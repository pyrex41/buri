"""Replay the conditional arithmetic theorems over captured instruction bytes."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import tempfile


def run_holmake(command, *, cwd, timeout):
    """Keep a timed-out theory builder from writing after its workdir closes."""
    # Popen can receive SIGTERM before it returns a process-group handle.
    # Defer cancellation until we own the handle and can reap the group.
    pending = None
    waiting = False

    def cancelled(signum, frame):
        nonlocal pending
        pending = signum
        if waiting:
            raise SystemExit(128 + signum)

    previous = signal.signal(signal.SIGTERM, cancelled)
    try:
        with subprocess.Popen(command, cwd=cwd, start_new_session=True) as job:
            try:
                waiting = True
                if pending is not None:
                    raise SystemExit(128 + pending)
                code = job.wait(timeout=timeout)
                if code:
                    raise subprocess.CalledProcessError(code, command)
            except BaseException:
                waiting = False
                try:
                    os.killpg(job.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                job.wait()
                raise
            finally:
                waiting = False
    finally:
        signal.signal(signal.SIGTERM, previous)
    if pending is not None:
        raise SystemExit(128 + pending)


def stage(root, work):
    """Return flat Holmake -I arguments. Keep work alive while using the theory."""
    root = Path(root).resolve()
    work = Path(work).resolve()
    hol = Path(os.environ.get('HOL4_ROOT', root / '.tools/hol4-k14')).resolve(strict=True)
    pins = json.loads((root / 'migration/l3-sources.json').read_text())
    base = 'src/hol-kananaskis-14/examples/l3-machine-code/'
    sources = ('common/Import.sig', 'common/Import.sml', 'riscv/model/riscvScript.sml')
    if set(pins) != {base + name for name in sources}:
        raise ValueError('unexpected L3 source set')
    work.mkdir(parents=True, exist_ok=True)
    dest = Path(tempfile.mkdtemp(prefix='l3-', dir=work))
    # Holdep requires only Import and the generated script outside HOL4 sigobj.
    # Co-locating them avoids building unrelated examples in the Nix store.
    for name in sources:
        rel = base + name
        data = (hol / rel).read_bytes()
        if hashlib.sha256(data).hexdigest() != pins[rel]:
            raise ValueError('L3 source mismatch: ' + rel)
        (dest / Path(name).name).write_bytes(data)
    run_holmake([str(hol / 'bin/Holmake'), '--no_hmakefile', '-j2',
                    'riscvTheory.uo'], cwd=dest, timeout=600)
    for name in ('Import.ui', 'Import.uo', 'riscvTheory.dat', 'riscvTheory.uo'):
        if not (dest / name).stat().st_size:
            raise ValueError('empty L3 build output: ' + name)
    return ['-I', str(dest)]


parser = argparse.ArgumentParser()
mode = parser.add_mutually_exclusive_group()
mode.add_argument("--l3", action="store_true")
mode.add_argument("--allocator-candidates", action="store_true")
mode.add_argument("--growth-candidates", action="store_true")
mode.add_argument("--size-candidates", action="store_true")
mode.add_argument("--fast-candidates", action="store_true")
args = parser.parse_args()

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT/'migration'
record = json.loads((DATA/'installed-021.json').read_bytes())
lock = json.loads((ROOT/'ports/shen-jit/v021.lock.json').read_bytes())
trace = json.loads((DATA/'rv64-entry.json').read_bytes())
entry = json.loads((DATA/'entry-v021.json').read_bytes())
if (record['revision'] != lock['commit'] or lock['release'] != 'v0.21'
        or trace['revision'] != lock['commit'] or entry['revision'] != lock['commit']
        or trace['binary_sha256'] != lock['binary_sha256'] or trace['kind'] != 'empirical'
        or record['installation'] != 'UNKNOWN' or record['scope'] != 'conditional_byte_model'):
    raise SystemExit('unexpected byte model scope')


review = record['review']
if (review['evidence'] != 'independent_agent_review_only'
        or review['goals'].keys() != record['goals'].keys()
        or review['revision'] != record['revision']):
    raise SystemExit('installed review coverage drift')
for name, term in record['goals'].items():
    note = review['goals'][name]
    if (note['verdict'] != 'approved_local_model' or note['term_sha256'] != term
            or not note['scope']):
        raise SystemExit('missing installed model approval '+name)
for name in ('Bytes', 'Image', 'Contracts', 'Jump'):
    path = 'hol4/installed/'+name+'.sml'
    if review['models'][path] != record['inputs'][path]:
        raise SystemExit('installed review dependency drift '+path)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def source(name):
    data = (ROOT/name).read_bytes()
    if digest(data) != record['inputs'][name]:
        raise SystemExit('changed byte model input '+name)
    return data


def conclusions(path):
    result = {}
    for row in path.read_bytes().splitlines():
        name, term = row.split(b'\t', 1)
        if name.decode() in result:
            raise SystemExit('duplicate goal')
        result[name.decode()] = digest(term)
    return result


for path in record['inputs']:
    source(path)
with tempfile.TemporaryDirectory(prefix='buri-installed-') as tmp:
    work = Path(tmp)
    for model in ['buriRVEntryStep','buriRVArithmetic021','buriRVDispatch','buriRVFunction021']:
        name = model+'Script.sml'
        data = source('hol4/'+name)
        if digest(data) != entry['models'][model]:
            raise SystemExit('release model drift '+model)
        (work/name).write_bytes(data)
    (work/'buriTerm.sml').write_bytes(source('hol4/buriTerm.sml'))
    for key,name in [('trace','entry'),('memory','memory'),('exits','exits')]:
        filename = 'rv64-'+name+'.tsv'
        data = source('migration/'+filename)
        if digest(data) != trace[key+'_sha256']:
            raise SystemExit('changed trace '+name)
        (work/filename).write_bytes(data)
    (work/'rv64-blocks.tsv').write_bytes(source('migration/rv64-blocks.tsv'))

    def fragment(name):
        return source('hol4/installed/'+name+'.sml').decode()
    pieces = [fragment(n) for n in ('Header','Bytes','Image','Contracts','Jump')]
    pieces += ['val _ = buriTerm.emit "Installed021." goals;',
               'val _ = OS.FileSys.rename {old="buriInstalled021.terms",new="registered.terms"};',
               source('hol4/production/Replay.sml').decode(), fragment('Controls'), fragment('Blocks'),
               source('hol4/production/Arithmetic.sml').decode(),
               fragment('Fetch'), fragment('Steps'), fragment('Execution'), fragment('Witness'), fragment('Transfer'),
               'val _ = writeChecked ();', 'val _ = export_theory();']
    (work/'buriInstalled021Script.sml').write_text('\n'.join(pieces))
    run_holmake([ROOT/'scripts/hol4','-j2','buriInstalled021Theory.uo'],
                   cwd=work, timeout=420)
    registered = conclusions(work/'registered.terms')
    checked = conclusions(work/'buriInstalled021.terms')
    # Replay.sml uses the original Entry021 serializer prefix.
    if (len(registered) != 5 or registered != record['goals']
            or checked != {name.replace('Installed021.', 'Entry021.', 1): h
                           for name,h in registered.items()}):
        raise SystemExit('installed theorem mismatch')
    lines = (work/'.hollogs/buriInstalled021Theory').read_text().splitlines()
    if [s.split()[1] for s in lines if s.startswith('BURI_INSTALLED_CONTROL ')] != record['controls']:
        raise SystemExit('installed controls mismatch')
    print(json.dumps(dict(checked=registered, installation='UNKNOWN',
                          controls=record['controls']),sort_keys=True))
    if args.l3 or args.allocator_candidates or args.growth_candidates or args.fast_candidates or args.size_candidates:
        isa = json.loads((DATA/'l3-021.json').read_bytes())
        for path in ['migration/installed-021.json', 'migration/l3-sources.json']:
            if digest((ROOT/path).read_bytes()) != isa['inputs'][path]:
                raise SystemExit('L3 dependency drift '+path)

        def l3(name):
            path = 'hol4/l3/'+name+'.sml'
            data = (ROOT/path).read_bytes()
            if digest(data) != isa['inputs'][path]:
                raise SystemExit('L3 fragment drift '+path)
            return data.decode()

        allocator_path = 'migration/rv64-allocator.json'
        allocator_data = (ROOT/allocator_path).read_bytes()
        if digest(allocator_data) != isa['inputs'][allocator_path]:
            raise SystemExit('allocator artifact input drift')
        allocator = json.loads(allocator_data)
        allocator_symbols = {row['name']: row for row in allocator['symbols']}
        if (len(allocator_symbols) != len(allocator['symbols'])
                or not {'realloc', '__libc_realloc'} <= set(allocator_symbols)):
            raise SystemExit('allocator symbol set drift')
        realloc = allocator_symbols['realloc']
        libc_realloc = allocator_symbols['__libc_realloc']
        realloc_bytes = bytes.fromhex(realloc['data'])
        libc_realloc_bytes = bytes.fromhex(libc_realloc['data'])
        expected_projection = f'''(* Independent immutable projection value copied from the realloc entry in
   migration/rv64-allocator.json. *)
Definition lockedAllocatorReallocProjection021_def:
 lockedAllocatorReallocProjection021 : word8 list =
  [{';'.join('0x%02xw' % byte for byte in realloc_bytes)}]
End

(* Independent symbol address copied from the same locked artifact. *)
Definition lockedAllocatorLibcReallocAddress021_def:
 lockedAllocatorLibcReallocAddress021 : word64 = 0x{libc_realloc['address']:x}w
End
'''
        projection = l3('vmrootallocatorentry/Projection')
        if (allocator['kind'] != 'elf_symbol_bytes'
                or allocator['execution'] != 'UNKNOWN' or allocator['release'] != lock['release']
                or allocator['revision'] != lock['commit']
                or allocator['binary_sha256'] != lock['binary_sha256']
                or realloc['address'] != 0x4e1ee or realloc['size'] != 8
                or realloc['data'] != '1703000067008300'
                or realloc['data_sha256'] != '6904b729777635902da20058470733f1d3b99e4b97f64097cd6a094681fb980d'
                or len(realloc_bytes) != 8
                or digest(realloc_bytes) != realloc['data_sha256']
                or libc_realloc['address'] != 0x4e1f6
                or libc_realloc['data_sha256'] != 'd6d7522a9a32a750dd98da7ae90a6c3db26941994cc5c9a20b8cbc26d1316e40'
                or digest(libc_realloc_bytes) != libc_realloc['data_sha256']
                or projection != expected_projection):
            raise SystemExit('allocator entry projection drift')

        theories = [('L3Decode021', '', ['Header','Project','Contracts'], ['decode_blocks']),
                    ('L3Jal021', 'jal/', ['Header','Contracts'], ['jal_execution']),
                    ('L3JalNext021', 'next/', ['Header','Contracts'],
                     ['jal_next','bare_jal','bare_witness']),
                    ('L3Arity021', 'guard/', ['Header','Contracts'],
                     ['entry_li','entry_beq','arity_pair','arity_wrong','arity_witness']),
                    ('L3Body021', 'body/', ['Header','Contracts'],
                     ['move_in','operand','tags','mask','tag_guard','xor_args','add_or_borrow',
                      'carry_or_sub','xor_result','shift','overflow','fit_guard','save',
                      'move_out','return_address','return']),
                    ('L3Path021', 'path/', ['Header','Contracts'],
                     ['body_covered','arithmetic_path','path_witness','register_outcome','frame_gap']),
                    ('L3Reload021', 'reload/', ['Header','Contracts'],
                     ['reload_x','reload_y','reload_pair','reload_path','reload_witness']),
                    ('L3Retag021', 'retag/', ['Header','Contracts'],
                     ['retag_or','retag_mask','retag_branch','retag_path','retag_witness']),
                    ('L3Store021', 'store/', ['Header','Contracts'],
                     ['store_frame','store_top','store_first','store_second']),
                    ('L3Publish021', 'publish/', ['Header','Contracts'],
                     ['compute_top','read_first','read_second','selector',
                      'link_pc','link_add','primitive_jump']),
                    ('L3Transfer021', 'transfer/', ['Header','Contracts'],
                     ['preserve_inputs','primitive_transfer','transfer_witness']),
                    ('L3Overflow021', 'overflow/', ['Header','Contracts'],
                     ['overflow_transfer','overflow_witness']),
                    ('L3Stub021', 'stub/', ['Header','Contracts'],
                     ['stub_call','stub_witness']),
                    ('L3Call021', 'call/', ['Header','Contracts'],
                     ['overflow_heap','overflow_call','call_witness']),
                    ('L3Epilogue021', 'epilogue/', ['Header','Contracts'],
                     ['clear_count','restore_frame','primitive_return','return_witness']),
                    ('L3Resume021', 'resume/', ['Header','Contracts'],
                     ['resume_stub','resume_witness']),
                    ('L3Rejoin021', 'rejoin/', ['Header','Contracts'],
                     ['return_dispatch','dispatch_witness']),
                    ('L3Exit021', 'exit/', ['Header','Contracts'],
                     ['save_result','exit_steps','caller_return','exit_witness']),
                    ('L3Finish021', 'finish/', ['Header','Contracts'],
                     ['ordinary_return','ordinary_witness']),
                    ('L3Stack021', 'stack/', ['Header','Contracts'],
                     ['primitive_stack','stack_witness']),
                    ('L3CallStack021', 'callstack/', ['Header','Contracts'],
                     ['overflow_sp','call_sp','call_stack','call_stack_witness']),
                    ('L3Selector021', 'selector/', ['Header','Contracts'],
                     ['selector_lookup','selector_oob','selector_arithmetic',
                      'selector_witness','selector_table_witness']),
                    ('L3Enter021', 'enter/', ['Header','Contracts'],
                     ['publish_count','enter_steps','primitive_enter','enter_witness']),
                    ('L3Prologue021', 'prologue/', ['Header','Contracts'],
                     ['primitive_prologue','prologue_witness']),
                    ('L3Bridge021', 'bridge/', ['Header','Contracts'],
                     ['helper_install','overflow_run','bridge_witness']),
                    ('L3RunStack021', 'runstack/', ['Header','Contracts'],
                     ['run_stack','run_limit','run_stack_witness']),
                    ('L3Operands021', 'operands/', ['Header','Contracts'],
                     ['bridge_operands','operands_stable','run_operands','operands_witness']),
                    ('L3RunSelector021', 'runselector/', ['Header','Contracts'],
                     ['run_reject','run_lookup','run_selector_witness']),
                    ('L3RunLive021', 'runlive/', ['Header','Contracts'],
                     ['table_live','run_frame','run_live_witness']),
                    ('L3RunTable021', 'runtable/', ['Header','Contracts'],
                     ['table_lookup','arithmetic_slots']),
                    ('L3RunTransfer021', 'runtransfer/', ['Header','Contracts'],
                     ['run_transfer','run_transfer_witness']),
                    ('L3RunDispatch021', 'rundispatch/', ['Header','Contracts'],
                     ['dispatch_slot','dispatch_table','overflow_dispatch','dispatch_witness']),
                    ('L3RunTags021', 'runtags/', ['Header','Contracts'],
                     ['run_tag_first','run_tag_second','run_tags','run_tags_witness']),
                    ('L3RunOpClass021', 'runopclass/', ['Header','Contracts'],
                     ['op_sext','op_class','op_arithmetic','op_class_witness']),
                    ('L3RunIntegerBranch021', 'runintegerbranch/', ['Header','Contracts'],
                     ['run_integer_branch','run_integer_branch_witness']),
                    ('L3RunIntegerEntry021', 'runintegerentry/', ['Header','Contracts'],
                     ['integer_code','overflow_integer','integer_witness']),
                    ('L3RunUntag021', 'rununtag/', ['Header','Contracts'],
                     ['run_untag','run_untag_witness']),
                    ('L3RunOpRoute021', 'runoproute/', ['Header','Contracts'],
                     ['op_route','op_route_arithmetic','op_route_witness']),
                    ('L3RunOpCalc021', 'runopcalc/', ['Header','Contracts'],
                     ['run_op_calc','run_op_calc_witness']),
                    ('L3RunValue021', 'runvalue/', ['Header','Contracts'],
                     ['run_shift','run_exact','run_fit','run_value_witness']),
                    ('L3RunRange021', 'runrange/', ['Header','Contracts'],
                     ['run_range','run_range_witness']),
                    ('L3RunOverflowExit021', 'runoverflowexit/', ['Header','Contracts'],
                     ['exit_code','integer_result','overflow_exit','exit_witness']),
                    ('L3RunExitSetup021', 'runexitsetup/', ['Header','Contracts'],
                     ['exit_setup_0','exit_setup_1','exit_setup_2','exit_setup_3','exit_setup_4',
                      'exit_setup_composed','exit_setup_witness']),
                    ('L3RunExitCall021', 'runexitcall/', ['Header','Contracts'],
                     ['run_exit_call','run_exit_call_witness']),
                    ('L3RunRaiseEntry021', 'runraiseentry/', ['Header','Contracts'],
                     ['raise_code','raise_message','overflow_raise','raise_witness']),
                    ('L3RaiseRoot021', 'raiseroot/', ['Header','Contracts'],
                     ['raise_root','raise_root_witness']),
                    ('L3RaiseFrame021', 'raiseframe/', ['Header','Contracts'],
                     ['raise_frame','raise_frame_witness']),
                    ('L3RaiseQuiet021', 'raisequiet/', ['Header','Contracts'],
                     ['raise_quiet_empty','raise_quiet_nonempty',
                      'raise_quiet_empty_witness','raise_quiet_nonempty_witness']),
                    ('L3RaiseInstallPacket021','raiseinstall/', ['Header','Projection','Contracts'],
                     ['locked_projection_slices','projection_slices_and_install_imply_components',
                      'arbitrary_projection_counterexample','locked_install_implies_components',
                      'locked_projection_nonvacuity']),
                    ('L3RaiseEmptyCall021','raiseempty/', ['Header','Contracts'],
                     ['raise_empty_call','raise_empty_call_witness']),
                    ('L3VMRootFields021', 'vmrootfields/', ['Header','Contracts'],
                     ['vm_root_fields', 'vm_root_fields_witness']),
                    ('LunaVMRootRealloc021', 'vmrootrealloc/', ['Header','Contracts'],
                     ['vm_root_realloc_call', 'vm_root_realloc_call_witness']),
                    ('L3VMRootFrame021', 'vmrootframe/', ['Header','Contracts'],
                     ['vm_root_frame', 'vm_root_frame_witness']),
                    ('L3RunVmRootCapacity021', 'vmrootcapacity/', ['Header','Contracts'],
                     ['vm_root_capacity', 'vm_root_capacity_witness', 'vm_root_capacity_unsigned_witness']),
                    ('L3VMRootReturn021', 'vmrootreturn/', ['Header','Contracts'],
                     ['vm_root_return', 'vm_root_return_witness']),
                    ('L3VmRootNullDraft', 'vmrootnull/', ['Header','Contracts'],
                     ['vm_root_branch_a', 'vm_root_branch_b', 'vm_root_branch_a_witness_taken', 'vm_root_branch_a_witness_fallthrough', 'vm_root_branch_b_witness_taken', 'vm_root_branch_b_witness_fallthrough']),
                    ('L3VmRootPublish021', 'vmrootpublish/', ['Header', 'Contracts'],
                     ['vm_root_publish_first', 'vm_root_publish_second', 'vm_root_publish_slli', 'vm_root_publish_add', 'vm_root_publish_final_store', 'vm_root_publish_composed', 'vm_root_publish_witness', 'vm_root_publish_live', 'vm_root_publish_live_witness']),
                    ('L3VMRootPrefix021', 'vmrootprefix/', ['Header', 'Contracts'],
                     ['vm_root_prefix', 'vm_root_prefix_count_lt_capacity_witness', 'vm_root_prefix_count_eq_capacity_witness']),
                    ('L3VmRootGrowth021', 'vmrootgrowth/', ['Header', 'Contracts'],
                     ['vm_root_growth_init', 'vm_root_growth_step', 'vm_root_growth_bounded', 'vm_root_growth_witness', 'vm_root_growth_bounded_witness']),
                    ('L3RaiseProtected021', 'raiseprotected/', ['Header', 'Contracts'],
                     ['raise_protected_bytes', 'raise_protected_callee']),
                    ('L3VmRootImage021', 'vmrootimage/', ['Header', 'Contracts'],
                     ['vm_root_image_shape', 'vm_root_install_implies_six', 'vm_root_image_witness']),
                    ('LunaVMRootResume021', 'vmrootresume/', ['Header', 'Projection', 'Contracts'],
                     ['vm_root_resume_projection_slice', 'vm_root_resume_count_reload', 'vm_root_resume_capacity_store', 'vm_root_resume_modulo_increment', 'vm_root_resume_jump', 'vm_root_resume_composed', 'vm_root_resume_general_witness']),
                    ('L3VmRootFatalDraft', 'vmrootfatal/', ['Header', 'Contracts'],
                     ['vm_root_fprintf_segment', 'vm_root_abort_segment', 'vm_root_fprintf_witness', 'vm_root_abort_witness']),
                    ('L3OverflowRoot021', 'overflowroot/', ['Header', 'Contracts'],
                     ['overflow_root_entry', 'overflow_root_entry_witness']),
                    ('L3VmRootResources021', 'vmrootresources/', ['Header', 'Contracts'],
                     ['vm_root_resource_iterations', 'vm_root_resource_finite_safe', 'vm_root_resource_iteration_bound', 'vm_root_resource_equal_capacity', 'vm_root_resource_zero_target', 'vm_root_resource_zero_capacity_positive_target', 'vm_root_resource_overflow_boundary', 'vm_root_resource_final_double_wrap_boundary', 'vm_root_resource_init', 'vm_root_resource_init_zero_witness', 'vm_root_resource_safe_loop_witness', 'vm_root_resource_fallback_safe_execution', 'vm_root_resource_final_double_wrap_execution']),
                    ('L3VmRootResourceDiscipline021', 'vmrootresourcediscipline/', ['Header', 'Contracts'],
                     ['vm_root_resource_fast_push_preserves_bounds', 'vm_root_resource_zero_fallback_preserves_bounds',
                      'vm_root_resource_doubling_push_preserves_bounds', 'vm_root_resource_allocator_limit_rejects_2_to_59',
                      'vm_root_resource_bounded_pop_preserves_bounds', 'vm_root_resource_bounded_multi_pop_preserves_bounds',
                      'vm_root_resource_callback_restore_preserves_bounds',
                      'vm_root_resource_doubling_boundary_and_next_request_wrap']),
                    ('L3VmRootImageAll021', 'vmrootimageall/', ['Header', 'Contracts'],
                     ['vm_root_image_shape_all', 'vm_root_install_implies_all', 'vm_root_image_witness_all', 'vm_root_joint_satisfiability']),
                    ('L3VmRootCallerBounds021', 'vmrootcallerbounds/', ['Header','Contracts'],
                     ['vm_root_caller_full_implies_equality','vm_root_caller_size_bound_gives_increment_no_wrap',
                      'vm_root_caller_allocation_size_exact','vm_root_caller_allocation_size_boundary',
                      'vm_root_caller_zero_fallback_loop','vm_root_caller_positive_full_loop',
                      'vm_root_caller_positive_full_loop_boundary','vm_root_caller_size_and_loop_both_fail_boundary',
                      'vm_root_caller_size_safe_implies_loop_no_wrap','vm_root_caller_input_bound_nonvacuity']),
                    ('L3VmRootGrowthArgs021', 'vmrootgrowthargs/', ['Header','Contracts'],
                     ['vm_root_growth_args_full_count_capacity','vm_root_growth_args_zero_fallback',
                      'vm_root_growth_args_safe_input','vm_root_growth_args_fallback_witness',
                      'vm_root_growth_args_positive_witness']),
                    ('L3VmRootZeroInit021', 'vmrootzeroinit/', ['Header','Contracts'],
                     ['vm_root_init_zero_bytes_imply_three_fields','vm_root_init_zero_prefix_implies_three_fields',
                      'vm_root_init_zero_bytes_satisfiable','vm_root_init_nonwrap_satisfiable',
                      'vm_root_init_zero_prefix_satisfiable','vm_root_init_offsets_nonwrapping']),
                    ('L3VmRootReallocSuccess021', 'vmrootreallocsuccess/', ['Header','Contracts'],
                     ['vm_root_realloc_success_composed','vm_root_realloc_success_joint_witness']),
                    ('L3ReallocFailureDraft', 'vmrootreallocfailure/', ['Header','Contracts'],
                     ['vm_root_null_to_fprintf_entry','vm_root_null_fprintf_joint_witness']),
                    ('L3AllocatorEntryDraft', 'vmrootallocatorentry/', ['Header','Projection','Contracts'],
                     ['allocator_realloc_entry_projection','allocator_realloc_code_projection',
                      'allocator_realloc_two_step_forwarding','allocator_realloc_entry_nonhalted_witness']),
                    ('L3VmRootRequestBridge021', 'vmrootrequestbridge/', ['Header','Contracts'],
                     ['vm_root_request_positive_capacity_exact','vm_root_request_guard_and_capacity_bridge',
                      'vm_root_request_positive_full_push_preserves_invariant',
                      'vm_root_request_guard_implies_allocator_arithmetic_bound',
                      'vm_root_request_restore_invariant','vm_root_request_zero_fallback',
                      'vm_root_request_guard_alone_allows_wrap_witness']),
                    ('L3AllocatorGuard021', 'allocatorguard/', ['Header','Contracts'],
                     ['allocator_guard_entry_witness','allocator_nonnull_prefix_reachability_witness',
                      'allocator_nonnull_prefix_to_size_guard','allocator_null_branch_witness',
                      'allocator_null_delegation','allocator_size_guard_fallthrough_witness',
                      'allocator_size_guard_taken_witness','allocator_size_guard_two_way']),
                    ('L3MallocPrefix021', 'mallocprefix/', ['Header','Contracts'],
                     ['allocator_malloc_prefix_to_size_compare','allocator_malloc_size_comparison_step',
                      'allocator_malloc_size_guard_512_witness','allocator_malloc_size_guard_equality_witness']),
                    ('L3RootGrowthGuard021', 'rootgrowthguard/', ['Header','Contracts'],
                     ['root_growth_nonnull_guard','root_growth_zero_to_malloc',
                      'root_growth_full_witnesses','root_growth_zero_witness'])]
        models = {f'hol4/l3/{folder}{name}.sml': isa['inputs'][f'hol4/l3/{folder}{name}.sml']
                  for _,folder,names,_ in theories for name in names}
        models['migration/l3-sources.json'] = isa['inputs']['migration/l3-sources.json']
        models.update({path: review['models'][path] for path in
                       ('hol4/installed/'+n+'.sml' for n in ('Bytes','Image','Contracts','Jump'))})
        if (isa['review'] != dict(verdict='approved_local_model', reviewers=['kt2','qe61a'],
                                 models=models, goals=isa['goals'])
                or isa['scope'] != 'Installed arithmetic paths through conditional primitive call and separate helper return under masked bare RV64'
                or isa['full_step_refinement'] != 'UNKNOWN'):
            raise SystemExit('L3 scope or review drift')
        includes = stage(ROOT,work)
        results = {}
        allocator_folders = {
            'allocatorguard/': ('vm-root-allocator-guard', 'AllocatorGuard021'),
            'mallocprefix/': ('vm-root-malloc-prefix', 'AllocatorMallocPrefix021'),
            'rootgrowthguard/': ('vm-root-growth-guard', 'RootGrowthGuard021'),
        }

        def pinned_input(path):
            data = (ROOT/path).read_bytes()
            if digest(data) != isa['inputs'][path]:
                raise SystemExit('allocator input drift '+path)
            return data

        packets = json.loads(pinned_input('migration/allocator-candidates.json'))
        if args.allocator_candidates:
            # Build prerequisites through Store. Only --l3 can report full coverage.
            stop = next(i for i, row in enumerate(theories) if row[0] == 'L3Store021')
            selected = theories[:stop+1] + [
                row for row in theories if row[1] in ('allocatorguard/', 'mallocprefix/')]
        else:
            selected = theories
        for theory,folder,names,goals in selected:
            base = 'buri'+theory
            pieces = [l3(folder+n) for n in names]
            pieces += [f'val _ = buriTerm.emit "{theory}." goals;',
                       f'val _ = OS.FileSys.rename {{old="{base}.terms",new="{base}.typed"}};',
                       source('hol4/production/Replay.sml').decode()]
            if folder in ('jal/', 'next/', 'guard/', 'body/', 'reload/', 'retag/',
                          'store/', 'publish/', 'stub/', 'epilogue/', 'resume/', 'exit/'):
                pieces.append(l3('jal/Jump'))
            if folder in ('guard/', 'body/', 'reload/', 'retag/', 'store/', 'publish/',
                          'stub/', 'epilogue/', 'resume/', 'exit/'):
                pieces.extend(l3('guard/'+n) for n in
                              ('FetchFrame','Interrupts','Projections'))
            if folder in ('stub/', 'resume/', 'exit/'):
                pieces.append(l3('StubBytes'))
                (work/'rv64-primitive.tsv').write_bytes(source('migration/rv64-primitive.tsv'))
            if folder in ('epilogue/', 'resume/', 'exit/'):
                pieces.extend(l3('body/'+n) for n in ('Read','LD','Registers'))
                if folder == 'epilogue/':
                    artifact = json.loads(source('migration/rv64-call-bytes.json'))
                    helper = artifact['functions']['sj_primitive']
                    if (artifact['revision'] != lock['commit'] or artifact['kind'] != 'elf_bytes'
                            or artifact['binary_sha256'] != lock['binary_sha256']
                            or artifact['execution'] != 'UNKNOWN' or helper['address'] != '0x1da40'
                            or helper['size'] != 62):
                        raise SystemExit('unexpected helper byte source')
                    (work/'sj_primitive.bin').write_bytes(bytes.fromhex(helper['data']))
                    pieces.append(l3('store/Mem'))
                    proofs = ['Samples','Fetch','SW','Clear','Restore','Compose','Witness']
                elif folder == 'exit/':
                    pieces.extend(l3('store/'+n) for n in ('Mem','SD','Agree'))
                    proofs = ['Samples','Fetch','Save','Steps','Compose','Witness']
                else:
                    proofs = ['Samples','Fetch','Steps','Compose','Witness']
            elif folder in ('selector/', 'enter/'):
                pieces.append(l3('jal/Jump'))
                pieces.extend(l3('guard/'+n) for n in ('FetchFrame','Interrupts','Projections'))
                pieces.append(l3('body/Registers'))
                if folder == 'selector/':
                    layout = json.loads(source('migration/rv64-primitives.json'))
                    table = bytes.fromhex(source('migration/rv64-primitive-table.hex').decode())
                    if (layout['revision'] != lock['commit'] or layout['proof'] != 'UNKNOWN'
                            or layout['kind'] != 'static_ELF_observation'
                            or layout['executable'] != lock['binary_sha256']
                            or layout['layout'] != dict(address=0x60588, offset=0x50588,
                                                       size=2384, sha256=digest(table))
                            or len(table) != 2384):
                        raise SystemExit('unexpected primitive table projection')
                    (work/'primitive-table.bin').write_bytes(table)
                    proofs = ['Samples','Steps','Load','Compose','Arithmetic','Witness']
                else:
                    pieces.append(l3('store/Mem'))
                    proofs = ['Samples','Steps','SW','Outside','Publish','Compose','Witness']
            elif folder == 'prologue/':
                proofs = ['Keep','Prefix','Compose','Witness']
            elif folder == 'bridge/':
                body = json.loads(source('migration/rv64-call-bytes.json'))['functions']['run_primitive']
                code = bytes.fromhex(body['data'])
                if (body['address'] != '0x1da80' or body['file_offset'] != 0xda80
                        or body['size'] != 8190 or len(code) != 8190
                        or digest(code) != '2b541325ed188a08310e8c02aae072fe121636abb8c71a97b1f5694b57004c41'):
                    raise SystemExit('unexpected run_primitive projection')
                (work/'run_primitive.bin').write_bytes(code)
                proofs = ['Image','Outside','Install','Compose','Layout','Witness','Literal']
            elif folder == 'operands/':
                pieces.extend(l3('stack/'+n) for n in ('Preserve','Keep'))
                proofs = ['Stable','Read','Compose']
            elif folder in ('runstack/', 'runselector/'):
                pieces.append(l3('jal/Jump'))
                pieces.extend(l3('guard/'+n) for n in ('FetchFrame','Interrupts','Projections'))
                pieces.append(l3('body/Registers'))
                if folder == 'runstack/':
                    pieces.extend(l3('store/'+n) for n in ('Mem','SD','Agree'))
                    proofs = ['Samples','Preserve','Read','Steps','Compose','Witness']
                else:
                    proofs = ['Samples','Load','Steps','LW','Compose','Witness']
            elif folder == 'runlive/':
                jt = json.loads(source('migration/rv64-run-table.json'))
                data = bytes.fromhex(jt['data'])
                if (jt['execution'] != 'UNKNOWN' or jt['kind'] != 'elf_jump_table_bytes'
                        or jt['binary_sha256'] != lock['binary_sha256'] or jt['revision'] != lock['commit']
                        or jt['address'] != '0x5d5a0' or jt['file_offset'] != 0x4d5a0
                        or jt['size'] != 596 or len(data) != 596
                        or digest(data) != '41634f87b11d2ef0d5649b5618b6bf2932d82d3aeb0adc5fa6c7d2778cb996b0'):
                    raise SystemExit('changed run_primitive dispatch table')
                (work/'run-table.bin').write_bytes(data)
                pieces.extend(l3(n) for n in ('stack/Preserve','bridge/Image','RuntimePrefix',
                                               'bridge/Outside','enter/Outside','bridge/Layout','RuntimeInstances'))
                pieces.extend(l3(folder+n) for n in ('Prefix','Table','Compose','Layout'))
                pieces.append(l3('RuntimeModel'))
                proofs = ['Witness','Literal']
            elif folder == 'runtable/':
                proofs = ['Lookup','Arithmetic']
            elif folder == 'runtransfer/':
                pieces.extend(l3(n) for n in ('jal/Jump','guard/FetchFrame','guard/Interrupts',
                                               'guard/Projections','body/Registers','body/Read','body/LD'))
                proofs = ['Samples','Steps','Compose','Witness']
            elif folder == 'rundispatch/':
                pieces.extend(l3(n) for n in ('RuntimePrefix','RuntimeInstances'))
                proofs = ['Prefix','Dispatch','Compose','Witness','Literal']
            elif folder in ('runtags/', 'runopclass/', 'runintegerbranch/',
                             'rununtag/', 'runoproute/', 'runopcalc/', 'runrange/',
                             'runexitsetup/', 'runexitcall/', 'raiseroot/'):
                pieces.extend(l3(n) for n in ('jal/Jump','guard/FetchFrame','guard/Interrupts','guard/Projections'))
                if folder == 'runintegerbranch/':
                    proofs = ['Steps','Witness']
                else:
                    pieces.append(l3('body/Registers'))
                    proofs = ['Steps','Witness'] if folder == 'runopcalc/' else ['Steps','Compose','Witness']
            elif folder in ('runintegerentry/', 'runoverflowexit/'):
                pieces.append(l3('RuntimeSites'))
                pieces.append(l3('RuntimeInstances'))
                proofs = ['Code','Compose','Witness','Literal']
                if folder == 'runoverflowexit/':
                    proofs.insert(1, 'Result')
            elif folder in ('vmrootpublish/', 'vmrootprefix/'):
                pieces.extend(l3(n) for n in ('jal/Jump','guard/FetchFrame','guard/Interrupts',
                                               'guard/Projections','body/Registers','store/SD','store/Agree','store/Mem'))
                proofs = (['Preserve','Compose','Witness'] if folder == 'vmrootprefix/' else
                          ['Fetch','Steps','Stores','Compose','Read','Order','Finish','Layout','Witness','Live'])
            elif folder == 'vmrootgrowth/':
                pieces.extend(l3(n) for n in ('jal/Jump','guard/FetchFrame','guard/Interrupts',
                                               'guard/Projections','body/Registers'))
                proofs = ['Init','Steps','Compose','Bound','Witness']
            elif folder == 'raiseprotected/':
                proofs = ['Proof']
            elif folder == 'vmrootimage/':
                image = json.loads(source('migration/rv64-root.json'))
                raw = bytes.fromhex(image['data'])
                if (image['binary_sha256'] != lock['binary_sha256'] or image['revision'] != lock['commit']
                        or image['address'] != '0x110c0' or image['file_offset'] != 0x10c0
                        or image['size'] != 148 or len(raw) != 148 or image['symbol'] != 'vm_root'):
                    raise SystemExit('changed vm_root projection')
                (work/'root.bin').write_bytes(raw)
                pieces.append(l3('RuntimeInstances'))
                proofs = ['Proof','Literal']
            elif folder in ('vmrootresume/', 'vmrootfatal/'):
                pieces.extend(l3(n) for n in ('jal/Jump','guard/FetchFrame','guard/Interrupts',
                                               'guard/Projections','body/Registers'))
                if folder == 'vmrootresume/':
                    pieces.extend(l3(n) for n in ('body/Read','body/LD','store/Mem','store/Agree','store/SD'))
                    proofs = ['Proof']
                else:
                    proofs = ['Abort','Read','Print','Replay']
            elif folder == 'overflowroot/':
                proofs = ['Compose','Open','Witness','Layout','Model','Finish']
            elif folder == 'vmrootresources/':
                proofs = ['Operations','Witness','Arithmetic']
            elif folder == 'vmrootresourcediscipline/':
                proofs = ['Proof']
            elif folder == 'vmrootimageall/':
                proofs = ['Proof']
            elif folder == 'vmrootcallerbounds/':
                proofs = ['Proof']
            elif folder == 'vmrootgrowthargs/':
                proofs = ['Proof','Witness']
            elif folder == 'vmrootzeroinit/':
                proofs = ['Proof']
            elif folder == 'vmrootreallocsuccess/':
                proofs = ['Proof']
            elif folder == 'vmrootreallocfailure/':
                proofs = ['Proof']
            elif folder == 'vmrootallocatorentry/':
                pieces.extend(l3(n) for n in ('guard/FetchFrame','guard/Interrupts','guard/Projections'))
                proofs = ['Proof']
            elif folder == 'vmrootrequestbridge/':
                proofs = ['Proof']
            elif folder == 'vmrootnull/':
                pieces.extend(l3('guard/'+n) for n in ('FetchFrame','Projections','Interrupts'))
                proofs = ['Replay']
            elif folder in ('vmrootframe/', 'vmrootreturn/', 'vmrootcapacity/',
                             'vmrootfields/', 'vmrootrealloc/'):
                pieces.extend(l3(n) for n in ('jal/Jump','guard/FetchFrame','guard/Interrupts',
                                               'guard/Projections','body/Registers'))
                if folder == 'vmrootframe/':
                    pieces.extend(l3('store/'+n) for n in ('SD','Agree','Mem'))
                    proofs = ['Fetch','Steps','Preserve','Stores','Readbacks','Compose','Witness']
                elif folder == 'vmrootfields/':
                    pieces.extend(l3('body/'+n) for n in ('Read','LD'))
                    proofs = ['Steps','Compose','Witness']
                elif folder == 'vmrootrealloc/':
                    pieces.extend(l3('body/'+n) for n in ('Read','LD'))
                    proofs = ['Fetch','Proof','Compose','Witness']
                elif folder == 'vmrootreturn/':
                    pieces.extend(l3('body/'+n) for n in ('Read','LD'))
                    proofs = ['Fetch','Steps','Compose','Witness']
                else:
                    proofs = ['Steps','Compose','Witness']
            elif folder == 'raiseempty/':
                proofs = ['Proof','Witness']
            elif folder == 'raiseinstall/':
                image = json.loads(source('migration/rv64-raise.json'))
                raw = bytes.fromhex(image['data'])
                if (image['binary_sha256'] != lock['binary_sha256'] or image['revision'] != lock['commit']
                        or image['address'] != '0x1c500' or image['file_offset'] != 0xc500
                        or image['size'] != 278 or len(raw) != 278 or image['symbol'] != 'raise_with'):
                    raise SystemExit('changed raise_with projection')
                (work/'raise_with.bin').write_bytes(raw)
                pieces.append(l3('RuntimeInstances'))
                proofs = ['Proof','Literal']
            elif folder == 'raisequiet/':
                pieces.extend(l3(n) for n in ('jal/Jump','guard/FetchFrame','guard/Interrupts',
                                               'guard/Projections','body/Registers','body/Read','body/LD'))
                proofs = ['Fetch','Proof','Compose','Empty','Witness']
            elif folder == 'raiseframe/':
                pieces.extend(l3(n) for n in ('jal/Jump','guard/FetchFrame','guard/Interrupts',
                                               'guard/Projections','body/Registers','body/Read',
                                               'body/LD','store/Mem','store/Agree','store/SD'))
                proofs = ['Fetch','Preserve','Stores','Moves','Count','Compose','Readbacks','Finish','Witness']
            elif folder == 'runraiseentry/':
                msg = json.loads(source('migration/rv64-overflow-message.json'))
                message = bytes.fromhex(msg['data'])
                if (msg['execution'] != 'UNKNOWN' or msg['kind'] != 'elf_overflow_message_bytes'
                        or msg['revision'] != lock['commit'] or msg['binary_sha256'] != lock['binary_sha256']
                        or msg['address'] != '0x5940a' or msg['file_offset'] != 0x4940a
                        or msg['size'] != 17 or len(message) != 17):
                    raise SystemExit('changed runtime message projection')
                (work/'overflow-message.bin').write_bytes(message)
                pieces.extend(l3(n) for n in ('bridge/Layout','runlive/Layout','RuntimeModel',
                                               'RuntimeSites','RuntimeInstances'))
                proofs = ['Code','Message','Compose','Witness','Literal']
            elif folder == 'runvalue/':
                pieces.append(source('hol4/production/Arithmetic.sml').decode())
                proofs = ['Proof']
            elif folder == 'stack/':
                # The epilogue projection stages the same locked 62-byte function.
                pieces.append(l3('jal/Jump'))
                pieces.extend(l3('guard/'+n) for n in ('FetchFrame','Interrupts','Projections'))
                pieces.append(l3('body/Registers'))
                pieces.extend(l3('store/'+n) for n in ('Mem','SD','Agree'))
                proofs = ['Samples','Preserve','Keep','Steps','Compose','Witness']
            elif folder == 'callstack/':
                pieces.extend([l3('overflow/Path'), l3('stub/Preserve')])
                proofs = ['Compose','Layout','Witness']
            elif folder in ('rejoin/', 'finish/'):
                proofs = ['Compose','Witness']
            elif folder == 'body/':
                pieces.append(fragment('Fetch'))
                proofs = ['Read','LD','Registers','Sim','Proof']
            elif folder in ('reload/', 'retag/', 'store/', 'publish/', 'stub/'):
                (work/'rv64-slow.tsv').write_bytes(source('migration/rv64-slow.tsv'))
                pieces.append(l3('Continuation'))
                if folder in ('reload/', 'publish/'):
                    pieces.extend(l3('body/'+n) for n in ('Read','LD'))
                pieces.append(l3('body/Registers'))
                if folder == 'store/':
                    proofs = ['SD','Agree','Mem','Fetch','Samples','Steps']
                elif folder == 'stub/':
                    pieces.extend(l3('store/'+n) for n in ('SD','Agree','Mem'))
                    proofs = ['Samples','Steps','Preserve','Compose','Witness']
                elif folder == 'publish/':
                    proofs = ['Fetch','Samples','Load','Steps']
                else:
                    proofs = ['Samples','Steps','Path','Witness']
            elif folder == 'transfer/':
                (work/'rv64-slow.tsv').write_bytes(source('migration/rv64-slow.tsv'))
                pieces.append(l3('Continuation'))
                proofs = ['Samples','Preserve','Compose','Witness']
            elif folder in ('overflow/', 'call/'):
                pieces.append(l3('overflow/Path'))
                if folder == 'call/':
                    pieces.append(l3('stub/Preserve'))
                proofs = ['Compose','Witness']
            elif folder == 'path/':
                pieces += ['open buriRVArithmetic021Theory;',
                           source('hol4/production/Arithmetic.sml').decode(),
                           fragment('Fetch'),fragment('Steps')]
                proofs = ['Coverage','Compose','Witness','Finish']
            elif folder == 'guard/':
                proofs = ['Fetch','Step','Witness']
            elif folder in allocator_folders:
                task, prefix = allocator_folders[folder]
                packet = packets[task]
                if packet['pending'] or sorted(packet['expected']) != sorted(goals):
                    raise SystemExit('incomplete allocator packet '+task)

                def fragment_bytes(path):
                    data = pinned_input(path)
                    if digest(data) != packet['inputs'][path]:
                        raise SystemExit('allocator packet drift '+path)
                    return data

                draft = 'migration/l3-drafts/'+task+'/'
                for name in names:
                    if fragment_bytes(draft+name+'.sml').decode() != l3(folder+name):
                        raise SystemExit('allocator model drift '+task)
                reviewed = fragment_bytes(draft+'reviewed.tsv')
                if folder != 'rootgrowthguard/':
                    pieces += [l3(n) for n in ('guard/FetchFrame','guard/Projections',
                                               'guard/Interrupts','body/Registers')]
                    pieces.append(fragment_bytes('hol4/allocator/StoreOrder.sml').decode())
                if folder == 'allocatorguard/':
                    pieces.append(fragment_bytes('hol4/allocator/'+task+'/SavedOrder.sml').decode())
                pieces.append(fragment_bytes('hol4/allocator/'+task+'/Proof.sml').decode())
                proofs = []
            else:
                proofs = ['Proof']
            if folder == 'vmrootrequestbridge/':
                plan_path = 'hol4/l3/vmrootrequestbridge/request.plan'
                with (ROOT/plan_path).open('rb') as stream:
                    plan = stream.read(65)
                if len(plan) > 64 or digest(plan) != isa['inputs'][plan_path]:
                    raise SystemExit('request plan input drift')
                (work/'candidate.plan').write_bytes(plan)
            pieces.extend(l3(folder+n) for n in proofs)
            pieces += ['val _ = writeChecked ();', 'val _ = export_theory();']
            (work/(base+'Script.sml')).write_text('\n'.join(pieces))
            run_holmake([ROOT/'scripts/hol4','--no_prereqs',*includes,
                            '-j1',base+'Theory.uo'],cwd=work,timeout=420)
            typed = conclusions(work/(base+'.typed'))
            proved = conclusions(work/(base+'.terms'))
            expected = {theory+'.'+g: isa['goals'][theory+'.'+g] for g in goals}
            if typed != expected or proved != {'Entry021.'+g: expected[theory+'.'+g] for g in goals}:
                raise SystemExit('L3 theorem mismatch '+theory)
            if folder in allocator_folders:
                rows = (work/(base+'.typed')).read_bytes().splitlines(keepends=True)
                original = b''.join(prefix.encode()+row[len(theory):] for row in rows)
                if original != reviewed:
                    raise SystemExit('allocator reviewed statement drift '+task)
                if args.allocator_candidates or args.growth_candidates:
                    print(json.dumps(dict(packet=task, checked=proved, pending=[],
                                          full_step_refinement='UNKNOWN'), sort_keys=True))
            results.update(typed)
        if args.fast_candidates or args.size_candidates:
            if results != isa['goals']:
                raise SystemExit('L3 coverage drift before candidate replay')
            if args.size_candidates:
                task = 'vm-root-allocator-size'
                base, namespace = 'buriL3VmRootAllocatorSize021', 'AllocatorSize021.'
                index, snapshot = 'migration/allocator-size-candidates.json', 'reviewed.tsv'
                proof_paths = ['hol4/allocator/'+task+'/'+name+'.sml'
                               for name in ('Arithmetic', 'Compare', 'Witness', 'RequestBridge', 'CodeFrame', 'ErrnoStore', 'Restore', 'Readback', 'ErrnoCall', 'ErrnoMoves', 'Suffix', 'Rejection', 'HeaderReads')]
            else:
                task = 'vm-root-fast'
                base, namespace = 'buriL3VMRootFast021', 'L3VMRootFast021.'
                index, snapshot = 'migration/fast-candidates.json', 'typed.tsv'
                proof_paths = ['hol4/fast/'+n+'.sml' for n in ('Branch','Witness')]
            packet = json.loads(pinned_input(index))

            def candidate_input(path):
                data = (ROOT/path).read_bytes()
                if digest(data) != packet['inputs'][path]:
                    raise SystemExit('candidate source drift '+path)
                return data

            draft = 'migration/l3-drafts/'+task+'/'
            terms = candidate_input(draft+snapshot)
            parts = [candidate_input(draft+n+'.sml').decode() for n in ('Header','Contracts')]
            parts += [f'val _ = buriTerm.emit "{namespace}" goals;',
                      f'val _ = OS.FileSys.rename {{old="{base}.terms",new="{base}.typed"}};',
                      source('hol4/production/Replay.sml').decode()]
            if args.fast_candidates:
                parts += [l3(n) for n in ('jal/Jump','guard/FetchFrame','guard/Interrupts',
                                           'guard/Projections','body/Registers','store/SD',
                                           'store/Agree','store/Mem')]
            else:
                candidate_input('migration/rv64-errno.json')
                split = proof_paths.index('hol4/allocator/'+task+'/ErrnoStore.sml')
                parts += [candidate_input(path).decode() for path in proof_paths[:split]]
                parts += [l3(n) for n in ('guard/Projections','guard/FetchFrame',
                                           'guard/Interrupts','body/Registers','body/Read','body/LD')]
                proof_paths = proof_paths[split:]
            parts += [candidate_input(path).decode() for path in proof_paths]
            parts += ['val _ = writeChecked ();', 'val _ = export_theory();']
            (work/(base+'Script.sml')).write_text('\n'.join(parts))
            run_holmake([ROOT/'scripts/hol4','--no_prereqs',*includes,
                            '-j1',base+'Theory.uo'],cwd=work,timeout=900 if args.size_candidates else 420)
            typed_path = work/(base+'.typed')
            if typed_path.read_bytes() != terms:
                raise SystemExit('typed statement drift '+task)
            typed = conclusions(typed_path)
            proved = conclusions(work/(base+'.terms'))
            expected = {'Entry021.'+n: typed[namespace+n] for n in packet['expected']}
            names = packet['expected'] + packet['pending']
            if (not expected or proved != expected or len(names) != len(typed)
                    or {namespace+n for n in names} != set(typed)):
                raise SystemExit('candidate mismatch '+task)
            print(json.dumps(dict(packet=task, checked=proved, pending=packet['pending'],
                                  full_step_refinement='UNKNOWN'), sort_keys=True))
            raise SystemExit(0)
        if args.allocator_candidates:
            raise SystemExit(0)
        if results != isa['goals']:
            raise SystemExit('L3 coverage drift')
        print(json.dumps(dict(checked=results,full_step_refinement='UNKNOWN')))

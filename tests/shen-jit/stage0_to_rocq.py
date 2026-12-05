#!/usr/bin/env python3
"""Turn one stage 0 file pair (<name>.forms, <name>.sbc) into Rocq data, for JitLowerStage0.v.

Trusted, and only a reader: it tokenizes the files' syntax (src/lowerer/README.md, "Output syntax")
into the generic tree `sx` of rocq/JitLowerStage0.v. It does not decide what a symbol, list or
instruction means; Rocq turns the trees into KLambda values and code objects and runs the checker.
Its one numeric step is decoding a real literal to IEEE-754 bits (struct), named in the ledger as
OB-JIT-LOWER-READER.

    stage0_to_rocq.py STAGE0_DIR NAME OUT.v
    stage0_to_rocq.py --norm STAGE0_DIR NORM_DIR NAME OUT.v
    stage0_to_rocq.py --share STAGE0_DIR SHARE_DIR NAME OUT.v

The second form also reads NORM_DIR/<name>.norm, lower.shen's normal form of each definition (one
entry per definition, in .forms order), into a third list of the same trees, for
rocq/JitNormStage0.v. It tokenizes that file exactly as the others and decides nothing about it.

    stage0_to_rocq.py --D STAGE0_DIR NORM_DIR OUT.v NAME...

The third form (D00) reads <name>.forms, NORM_DIR/<name>.norm and <name>.sbc for each NAME, in the
order given, and writes the three lists concatenated, for rocq/JitFrontD.v: Rocq decodes the rows,
builds each definition's store D (JitFrontD.D_of) and decides D_compiled'. Which names a D holds is
decided in Rocq, never here; this mode only tokenizes, as the others do.

    stage0_to_rocq.py --prolog STAGE0_DIR OUT.v NAME...

The fourth form (r1-f-prolog) reads <name>.forms for each NAME and writes them for
rocq/JitFrontProlog.v, whose prolog_scan counts the Prolog rewrites' source shapes in Rocq.

    stage0_to_rocq.py --prolog-D STAGE0_DIR NORM_DIR OUT.v NAME...

The fifth form reads what --D reads and runs JitFrontProlog.bind_rule_run (bind_rule on each real
bound-now site against its D_of store) in Rocq.
    stage0_to_rocq.py --image EXE OUT.v

The sixth form (r21-image-lane) reads the last heap image of EXE (found from its trailer's length,
as image_load does) and writes each of its bytes, in file order, as a constructor of Rocq's
ordinary inductive Byte.byte, for rocq/JitImage.v (OB-JIT-IMAGE-READER). It reads no .sbc file: the
driver it writes imports the lane's own S0_<file> modules (Buri.s0, compiled by the stage 0 step)
for the 24 files' trees. Rocq joins the bytes into words, parses the image, and proves image_code_ok
(JitImage.code_check) by vm_compute, closed under the global context; this mode only copies bytes.

    stage0_to_rocq.py --share STAGE0_DIR SHARE_DIR NAME OUT.v

The --share form (F00, r1-share-ht) reads STAGE0_DIR/<name>.forms and SHARE_DIR/<name>.share, lower.shen's share output
for each definition (`(defun F Params S)`, one per definition, in .forms order), into two lists of
the same trees, for rocq/JitFrontShare.v's tally_share. Again a tokenizer only: Rocq parses both
trees and runs check_share.

    stage0_to_rocq.py --uncurry STAGE0_DIR OUT.v NAME...

The --uncurry form (r1-f-copy-fold-apply) reads <name>.forms for each NAME and writes them for
rocq/JitFrontCopyFold.v, whose uncurry_scan counts the dynamic applications of two or more
arguments in Rocq.
"""
import struct, sys

def tokens(text):
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if c in ' \n\t\r':
            i += 1
        elif c in '()':
            yield c; i += 1
        elif c == '"':
            j, out = i + 1, []
            while text[j] != '"':
                if text[j] == '\\':
                    k = text[j + 1]
                    if k == 'x':
                        out.append(int(text[j + 2:j + 4], 16)); j += 4
                    else:
                        out.append(ord(k)); j += 2
                else:
                    out.append(ord(text[j])); j += 1
            yield ('str', out); i = j + 1
        else:
            j = i
            while j < n and text[j] not in ' \n\t\r()"':
                j += 1
            yield ('atom', text[i:j]); i = j

def parse(toks):
    stack = [[]]
    for t in toks:
        if t == '(':
            stack.append([])
        elif t == ')':
            x = stack.pop(); stack[-1].append(('list', x))
        else:
            stack[-1].append(t)
    assert len(stack) == 1
    return stack[0]

def is_number(a):
    return a[0].isdigit() or (len(a) > 1 and a[0] in '+-.' and (a[1].isdigit() or a[1] == '.'))

def rocq(x):
    if x[0] == 'list':
        return '(XList [' + ';'.join(rocq(y) for y in x[1]) + '])'
    if x[0] == 'str':
        return '(XStr [' + ';'.join('%d%%N' % b for b in x[1]) + '])'
    a = x[1]
    if is_number(a):
        if any(ch in a for ch in '.eE'):
            bits = struct.unpack('<Q', struct.pack('<d', float(a)))[0]
            return '(XReal %d)' % bits
        return '(XInt (%d))' % int(a)
    assert '"' not in a and '\\' not in a, a
    return '(XSym "%s")' % a

def main(d, name, out):
    forms = parse(tokens(open('%s/%s.forms' % (d, name)).read()))
    sbc = parse(tokens(open('%s/%s.sbc' % (d, name)).read()))
    ident = name.replace('-', '_')
    with open(out, 'w') as f:
        f.write('(* Generated by tests/shen-jit/stage0_to_rocq.py from %s.forms and %s.sbc. *)\n' % (name, name))
        f.write('From Stdlib Require Import List ZArith NArith String.\nFrom Buri Require Import JitLowerStage0.\n')
        f.write('Import ListNotations JitLowerStage0.JitLowerStage0.\nOpen Scope string_scope.\n')
        f.write('Definition forms_%s : list sx := [%s].\n' % (ident, ';\n '.join(rocq(x) for x in forms)))
        f.write('Definition sbc_%s : list sx := [%s].\n' % (ident, ';\n '.join(rocq(x) for x in sbc)))
        f.write('Definition result_%s := Eval vm_compute in tally forms_%s sbc_%s.\n' % (ident, ident, ident))
        f.write('Print result_%s.\n' % ident)

def main_norm(d, nd, name, out):
    forms = parse(tokens(open('%s/%s.forms' % (d, name)).read()))
    norm = parse(tokens(open('%s/%s.norm' % (nd, name)).read()))
    sbc = parse(tokens(open('%s/%s.sbc' % (d, name)).read()))
    ident = name.replace('-', '_')
    with open(out, 'w') as f:
        f.write('(* Generated by tests/shen-jit/stage0_to_rocq.py --norm from %s.forms, %s.norm and %s.sbc. *)\n' % (name, name, name))
        f.write('From Stdlib Require Import List ZArith NArith String.\nFrom Buri Require Import JitLowerStage0 JitNormStage0.\n')
        f.write('Import ListNotations JitLowerStage0.JitLowerStage0 JitNormStage0.JitNormStage0.\nOpen Scope string_scope.\n')
        f.write('Definition forms_%s : list sx := [%s].\n' % (ident, ';\n '.join(rocq(x) for x in forms)))
        f.write('Definition norm_%s : list sx := [%s].\n' % (ident, ';\n '.join(rocq(x) for x in norm)))
        f.write('Definition sbc_%s : list sx := [%s].\n' % (ident, ';\n '.join(rocq(x) for x in sbc)))
        f.write('Definition nresult_%s := Eval vm_compute in tally_norm forms_%s norm_%s sbc_%s.\n' % (ident, ident, ident, ident))
        f.write('Print nresult_%s.\n' % ident)

def main_D(d, nd, out, names):
    fs, ns, ss = [], [], []
    for name in names:
        fs += parse(tokens(open('%s/%s.forms' % (d, name)).read()))
        ns += parse(tokens(open('%s/%s.norm' % (nd, name)).read()))
        ss += parse(tokens(open('%s/%s.sbc' % (d, name)).read()))
    with open(out, 'w') as f:
        f.write('(* Generated by tests/shen-jit/stage0_to_rocq.py --D from the .forms, .norm and .sbc of: %s. *)\n' % ' '.join(names))
        f.write('From Stdlib Require Import List ZArith NArith String.\nFrom Buri Require Import JitLowerStage0 JitFrontD.\n')
        f.write('Import ListNotations JitLowerStage0.JitLowerStage0.\nOpen Scope string_scope.\n')
        f.write('Definition dforms : list sx := [%s].\n' % ';\n '.join(rocq(x) for x in fs))
        f.write('Definition dnorm : list sx := [%s].\n' % ';\n '.join(rocq(x) for x in ns))
        f.write('Definition dsbc : list sx := [%s].\n' % ';\n '.join(rocq(x) for x in ss))
        f.write('Definition dstats := Eval vm_compute in JitFrontD.JitFrontD.D_stats dforms dnorm dsbc.\n')
        f.write('Print dstats.\n')

def main_prolog(d, out, names):
    """r1-f-prolog: the .forms of every NAME, for JitFrontProlog.prolog_scan (tokenizer only)."""
    fs = []
    for name in names:
        fs += parse(tokens(open('%s/%s.forms' % (d, name)).read()))
    with open(out, 'w') as f:
        f.write('(* Generated by tests/shen-jit/stage0_to_rocq.py --prolog from the .forms of: %s. *)\n' % ' '.join(names))
        f.write('From Stdlib Require Import List ZArith NArith String.\nFrom Buri Require Import JitLowerStage0 JitFrontProlog.\n')
        f.write('Import ListNotations JitLowerStage0.JitLowerStage0.\nOpen Scope string_scope.\n')
        f.write('Definition pforms : list sx := [%s].\n' % ';\n '.join(rocq(x) for x in fs))
        f.write('Definition pscan := Eval vm_compute in JitFrontProlog.JitFrontProlog.prolog_scan pforms.\n')
        f.write('Print pscan.\n')

if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == '--prolog':
    import threading
    sys.setrecursionlimit(200000)
    threading.stack_size(1 << 29)
    failed = []
    def run_prolog():
        try:
            main_prolog(sys.argv[2], sys.argv[3], sys.argv[4:])
        except BaseException as e:
            failed.append(e); raise
    th = threading.Thread(target=run_prolog); th.start(); th.join()
    sys.exit(1 if failed else 0)

def main_prolog_D(d, nd, out, names):
    """r1-f-prolog: the --D tables, for JitFrontProlog.bind_rule_run (tokenizer only)."""
    fs, ns, ss = [], [], []
    for name in names:
        fs += parse(tokens(open('%s/%s.forms' % (d, name)).read()))
        ns += parse(tokens(open('%s/%s.norm' % (nd, name)).read()))
        ss += parse(tokens(open('%s/%s.sbc' % (d, name)).read()))
    with open(out, 'w') as f:
        f.write('(* Generated by tests/shen-jit/stage0_to_rocq.py --prolog-D from the .forms, .norm and .sbc of: %s. *)\n' % ' '.join(names))
        f.write('From Stdlib Require Import List ZArith NArith String.\nFrom Buri Require Import JitLowerStage0 JitFrontProlog.\n')
        f.write('Import ListNotations JitLowerStage0.JitLowerStage0.\nOpen Scope string_scope.\n')
        f.write('Definition dforms : list sx := [%s].\n' % ';\n '.join(rocq(x) for x in fs))
        f.write('Definition dnorm : list sx := [%s].\n' % ';\n '.join(rocq(x) for x in ns))
        f.write('Definition dsbc : list sx := [%s].\n' % ';\n '.join(rocq(x) for x in ss))
        f.write('Definition brun := Eval vm_compute in JitFrontProlog.JitFrontProlog.bind_rule_run dforms dnorm dsbc.\n')
        f.write('Print brun.\n')

if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == '--prolog-D':
    import threading
    sys.setrecursionlimit(200000)
    threading.stack_size(1 << 29)
    failed = []
    def run_prolog_D():
        try:
            main_prolog_D(sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5:])
        except BaseException as e:
            failed.append(e); raise
    th = threading.Thread(target=run_prolog_D); th.start(); th.join()
    sys.exit(1 if failed else 0)

if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == '--D':
    # As for --norm: witness trees nest deeply, so a larger stack and recursion limit (resource only).
    import threading
    sys.setrecursionlimit(200000)
    threading.stack_size(1 << 29)
    failed = []
    def run_D():
        try:
            main_D(sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5:])
        except BaseException as e:
            failed.append(e); raise
    th = threading.Thread(target=run_D); th.start(); th.join()
    sys.exit(1 if failed else 0)

IMAGE_FILES = ["toplevel", "core", "sys", "dict", "sequent", "yacc", "reader", "prolog", "track", "load",
    "writer", "macros", "declarations", "types", "t-star", "init", "shen-jit", "lower",
    "extension-features", "extension-launcher", "extension-programmable-pattern-matching",
    "extension-namespaces", "extension-expand-dynamic", "extension-type-annotations"]

def main_image(exe, out):
    """r21-image-lane: the image of EXE as bytes (Init.Byte constructors), and the driver for JitImage (reader only)."""
    b = open(exe, 'rb').read()
    assert len(b) >= 16 and b[-8:] == b'SJHI-END'
    n = struct.unpack('<Q', b[-16:-8])[0]
    assert n % 8 == 0 and 16 <= n <= len(b)
    img = b[len(b) - n:]
    ids = [fl.replace('-', '_') for fl in IMAGE_FILES]
    with open(out, 'w') as f:
        f.write('(* Generated by tests/shen-jit/stage0_to_rocq.py --image from %s (%d image bytes at offset %d). *)\n' % (exe, n, len(b) - n))
        f.write('From Stdlib Require Import List ZArith NArith String.\nFrom Buri Require Import JitBytecode JitLowerStage0 JitImage.\n')
        f.write('From Buri.s0 Require %s.\n' % ' '.join('S0_%s' % i for i in ids))
        f.write('Import ListNotations.\nOpen Scope string_scope.\nModule I := JitImage.JitImage.\n')
        # Each image byte as the constructor xHH of the ordinary inductive Byte.byte, in file order, in
        # chunks of 8000 (1000 words). Rocq joins them (JitImage.words_of_bytes); nothing is assumed.
        f.write('Import Corelib.Init.Byte.\n')
        names = []
        for i in range(0, n, 8000):
            nm = 'b%d' % (i // 8000); names.append(nm)
            f.write('Definition %s : list byte := [%s].\n' % (nm, ';'.join('x%02x' % c for c in img[i:i + 8000])))
        f.write('Definition bytes : list byte := %s.\n' % ' ++ '.join(names))
        f.write('Definition words : list N := I.words_of_bytes bytes.\n')
        f.write('Definition sbc_files := [%s].\n' % ';\n '.join('("%s", S0_%s.sbc_%s)' % (fl, i, i) for fl, i in zip(IMAGE_FILES, ids)))
        f.write('Definition fs := I.files_val sbc_files.\n')
        f.write('Definition defs := flat_map snd fs.\n')
        f.write('Lemma image_files : map fst sbc_files = I.stage1_files.\nProof. vm_compute. reflexivity. Qed.\n')
        f.write('Lemma image_code_ok : I.code_check words fs = true.\nProof. vm_compute. reflexivity. Qed.\n')
        f.write('Print Assumptions image_code_ok.\n')
        f.write('Definition g_print := JitBytecode.JitBytecode.sym "print".\n')
        f.write('Lemma image_mutants_caught :\n'
                '  (I.mut_caught (I.mut_arity words g_print) (List.length words) defs g_print &&\n'
                '   I.mut_caught (I.mut_byte words g_print) (List.length words) defs g_print)%bool = true.\n'
                'Proof. vm_compute. reflexivity. Qed.\n'
                'Print Assumptions image_mutants_caught.\n')
        f.write('Definition image_facts := Eval vm_compute in\n'
                ' match I.image_of words with\n'
                ' | Some (_, c) => Some (List.length words, List.length defs, I.census_of c defs, I.sealed_by_file c fs,\n'
                '     map (fun s => (s, I.name_facts c defs (JitBytecode.JitBytecode.sym s)))\n'
                '       ["thaw"; "hd"; "tl"; "thread"; "shen.x.launcher.execute-all"; "shen.x.launcher.main"])\n'
                ' | None => None end.\n')
        f.write('Print image_facts.\n')

if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == '--image':
    main_image(sys.argv[2], sys.argv[3])
    sys.exit(0)

def main_hooks(d, name, out, hookmod):
    """r22-emit-check: <name>.forms and <name>.sbc (tokenizer only, as main), for
    tests/shen-jit/judge_hooks.sh. The file it writes imports the hook module HOOKMOD (a rocq/
    module whose Module HOOKMOD defines `hooks : JitEmitCheck.Hooks`) and has Rocq compute, by
    vm_compute, each definition's verdict code (1 accepted, 2 rejected, 0 unreadable) under the
    existing judge (JitLowerStage0.judge_all) and under the hook judge
    (JitEmitCheck.judge_emit_all HOOKMOD.hooks), and the hook judge's tally. This mode decides
    nothing; Rocq judges, and the driver only compares the printed codes.

        stage0_to_rocq.py --hooks STAGE0_DIR NAME OUT.v HOOKMOD
    """
    forms = parse(tokens(open('%s/%s.forms' % (d, name)).read()))
    sbc = parse(tokens(open('%s/%s.sbc' % (d, name)).read()))
    ident = name.replace('-', '_')
    assert hookmod.isidentifier(), hookmod
    mods = 'JitLowerStage0 JitEmitCheck' + ('' if hookmod == 'JitEmitCheck' else ' ' + hookmod)
    with open(out, 'w') as f:
        f.write('(* Generated by tests/shen-jit/stage0_to_rocq.py --hooks from %s.forms and %s.sbc, hooks %s.hooks. *)\n' % (name, name, hookmod))
        f.write('From Stdlib Require Import List ZArith NArith String.\nFrom Buri Require Import %s.\n' % mods)
        f.write('Import ListNotations JitLowerStage0.JitLowerStage0.\nOpen Scope string_scope.\n')
        f.write('Definition forms_%s : list sx := [%s].\n' % (ident, ';\n '.join(rocq(x) for x in forms)))
        f.write('Definition sbc_%s : list sx := [%s].\n' % (ident, ';\n '.join(rocq(x) for x in sbc)))
        f.write('Definition ocodes_%s := Eval vm_compute in map JitEmitCheck.JitEmitCheck.vcode (judge_all forms_%s sbc_%s).\n' % (ident, ident, ident))
        f.write('Definition hcodes_%s := Eval vm_compute in map JitEmitCheck.JitEmitCheck.vcode (JitEmitCheck.JitEmitCheck.judge_emit_all %s.%s.hooks forms_%s sbc_%s).\n' % (ident, hookmod, hookmod, ident, ident))
        f.write('Definition hcount_%s := Eval vm_compute in let \'(a, r, u, _) := JitEmitCheck.JitEmitCheck.tally_emit %s.%s.hooks forms_%s sbc_%s in (a, r, u).\n' % (ident, hookmod, hookmod, ident, ident))
        f.write('Print ocodes_%s.\nPrint hcodes_%s.\nPrint hcount_%s.\n' % (ident, ident, ident))

if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == '--hooks':
    main_hooks(sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5])
    sys.exit(0)
def main_share(d, sd, name, out):
    forms = parse(tokens(open('%s/%s.forms' % (d, name)).read()))
    share = parse(tokens(open('%s/%s.share' % (sd, name)).read()))
    ident = name.replace('-', '_')
    with open(out, 'w') as f:
        f.write('(* Generated by tests/shen-jit/stage0_to_rocq.py --share from %s.forms and %s.share. *)\n' % (name, name))
        f.write('From Stdlib Require Import List ZArith NArith String.\nFrom Buri Require Import JitLowerStage0 JitFrontShare.\n')
        f.write('Import ListNotations JitLowerStage0.JitLowerStage0 JitFrontShare.JitFrontShare.\nOpen Scope string_scope.\n')
        f.write('Definition forms_%s : list sx := [%s].\n' % (ident, ';\n '.join(rocq(x) for x in forms)))
        f.write('Definition share_%s : list sx := [%s].\n' % (ident, ';\n '.join(rocq(x) for x in share)))
        f.write('Definition sresult_%s := Eval vm_compute in tally_share forms_%s share_%s.\n' % (ident, ident, ident))
        f.write('Print sresult_%s.\n' % ident)

# Modes that read deep witness trees (append new ones here; the default mode stays as it was).
DEEP_MODES = {'--norm': (main_norm, 4), '--share': (main_share, 4)}

def main_uncurry(d, out, names):
    """r1-f-copy-fold-apply: the .forms of every NAME, for JitFrontCopyFold.uncurry_scan (tokenizer only)."""
    fs = []
    for name in names:
        fs += parse(tokens(open('%s/%s.forms' % (d, name)).read()))
    with open(out, 'w') as f:
        f.write('(* Generated by tests/shen-jit/stage0_to_rocq.py --uncurry from the .forms of: %s. *)\n' % ' '.join(names))
        f.write('From Stdlib Require Import List ZArith NArith String.\nFrom Buri Require Import JitLowerStage0 JitFrontCopyFold.\n')
        f.write('Import ListNotations JitLowerStage0.JitLowerStage0.\nOpen Scope string_scope.\n')
        f.write('Definition uforms : list sx := [%s].\n' % ';\n '.join(rocq(x) for x in fs))
        f.write('Definition uscan := Eval vm_compute in JitFrontCopyFold.JitFrontCopyFold.uncurry_scan uforms.\n')
        f.write('Print uscan.\n')

if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == '--uncurry':
    import threading
    sys.setrecursionlimit(200000)
    threading.stack_size(1 << 29)
    failed = []
    def run_uncurry():
        try:
            main_uncurry(sys.argv[2], sys.argv[3], sys.argv[4:])
        except BaseException as e:
            failed.append(e); raise
    th = threading.Thread(target=run_uncurry); th.start(); th.join()
    sys.exit(1 if failed else 0)

if __name__ == '__main__':
    if sys.argv[1] in DEEP_MODES:
        # Witness trees nest deeper than Python's default recursion limit (init.norm): a resource
        # limit only, raised on a thread with a larger stack.
        import threading
        sys.setrecursionlimit(200000)
        threading.stack_size(1 << 29)
        failed = []
        fn, nargs = DEEP_MODES[sys.argv[1]]
        def run():
            try:
                fn(*sys.argv[2:2 + nargs])
            except BaseException as e:
                failed.append(e); raise
        th = threading.Thread(target=run); th.start(); th.join()
        if failed:
            sys.exit(1)
    else:
        main(*sys.argv[1:4])


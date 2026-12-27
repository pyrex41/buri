.PHONY: bootstrap test prove conformance check report demo check-cl-port check-arm check-shen-jit manifest manifest-compare manifest-test
bootstrap:
	./scripts/bootstrap
	./scripts/bootstrap-rocq

test:
	./scripts/check-shen tests/kernel.shen
	./scripts/check-shen tests/evaluator.shen
	./scripts/check-shen tests/wire.shen
	./scripts/check-shen tests/frontend.shen
	./scripts/check-shen tests/trust.shen
	./scripts/check-shen tests/observed.shen
	./scripts/check-shen tests/bindings.shen
	./scripts/check-shen tests/sealed.shen
	./scripts/check-shen tests/constructor.shen
	./scripts/check-shen tests/adapter.shen
	./scripts/check-shen tests/bootstrap.shen
	./scripts/check-shen tests/compilerpass.shen
	./scripts/check-shen tests/checkedio.shen
	./scripts/check-shen tests/correctness.shen
	./scripts/check-shen tests/stages.shen
	./scripts/check-shen tests/equalityseal.shen
	./scripts/check-shen tests/scheme-port-merge.shen
	./scripts/check-shen tests/scheme-port-order.shen
	./scripts/check-shen tests/scheme-compose.shen
	./scripts/check-shen tests/cl-port-guard.shen
	./scripts/check-shen tests/observation.shen
	./scripts/check-shen tests/ledger.shen
	./scripts/check-shen tests/cl-lowering-capture.shen
	./scripts/check-shen tests/primitives.shen
	./scripts/check-shen tests/representation.shen
	./scripts/check-shen tests/contracts.shen
	python3 tests/gates.py

prove:
	@mkdir -p _build
	./scripts/prove > _build/prove.log 2>&1 || { cat _build/prove.log; exit 1; }
	@cat _build/prove.log
	@grep -q '^BURI_ROCQ_OK [0-9][0-9]* audited theorems; ' _build/prove.log || { echo 'make prove: scripts/prove exited 0 without BURI_ROCQ_OK' >&2; exit 1; }
	./scripts/proof-mutations

conformance:
	./scripts/check-shen tests/conformance.shen

check: test prove conformance

report:
	./scripts/report

# Build identity manifest of the last gate run (identity evidence only, not proof).
manifest:
	python3 scripts/build-manifest.py write _build/manifest.json

manifest-compare:
	python3 scripts/build-manifest.py compare $(A) $(B)

manifest-test:
	python3 tests/manifest-gates.py

demo:
	./scripts/shen -l buri.shen -l proofs/compiler.shen -e '(buri.prove)' -e '(buri.normalize [run [compile [add [lit [succ [zero]]] [lit [succ [succ [zero]]]]] [halt]] [nil]] 100)'

# Native source regeneration requires the separately pinned Shen-CL checkout.
check-cl-port:
	./scripts/check-cl-port.sh

# Opt-in ARM model proof (E2E-20); needs SAIL_ARM_COQ and COQ_SAIL (docs/ARM-FOUNDATION.md section 10).
check-arm:
	./scripts/check-arm.sh

# Opt-in Shen/JIT lane (E2E-37); runs in the container from spikes/jit-in-model/setup.sh (docs/SHEN-JIT.md).
check-shen-jit:
	./scripts/check-shen-jit.sh

.PHONY: hol-arithmetic
hol-arithmetic:
	./scripts/check-hol-module Arithmetic

.PHONY: hol-equality
hol-equality:
	./scripts/check-hol-module Equality

.PHONY: hol-lambda
hol-lambda:
	./scripts/check-hol-module Lambda

.PHONY: hol-bridge
hol-bridge:
	./scripts/check-hol-module EquationBridge

.PHONY: hol-native-arithmetic
hol-native-arithmetic:
	./scripts/check-hol-module NativeArithmetic

.PHONY: hol-native-output hol-pilot
hol-native-output:
	./scripts/check-hol-module NativeOutput

.PHONY: hol-primitive-sources
hol-primitive-sources:
	./scripts/check-hol-module PrimitiveSources

.PHONY: hol-prims2-sources
hol-prims2-sources:
	./scripts/check-hol-module Prims2Sources

.PHONY: hol-stock-division-input
hol-stock-division-input:
	./scripts/check-hol-module StockDivisionInput

.PHONY: hol-patched-primitive-sources
hol-patched-primitive-sources:
	./scripts/check-hol-module PatchedPrimitiveSources

.PHONY: hol-encoder-scheme
hol-encoder-scheme:
	./scripts/check-hol-module EncoderScheme

.PHONY: hol-source-reader
hol-source-reader:
	./scripts/check-hol-module SourceReader

.PHONY: hol-chez-word
hol-chez-word:
	./scripts/check-hol-module ChezWord

.PHONY: hol-sbcl-word
hol-sbcl-word:
	./scripts/check-hol-module SbclWord

.PHONY: hol-native
hol-native:
	./scripts/check-hol-module Native

.PHONY: hol-sbcl-a64
hol-sbcl-a64:
	./scripts/check-hol-module SbclA64

.PHONY: hol-native-runtime
hol-native-runtime:
	./scripts/check-hol-module NativeRuntime

.PHONY: hol-observed-encoder
hol-observed-encoder:
	./scripts/check-hol-module ObservedEncoder

.PHONY: hol-chez-np-reader
hol-chez-np-reader:
	./scripts/check-hol-module ChezNpReader

.PHONY: hol-sbcl-type-tests
hol-sbcl-type-tests:
	./scripts/check-hol-module SbclTypeTests

.PHONY: hol-kl-metatheory
hol-kl-metatheory:
	./scripts/check-hol-module KLMetatheory

.PHONY: hol-jit-float
hol-jit-float:
	./scripts/check-hol-module JitFloat

.PHONY: hol-bootstrap-input
hol-bootstrap-input:
	./scripts/check-hol-module BootstrapInput

.PHONY: hol-checked-io-input
hol-checked-io-input:
	./scripts/check-hol-module CheckedIOInput

.PHONY: hol-compiler-branches-input
hol-compiler-branches-input:
	./scripts/check-hol-module CompilerBranchesInput

.PHONY: hol-compiler-branches-patched-input
hol-compiler-branches-patched-input:
	./scripts/check-hol-module CompilerBranchesPatchedInput

.PHONY: hol-compiler-pass-input
hol-compiler-pass-input:
	./scripts/check-hol-module CompilerPassInput

.PHONY: hol-equality-core-input
hol-equality-core-input:
	./scripts/check-hol-module EqualityCoreInput

.PHONY: hol-equality-induction-base-input
hol-equality-induction-base-input:
	./scripts/check-hol-module EqualityInductionBaseInput

.PHONY: hol-equality-induction-equations-input
hol-equality-induction-equations-input:
	./scripts/check-hol-module EqualityInductionEquationsInput

.PHONY: hol-equality-induction-kernel-input
hol-equality-induction-kernel-input:
	./scripts/check-hol-module EqualityInductionKernelInput

.PHONY: hol-equality-induction-theory-input
hol-equality-induction-theory-input:
	./scripts/check-hol-module EqualityInductionTheoryInput

.PHONY: hol-equality-seal-input
hol-equality-seal-input:
	./scripts/check-hol-module EqualitySealInput

.PHONY: hol-io-read-input
hol-io-read-input:
	./scripts/check-hol-module IOReadInput

.PHONY: hol-k-lambda-evaluator-input
hol-k-lambda-evaluator-input:
	./scripts/check-hol-module KLambdaEvaluatorInput

.PHONY: hol-kernel-element-input
hol-kernel-element-input:
	./scripts/check-hol-module KernelElementInput

.PHONY: hol-kernel-list-input
hol-kernel-list-input:
	./scripts/check-hol-module KernelListInput

.PHONY: hol-observer-forms-input
hol-observer-forms-input:
	./scripts/check-hol-module ObserverFormsInput

.PHONY: hol-observer-input
hol-observer-input:
	./scripts/check-hol-module ObserverInput

.PHONY: hol-order-call-input
hol-order-call-input:
	./scripts/check-hol-module OrderCallInput

.PHONY: hol-chez-repr
hol-chez-repr:
	./scripts/check-hol-module ChezRepr

.PHONY: hol-equality-induction-model
hol-equality-induction-model:
	./scripts/check-hol-module EqualityInductionModel

.PHONY: hol-contract-cert
hol-contract-cert:
	./scripts/check-hol-module ContractCert

.PHONY: hol-chez-np-capture-input
hol-chez-np-capture-input:
	./scripts/check-hol-module ChezNpCaptureInput

.PHONY: hol-chez-np-languages-input
hol-chez-np-languages-input:
	./scripts/check-hol-module ChezNpLanguagesInput

.PHONY: hol-chez-prim-raw-input
hol-chez-prim-raw-input:
	./scripts/check-hol-module ChezPrimRawInput

.PHONY: hol-native-tests
hol-native-tests:
	./scripts/check-hol-module NativeTests

.PHONY: hol-native-simulation
hol-native-simulation:
	./scripts/check-hol-module NativeSimulation

.PHONY: hol-observer-effects
hol-observer-effects:
	./scripts/check-hol-module ObserverEffects

.PHONY: hol-observer-io
hol-observer-io:
	./scripts/check-hol-module ObserverIO

.PHONY: hol-observed-tests
hol-observed-tests:
	./scripts/check-hol-module ObservedTests

.PHONY: hol-kl-examples
hol-kl-examples:
	./scripts/check-hol-module KLExamples

.PHONY: hol-kl-tail
hol-kl-tail:
	./scripts/check-hol-module KLTail

.PHONY: hol-sealed
hol-sealed:
	./scripts/check-hol-module Sealed

.PHONY: hol-chez-np-grammar
hol-chez-np-grammar:
	./scripts/check-hol-module ChezNpGrammar

.PHONY: hol-chez-np-core
hol-chez-np-core:
	./scripts/check-hol-module ChezNpCore

.PHONY: hol-chez-prim-blocks
hol-chez-prim-blocks:
	./scripts/check-hol-module ChezPrimBlocks

.PHONY: hol-decode-facts
hol-decode-facts:
	./scripts/check-hol-module DecodeFacts

.PHONY: hol-effect-contract
hol-effect-contract:
	./scripts/check-hol-module EffectContract

.PHONY: hol-native-composition
hol-native-composition:
	./scripts/check-hol-module NativeComposition

.PHONY: hol-chez-np-reloc
hol-chez-np-reloc:
	./scripts/check-hol-module ChezNpReloc

.PHONY: hol-observed-capture
hol-observed-capture:
	./scripts/check-hol-module ObservedCapture

.PHONY: hol-native-helpers
hol-native-helpers:
	./scripts/check-hol-module NativeHelpers

.PHONY: hol-equality-induction-oracle
hol-equality-induction-oracle:
	./scripts/check-hol-module EqualityInductionOracle

.PHONY: hol-equality-induction-kernel
hol-equality-induction-kernel:
	./scripts/check-hol-module EqualityInductionKernel

.PHONY: hol-sbcl-tests
hol-sbcl-tests:
	./scripts/check-hol-module SbclTests

.PHONY: hol-adapter-input
hol-adapter-input:
	./scripts/check-hol-module AdapterInput

.PHONY: hol-checked-file-io
hol-checked-file-io:
	./scripts/check-hol-module CheckedFileIO

.PHONY: hol-chez-np-validate
hol-chez-np-validate:
	./scripts/check-hol-module ChezNpValidate

.PHONY: hol-compiler-pass-correct
hol-compiler-pass-correct:
	./scripts/check-hol-module CompilerPassCorrect

.PHONY: hol-constructor-input
hol-constructor-input:
	./scripts/check-hol-module ConstructorInput

.PHONY: hol-equality-core-correct
hol-equality-core-correct:
	./scripts/check-hol-module EqualityCoreCorrect

.PHONY: hol-sealed-input
hol-sealed-input:
	./scripts/check-hol-module SealedInput

.PHONY: hol-equality-induction-specs
hol-equality-induction-specs:
	./scripts/check-hol-module EqualityInductionSpecs

.PHONY: hol-chez-np-syntax
hol-chez-np-syntax:
	./scripts/check-hol-module ChezNpSyntax

.PHONY: hol-contract-logic
hol-contract-logic:
	./scripts/check-hol-module ContractLogic

.PHONY: hol-k-lambda-evaluator-capture
hol-k-lambda-evaluator-capture:
	./scripts/check-hol-module KLambdaEvaluatorCapture

.PHONY: hol-chez-np-grammar-check
hol-chez-np-grammar-check:
	./scripts/check-hol-module ChezNpGrammarCheck

.PHONY: hol-kl-port
hol-kl-port:
	./scripts/check-hol-module KLPort

.PHONY: hol-jit-meta
hol-jit-meta:
	./scripts/check-hol-module JitMeta

.PHONY: hol-jit-profile
hol-jit-profile:
	./scripts/check-hol-module JitProfile

.PHONY: hol-jit-lower-rel
hol-jit-lower-rel:
	./scripts/check-hol-module JitLowerRel

.PHONY: hol-jit-emit-rule-app
hol-jit-emit-rule-app:
	./scripts/check-hol-module JitEmitRuleApp

.PHONY: hol-jit-emit-rule-clo
hol-jit-emit-rule-clo:
	./scripts/check-hol-module JitEmitRuleClo

.PHONY: hol-jit-emit-rule-do-fold
hol-jit-emit-rule-do-fold:
	./scripts/check-hol-module JitEmitRuleDoFold

.PHONY: hol-jit-emit-rule-eq
hol-jit-emit-rule-eq:
	./scripts/check-hol-module JitEmitRuleEq

.PHONY: hol-jit-emit-rule-prim
hol-jit-emit-rule-prim:
	./scripts/check-hol-module JitEmitRulePrim

.PHONY: hol-jit-emit-rule-store
hol-jit-emit-rule-store:
	./scripts/check-hol-module JitEmitRuleStore

.PHONY: hol-jit-emit-rule-trap
hol-jit-emit-rule-trap:
	./scripts/check-hol-module JitEmitRuleTrap

.PHONY: hol-jit-lower-kont
hol-jit-lower-kont:
	./scripts/check-hol-module JitLowerKont

.PHONY: hol-jit-lower-check
hol-jit-lower-check:
	./scripts/check-hol-module JitLowerCheck

.PHONY: hol-jit-lower-prim
hol-jit-lower-prim:
	./scripts/check-hol-module JitLowerPrim

.PHONY: hol-jit-lower-stable
hol-jit-lower-stable:
	./scripts/check-hol-module JitLowerStable

.PHONY: hol-jit-lower-stage0
hol-jit-lower-stage0:
	./scripts/check-hol-module JitLowerStage0

.PHONY: hol-jit-norm
hol-jit-norm:
	./scripts/check-hol-module JitNorm

.PHONY: hol-jit-emit-rel
hol-jit-emit-rel:
	./scripts/check-hol-module JitEmitRel

.PHONY: hol-jit-emit-nest-test
hol-jit-emit-nest-test:
	./scripts/check-hol-module JitEmitNestTest

.PHONY: hol-jit-norm-stage0
hol-jit-norm-stage0:
	./scripts/check-hol-module JitNormStage0

.PHONY: hol-jit-emit-kont
hol-jit-emit-kont:
	./scripts/check-hol-module JitEmitKont

.PHONY: hol-jit-lower-step
hol-jit-lower-step:
	./scripts/check-hol-module JitLowerStep

.PHONY: hol-jit-lower-thm
hol-jit-lower-thm:
	./scripts/check-hol-module JitLowerThm

.PHONY: hol-jit-image
hol-jit-image:
	./scripts/check-hol-module JitImage

.PHONY: hol-jit-k-ref
hol-jit-k-ref:
	./scripts/check-hol-module JitKRef

.PHONY: hol-jit-k-term
hol-jit-k-term:
	./scripts/check-hol-module JitKTerm

.PHONY: hol-jit-k-ref-fv
hol-jit-k-ref-fv:
	./scripts/check-hol-module JitKRefFv

.PHONY: hol-jit-k-term-fv
hol-jit-k-term-fv:
	./scripts/check-hol-module JitKTermFv

.PHONY: hol-jit-k-ref-ground
hol-jit-k-ref-ground:
	./scripts/check-hol-module JitKRefGround

.PHONY: hol-jit-k-term-ground
hol-jit-k-term-ground:
	./scripts/check-hol-module JitKTermGround

.PHONY: hol-jit-k-ref-compose
hol-jit-k-ref-compose:
	./scripts/check-hol-module JitKRefCompose

.PHONY: hol-jit-k-ref-term
hol-jit-k-ref-term:
	./scripts/check-hol-module JitKRefTerm

.PHONY: hol-jit-k-ref-base
hol-jit-k-ref-base:
	./scripts/check-hol-module JitKRefBase

.PHONY: hol-jit-k-term-base
hol-jit-k-term-base:
	./scripts/check-hol-module JitKTermBase

.PHONY: hol-jit-lower-equiv
hol-jit-lower-equiv:
	./scripts/check-hol-module JitLowerEquiv

.PHONY: hol-jit-front-check
hol-jit-front-check:
	./scripts/check-hol-module JitFrontCheck

.PHONY: hol-jit-k-ref-compat-clo
hol-jit-k-ref-compat-clo:
	./scripts/check-hol-module JitKRefCompatClo

.PHONY: hol-jit-k-term-compat-clo
hol-jit-k-term-compat-clo:
	./scripts/check-hol-module JitKTermCompatClo

.PHONY: hol-jit-eq-budget
hol-jit-eq-budget:
	./scripts/check-hol-module JitEqBudget

.PHONY: hol-jit-front-chain-test
hol-jit-front-chain-test:
	./scripts/check-hol-module JitFrontChainTest

.PHONY: hol-jit-eq-budget-step
hol-jit-eq-budget-step:
	./scripts/check-hol-module JitEqBudgetStep

.PHONY: hol-jit-eq-budget-walk
hol-jit-eq-budget-walk:
	./scripts/check-hol-module JitEqBudgetWalk

.PHONY: hol-jit-eq-budget-core
hol-jit-eq-budget-core:
	./scripts/check-hol-module JitEqBudgetCore

.PHONY: hol-jit-front-d
hol-jit-front-d:
	./scripts/check-hol-module JitFrontD

.PHONY: hol-jit-k-ref-prim
hol-jit-k-ref-prim:
	./scripts/check-hol-module JitKRefPrim

.PHONY: hol-jit-k-term-prim
hol-jit-k-term-prim:
	./scripts/check-hol-module JitKTermPrim

.PHONY: hol-jit-k-ref-compat-ctl
hol-jit-k-ref-compat-ctl:
	./scripts/check-hol-module JitKRefCompatCtl

.PHONY: hol-jit-k-term-compat-ctl
hol-jit-k-term-compat-ctl:
	./scripts/check-hol-module JitKTermCompatCtl

.PHONY: hol-jit-k-ref-compat-call
hol-jit-k-ref-compat-call:
	./scripts/check-hol-module JitKRefCompatCall

.PHONY: hol-jit-k-term-compat-call
hol-jit-k-term-compat-call:
	./scripts/check-hol-module JitKTermCompatCall

.PHONY: hol-jit-k-ref-fund
hol-jit-k-ref-fund:
	./scripts/check-hol-module JitKRefFund

.PHONY: hol-jit-k-term-fund
hol-jit-k-term-fund:
	./scripts/check-hol-module JitKTermFund

.PHONY: hol-jit-k-ref-term-thm
hol-jit-k-ref-term-thm:
	./scripts/check-hol-module JitKRefTermThm

.PHONY: hol-jit-front-share
hol-jit-front-share:
	./scripts/check-hol-module JitFrontShare

.PHONY: hol-jit-front-inline
hol-jit-front-inline:
	./scripts/check-hol-module JitFrontInline

.PHONY: hol-jit-front-sugar
hol-jit-front-sugar:
	./scripts/check-hol-module JitFrontSugar

.PHONY: hol-jit-front-prolog
hol-jit-front-prolog:
	./scripts/check-hol-module JitFrontProlog

.PHONY: hol-jit-k-ref-call-no-table-cex
hol-jit-k-ref-call-no-table-cex:
	./scripts/check-hol-module JitKRefCallNoTableCex

.PHONY: hol-compiler-bindings
hol-compiler-bindings:
	./scripts/check-hol-module CompilerBindings

.PHONY: hol-k-lambda-evaluator-equations
hol-k-lambda-evaluator-equations:
	./scripts/check-hol-module KLambdaEvaluatorEquations

.PHONY: hol-k-lambda-evaluator-global
hol-k-lambda-evaluator-global:
	./scripts/check-hol-module KLambdaEvaluatorGlobal

.PHONY: hol-k-lambda-evaluator-primitives
hol-k-lambda-evaluator-primitives:
	./scripts/check-hol-module KLambdaEvaluatorPrimitives

.PHONY: hol-equality-induction-helpers
hol-equality-induction-helpers:
	./scripts/check-hol-module EqualityInductionHelpers

.PHONY: hol-equality-induction-samples
hol-equality-induction-samples:
	./scripts/check-hol-module EqualityInductionSamples

.PHONY: hol-call-refinement
hol-call-refinement:
	./scripts/check-hol-module CallRefinement

.PHONY: hol-equality-admission
hol-equality-admission:
	./scripts/check-hol-module EqualityAdmission

.PHONY: hol-k-lambda-evaluator-forward
hol-k-lambda-evaluator-forward:
	./scripts/check-hol-module KLambdaEvaluatorForward

.PHONY: hol-k-lambda-evaluator-refinement
hol-k-lambda-evaluator-refinement:
	./scripts/check-hol-module KLambdaEvaluatorRefinement

.PHONY: hol-k-lambda-evaluator-samples
hol-k-lambda-evaluator-samples:
	./scripts/check-hol-module KLambdaEvaluatorSamples

.PHONY: hol-k-lambda-evaluator-extended
hol-k-lambda-evaluator-extended:
	./scripts/check-hol-module KLambdaEvaluatorExtended

.PHONY: hol-native-applications
hol-native-applications:
	./scripts/check-hol-module NativeApplications

.PHONY: hol-k-lambda-evaluator-complete
hol-k-lambda-evaluator-complete:
	./scripts/check-hol-module KLambdaEvaluatorComplete

.PHONY: hol-native-codec
hol-native-codec:
	./scripts/check-hol-module NativeCodec

.PHONY: hol-pure-effect-bridge
hol-pure-effect-bridge:
	./scripts/check-hol-module PureEffectBridge

.PHONY: hol-effect-big-step
hol-effect-big-step:
	./scripts/check-hol-module EffectBigStep

.PHONY: hol-observer-pipeline
hol-observer-pipeline:
	./scripts/check-hol-module ObserverPipeline

.PHONY: hol-order-call-correct
hol-order-call-correct:
	./scripts/check-hol-module OrderCallCorrect

.PHONY: hol-adapter-correct
hol-adapter-correct:
	./scripts/check-hol-module AdapterCorrect

.PHONY: hol-fresh-supply
hol-fresh-supply:
	./scripts/check-hol-module FreshSupply

.PHONY: hol-io-read-correct
hol-io-read-correct:
	./scripts/check-hol-module IOReadCorrect

.PHONY: hol-observer-total
hol-observer-total:
	./scripts/check-hol-module ObserverTotal

.PHONY: hol-native-reverse
hol-native-reverse:
	./scripts/check-hol-module NativeReverse

.PHONY: hol-equality-seal-correct
hol-equality-seal-correct:
	./scripts/check-hol-module EqualitySealCorrect

.PHONY: hol-equality-induction-drivers
hol-equality-induction-drivers:
	./scripts/check-hol-module EqualityInductionDrivers

.PHONY: hol-bootstrap-correct
hol-bootstrap-correct:
	./scripts/check-hol-module BootstrapCorrect

.PHONY: hol-codec-correspondence
hol-codec-correspondence:
	./scripts/check-hol-module CodecCorrespondence

.PHONY: hol-stock-division
hol-stock-division:
	./scripts/check-hol-module StockDivision

.PHONY: hol-equality-induction-refinement
hol-equality-induction-refinement:
	./scripts/check-hol-module EqualityInductionRefinement

.PHONY: hol-order-call-pass
hol-order-call-pass:
	./scripts/check-hol-module OrderCallPass

.PHONY: hol-scheme-port-merge
hol-scheme-port-merge:
	./scripts/check-hol-module SchemePortMerge

.PHONY: hol-stock-division-general
hol-stock-division-general:
	./scripts/check-hol-module StockDivisionGeneral

.PHONY: hol-cl-lowering
hol-cl-lowering:
	./scripts/check-hol-module CLLowering

.PHONY: hol-cl-lowering-capture
hol-cl-lowering-capture:
	./scripts/check-hol-module CLLoweringCapture

.PHONY: hol-port-reader
hol-port-reader:
	./scripts/check-hol-module PortReader

.PHONY: hol-stage-tests
hol-stage-tests:
	./scripts/check-hol-module StageTests

.PHONY: hol-order-call-preserve
hol-order-call-preserve:
	./scripts/check-hol-module OrderCallPreserve

.PHONY: hol-cl-lowering-samples
hol-cl-lowering-samples:
	./scripts/check-hol-module CLLoweringSamples

.PHONY: hol-scheme-branches
hol-scheme-branches:
	./scripts/check-hol-module SchemeBranches

.PHONY: hol-scheme-wrappers
hol-scheme-wrappers:
	./scripts/check-hol-module SchemeWrappers

.PHONY: hol-cl-wrappers
hol-cl-wrappers:
	./scripts/check-hol-module CLWrappers

.PHONY: hol-scheme-compose
hol-scheme-compose:
	./scripts/check-hol-module SchemeCompose

.PHONY: hol-scheme-intern
hol-scheme-intern:
	./scripts/check-hol-module SchemeIntern

.PHONY: hol-chez-prim-raw
hol-chez-prim-raw:
	./scripts/check-hol-module ChezPrimRaw

.PHONY: hol-cl-contracts
hol-cl-contracts:
	./scripts/check-hol-module CLContracts

.PHONY: hol-cl-lowering-patch
hol-cl-lowering-patch:
	./scripts/check-hol-module CLLoweringPatch

.PHONY: hol-cl-multiply-patched
hol-cl-multiply-patched:
	./scripts/check-hol-module CLMultiplyPatched

.PHONY: hol-scheme-patched
hol-scheme-patched:
	./scripts/check-hol-module SchemePatched

.PHONY: hol-chez-prim-expand
hol-chez-prim-expand:
	./scripts/check-hol-module ChezPrimExpand

.PHONY: hol-cl-strings
hol-cl-strings:
	./scripts/check-hol-module CLStrings

.PHONY: hol-cl-lowering-patch-capture
hol-cl-lowering-patch-capture:
	./scripts/check-hol-module CLLoweringPatchCapture

.PHONY: hol-chez-prim-validate
hol-chez-prim-validate:
	./scripts/check-hol-module ChezPrimValidate

.PHONY: hol-order-call-progress
hol-order-call-progress:
	./scripts/check-hol-module OrderCallProgress

.PHONY: hol-equality-induction-trace
hol-equality-induction-trace:
	./scripts/check-hol-module EqualityInductionTrace

.PHONY: hol-sbcl-values
hol-sbcl-values:
	./scripts/check-hol-module SbclValues

hol-pilot: hol-sbcl-values hol-equality-induction-trace hol-order-call-progress hol-chez-prim-validate hol-cl-lowering-patch-capture hol-cl-strings hol-chez-prim-expand hol-scheme-patched hol-cl-multiply-patched hol-cl-lowering-patch hol-cl-contracts hol-chez-prim-raw hol-scheme-intern hol-scheme-compose hol-cl-wrappers hol-scheme-wrappers hol-scheme-branches hol-cl-lowering-samples hol-order-call-preserve hol-stage-tests hol-port-reader hol-cl-lowering-capture hol-cl-lowering hol-stock-division-general hol-scheme-port-merge hol-order-call-pass hol-equality-induction-refinement hol-stock-division hol-codec-correspondence hol-bootstrap-correct hol-equality-induction-drivers hol-equality-seal-correct hol-native-reverse hol-observer-total hol-io-read-correct hol-fresh-supply hol-adapter-correct hol-order-call-correct hol-observer-pipeline hol-effect-big-step hol-pure-effect-bridge hol-native-codec hol-k-lambda-evaluator-complete hol-native-applications hol-k-lambda-evaluator-extended hol-k-lambda-evaluator-samples hol-k-lambda-evaluator-refinement hol-k-lambda-evaluator-forward hol-equality-admission hol-call-refinement hol-equality-induction-samples hol-equality-induction-helpers hol-k-lambda-evaluator-primitives hol-k-lambda-evaluator-global hol-k-lambda-evaluator-equations hol-compiler-bindings hol-jit-k-ref-call-no-table-cex hol-jit-front-prolog hol-jit-front-sugar hol-jit-front-inline hol-jit-front-share hol-jit-k-ref-term-thm hol-jit-k-term-fund hol-jit-k-ref-fund hol-jit-k-term-compat-call hol-jit-k-ref-compat-call hol-jit-k-term-compat-ctl hol-jit-k-ref-compat-ctl hol-jit-k-term-prim hol-jit-k-ref-prim hol-jit-front-d hol-jit-eq-budget-core hol-jit-eq-budget-walk hol-jit-eq-budget-step hol-jit-front-chain-test hol-jit-eq-budget hol-jit-k-term-compat-clo hol-jit-k-ref-compat-clo hol-jit-front-check hol-jit-lower-equiv hol-jit-k-term-base hol-jit-k-ref-base hol-jit-k-ref-term hol-jit-k-ref-compose hol-jit-k-term-ground hol-jit-k-ref-ground hol-jit-k-term-fv hol-jit-k-ref-fv hol-jit-k-term hol-jit-k-ref hol-jit-image hol-jit-lower-thm hol-jit-lower-step hol-jit-emit-kont hol-jit-norm-stage0 hol-jit-emit-nest-test hol-jit-emit-rel hol-jit-norm hol-jit-lower-stage0 hol-jit-lower-stable hol-jit-lower-prim hol-jit-lower-check hol-jit-lower-kont hol-jit-emit-rule-trap hol-jit-emit-rule-store hol-jit-emit-rule-prim hol-jit-emit-rule-eq hol-jit-emit-rule-do-fold hol-jit-emit-rule-clo hol-jit-emit-rule-app hol-jit-lower-rel hol-jit-profile hol-jit-meta hol-kl-port hol-chez-np-grammar-check hol-k-lambda-evaluator-capture hol-contract-logic hol-chez-np-syntax hol-equality-induction-specs hol-sealed-input hol-equality-core-correct hol-constructor-input hol-compiler-pass-correct hol-chez-np-validate hol-checked-file-io hol-adapter-input hol-sbcl-tests hol-equality-induction-kernel hol-equality-induction-oracle hol-native-helpers hol-observed-capture hol-chez-np-reloc hol-native-composition hol-effect-contract hol-decode-facts hol-chez-prim-blocks hol-chez-np-core hol-chez-np-grammar hol-sealed hol-kl-tail hol-kl-examples hol-observed-tests hol-observer-io hol-observer-effects hol-native-simulation hol-native-tests hol-chez-prim-raw-input hol-chez-np-languages-input hol-chez-np-capture-input hol-contract-cert hol-equality-induction-model hol-chez-repr hol-order-call-input hol-observer-input hol-observer-forms-input hol-kernel-list-input hol-kernel-element-input hol-k-lambda-evaluator-input hol-io-read-input hol-equality-seal-input hol-equality-induction-theory-input hol-equality-induction-kernel-input hol-equality-induction-equations-input hol-equality-induction-base-input hol-equality-core-input hol-compiler-pass-input hol-compiler-branches-patched-input hol-compiler-branches-input hol-checked-io-input hol-bootstrap-input hol-jit-float hol-kl-metatheory hol-sbcl-type-tests hol-chez-np-reader hol-observed-encoder hol-native-runtime hol-sbcl-a64 hol-native hol-sbcl-word hol-chez-word hol-source-reader hol-encoder-scheme hol-patched-primitive-sources hol-stock-division-input hol-prims2-sources hol-primitive-sources hol-encoder-klambda hol-capture-tag hol-encoder-frontend-tests hol-encoder-frontend hol-native-capture hol-sbcl-repr hol-kl-bridge hol-encoder-names hol-kl-well-formed hol-kl-semantics hol-byte-domain hol-encoder-tests hol-kl-syntax hol-kl-value hol-observation hol-encoder hol-encoder-source hol-layouts hol-arithmetic hol-equality hol-lambda hol-bridge hol-native-arithmetic hol-native-output hol-resolve hol-wire hol-normalize hol-binding-versions hol-cl-port-guard hol-cl-port-capture hol-native-validation hol-wire-tests hol-jit-symbols
	sh tests/hol-arithmetic-mutation.sh

.PHONY: hol-resolve
hol-resolve:
	./scripts/check-hol-module Resolve

.PHONY: hol-wire
hol-wire:
	./scripts/check-hol-module Wire

.PHONY: hol-normalize
hol-normalize:
	./scripts/check-hol-module Normalize

.PHONY: hol-binding-versions
hol-binding-versions:
	./scripts/check-hol-module BindingVersions

.PHONY: hol-cl-port-guard
hol-cl-port-guard:
	./scripts/check-hol-module CLPortGuard

.PHONY: hol-native-validation hol-wire-tests
hol-native-validation:
	./scripts/check-hol-module NativeValidation
hol-wire-tests:
	./scripts/check-hol-module WireTests

.PHONY: hol-jit-symbols hol-jit-bytecode hol-jit-entry021 jit-queue
jit-queue:
	python3 scripts/hol-queue.py --jit

.PHONY: check-jit-entry-rv64
check-jit-entry-rv64:
	python3 scripts/check-jit-entry-rv64.py "$(SHEN_JIT_REPO)" "$(RV64_ELF)"

.PHONY: hol-installed021
hol-installed021:
	python3 scripts/check-installed.py

hol-jit-entry021:
	python3 scripts/check-rv64-overlay.py "$(SHEN_JIT_REPO)"
	python3 scripts/check-jit-entry.py "$(SHEN_JIT_REPO)"

hol-jit-symbols: hol-jit-bytecode
hol-jit-bytecode:
	./scripts/check-hol-module JitBytecode

.PHONY: hol-cl-port-capture
hol-cl-port-capture:
	./scripts/check-hol-module CLPortCapture

.PHONY: hol-layouts
hol-layouts:
	./scripts/check-hol-layouts

.PHONY: hol-encoder-tests
hol-encoder-tests:
	./scripts/check-hol-module EncoderTests

.PHONY: hol-byte-domain
hol-byte-domain:
	./scripts/check-hol-module ByteDomain

.PHONY: hol-encoder hol-encoder-source
hol-encoder:
	./scripts/check-hol-module Encoder
hol-encoder-source:
	./scripts/check-hol-module EncoderSource

.PHONY: hol-observation
hol-observation:
	./scripts/check-hol-module Observation

.PHONY: cost-shen cost-replay cost-offline
cost-shen:
	./scripts/check-cost --shen-only
cost-replay:
	./scripts/check-cost
cost-offline:
	./scripts/check-cost --offline

.PHONY: hol-kl-syntax hol-kl-value
hol-kl-syntax:
	./scripts/check-hol-module KLSyntax
hol-kl-value:
	./scripts/check-hol-module KLValue

.PHONY: check-work
check-work: check-audits
	python3 scripts/l3-review.py
	python3 tests/l3_review.py
	python3 tests/l3_preflight.py
	python3 scripts/model-coverage.py
	python3 scripts/scheme-types.py
	python3 scripts/campaign.py
	python3 tests/source_declarations.py
	python3 tests/declaration_queue.py
	python3 tests/proof_shards.py
	./scripts/check-typed-proof
	python3 scripts/proof-shards.py --summary

.PHONY: check-packages
check-packages:
	python3 tests/theory_jobs.py
	python3 tests/l3_work.py
	HOL4_ROOT="$${HOL4_ROOT:-$$PWD/.tools/hol4-k14}" python3 tests/proof_packages.py
	HOL4_ROOT="$${HOL4_ROOT:-$$PWD/.tools/hol4-k14}" python3 scripts/proof-package.py replay demo

.PHONY: hol-kl-semantics
hol-kl-semantics:
	./scripts/check-kl-semantics

.PHONY: hol-kl-well-formed
hol-kl-well-formed:
	./scripts/check-hol-module KLWellFormed

.PHONY: hol-encoder-names
hol-encoder-names:
	./scripts/check-hol-module EncoderNames

.PHONY: hol-kl-bridge
hol-kl-bridge:
	./scripts/check-hol-module KLBridge

RV64_ELF ?= _build/rv64-v021/shen-jit
SHEN_JIT_REPO ?= ../shen-jit
.PHONY: check-rv64-primitives
check-rv64-primitives:
	python3 scripts/rv64-primitives.py --check "$(SHEN_JIT_REPO)" "$(RV64_ELF)"

.PHONY: hol-rv64-primitives
hol-rv64-primitives: check-rv64-primitives
	python3 scripts/check-rv64-hol.py "$(RV64_ELF)" "$(SHEN_JIT_REPO)"

.PHONY: hol-sbcl-repr
hol-sbcl-repr:
	./scripts/check-hol-module SbclRepr

.PHONY: check-audits
check-audits:
	python3 scripts/audit-inventory.py

STAGE0_CAPTURE ?= $(wildcard _build/rv64-v021/trace.*)
.PHONY: check-stage0-primitives
check-stage0-primitives: hol-rv64-primitives
	test "$(words $(STAGE0_CAPTURE))" = 1
	python3 scripts/stage0-primitives.py "$(STAGE0_CAPTURE)" --check

.PHONY: hol-native-capture
hol-native-capture:
	./scripts/check-hol-module NativeCapture

.PHONY: hol-encoder-frontend
hol-encoder-frontend:
	./scripts/check-hol-module EncoderFrontend

.PHONY: hol-encoder-frontend-tests
hol-encoder-frontend-tests:
	./scripts/check-hol-module EncoderFrontendTests

.PHONY: hol-capture-tag
hol-capture-tag:
	./scripts/check-hol-module CaptureTag

.PHONY: hol-encoder-klambda
hol-encoder-klambda:
	./scripts/check-hol-module EncoderKLambda

.PHONY: hol-rv64-slots
hol-rv64-slots: hol-rv64-primitives
	python3 scripts/check-rv64-slots.py "$(RV64_ELF)"

.PHONY: cost-wave cost-wave-offline
cost-wave:
	python3 scripts/check-cost-wave.py
cost-wave-offline:
	python3 scripts/check-cost-wave.py --offline

.PHONY: hol-l3-021
hol-l3-021:
	python3 tests/l3_preflight.py
	python3 scripts/check-installed.py --l3

.PHONY: check-rv64-allocator
check-rv64-allocator:
	python3 scripts/rv64-allocator.py "$(RV64_ELF)" --check migration/rv64-allocator.json
	python3 scripts/rv64-allocator.py "$(RV64_ELF)" --symbols __errno_location --check migration/rv64-errno.json
	RV64_ELF="$(RV64_ELF)" python3 tests/rv64_allocator.py

.PHONY: cost-request
cost-request:
	./scripts/check-cost-request

.PHONY: hol-allocator-candidates
hol-allocator-candidates:
	python3 tests/l3_preflight.py
	python3 scripts/check-installed.py --allocator-candidates

.PHONY: hol-growth-candidates
hol-growth-candidates:
	python3 scripts/check-installed.py --growth-candidates

.PHONY: hol-size-candidates
hol-size-candidates:
	python3 tests/l3_preflight.py
	python3 scripts/l3-work.py --ready >/dev/null
	python3 scripts/check-installed.py --size-candidates

.PHONY: hol-fast-candidates
hol-fast-candidates:
	python3 scripts/check-installed.py --fast-candidates

ATLAS_SPEC ?= atlas/examples/affine.atlas
ATLAS_OUT ?= _build/atlas/generated
.PHONY: atlas atlas-check atlas-test atlas-prove
atlas:
	@if test -e "$(ATLAS_OUT)"; then scripts/atlas check "$(ATLAS_SPEC)" "$(ATLAS_OUT)"; \
	else scripts/atlas generate "$(ATLAS_SPEC)" "$(ATLAS_OUT)"; fi

atlas-check:
	scripts/atlas check "$(ATLAS_SPEC)" "$(ATLAS_OUT)"

atlas-test:
	python3 -B tests/atlas.py

atlas-prove:
ifeq ($(ATLAS_SPEC)|$(ATLAS_OUT),atlas/examples/affine.atlas|_build/atlas/generated)
	timeout 1200 scripts/atlas-hol
else
	timeout 1200 scripts/atlas-hol "$(ATLAS_SPEC)" "$(ATLAS_OUT)"
endif

ANVIL_BUNDLE ?= _build/anvil/bundle
.PHONY: anvil-check anvil-test anvil-prove
anvil-check:
	python3 -B scripts/anvil-check.py "$(ANVIL_BUNDLE)"

anvil-test:
	python3 -B tests/anvil_bundle.py

anvil-prove:
	timeout 1200 scripts/anvil-hol "$(ANVIL_BUNDLE)"

.PHONY: anvil-prove-legacy
anvil-prove-legacy:
	ANVIL_LEGACY_SUITE=1 timeout 1200 scripts/anvil-hol "$(ANVIL_BUNDLE)"

.PHONY: anvil-prove-metal
anvil-prove-metal:
	@test -n "$(ANVIL_BUNDLE)" || (echo "usage: make anvil-prove-metal ANVIL_BUNDLE=DIR [BINARY=PATH]" >&2; exit 2)
	timeout 1200 scripts/anvil-metal "$(ANVIL_BUNDLE)" $(if $(BINARY),"$(BINARY)",)

.PHONY: check-shen0
check-shen0:
	@HOL_BIN="$${HOL4_ROOT:-$(CURDIR)/.tools/hol4-k14}/bin"; \
	BASE_DIR="$(CURDIR)/_build/anvil/base"; \
	cd "$(CURDIR)/hol4/shen0" && \
	"$$HOL_BIN/Holmake" -I "$$BASE_DIR" --no_prereqs -j1 buriShen0CoreTheory.uo buriShen0ParseTheory.uo buriShen0ValueTheory.uo buriA64Theory.uo buriShen0EncodeArmTheory.uo buriShen0MemTheory.uo buriShen0HeapTheory.uo buriShen0ValBridgeTheory.uo buriShen0BytecodeTheory.uo buriShen0Arm64JitTheory.uo AnvilArm64ValTheory.uo && \
	{ printf 'val _ = loadPath := "%s" :: !loadPath;\n' "$$BASE_DIR"; cat audit_shen0.sml; } | "$$HOL_BIN/hol"

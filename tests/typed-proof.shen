(load "buri.shen")
(load "shen/typed-proof.shen")
(load "tests/support.shen")

(set buri.tp-env [[x term] [P [fun term prop]]])
(set buri.tp-atom [tp-var x term])
(set buri.tp-pred [tp-const P [fun term prop]])
(set buri.tp-application (buri.tp-form "tp-app" [(value buri.tp-pred) [(value buri.tp-atom)]]))
(buri.test typed-variable (buri.tp-type (value buri.tp-atom) (value buri.tp-env)) [ok term])
(buri.test typed-application (buri.tp-type (value buri.tp-application) (value buri.tp-env)) [ok prop])
(buri.test typed-rejects-unbound (buri.tp-type [tp-var z term] (value buri.tp-env)) [err unbound-or-wrong-type])
(buri.test typed-rejects-wrong-argument (buri.tp-type [tp-app (value buri.tp-pred) [[tp-const c num]]] (value buri.tp-env)) [err wrong-argument])
(buri.test typed-alpha-binders
  (buri.tp-alpha? [tp-forall x term [tp-eq [tp-var x term] [tp-var x term]]]
                  [tp-forall y term [tp-eq [tp-var y term] [tp-var y term]]] [] []) true)
(set buri.tp-left (buri.tp-form "tp-eq" [(buri.tp-form "tp-var" [x term]) (buri.tp-form "tp-const" [d term])]))
(set buri.tp-right (buri.tp-form "tp-eq" [(buri.tp-form "tp-const" [c term]) (buri.tp-form "tp-const" [d term])]))
(buri.test typed-substitution (buri.tp-subst x (buri.tp-form "tp-const" [c term]) (value buri.tp-left)) (value buri.tp-right))
(set buri.tp-p1 (buri.tp-form "tp-eq" [(buri.tp-form "tp-const" [c term]) (buri.tp-form "tp-const" [c term])]))
(set buri.tp-p2 (buri.tp-form "tp-eq" [(buri.tp-form "tp-const" [d term]) (buri.tp-form "tp-const" [d term])]))
(buri.test typed-plan-dependencies
  (buri.tp-validate-plan
    [[a r [] (value buri.tp-p1)]
     [b r [a] (value buri.tp-p2)]] [])
  [ok [a b]])
(buri.test typed-plan-rejects-forward-reference
  (buri.tp-validate-plan
    [[b r [a] (value buri.tp-p2)]
     [a r [] (value buri.tp-p1)]] [])
  [err bad-plan-dependency])
(set buri.tp-alpha-shadow-a
  (buri.tp-form "tp-forall" [x term (buri.tp-form "tp-forall" [x term (buri.tp-form "tp-var" [x term])])]))
(set buri.tp-alpha-shadow-b
  (buri.tp-form "tp-forall" [y term (buri.tp-form "tp-forall" [z term (buri.tp-form "tp-var" [z term])])]))
(buri.test typed-alpha-shadowing (buri.tp-alpha? (value buri.tp-alpha-shadow-a) (value buri.tp-alpha-shadow-b) [] []) true)
(set buri.tp-alpha-free-a (buri.tp-form "tp-var" [x term]))
(set buri.tp-alpha-free-b (buri.tp-form "tp-var" [y term]))
(buri.test typed-alpha-free-names-differ (buri.tp-alpha? (value buri.tp-alpha-free-a) (value buri.tp-alpha-free-b) [] []) false)
(buri.test typed-malformed-type (buri.tp-type (buri.tp-form "tp-var" [x nonsense]) (value buri.tp-env)) [err bad-variable])
(buri.test typed-capture-rejected
  (buri.tp-subst x (buri.tp-form "tp-var" [y term])
    (buri.tp-form "tp-forall" [y term (buri.tp-form "tp-var" [x term])]))
  (buri.tp-form "tp-error" [capture-risk]))
(buri.test typed-duplicate-dependency
  (buri.tp-validate-plan [[a r [] (value buri.tp-p1)] [b r [a a] (value buri.tp-p2)]] [])
  [err bad-plan-dependency])
(buri.test typed-shadow-different-depth
  (buri.tp-alpha? [tp-forall x term [tp-forall x term [tp-var x term]]]
                  [tp-forall a term [tp-forall b term [tp-var a term]]] [] []) false)
(buri.test typed-non-function
  (buri.tp-type [tp-app [tp-const zero num] [[tp-const x num]]] []) [err non-function])
(buri.test typed-equal-errors
  (buri.tp-type [tp-eq [tp-var x num] [tp-var y num]] []) [err terms-must-share-type])
(buri.test typed-short-step (buri.tp-validate-plan [[a r]] []) [err bad-plan-dependency])
(set buri.tp-rule
  [tp-forall x num
    [tp-implies [tp-eq [tp-var x num] [tp-const zero num]]
     [tp-implies [tp-const enabled prop]
      [tp-eq [tp-app [tp-const double [fun num num]] [[tp-var x num]]] [tp-var x num]]]]])
(set buri.tp-target [tp-app [tp-const double [fun num num]] [[tp-const three num]]])
(buri.test typed-root-conditions
 (buri.tp-plan-root-rewrite twice (value buri.tp-rule) [[tp-const three num]] (value buri.tp-target) [])
 [candidate twice [[tp-const three num]] (value buri.tp-target) [tp-const three num]
  [[tp-eq [tp-const three num] [tp-const zero num]] [tp-const enabled prop]]])
(buri.test typed-root-mismatch
 (buri.tp-plan-root-rewrite twice (value buri.tp-rule) [[tp-const zero num]] (value buri.tp-target) [])
 [err left-side-mismatch])
(buri.test typed-bad-specialization
 (buri.tp-instantiate (value buri.tp-rule) [[tp-const zero bool]] [])
 [err wrong-instantiation-type])
(buri.test typed-extra-arguments
 (buri.tp-instantiate (value buri.tp-rule) [[tp-const zero num] [tp-const zero num]] [])
 [err expected-universal])
(buri.test typed-binder-capture
 (buri.tp-instantiate [tp-forall x num [tp-forall y num [tp-eq [tp-var x num] [tp-var y num]]]]
  [[tp-var y num]] [[y num]])
 [err unsafe-substitution])
(buri.test typed-unused-binder
 (buri.tp-instantiate [tp-forall x num [tp-forall y num [tp-eq [tp-var y num] [tp-var y num]]]]
  [[tp-var y num]] [[y num]])
 [ok [tp-forall y num [tp-eq [tp-var y num] [tp-var y num]]]])
(buri.test typed-ill-formed-rule
 (buri.tp-instantiate [tp-eq [tp-var q num] [tp-var q num]] [] []) [err ill-typed-rule])
(buri.done)

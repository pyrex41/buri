\\ A small, inert interchange format for Shen proof plans.
\\ This module validates terms and dependencies. It never proves a claim.

(define buri.tp-form Tag Args -> (cons (intern Tag) Args))

(define buri.tp-type?
  prop -> true
  term -> true
  num -> true
  bool -> true
  [fun A B] -> (and (buri.tp-type? A) (buri.tp-type? B))
  _ -> false)

(define buri.tp-lookup X [] -> missing
  X [[Y T] | R] -> (if (= X Y) [found T] (buri.tp-lookup X R)))

(define buri.tp-type
  [tp-var X T] Env -> (if (and (symbol? X) (buri.tp-type? T))
                       (if (= (buri.tp-lookup X Env) [found T]) [ok T] [err unbound-or-wrong-type])
                       [err bad-variable])
  [tp-const X T] _ -> (if (and (symbol? X) (buri.tp-type? T)) [ok T] [err bad-constant])
  [tp-app F Args] Env -> (buri.tp-app-type F Args Env)
  [tp-eq A B] Env -> (buri.tp-same-term A B Env)
  [tp-and A B] Env -> (buri.tp-bool-op A B Env)
  [tp-implies A B] Env -> (buri.tp-same-prop A B Env)
  [tp-forall X T Body] Env ->
    (if (and (symbol? X) (buri.tp-type? T))
        (let R (buri.tp-type Body [[X T] | Env])
          (if (= R [ok prop]) [ok prop] [err bad-forall-body]))
        [err bad-binder])
  _ _ -> [err malformed-term])

(define buri.tp-app-type
  F [Arg] Env -> (buri.tp-apply-type (buri.tp-type F Env) Arg Env)
  _ _ _ -> [err malformed-application])
(define buri.tp-apply-type
  [ok [fun A B]] Arg Env -> (if (= (buri.tp-type Arg Env) [ok A]) [ok B] [err wrong-argument])
  [ok _] _ _ -> [err non-function]
  [err E] _ _ -> [err E])

(define buri.tp-same-prop A B Env ->
  (let X (buri.tp-type A Env) Y (buri.tp-type B Env)
    (if (and (= X [ok prop]) (= Y [ok prop])) [ok prop] [err proposition-required])))

(define buri.tp-same-term A B Env ->
  (let X (buri.tp-type A Env) Y (buri.tp-type B Env)
    (if (and (buri.tp-ok-type? X) (buri.tp-ok-type? Y)
             (= (tl X) (tl Y)))
        [ok prop]
        [err terms-must-share-type])))

(define buri.tp-ok-type? [ok _] -> true _ -> false)

(define buri.tp-bool-op A B Env ->
  (let X (buri.tp-type A Env) Y (buri.tp-type B Env)
    (if (and (= X [ok prop]) (= Y [ok prop])) [ok prop] [err proposition-required])))

(define buri.tp-subst
  X New [tp-var X _] -> New
  X _ [tp-var Y T] -> (buri.tp-form "tp-var" [Y T])
  _ _ [tp-const Y T] -> (buri.tp-form "tp-const" [Y T])
  X R [tp-app F Args] -> (buri.tp-form "tp-app" [(buri.tp-subst X R F) (buri.tp-subst-list X R Args)])
  X R [tp-eq A B] -> (buri.tp-form "tp-eq" [(buri.tp-subst X R A) (buri.tp-subst X R B)])
  X R [tp-and A B] -> (buri.tp-form "tp-and" [(buri.tp-subst X R A) (buri.tp-subst X R B)])
  X R [tp-implies A B] -> (buri.tp-form "tp-implies" [(buri.tp-subst X R A) (buri.tp-subst X R B)])
  X _ [tp-forall X T Body] -> (buri.tp-form "tp-forall" [X T Body])
  X R [tp-forall Y T Body] ->
    (if (and (buri.tp-member? X (buri.tp-free-vars Body []))
             (buri.tp-member? Y (buri.tp-free-vars R [])))
        (buri.tp-form "tp-error" [capture-risk])
        (buri.tp-form "tp-forall" [Y T (buri.tp-subst X R Body)]))
  _ _ T -> T)
(define buri.tp-subst-list _ _ [] -> []
  X R [A | B] -> [ (buri.tp-subst X R A) | (buri.tp-subst-list X R B)])

(define buri.tp-alpha?
  [tp-var X TX] [tp-var Y TY] M N -> (and (= TX TY) (buri.tp-alpha-var X Y M N))
  [tp-const X TX] [tp-const Y TY] _ _ -> (and (symbol? X) (symbol? Y) (= X Y) (buri.tp-type? TX) (= TX TY))
  [tp-app F As] [tp-app G Bs] M N -> (and (buri.tp-alpha? F G M N) (buri.tp-alpha-list? As Bs M N))
  [tp-eq A B] [tp-eq C D] M N -> (and (buri.tp-alpha? A C M N) (buri.tp-alpha? B D M N))
  [tp-and A B] [tp-and C D] M N -> (and (buri.tp-alpha? A C M N) (buri.tp-alpha? B D M N))
  [tp-implies A B] [tp-implies C D] M N -> (and (buri.tp-alpha? A C M N) (buri.tp-alpha? B D M N))
  [tp-forall X T A] [tp-forall Y U B] M N ->
    (and (= T U) (buri.tp-alpha? A B [[X (length M)] | M] [[Y (length N)] | N]))
  _ _ _ _ -> false)

(define buri.tp-alpha-var X Y M N ->
  (let A (buri.tp-lookup X M) B (buri.tp-lookup Y N)
    (if (and (buri.tp-found? A) (buri.tp-found? B)) (= (tl A) (tl B))
        (if (and (= A missing) (= B missing)) (= X Y) false))))

(define buri.tp-found? [found _] -> true _ -> false)
(define buri.tp-alpha-list? [] [] _ _ -> true
  [A | As] [B | Bs] M N -> (and (buri.tp-alpha? A B M N) (buri.tp-alpha-list? As Bs M N))
  _ _ _ _ -> false)

(define buri.tp-id? X -> (and (symbol? X) (not (= X []))))
(define buri.tp-member? X [] -> false X [X | _] -> true X [_ | R] -> (buri.tp-member? X R))
(define buri.tp-plan-ids [] -> []
  [[I _ _ _] | R] -> [I | (buri.tp-plan-ids R)])
(define buri.tp-plan-ok? [] _ -> true
  [[I _ Ps _] | R] Done ->
    (and (buri.tp-id? I) (not (buri.tp-member? I Done))
         (buri.tp-deps-before? Ps Done)
         (buri.tp-plan-ok? R [I | Done]))
  _ _ -> false)
(define buri.tp-deps-before? [] _ -> true
  [P | Ps] Done -> (and (buri.tp-id? P) (buri.tp-member? P Done)
                         (not (buri.tp-member? P Ps))
                         (buri.tp-deps-before? Ps Done))
  _ _ -> false)

(define buri.tp-validate-plan Steps Env ->
  (if (buri.tp-plan-ok? Steps [])
      (if (buri.tp-plan-terms? Steps Env) [ok (buri.tp-plan-ids Steps)] [err bad-plan-term])
      [err bad-plan-dependency]))
(define buri.tp-plan-terms? [] _ -> true
  [[_ _ _ T] | R] Env -> (and (= (buri.tp-type T Env) [ok prop]) (buri.tp-plan-terms? R Env))
  _ _ -> false)

(define buri.tp-free-vars T Bound -> (buri.tp-free-vars-h T Bound))
(define buri.tp-free-vars-h [tp-var X _] Bound ->
  (if (buri.tp-member? X Bound) [] [X])
  [tp-const _ _] _ -> []
  [tp-app F As] Bound -> (buri.tp-append (buri.tp-free-vars-h F Bound) (buri.tp-free-list As Bound))
  [tp-eq A B] Bound -> (buri.tp-append (buri.tp-free-vars-h A Bound) (buri.tp-free-vars-h B Bound))
  [tp-and A B] Bound -> (buri.tp-append (buri.tp-free-vars-h A Bound) (buri.tp-free-vars-h B Bound))
  [tp-implies A B] Bound -> (buri.tp-append (buri.tp-free-vars-h A Bound) (buri.tp-free-vars-h B Bound))
  [tp-forall X _ Body] Bound -> (buri.tp-free-vars-h Body [X | Bound])
  _ _ -> [])
(define buri.tp-free-list [] _ -> []
  [A | R] Bound -> (buri.tp-append (buri.tp-free-vars-h A Bound) (buri.tp-free-list R Bound)))
(define buri.tp-append [] Y -> Y X Y -> [ (hd X) | (buri.tp-append (tl X) Y)])

\\ Instantiate a typed universal rule in order. The result is a candidate
\\ proposition only. A caller can supply an alpha-renamed rule to avoid capture.
(define buri.tp-instantiate
  Rule Args Env ->
    (if (= (buri.tp-type Rule Env) [ok prop])
        (buri.tp-inst-args Rule Args Env)
        [err ill-typed-rule]))

(define buri.tp-inst-args
  Rule [] _ -> [ok Rule]
  [tp-forall X T Body] [Arg | Rest] Env ->
    (if (= (buri.tp-type Arg Env) [ok T])
        (let Next (buri.tp-subst X Arg Body)
          (if (= (buri.tp-type Next Env) [ok prop])
              (buri.tp-inst-args Next Rest Env)
              [err unsafe-substitution]))
        [err wrong-instantiation-type])
  _ _ _ -> [err expected-universal])

\\ Preserve every side condition in source order, including duplicates.
\\ No condition or rule is assumed true by the planner.
(define buri.tp-plan-root-rewrite
  Id Rule Args Target Env ->
   (if (and (buri.tp-id? Id) (buri.tp-ok-type? (buri.tp-type Target Env)))
       (buri.tp-plan-instance (buri.tp-instantiate Rule Args Env) Id Args Target [])
       [err invalid-rewrite-input]))

(define buri.tp-plan-instance
  [err E] _ _ _ _ -> [err E]
  [ok [tp-implies P Rest]] Id Args Target Conditions ->
    (buri.tp-plan-instance [ok Rest] Id Args Target [P | Conditions])
  [ok [tp-eq Left Right]] Id Args Target Conditions ->
    (if (buri.tp-alpha? Left Target [] [])
        [candidate Id Args Target Right (reverse Conditions)]
        [err left-side-mismatch])
  _ _ _ _ _ -> [err expected-equation])

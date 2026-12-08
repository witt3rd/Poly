# Critic audit — advanced, not approved

2026-10-11; authoritative revision **722**; HEAD `1486040c7ea0035aa88087cfbffb28dfab302e98`; original baseline `ce229b4`. No Lean source edits or direct merges.

## Fresh checks and evidence

Read the revision-722 forum brief, prove_status, all 18 DAG packets (and the three extra authoritative targets), all 21 authoritative declaration records, previous critic, relevant Lean source, Git history, original-baseline diff and all seven accepted candidate patches. Current state was read through the bounded artifact page because the shell status preview is truncated; all 21 declaration records were decoded from that page. Compared with revision 719, only updated_at timestamps changed; statuses, accepted candidates, statements, and merge commits are unchanged. Authoritative records: `.unity/critic-records-722.json`; full status artifact `artifact-141d541305d9`, declaration-section retrieval `.unity/critic-status-page-722.txt`.

- `lake build` succeeds (1209 jobs), and explicit `lake build Poly.UvPoly.UPFan` succeeds (981 jobs). Logs: `.unity/critic-build-722.txt`, `.unity/critic-upfan-722.txt`. Builds still report pre-existing sorry warnings: compiling is not proof completeness.
- All 21 exact kernel axiom queries succeed; `.unity/critic-axioms-722.txt`, using `.unity/critic-audit-input.txt`. Seven solved declarations and four checker-misidentified complete definitions are transitively sorryAx-free. Ten exact targets still depend on sorryAx.
- Read `.unity/critic-diff-722.txt` and `.unity/critic-candidates-722.txt`. The full baseline diff is byte-identical to revision 719 (`cmp` exit 0). Re-read all seven immutable accepted patches in `.unity/critic-candidates-722.txt`; source and Git HEAD are unchanged. No introduced sorry, admit, axiom, native_decide, unsafe, metaprogramming proof escape, or other bypass was found. `git diff ce229b4 HEAD --check` passes. Existing compiled declarations still build. Pre-existing unchanged `#exit` at MvPoly/Basic.lean:237 excludes the remainder of that file from build certification; none of the audited targets lies below it.
- Source target signatures and ambient assumptions match their baseline/DAG statements; explicit Fan namespace preserves the exact kernel name. The DAG's original `kernel_type_repr` fields are empty, so an original elaborated-type/hash comparison cannot be run; no success is inferred for that unavailable check.
- Consulted `~/.unity/library/`: no files. Git working tree has no tracked Lean changes. Fresh `git merge-base --is-ancestor` checks pass for all seven recorded merge commits; solved status and accepted patches agree with current source. No concrete solved-candidate defect was found.

## Solved targets — retain all seven

| Exact declaration | Accepted candidate | Immutable candidate commit |
|---|---|---|
| CategoryTheory.PartialProduct.Fan.ext | candidate-4cacad1c5b1a | 1f47fe451c1f |
| CategoryTheory.MvPoly.idApplyIso | candidate-f6ab9f0b4096 | ad1d03533747 |
| CategoryTheory.MvPoly.prod | candidate-8c18cc650d3d | aaeb10a2d760 |
| CategoryTheory.UvPoly.idApplyIso | candidate-ff9fc299b191 | 176a6b33be01 |
| CategoryTheory.UvPoly.smul | candidate-fe4911da01cc | 5431ab717016 |
| Poly.sumEquiv | candidate-ebcddcc37941 | 6a37687529c0 |
| CategoryTheory.UvPoly.equiv | candidate-bb3fda88f1d1 | 1b36b7a2c84f |

Fresh kernel audit: sumEquiv uses no axioms; the other six use only propext, Classical.choice and Quot.sound. In particular equiv is sorryAx-free after the explicit UPFan build; do not reopen it using historical stale-olean output.

## Checker-wrong — repair extraction, not statements

Four unresolved packets already name complete, transitively sorryAx-free definitions:

1. **CategoryTheory.MvPoly.id**, MvPoly/Basic.lean:51–52: DAG span includes unrelated sorried example/initial-map instance (:57–65). Fix declaration boundaries and spurious Total.of dependency.
2. **PolyFunctor.comp.functor**, Type/Univariate.lean:226–235: following sorry at :238 belongs to an unrelated example. Fix span/name resolution.
3. **CategoryTheory.UvPoly.Total.of**, UvPoly/Basic.lean:244: body is `Total.mk P`; following sorried Category instance is distinct. Fix boundaries.
4. **CategoryTheory.UvPoly.comp**, UvPoly/Basic.lean:382–391: DAG statement describes this complete polynomial constructor, but recorded original span selects **CategoryTheory.UvPoly.Hom.comp** (:232–233), a different declaration taking Hom arguments. Correct mapping and track Hom.comp separately with its actual statement. Never substitute a Hom.comp proof for the polynomial constructor.

**Total.ofHom name/type lookup:** actual kernel declaration is **CategoryTheory.Total.ofHom**, UvPoly/Basic.lean:264–265, not CategoryTheory.UvPoly.Total.ofHom. Its current morphism type depends on the sorried Category instance. Merely replacing its body with `α` is not sufficient to certify transitive dependencies. Research an independent definitionally equal Quiver, preserve the exact original kernel type, and repair authoritative resolution rather than rename/weaken the declaration.

Prior audit evidence for the unaccepted mechanical failures remains recorded in `.unity/critic-failed-review-1.txt` and `-2.txt`: candidate-a494026eedc9 (`816f8ae49358965d779d3c880259e8f54dc8693d`, artifact-f74af6613631) has build_returncode=0, target_exists=true, target_sorried=false, unsafe_dependencies=[], but source_fallback signature_unchanged=false. Candidate-a79c4c684da2 (`97be65cd47cebe7774b7cfbc8f9fbe0080b3a6fc`, artifact-95f3db155ca8) builds but fallback reports target_exists=false/signature_unchanged=false. Both are unaccepted. Record/check the original elaborated type and re-review an exact-type candidate; do not accept a failed candidate on this report alone.

## Checker-wrong — specification concerns requiring resolution

**CategoryTheory.UvPoly.const**, Basic.lean:64, requires exponentiability of `initial.to S` under only Category/HasPullbacks/HasTerminal/HasInitial (:43–56). These assumptions do not generally imply it. Mathematical counterexample in Grp: for S=C₂, kernels of two identity objects C₂→C₂ are trivial, but the kernel of their slice coproduct fold C₂*C₂→C₂ is nontrivial. Kernel pullback therefore fails to preserve coproducts, so cannot be a left adjoint. This is mathematical evidence, not a locally formalized Lean disproof. Formalize or obtain explicit specification correction; do not silently add hypotheses or borrow the pre-existing sorried MvPoly initial-map instance. Audit analogous sum/prod closure assumptions.

**CategoryTheory.UvPoly.compFunctorIso**, Basic.lean:394–397, apparently reverses composition. Constructor :378–391 has P-shapes with Q-shapes assigned to P-positions, describing P(Q(X)) in Type. The statement `P.functor ⋙ Q.functor` evaluates Q(P(X)). Test P(X)=X² and Q(X)=1+X at singleton: constructor yields four elements, stated left side two. This is source-grounded mathematical evidence, not a Lean-certified disproof. The new `.unity/comp-counterexample2.lean` defines P and Q and checks the two functor types, but its cardinality claims are comments, not kernel-proven inequalities; do not treat it as a certified disproof. Formalize the finite Type test or obtain explicit specification correction to `Q.functor ⋙ P.functor` before attempting BC rewrites. Never silently change the DAG statement.

## Actor-wrong / incomplete — remaining obligations

Every declaration in this table has sorryAx in the fresh kernel audit. Four checker-complete definitions above plus these ten incomplete declarations plus seven solved proofs exhaust the 21 authoritative targets.

| Exact declaration | Current hole | Actionable next step |
|---|---|---|
| CategoryTheory.isCartesian_cellLeft | Distributivity.lean:121 | Prove component pullback universal properties. |
| CategoryTheory.cellRight' | Distributivity.lean:127 | Construct the Beck–Chevalley mate iso in its stated orientation. |
| CategoryTheory.pentagonIso | Distributivity.lean:155 | Prove terminal-component invertibility and preceding dependencies. |
| CategoryTheory.MvPoly.sum | MvPoly/Basic.lean:86 | Establish coproduct exponentiability under exact assumptions, or document a specification gap. |
| CategoryTheory.UvPoly.const | Basic.lean:64 | Resolve the specification concern above explicitly. |
| CategoryTheory.UvPoly.prod | Basic.lean:88 | Prove closure under exact hypotheses; accepted MvPoly.prod requires FinitaryExtensive, absent here. |
| CategoryTheory.Total.ofHom | Basic.lean:265 | Repair lookup; prove using independent definitionally equal Quiver if possible, checking exact type and dependencies. |
| CategoryTheory.UvPoly.smul_eq_prod_const | Basic.lean:279–282 | Construct inverse morphisms/laws after const/prod/category foundations. |
| CategoryTheory.UvPoly.compFunctorIso | Basic.lean:397 | Resolve orientation concern, then identify nested partial-product fans and prove naturality without sorried pentagon. |
| CategoryTheory.UvPoly.monoidal | Basic.lean:399–406 | Supply whiskering, unit, associator/unitors and coherence after genuine category foundations. |

Separate prerequisite **CategoryTheory.UvPoly.Hom.comp** remains sorry at Basic.lean:233. Corrected construction from checked field endpoints (:213–220): for f:P→Q, g:Q→R use `T := pullback (f.ψ ≫ f.δ) g.ψ`, with ψ=fst≫f.ψ, φ=snd≫g.φ, ρ=fst≫f.ρ, δ=f.δ≫g.δ. Prove the square via the universal properties of g.is_pb, f.is_pb and this pullback; prove w using f.w. Earlier report's `pullback f.φ g.ρ` proposal is not the recommended construction. This prerequisite is not the polynomial constructor named by the DAG statement. Hom.Pb is a literal object field, not an apex-isomorphism quotient: chosen pullback isomorphisms alone do not supply strict category unit equalities. Investigate this representation obstacle or request explicit specification approval; do not silently quotient Hom.

## Current decision and directives

**approved=false; verdict=advanced; reopen=[]**. Seven genuine accepted improvements over the original run baseline remain independently verified; no further candidate has been accepted since the preceding critic. Ten exact targets remain sorried and four unresolved packets require checker correction. None of those unresolved declarations belongs in reopen.

Repair extraction/name/type mapping before further namespace-only Total.of/Total.ofHom retries. Re-review only exact-type immutable candidates after fixing lookup, rather than accepting failed fallback reviews.

Resolve the const assumptions and compFunctorIso orientation concerns explicitly. The mathematical counterexamples above are diagnostics, not Lean-certified disproofs. Implement remaining proofs through registered strategies and immutable candidates, without silently weakening statements, strengthening hypotheses, or using sorried prerequisites. The critic owns no strategy; concrete blockers and next-step guidance are released in this report.

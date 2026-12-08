# Critic audit — advanced, not approved

2026-10-11. HEAD `1486040c7ea0035aa88087cfbffb28dfab302e98`; baseline `ce229b4`; authoritative revision **664**. No Lean source edits or direct merges.

## Fresh verification

Read forum_brief, prove_status, DAG, previous critic, source, Git history, full baseline diff, and all seven accepted immutable candidate patches. Audited all 18 DAG packets and the union of 21 authoritative targets: seven solved, fourteen unresolved.

- `lake build` succeeded (1209 jobs); explicit `lake build Poly.UvPoly.UPFan` succeeded (981 jobs). Both have pre-existing sorry warnings, so the project compiles but is not sorry-clean.
- Fresh kernel queries for all 21 exact names succeeded: `.unity/critic-axioms-658.txt`, input `.unity/critic-audit-input.txt`. Seven solved and four mis-extracted definitions are sorryAx-free; ten targets still depend on sorryAx.
- Full diff `.unity/critic-diff-658.txt` was read and is byte-identical to the previous audit diff. `git diff ce229b4 HEAD --check` passed. Accepted patches regenerated/read in `.unity/critic-candidates-658.txt`; no introduced sorry, admit, axiom, native_decide, unsafe or metaprogramming proof bypass. Ordinary tactics and universal-property proofs only. Existing declarations still compile; unchanged pre-existing `#exit` at MvPoly/Basic.lean:237 means declarations below it are not certified by this build.
- Fresh authoritative status artifact `artifact-14749d8137fc` (484294 bytes, SHA-256 bc6fc782b1220f9ebc90491dacb64f54a6a547e9fceb2f164e87638ce42e6d1a) was read through its complete declaration section; all 21 records decoded into `.unity/critic-records-658.json`. Seven solved and fourteen unresolved; every solved merge is an ancestor of HEAD. Candidate patches were regenerated and read, and the complete baseline diff remains byte-identical to revision 654. Working tree remains clean.
- Source signatures and ambient assumptions preserve baseline/DAG statements; Fan.ext's namespace spelling preserves its kernel name. Original kernel_type_repr fields are empty: original elaborated-type/hash comparison is unavailable, not inferred successful. Consulted `~/.unity/library/`, which contains no files.

## Solved declarations — no reopening defect

| Exact declaration | Accepted candidate | Candidate commit | Main merge |
|---|---|---|---|
| CategoryTheory.PartialProduct.Fan.ext | candidate-4cacad1c5b1a | 1f47fe451c1f | 9b15d267025e |
| CategoryTheory.MvPoly.idApplyIso | candidate-f6ab9f0b4096 | ad1d03533747 | 54168183a3a6 |
| CategoryTheory.MvPoly.prod | candidate-8c18cc650d3d | aaeb10a2d760 | 3ff0153781b3 |
| CategoryTheory.UvPoly.idApplyIso | candidate-ff9fc299b191 | 176a6b33be01 | e5297a8cdb4e |
| CategoryTheory.UvPoly.smul | candidate-fe4911da01cc | 5431ab717016 | 87b103d9715f |
| Poly.sumEquiv | candidate-ebcddcc37941 | 6a37687529c0 | e89e93061e75 |

| CategoryTheory.UvPoly.equiv | candidate-bb3fda88f1d1 | 1b36b7a2c84f | 1486040c7ea0 |

All seven are transitively sorryAx-free. Poly.sumEquiv has no axioms; the other six use only propext, Classical.choice, Quot.sound. Authoritative solved/candidate/main records agree with source and Git; every recorded merge is an ancestor of HEAD. No concrete defect was found in any currently solved declaration.

Important historical cache check from the previous audit: its first imported-olean audit reported sorryAx for equiv. Direct compilation of UPFan succeeded; explicitly rebuilding `lake build Poly.UvPoly.UPFan` regenerated its stale olean. The fresh current kernel audit independently certifies equiv without sorryAx. Do not reopen this valid candidate based on the stale output (`critic-audit-latest.txt`, `critic-equiv-full.txt`). The default lake build alone did not rebuild this module.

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

**CategoryTheory.UvPoly.compFunctorIso**, Basic.lean:394–397, apparently reverses composition. Constructor :378–391 has P-shapes with Q-shapes assigned to P-positions, describing P(Q(X)) in Type. The statement `P.functor ⋙ Q.functor` evaluates Q(P(X)). Test P(X)=X² and Q(X)=1+X at singleton: constructor yields four elements, stated left side two. This is source-grounded mathematical evidence, not a Lean-certified disproof. Formalize the finite Type test or obtain explicit specification correction to `Q.functor ⋙ P.functor` before attempting BC rewrites. Never silently change the DAG statement.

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

## Decision and next iteration

**approved=false; verdict=advanced; reopen=[]**.

Seven accepted declarations are genuinely proved and constitute real progress relative to the run's original baseline. No currently solved declaration has a concrete defect requiring reopening. Ten exact targets remain transitively sorried, and four unresolved packets refer to already complete declarations. Authoritative solved candidate state agrees with current source and Git history; unresolved completion/extraction discrepancies are identified above, not silently treated as accepted.

First repair extraction/name resolution and explicitly resolve the const hypotheses and compFunctorIso orientation concerns. Then implement remaining exact-statement proofs through registered strategies and immutable candidates. Do not silently strengthen assumptions, change statements, use the sorried Category/initial-map instances, or equate a successful build with proof completeness. The critic claims no strategy; the concrete blockers and next-step directions are published here.

## Current-turn decision

No new candidate was accepted since the preceding critic, but the run retains seven independently verified improvements over its original baseline. Thus **advanced**, not proven. No currently solved declaration has a concrete defect: **reopen=[]**. All remaining blockers are unresolved already and must not be added to reopen.

Fresh revision 658 still reports unresolved Total.of/Total.ofHom despite exact-header attempts; see findings finding-bcb9d836b54a and finding-207a35b15abf and unaccepted candidate-65cbb44ce709 (`cdc5af95a6bb61ef63e00f6f7c0dad3a8c269c3b`). Stop namespace-only retries: repair exact kernel-name/type mapping and mechanically review unchanged-type candidates. Do not accept a failed candidate on this report alone.

The critic owns no proof strategy. Concrete blockers and actionable next steps are documented above; no Lean correction was implemented here.

## Fresh audit scope and limitations

This audit reread all 18 DAG packets, all 21 authoritative declaration records, all seven immutable accepted candidate patches, current source at each remaining hole, and the complete original-baseline diff. Both builds and all 21 kernel axiom queries were rerun successfully. No Lean source was edited. The global Unity library has no files. Original elaborated-type comparison remains unavailable because the recorded kernel types are empty; source headers and ambient assumptions were checked against the original baseline instead. No new bypass or changed target statement was found. Existing `#exit` is baseline code, not an accepted-candidate addition. The critic holds no strategy; the unresolved blockers and required corrections are released in this report.

## Independent refresh for this requested audit (revision 668)

HEAD remains `1486040c7ea0035aa88087cfbffb28dfab302e98`; no new accepted changes since the previous audit. Fresh forum_brief/prove_status are `.unity/audit-brief-current.json` and `.unity/audit-status-current.json`. The latter is a bounded preview; authoritative artifact **artifact-39ad0f96c7a2**, SHA-256 `a69789813084e5d8dbde81c06374c930720a3106845689b1e830cbf883622513`, is 492232 bytes. Its complete declaration section was retrieved in `.unity/audit-status-page-current.txt` and decoded into `.unity/audit-records-current.json`: all 21 records, seven solved and fourteen unresolved. Every solved merge was independently checked to be an ancestor of HEAD.

Fresh `unity capture -- lake build` succeeded (1209 jobs) and explicit `lake build Poly.UvPoly.UPFan` succeeded (981 jobs). Pre-existing sorry warnings persist: builds succeed but the project is not proof-complete. Fresh `lake env lean --stdin < .unity/critic-audit-input.txt` succeeded; all 21 exact kernel-name axiom reports are `.unity/audit-axioms-current.txt`. Seven solved targets and four checker-misidentified complete definitions remain sorryAx-free; ten targets still depend on sorryAx. No solved target needs reopening.

Read all seven immutable accepted patches regenerated into `.unity/audit-candidates-current.txt`, the complete baseline diff `.unity/audit-diff-current.txt`, current sources at every remaining target, DAG, history, and previous critic. Source headers and ambient assumptions remain unchanged relative to baseline/DAG, apart from Fan.ext's equivalent namespace spelling. No introduced sorry/admit/axiom/native_decide/unsafe or metaprogramming proof bypass was found in accepted changes. `git diff ce229b4 HEAD --check` succeeds. Existing compiled declarations still build. Original elaborated-type comparison cannot be performed because recorded kernel_type_repr fields are empty; no hash comparison is claimed. Pre-existing MvPoly/Basic.lean:237 `#exit` limits certification of declarations below it, and was not introduced by candidates. Consulted `~/.unity/library/`; it contains no files.

The checker-wrong extraction/name/specification issues and actor-wrong incomplete obligations above remain exhaustive. Repair the checker mappings before more namespace-only retries; independently resolve the const/prod assumptions and compFunctorIso orientation rather than silently changing statements. Mathematical counterexamples above remain source-grounded reasoning, not formalized Lean disproofs. Implement exact-statement corrections only via registered strategies and immutable candidates. All concrete blockers and next-step directions are released here; the critic holds no proof strategy and edited no Lean source.

**approved=false; verdict=advanced; reopen=[]**. Seven genuine accepted improvements over the original run baseline remain verified, although this turn adds no accepted proof. Approval is withheld because ten exact targets remain transitively sorried, and four unresolved target packets require checker repair. No currently solved declaration has a concrete accepted-candidate defect.

## Requested independent audit — authoritative revision 684

2026-10-11, HEAD remains `1486040c7ea0035aa88087cfbffb28dfab302e98`. This section supersedes previous revision numbers and evidence filenames; the declaration-by-declaration findings above remain applicable. No Lean source was edited and no work was merged.

Fresh `forum_brief` and `prove_status` were read (`brief-audit.json`, `status-audit.json`). The authoritative status artifact is `artifact-5c2baca2b471`, SHA-256 `76c38313681fef5fef14a11c4b6a17c68b91b62420c75721eaacfd9989999883`. Its complete declaration section was retrieved in `status-page-audit.txt` and decoded into `records-audit.json`: 21 targets, seven solved and fourteen unresolved. Every solved recorded merge is an ancestor of HEAD. Read all 18 DAG packets, current Git history, relevant source, previous critic, complete baseline diff (`diff-audit.txt`) and every accepted immutable candidate patch (`candidates-audit.txt`). The accepted commits and candidate IDs in the solved table above are unchanged.

Fresh `unity capture -- lake build` succeeded (1209 jobs). Explicit `lake build Poly.UvPoly.UPFan` succeeded (981 jobs; `build-upfan-audit.txt`), avoiding stale equiv oleans. Fresh kernel queries of every exact declaration in `critic-audit-input.txt` succeeded; results are `axioms-audit.txt`. All seven solved targets remain transitively sorryAx-free. `Poly.sumEquiv` has no axioms; the other six depend only on propext, Classical.choice and Quot.sound. Four unresolved complete definitions are also sorryAx-free; the remaining ten exact declarations contain sorryAx. Builds therefore succeed but are not sorry-clean. No solved declaration has a concrete accepted-candidate defect, so nothing is reopened.

All accepted patches and the full baseline diff preserve target headers and ambient hypotheses; the explicit Fan namespace preserves CategoryTheory.PartialProduct.Fan.ext. No introduced sorry/admit/axiom/native_decide/unsafe/metaprogramming escape or proof bypass was found. `git diff ce229b4 HEAD --check` passes. Previously compiled declarations still build. The original elaborated-type comparison cannot run because DAG/status kernel_type_repr values are empty: only source-header/ambient-assumption identity is certified, not a nonexistent original kernel hash. Baseline MvPoly/Basic.lean:237 `#exit` still limits certification below that point; it was not introduced by any candidate. The consulted global Unity library has no files.

### Checker-wrong directives

Repair the exact spans and names of CategoryTheory.MvPoly.id, PolyFunctor.comp.functor, CategoryTheory.UvPoly.Total.of and CategoryTheory.UvPoly.comp as documented above. These four already-complete declarations must not inherit unrelated holes. In particular, Hom.comp and polynomial comp are different targets. Resolve Total.ofHom to CategoryTheory.Total.ofHom; do not keep submitting namespace-only retries. Fresh brief reports the independent-quiver candidate `d1fe7215e018` at `65e85a2` built but failed source-fallback target/signature resolution (review artifact `artifact-a2c85333760b`); this is unaccepted and is not grounds to reopen a solved target. Obtain reliable original kernel-name/type data and re-review unchanged-type candidates.

Resolve the const exponentiability hypotheses and compFunctorIso composition-orientation concerns explicitly, rather than silently changing statements. The Grp and finite-Type tests described above are mathematical diagnostics, not Lean-certified disproofs. The accepted extensive-product proof does not justify UvPoly.prod or MvPoly.sum under their weaker hypotheses.

### Actor-wrong directives

The ten sorryAx-bearing exact declarations and their next proof obligations are exhaustively listed in the incomplete-obligations table above. Prioritize the pullback/Beck–Chevalley/distributivity obligations and genuine category foundations. Total.ofHom must not rely transitively on the sorried Category instance. smul_eq_prod_const and monoidal require actual morphisms, inverse/coherence laws and unsorried prerequisites. Investigate Hom's literal apex-object representation before claiming strict category laws from pullback isomorphisms alone. Implement corrections only through registered strategies and immutable candidates.

**Decision: approved=false; verdict=advanced; reopen=[]**. Seven genuine accepted improvements over the run baseline remain independently verified; no new accepted proof was added this audit. Ten exact targets remain sorried and four unresolved packets require checker repair. The critic owns no strategy; all concrete blockers and next-step directions are released here.

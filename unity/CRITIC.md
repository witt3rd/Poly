# Critic audit — advanced, not approved

2026-10-11; authoritative revision **1009**; HEAD `1486040c7ea0035aa88087cfbffb28dfab302e98`; original baseline `ce229b4`. No Lean source edits or direct merges.

## Fresh verification

Read fresh forum_brief, prove_status (revision 1009), all 18 `.unity/dag.json` packets and all 21 authoritative records, relevant source, Git history, all seven accepted candidate patches, and previous CRITIC.md. Status artifact: `artifact-8f7ee910092e1`; bounded declaration section: `.unity/critic-status-page-current.txt`; decoded records: `.unity/critic-records-current.json`. Fresh revision 1009 authoritative records retain the same seven solved declarations; all 18 DAG statements match their authoritative records.

- Fresh full `lake build` succeeds (1209 jobs); explicit `lake build Poly.UvPoly.UPFan` succeeds (981 jobs). Logs: `.unity/critic-build-current.txt`, `.unity/critic-upfan-current.txt`. Existing sorry warnings remain.
- Fresh kernel axiom inspection of all 21 exact declarations succeeds: `.unity/critic-axioms-current.txt`, using `.unity/critic-audit-input.txt`. Seven solved declarations and four misidentified complete definitions are transitively sorryAx-free. Ten exact declarations still depend on sorryAx.
- Baseline diff `.unity/critic-diff-current.txt` is byte-identical to the previous `.unity/critic-diff-779.txt`; `git diff ce229b4 HEAD --check` passes. Read all seven immutable candidate patches (full `git show`, not only merge summaries) in `.unity/critic-candidates-current.txt`; all seven authoritative merge commits pass ancestry checks. No new sorry/admit/axiom/native_decide/unsafe/metaprogramming escape, target weakening, or added hypothesis was introduced. Source signatures and ambient assumptions match baseline/DAG. Explicit Fan namespace retains the exact kernel name.
- No tracked working-tree changes or accepted-candidate defects. Builds do not certify declarations below the unchanged `#exit` at MvPoly/Basic.lean:237; no target lies below it. Previously working declarations are not broken by the accepted diffs/builds.
- Original kernel_type_repr fields are empty: original elaborated-type comparison cannot be performed. Source-level comparison passes, but this limitation is not inferred successful. Consulted `~/.unity/library/`: no files available. Source, authoritative solved state, and Git history agree.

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

**CategoryTheory.UvPoly.const**, Basic.lean:64, requires exponentiability of `initial.to S` under only Category/HasPullbacks/HasTerminal/HasInitial (:43–56). These assumptions do not generally imply it. Mathematical counterexample in Grp: for S=C₂, kernels of two identity objects C₂→C₂ are trivial, but the kernel of their slice coproduct fold C₂*C₂→C₂ is nontrivial. Kernel pullback therefore fails to preserve coproducts, so cannot be a left adjoint. This is mathematical evidence, not a locally formalized Lean disproof. Formalize or obtain explicit specification correction; do not silently add hypotheses or borrow the pre-existing sorried MvPoly initial-map instance. Audit analogous sum/prod closure assumptions. A simpler mathematical obstruction is Ab with S=ℤ: in Ab/ℤ, the coproduct of two identity objects is the addition map ℤ⊕ℤ→ℤ, whose kernel is ℤ, whereas each identity has zero kernel. Pullback along 0→ℤ is the kernel functor, so it fails to preserve this coproduct and cannot be a left adjoint. This calculation is mathematical, not a local Lean-certified disproof; the forum confidence label does not change that distinction.

**CategoryTheory.UvPoly.compFunctorIso**, Basic.lean:394–397, apparently reverses composition. Constructor :378–391 has P-shapes with Q-shapes assigned to P-positions, describing P(Q(X)) in Type. The statement `P.functor ⋙ Q.functor` evaluates Q(P(X)). Test P(X)=X² and Q(X)=1+X at singleton: constructor yields four elements, stated left side two. This is source-grounded mathematical evidence, not a Lean-certified disproof. The existing `.unity/comp-counterexample2.lean` defines P and Q and checks the two functor types, but its cardinality claims are comments, not kernel-proven inequalities; do not treat it as a certified disproof. Formalize the finite Type test or obtain explicit specification correction to `Q.functor ⋙ P.functor` before attempting BC rewrites. Never silently change the DAG statement.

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

**approved=false; verdict=advanced; reopen=[]**. Seven genuine accepted improvements over the original run baseline remain independently verified; no further candidate has been accepted since the preceding critic. The verdict is advanced relative to that run baseline, not a claim of new progress since the previous audit. Ten exact targets remain sorried and four unresolved packets require checker correction. None of those unresolved declarations belongs in reopen.

Repair extraction/name/type mapping before further namespace-only Total.of/Total.ofHom retries. Re-review only exact-type immutable candidates after fixing lookup, rather than accepting failed fallback reviews.

Resolve the const assumptions and compFunctorIso orientation concerns explicitly. The mathematical counterexamples above are diagnostics, not Lean-certified disproofs. Implement remaining proofs through registered strategies and immutable candidates, without silently weakening statements, strengthening hypotheses, or using sorried prerequisites. The critic owns no strategy; concrete blockers and next-step guidance are released in this report.


## This audit's evidence and limitations

Fresh authoritative status revision 1009: artifact `artifact-8f7ee910092e1`, SHA-256 `27bf1ef34c63a6aadd559d1fb7ce81317201e127fe6f759687695b8b609011a4`, 797028 bytes. The initial shell preview is truncated; the bounded artifact page `.unity/critic-status-page-current.txt` contains the complete declarations object, decoded into `.unity/critic-records-current.json`. All 21 records were read, every one of the 18 DAG statement strings matches, and every accepted merge commit is an ancestor of HEAD. Seven solved records retain exactly the candidates listed above.

Fresh full build, explicit UPFan build and all 21 kernel axiom queries completed successfully; logs and audit input are named above. All seven immutable candidate patches were read and regenerated from Git. The complete baseline diff was read and is byte-identical to `.unity/critic-diff-779.txt`; no source changes since the preceding audit. Relevant source locations and namespaces were inspected again. No new bypass, statement weakening, added assumption, tracked modification or concrete solved-target defect was found. Original elaborated kernel types remain unavailable; source-level statement/assumption checks are not a substitute for missing original fingerprints. The global Unity library contains no files.

Decision: **advanced**, not approved, `reopen=[]`. This is verified progress over the original run baseline, not new progress since the previous audit. Ten exact targets remain sorry-dependent; four unresolved packets incorrectly identify complete definitions. The critic edited no Lean and owns no strategy. Concrete blockers and next-step directives are released in this report.

## Fresh user-requested audit (revision 1009)

Repeated all checks without editing Lean. Fresh forum status was captured as artifact-df8bf4ffd15a; its complete 21-record declarations object was decoded from the bounded artifact page into `.unity/critic-records-current.json`. Every one of the 18 DAG statement strings still matches. All seven accepted merge SHAs are ancestors of unchanged HEAD 1486040; immutable candidate patches were regenerated and inspected in `.unity/critic-candidates-current.txt`. The baseline diff remains byte-identical to `.unity/critic-diff-779.txt`; no new bypass or statement/assumption changes appear. Working tree has no tracked changes.

Fresh full build succeeded (1209 jobs), explicit UPFan build succeeded (981 jobs), and fresh `lake env lean --stdin` ran all 21 exact kernel axiom queries successfully. Their current logs are `.unity/critic-build-current.txt`, `.unity/critic-upfan-current.txt`, and `.unity/critic-axioms-current.txt`. Exactly the ten incomplete declarations in the table above still depend on sorryAx. All seven solved declarations are sorryAx-free, with no concrete accepted-candidate defect: reopen remains empty. Four checker-misidentified definitions are also sorryAx-free, but remain authoritatively unresolved pending extraction repair. Global Unity library was consulted again and contains no files. Missing original kernel fingerprints remain a limitation, not a successful elaborated-type comparison.

No new accepted proof since the previous audit; advanced denotes the seven verified proofs over the original run baseline. Completion is concretely blocked by the ten sorry-dependent declarations and checker mapping/specification issues detailed above. The critic holds no strategy to release; actionable directions are published here for proving agents to implement through registered strategies and immutable candidates.

# Poly

Lean `4.36.0` + Mathlib `v4.36.0` fork of `sinhp/Poly` formalizing polynomial functors and locally cartesian closed categories, pinned as a dependency of `witt3rd/HoTTLean`.

## Invariants

- **Lean `4.36.0` `module` hygiene:** Put `module` on line 1 and wrap exported APIs in `@[expose] public section ... end`. Keep deprecation warnings at zero (no `TwoSquare.natTrans`).
- **Zero `sorry` in completed modules:** Never introduce `sorry`, `admit`, or `axiom` in `Poly/ForMathlib/CategoryTheory/LocallyCartesianClosed/Distributivity.lean`, `Poly/Type/Univariate.lean`, or the pullback-canonical `UvPoly.Hom` / `Category (UvPoly.Total C)` section of `Poly/UvPoly/Basic.lean`.
- **No builds on `roger`:** `roger` has `/etc/vbm/no-build-host`. Run all `lake` commands on `mcfeely`.
- **Fork-only by default:** Default branch is `master` (`origin` = `witt3rd/Poly`, `upstream` = `sinhp/Poly`). Do not open upstream PRs unless explicitly asked.

## Build & Verify (`mcfeely`)

```bash
# Sync local edits to mcfeely
rsync -az --delete --exclude .lake --exclude .git \
  ~/src/witt3rd/Poly/ mcfeely:~/src/witt3rd/Poly/

# Build full library (run `lake exe cache get` once on a fresh clone)
ssh mcfeely 'cd ~/src/witt3rd/Poly && mise exec github:leanprover/lean4@4.36.0 -- lake build'
```

## Map

- `Poly.lean`, `Poly/` — Lean `4.36.0` library root and modules:
  - `Poly/UvPoly/Basic.lean` — univariate polynomial functors, pullback-canonical `UvPoly.Hom`, and `Category (UvPoly.Total C)`.
  - `Poly/MvPoly/Basic.lean` — multivariate polynomial functors.
  - `Poly/Type/Univariate.lean` — type-level univariate polynomials (`comp.baseEquiv`).
  - `Poly/ForMathlib/CategoryTheory/LocallyCartesianClosed/Distributivity.lean` — LCCC distributivity `pentagonIso` (via Yoneda equivalence, `sorry`-free).
- `README.md` — upstream-fork overview, checklist, and references (kept separate from `AGENTS.md` because this is an upstream fork).
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` — Lean `4.36.0` / Mathlib `v4.36.0` toolchain and manifest.

## House Rules

Git and repo-steward conventions live in `fleet-git` and `fleet-caretaker`.

import Poly.UvPoly.Basic
open CategoryTheory Category Limits
noncomputable section
namespace Test
abbrev P : UvPoly (Fin 2) PUnit := ⟨(fun _ : Fin 2 => PUnit.unit), inferInstance⟩
abbrev Q : UvPoly PUnit (Fin 2) := ⟨(fun _ : PUnit => (0 : Fin 2)), inferInstance⟩
#check P.functor ⋙ Q.functor
#check (UvPoly.comp P Q).functor
-- At X = PUnit, source has cardinality 2 (P(PUnit)=PUnit, then Q gives Fin 2).
-- Target comp P Q has base P @ Fin 2 = (Fin 2 → Fin 2), hence cardinality 4 at PUnit.
end Test

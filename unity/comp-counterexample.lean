import Poly.UvPoly.Basic
open CategoryTheory Category Limits

noncomputable section
namespace Test
abbrev P : UvPoly (Fin 2) PUnit := ⟨(show Fin 2 → PUnit from fun _ => PUnit.unit), inferInstance⟩
abbrev Q : UvPoly PUnit (Fin 2) := ⟨(show PUnit → Fin 2 from fun _ => 0), inferInstance⟩
#check P.functor
#check Q.functor
#check UvPoly.comp P Q
#check (UvPoly.comp P Q).functor
end Test

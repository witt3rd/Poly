import Poly.UvPoly.Basic
open CategoryTheory CategoryTheory.Limits
noncomputable section
variable {C : Type*} [Category C] [HasPullbacks C] [HasTerminal C] (B X : C)
example : (UvPoly.id B) @ X ≅ B ⨯ X := (UvPoly.idIso B).app X
#print axioms CategoryTheory.UvPoly.Total.of

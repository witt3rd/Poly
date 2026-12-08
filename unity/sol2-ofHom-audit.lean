import Poly.UvPoly.Basic
open CategoryTheory CategoryTheory.UvPoly
#print axioms CategoryTheory.instCategoryTotal
#check CategoryTheory.Total.ofHom
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] [CategoryTheory.Limits.HasPullbacks C]
def checkedOfHom {E B E' B' : C} (P : UvPoly E B) (Q : UvPoly E' B') (α : P.Hom Q) : Total.of P ⟶ Total.of Q := α
#print axioms checkedOfHom

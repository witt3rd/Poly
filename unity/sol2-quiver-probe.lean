import Poly.UvPoly.Basic
noncomputable section
namespace CategoryTheory
open UvPoly
variable {C : Type*} [Category C] [Limits.HasPullbacks C]
section
local instance polynomialQuiver : Quiver (UvPoly.Total C) where
  Hom P Q := UvPoly.Hom P.poly Q.poly
variable {E B E' B' : C}
def independentOfHom (P : UvPoly E B) (Q : UvPoly E' B') (α : P.Hom Q) :
    Total.of P ⟶ Total.of Q := α
#print axioms independentOfHom
set_option pp.all true in
#check independentOfHom
end
variable {E B E' B' : C}
example (P : UvPoly E B) (Q : UvPoly E' B') (α : P.Hom Q) :
    Total.of P ⟶ Total.of Q := independentOfHom P Q α
end CategoryTheory

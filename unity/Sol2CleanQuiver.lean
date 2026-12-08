import Poly.UvPoly.Basic
namespace CategoryTheory
open UvPoly
universe u v
variable {C : Type u} [Category.{v} C] [Limits.HasPullbacks C]
instance (priority := 2000) cleanTotalQuiver : Quiver (UvPoly.Total C) where
  Hom P Q := UvPoly.Hom P.poly Q.poly

def cleanOfHom {E B E' B' : C} (P : UvPoly E B) (Q : UvPoly E' B') (α : P.Hom Q) :
    Total.of P ⟶ Total.of Q := α
#print axioms cleanOfHom
end CategoryTheory

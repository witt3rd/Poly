import Poly.UvPoly.Basic
open CategoryTheory
#print CategoryTheory.Total.ofHom
#print axioms CategoryTheory.Total.ofHom
universe u v
variable {C : Type u} [Category.{v} C] [CategoryTheory.Limits.HasPullbacks C]
variable {E B E' B' : C}
def probeOfHom (P : UvPoly E B) (Q : UvPoly E' B') (α : P.Hom Q) :
    UvPoly.Total.of P ⟶ UvPoly.Total.of Q := α
#print axioms probeOfHom

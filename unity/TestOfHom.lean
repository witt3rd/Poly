import Poly.UvPoly.Basic
open CategoryTheory CategoryTheory.UvPoly
open CategoryTheory.Limits
variable {C : Type*} [Category C] [HasPullbacks C] {E B E' B' : C}
def testOfHom (P : UvPoly E B) (Q : UvPoly E' B') (α : P.Hom Q) : Total.of P ⟶ Total.of Q := α
#print axioms testOfHom

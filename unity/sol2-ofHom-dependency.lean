import Poly.UvPoly.Basic
noncomputable section
open CategoryTheory CategoryTheory.UvPoly
namespace CategoryTheory
variable {C : Type*} [Category C] [Limits.HasPullbacks C] [Limits.HasTerminal C]
variable {E B E' B' : C}
def ofHomAudit (P : UvPoly E B) (Q : UvPoly E' B') (α : P.Hom Q) :
    Total.of P ⟶ Total.of Q := α
#print axioms ofHomAudit
#synth Category (UvPoly.Total C)
end CategoryTheory

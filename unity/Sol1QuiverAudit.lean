import Poly.UvPoly.Basic
namespace CategoryTheory
open UvPoly
universe u v
variable {C : Type u} [Category.{v} C] [Limits.HasPullbacks C]
def originalQuiver : Quiver (UvPoly.Total C) := inferInstance
instance (priority := 2000) cleanTotalQuiverAudit : Quiver (UvPoly.Total C) where
  Hom P Q := UvPoly.Hom P.poly Q.poly
example : @originalQuiver C _ _ = @cleanTotalQuiverAudit C _ _ := rfl
example {E B E' B' : C} (P : UvPoly E B) (Q : UvPoly E' B') :
    @Quiver.Hom _ originalQuiver (Total.of P) (Total.of Q) =
    @Quiver.Hom _ cleanTotalQuiverAudit (Total.of P) (Total.of Q) := rfl
end CategoryTheory

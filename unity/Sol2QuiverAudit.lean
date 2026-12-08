import Poly.UvPoly.Basic
#print axioms CategoryTheory.Total.ofHom
set_option pp.all true in
#print CategoryTheory.Total.ofHom
open CategoryTheory
example {C : Type} [Category C] [Limits.HasPullbacks C] (P Q : UvPoly.Total C) :
  @Quiver.Hom _ (@CategoryStruct.toQuiver _ (inferInstance : CategoryStruct (UvPoly.Total C))) P Q = @Quiver.Hom _ (totalQuiver) P Q := rfl

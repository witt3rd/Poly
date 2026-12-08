import Poly.UvPoly.Basic
open CategoryTheory CategoryTheory.Limits
universe v u
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
example {G B E X : C} {p : E ⟶ B} {b b' : G ⟶ B} (h : b' = b)
    (e : pullback b p ⟶ X) (e' : pullback b' p ⟶ X)
    (he : e' = (pullback.congrHom h rfl).hom ≫ e) : HEq e' e := by
  subst b'
  simpa [pullback.congrHom] using he

import Poly.UvPoly.Basic
noncomputable section
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.UvPoly
variable {C : Type*} [Category C] [HasPullbacks C] [HasTerminal C]
namespace CategoryTheory.UvPoly.Hom
open IsPullback
example {E B F D N M : C} {P : UvPoly E B} {Q : UvPoly F D} {R : UvPoly N M}
    (f : Hom P Q) (g : Hom Q R) : Hom P R := by
  let X := pullback f.δ g.ψ
  let a : X ⟶ f.Pb := pullback.fst f.δ g.ψ
  let b : X ⟶ g.Pb := pullback.snd f.δ g.ψ
  refine ⟨X, f.δ ≫ g.δ, b ≫ g.φ, a ≫ f.ψ, a ≫ f.ρ, ?_, ?_⟩
  · -- compose pullback square X over D with g square, then f square
    sorry
  · simp [a, f.w]
end CategoryTheory.UvPoly.Hom

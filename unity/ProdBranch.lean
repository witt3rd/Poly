import Poly.MvPoly.Basic
namespace CategoryTheory
open Limits
variable {C : Type*} [Category C] [HasPullbacks C] [HasTerminal C]
example {E B D O : C} (p : E ⟶ B) (o : B ⟶ O) (q : D ⟶ O) [ExponentiableMorphism p] :
    ExponentiableMorphism (pullback.map (p ≫ o) q o q p (𝟙 D) (𝟙 O) (by simp) (by simp)) := by
  apply ExponentiableMorphism.of_isPullback (fst := pullback.map (p ≫ o) q o q p (𝟙 D) (𝟙 O) (by simp) (by simp)) (snd := pullback.fst _ _) (f := pullback.fst _ _) (g := p)
  apply IsPullback.of_right (t := (IsPullback.of_hasPullback o q).flip)
  · simpa [pullback.map, pullback.lift_snd] using (IsPullback.of_hasPullback (p ≫ o) q).flip
  · simp [pullback.map, pullback.lift_fst]
example {E B D O : C} (p : E ⟶ B) (o : B ⟶ O) (q : D ⟶ O) [ExponentiableMorphism p] :
    ExponentiableMorphism (pullback.map q (p ≫ o) q o (𝟙 D) p (𝟙 O) (by simp) (by simp)) := by
  apply ExponentiableMorphism.of_isPullback (fst := pullback.map q (p ≫ o) q o (𝟙 D) p (𝟙 O) (by simp) (by simp)) (snd := pullback.snd _ _) (f := pullback.snd _ _) (g := p)
  apply IsPullback.of_right (t := IsPullback.of_hasPullback q o)
  · simpa [pullback.map, pullback.lift_fst] using IsPullback.of_hasPullback q (p ≫ o)
  · simp [pullback.map, pullback.lift_snd]
end CategoryTheory

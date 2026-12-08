import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
open CategoryTheory CategoryTheory.Limits
universe u v
variable {C : Type u} [Category.{v} C]
#check HasPullbacks C
#check HasTerminal C
example (h1 h2 : HasPullbacks C) : h1 = h2 := rfl
example (h1 h2 : HasTerminal C) : h1 = h2 := rfl
example : (HasPullbacks C ∧ HasPullbacks C ∧ HasTerminal C ∧ HasTerminal C) ↔
    (HasPullbacks C ∧ HasTerminal C) := by
  constructor
  · intro h
    exact ⟨h.1, h.2.2.1⟩
  · intro h
    exact ⟨h.1, h.1, h.2, h.2⟩

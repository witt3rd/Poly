import Poly.UvPoly.Basic
open CategoryTheory CategoryTheory.Limits ExponentiableMorphism
universe u
variable {C : Type u} [Category C] [HasPullbacks C] [HasTerminal C] [HasInitial C] (S : C)
#synth ExponentiableMorphism (initial.to S)

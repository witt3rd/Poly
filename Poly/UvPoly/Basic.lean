/-
Copyright (c) 2024 Sina Hazratpour. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sina Hazratpour, Wojciech Nawrocki
-/

module

public import Poly.ForMathlib.CategoryTheory.LocallyCartesianClosed.BeckChevalley -- LCCC.BeckChevalley
public import Poly.ForMathlib.CategoryTheory.LocallyCartesianClosed.Distributivity
public import Mathlib.CategoryTheory.Functor.TwoSquare
public import Poly.ForMathlib.CategoryTheory.PartialProduct
public import Poly.ForMathlib.CategoryTheory.NatTrans


/-!
# Polynomial Functor

The Universal property of polynomial functors is mediated through the partial product diagram
in below.
```
     X
     ^
     |
     |
     • -------fst-----> P @ X
     |                    |
     |        (pb)        | P.fstProj X
     v                    v
     E ---------------->  B
              P.p
```
-- TODO: there are various `sorry`-carrying proofs in below which require instances of
`ExponentiableMorphism` for various constructions on morphisms. They need to be defined in
`Poly.Exponentiable`.
-/


@[expose] public section

noncomputable section

namespace CategoryTheory

open Category Limits CategoryTheory.Functor Adjunction Over ExponentiableMorphism
  LocallyCartesianClosed

variable {C : Type*} [Category C] [HasPullbacks C]

/-- `P : UvPoly C` is a polynomial functors in a single variable -/
structure UvPoly (E B : C) where
  (p : E ⟶ B)
  (exp : ExponentiableMorphism p := by infer_instance)

attribute [instance] UvPoly.exp

namespace UvPoly

open TwoSquare

variable [HasTerminal C]

instance : HasBinaryProducts C :=
  hasBinaryProducts_of_hasTerminal_and_pullbacks C

variable {E B : C}

/-- The constant polynomial in many variables: for this we need the initial object -/
def const [HasInitial C] (S : C) : UvPoly (⊥_ C) S := ⟨initial.to S, sorry⟩

def smul (S : C) (P : UvPoly E B) : UvPoly (S ⨯ E) (S ⨯ B) :=
  ⟨prod.map (𝟙 S) P.p, by
    exact ExponentiableMorphism.of_isPullback
      (show IsPullback (prod.map (𝟙 S) P.p) prod.snd prod.snd P.p from {
        isLimit' := ⟨PullbackCone.isLimitAux' _ (fun t ↦ by
          refine ⟨prod.lift (t.fst ≫ prod.fst) t.snd, ?_, ?_, ?_⟩
          · change prod.lift (t.fst ≫ prod.fst) t.snd ≫ prod.map (𝟙 S) P.p = t.fst
            ext <;> simp [PullbackCone.condition]
          · change prod.lift (t.fst ≫ prod.fst) t.snd ≫ prod.snd = t.snd
            simp
          · intro m h₁ h₂
            dsimp only [PullbackCone.mk] at m h₁ h₂ ⊢
            change m ≫ prod.map (𝟙 S) P.p = t.fst at h₁
            change m ≫ prod.snd = t.snd at h₂
            apply prod.hom_ext
            · simpa using congrArg (fun k ↦ k ≫ prod.fst) h₁
            · simpa using h₂)⟩ })⟩

/-- The product of two polynomials in a single variable. -/
def prod {E' B'} (P : UvPoly E B) (Q : UvPoly E' B') [HasBinaryCoproducts C] :
    UvPoly ((E ⨯ B') ⨿ (B ⨯ E')) (B ⨯ B') where
  p := coprod.desc (prod.map P.p (𝟙 B')) (prod.map (𝟙 B) Q.p)
  exp := sorry -- perhaps we need extra assumptions on `C` to prove this, e.g. `C` is lextensive?

/-- For a category `C` with binary products, `P.functor : C ⥤ C` is the functor associated
to a single variable polynomial `P : UvPoly E B`. -/
def functor (P : UvPoly E B) : C ⥤ C :=
  star E ⋙ pushforward P.p ⋙ Over.forget B

/-- The evaluation function of a polynomial `P` at an object `X`. -/
def apply (P : UvPoly E B) : C → C := (P.functor).obj

@[inherit_doc]
infix:90 " @ " => UvPoly.apply

instance (P : UvPoly E B) : Limits.PreservesLimitsOfShape WalkingCospan P.functor := by
  unfold functor
  infer_instance

variable (B)

/-- The identity polynomial functor in single variable. -/
@[simps!]
def id : UvPoly B B := ⟨𝟙 B, by infer_instance⟩

/-- The functor associated to the identity polynomial is isomorphic to the identity functor. -/
def idIso : (UvPoly.id B).functor ≅ star B ⋙ Over.forget B :=
  isoWhiskerRight (isoWhiskerLeft _ (pushforwardIdIso B)) (Over.forget B)

/-- Evaluating the identity polynomial at an object `X` is isomorphic to `B × X`. -/
def idApplyIso (X : C) : (id B) @ X ≅ B ⨯ X := (idIso B).app X

variable {B}

/-- The fstProjection morphism from `∑ b : B, X ^ (E b)` to `B` again. -/
def fstProj (P : UvPoly E B) (X : C) : P @ X ⟶ B :=
  ((Over.star E ⋙ pushforward P.p).obj X).hom

@[reassoc (attr := simp)]
lemma map_fstProj {X Y : C} (P : UvPoly E B) (f : X ⟶ Y) :
    P.functor.map f ≫ P.fstProj Y = P.fstProj X := by
  simp [fstProj, functor]

/-- A vertical map `ρ : P.p ⟶ Q.p` of polynomials (i.e. a commutative triangle)
```
    ρ
E ----> F
 \     /
  \   /
   \ /
    B
```
induces a natural transformation `Q.functor ⟶ P.functor ` obtained by pasting the following 2-cells
```
              Q.p
C --- >  C/F ----> C/B -----> C
|         |          |        |
|   ↙     | ρ*  ≅    |   =    |
|         v          v        |
C --- >  C/E ---->  C/B ----> C
              P.p
```
-/
def verticalNatTrans {F : C} (P : UvPoly E B) (Q : UvPoly F B) (ρ : E ⟶ F) (h : P.p = ρ ≫ Q.p) :
    Q.functor ⟶ P.functor := by
  have sq : CommSq ρ P.p Q.p (𝟙 _) := by simp [h]
  let cellLeft : TwoSquare (star F) (𝟭 C) (Over.pullback ρ) (star E) :=
    (Over.starPullbackIsoStar ρ).hom
  let cellMid := (pushforwardPullbackTwoSquare ρ P.p Q.p (𝟙 _) sq)
  let cellLeftMidPasted := TwoSquare.whiskerRight (cellLeft ≫ₕ cellMid) (Over.pullbackId).inv
  let cell := cellLeftMidPasted ≫ₕ (vId (Over.forget B))
  exact (Functor.rightUnitor _).inv ≫ cell ≫ (Functor.leftUnitor _).hom

/-- A cartesian map of polynomials
```
           P.p
      E -------->  B
      |            |
   φ  |            | δ
      v            v
      F -------->  D
           Q.p
```
induces a natural transformation between their associated functors obtained by pasting the following
2-cells
```
              Q.p
C --- >  C/F ----> C/D -----> C
|         |          |        |
|   ↗     | φ*  ≅    | δ* ↗   |
|         v          v        |
C --- >  C/E ---->  C/B ----> C
              P.p
```
-/
def cartesianNatTrans {D F : C} (P : UvPoly E B) (Q : UvPoly F D)
    (δ : B ⟶ D) (φ : E ⟶ F) (pb : IsPullback P.p φ δ Q.p) : P.functor ⟶ Q.functor :=
  let cellLeft : TwoSquare (𝟭 C) (Over.star F) (Over.star E) (pullback φ) :=
    (Over.starPullbackIsoStar φ).inv
  let cellMid :  TwoSquare (pullback φ) (pushforward Q.p) (pushforward P.p) (pullback δ) :=
    (pushforwardPullbackIsoSquare pb.flip).inv
  let cellRight : TwoSquare (pullback δ) (Over.forget D) (Over.forget B) (𝟭 C) :=
    pullbackForgetTwoSquare δ
  let := cellLeft ≫ᵥ cellMid ≫ᵥ cellRight
  this

open NatTrans in
theorem isCartesian_cartesianNatTrans {D F : C} (P : UvPoly E B) (Q : UvPoly F D)
    (δ : B ⟶ D) (φ : E ⟶ F) (pb : IsPullback P.p φ δ Q.p) :
    NatTrans.IsCartesian (cartesianNatTrans P Q δ φ pb) :=
  (isCartesian_of_isIso _).vComp <|
  (isCartesian_of_isIso _).vComp <|
  isCartesian_pullbackForgetTwoSquare _

/-- A morphism from a polynomial `P` to a polynomial `Q` consists of a base morphism `δ : B ⟶ D`
and a backward morphism `ρ : pullback δ Q.p ⟶ E` over `B` (implementing `sinhp/Poly#39` without
bundling an arbitrary pullback object, so that `UvPoly.Total C` forms a strict 1-category):
```
      E -- P.p ->  B
      ^            |
   ρ  |            |
      |   fst      |
 pullback δ Q.p -> B
      |            |
  snd |            | δ
      v            v
      F -- Q.p ->  D
```
-/
structure Hom {F D : C} (P : UvPoly E B) (Q : UvPoly F D) where
  δ : B ⟶ D
  ρ : pullback δ Q.p ⟶ E
  w : ρ ≫ P.p = pullback.fst δ Q.p

namespace Hom

open IsPullback

omit [HasTerminal C] in
@[ext (iff := false)]
theorem ext {F D : C} {P : UvPoly E B} {Q : UvPoly F D} {f g : Hom P Q}
    (hδ : f.δ = g.δ)
    (hρ : eqToHom (congrArg (fun d => pullback d Q.p) hδ) ≫ g.ρ = f.ρ) : f = g := by
  cases f; cases g
  dsimp at hδ hρ
  cases hδ
  simp only [eqToHom_refl, Category.id_comp] at hρ
  cases hρ
  rfl

/-- The identity morphism in the category of polynomials. -/
def id (P : UvPoly E B) : Hom P P where
  δ := 𝟙 B
  ρ := pullback.snd (𝟙 B) P.p
  w := by rw [← pullback.condition, Category.comp_id]

omit [HasTerminal C] in
def pbPaste {X Y Z W : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : W ⟶ Z) :
    pullback (f ≫ g) h ⟶ pullback g h :=
  pullback.lift (pullback.fst (f ≫ g) h ≫ f) (pullback.snd (f ≫ g) h)
    ((Category.assoc _ _ _).trans pullback.condition)

omit [HasTerminal C] in
@[reassoc (attr := simp)]
theorem pbPaste_fst {X Y Z W : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : W ⟶ Z) :
    pbPaste f g h ≫ pullback.fst g h = pullback.fst (f ≫ g) h ≫ f :=
  pullback.lift_fst _ _ _

omit [HasTerminal C] in
@[reassoc (attr := simp)]
theorem pbPaste_snd {X Y Z W : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : W ⟶ Z) :
    pbPaste f g h ≫ pullback.snd g h = pullback.snd (f ≫ g) h :=
  pullback.lift_snd _ _ _

omit [HasTerminal C] in
def pbBack {F D N M : C} (Q : UvPoly F D) (R : UvPoly N M) {B : C}
    (δ₁ : B ⟶ D) (δ₂ : D ⟶ M) (ρ₂ : pullback δ₂ R.p ⟶ F) (w₂ : ρ₂ ≫ Q.p = pullback.fst δ₂ R.p) :
    pullback (δ₁ ≫ δ₂) R.p ⟶ pullback δ₁ Q.p :=
  pullback.lift (pullback.fst (δ₁ ≫ δ₂) R.p) (pbPaste δ₁ δ₂ R.p ≫ ρ₂)
    (by rw [Category.assoc, w₂, pbPaste_fst])

omit [HasTerminal C] in
@[reassoc (attr := simp)]
theorem pbBack_fst {F D N M : C} (Q : UvPoly F D) (R : UvPoly N M) {B : C}
    (δ₁ : B ⟶ D) (δ₂ : D ⟶ M) (ρ₂ : pullback δ₂ R.p ⟶ F) (w₂ : ρ₂ ≫ Q.p = pullback.fst δ₂ R.p) :
    pbBack Q R δ₁ δ₂ ρ₂ w₂ ≫ pullback.fst δ₁ Q.p = pullback.fst (δ₁ ≫ δ₂) R.p :=
  pullback.lift_fst _ _ _

omit [HasTerminal C] in
@[reassoc (attr := simp)]
theorem pbBack_snd {F D N M : C} (Q : UvPoly F D) (R : UvPoly N M) {B : C}
    (δ₁ : B ⟶ D) (δ₂ : D ⟶ M) (ρ₂ : pullback δ₂ R.p ⟶ F) (w₂ : ρ₂ ≫ Q.p = pullback.fst δ₂ R.p) :
    pbBack Q R δ₁ δ₂ ρ₂ w₂ ≫ pullback.snd δ₁ Q.p = pbPaste δ₁ δ₂ R.p ≫ ρ₂ :=
  pullback.lift_snd _ _ _

/-- The composition of morphisms in the category of polynomials. -/
def comp {E B F D N M : C} {P : UvPoly E B} {Q : UvPoly F D} {R : UvPoly N M}
    (f : Hom P Q) (g : Hom Q R) : Hom P R where
  δ := f.δ ≫ g.δ
  ρ := pbBack Q R f.δ g.δ g.ρ g.w ≫ f.ρ
  w := by rw [Category.assoc, f.w, pbBack_fst]

end Hom

variable (C) in
/-- Bundling up the polynomials over different bases to form the underlying type of the
category of polynomials. -/
structure Total where
  {E B : C}
  (poly : UvPoly E B)

def Total.of (P : UvPoly E B) : Total C := Total.mk P

end UvPoly

open UvPoly

@[reassoc]
private theorem eqToHom_pullback_fst {C : Type u} [Category.{v} C] [HasPullbacks C]
    {X Y Z : C} {f f' : X ⟶ Z} {g : Y ⟶ Z} (h : f = f') :
    eqToHom (congrArg (fun d => pullback d g) h) ≫ pullback.fst f' g = pullback.fst f g := by
  subst h; simp

@[reassoc]
private theorem eqToHom_pullback_snd {C : Type u} [Category.{v} C] [HasPullbacks C]
    {X Y Z : C} {f f' : X ⟶ Z} {g : Y ⟶ Z} (h : f = f') :
    eqToHom (congrArg (fun d => pullback d g) h) ≫ pullback.snd f' g = pullback.snd f g := by
  subst h; simp

/-- The category of polynomial functors in a single variable. -/
instance : Category (UvPoly.Total C) where
  Hom P Q := UvPoly.Hom P.poly Q.poly
  id P := UvPoly.Hom.id P.poly
  comp := UvPoly.Hom.comp
  id_comp {P Q} f := by
    apply UvPoly.Hom.ext (Category.id_comp f.δ)
    have hpb : eqToHom (congrArg (fun d => pullback d Q.poly.p) (Category.id_comp f.δ)) =
        UvPoly.Hom.pbPaste (𝟙 P.B) f.δ Q.poly.p := by
      apply pullback.hom_ext
      · rw [eqToHom_pullback_fst (Category.id_comp f.δ), UvPoly.Hom.pbPaste_fst, Category.comp_id]
      · rw [eqToHom_pullback_snd (Category.id_comp f.δ), UvPoly.Hom.pbPaste_snd]
    exact (congrArg (· ≫ f.ρ) hpb).trans
      (UvPoly.Hom.pbBack_snd P.poly Q.poly (𝟙 P.B) f.δ f.ρ f.w).symm
  comp_id {P Q} f := by
    apply UvPoly.Hom.ext (Category.comp_id f.δ)
    have hpb : eqToHom (congrArg (fun d => pullback d Q.poly.p) (Category.comp_id f.δ)) =
        UvPoly.Hom.pbBack Q.poly Q.poly f.δ (𝟙 Q.B) (pullback.snd (𝟙 Q.B) Q.poly.p)
          (by rw [← pullback.condition, Category.comp_id]) := by
      apply pullback.hom_ext
      · rw [eqToHom_pullback_fst (Category.comp_id f.δ), UvPoly.Hom.pbBack_fst]
      · rw [eqToHom_pullback_snd (Category.comp_id f.δ), UvPoly.Hom.pbBack_snd,
          UvPoly.Hom.pbPaste_snd]
    exact congrArg (· ≫ f.ρ) hpb
  assoc {P Q R S} f g h := by
    apply UvPoly.Hom.ext (Category.assoc f.δ g.δ h.δ)
    have hpb3 :
        eqToHom (congrArg (fun d => pullback d S.poly.p) (Category.assoc f.δ g.δ h.δ)) ≫
          UvPoly.Hom.pbPaste f.δ (g.δ ≫ h.δ) S.poly.p ≫
          UvPoly.Hom.pbPaste g.δ h.δ S.poly.p =
        UvPoly.Hom.pbPaste (f.δ ≫ g.δ) h.δ S.poly.p := by
      apply pullback.hom_ext
      · simp only [Category.assoc, UvPoly.Hom.pbPaste_fst, UvPoly.Hom.pbPaste_fst_assoc,
          eqToHom_pullback_fst_assoc]
      · simp only [Category.assoc, UvPoly.Hom.pbPaste_snd, eqToHom_pullback_snd]
    have hpb2 :
        eqToHom (congrArg (fun d => pullback d S.poly.p) (Category.assoc f.δ g.δ h.δ)) ≫
          UvPoly.Hom.pbPaste f.δ (g.δ ≫ h.δ) S.poly.p ≫
          UvPoly.Hom.pbBack R.poly S.poly g.δ h.δ h.ρ h.w =
        UvPoly.Hom.pbBack R.poly S.poly (f.δ ≫ g.δ) h.δ h.ρ h.w ≫
          UvPoly.Hom.pbPaste f.δ g.δ R.poly.p := by
      apply pullback.hom_ext
      · simp only [Category.assoc, UvPoly.Hom.pbBack_fst, UvPoly.Hom.pbBack_fst_assoc,
          UvPoly.Hom.pbPaste_fst, eqToHom_pullback_fst_assoc]
      · simp only [Category.assoc, UvPoly.Hom.pbBack_snd, UvPoly.Hom.pbPaste_snd]
        simpa only [Category.assoc] using congrArg (· ≫ h.ρ) hpb3
    have hpb :
        eqToHom (congrArg (fun d => pullback d S.poly.p) (Category.assoc f.δ g.δ h.δ)) ≫
          UvPoly.Hom.pbBack Q.poly S.poly f.δ (g.δ ≫ h.δ)
            (UvPoly.Hom.pbBack R.poly S.poly g.δ h.δ h.ρ h.w ≫ g.ρ)
            (by rw [Category.assoc, g.w, UvPoly.Hom.pbBack_fst]) =
        UvPoly.Hom.pbBack R.poly S.poly (f.δ ≫ g.δ) h.δ h.ρ h.w ≫
          UvPoly.Hom.pbBack Q.poly R.poly f.δ g.δ g.ρ g.w := by
      apply pullback.hom_ext
      · simp only [Category.assoc, UvPoly.Hom.pbBack_fst, eqToHom_pullback_fst]
      · simp only [Category.assoc, UvPoly.Hom.pbBack_snd]
        simpa only [Category.assoc] using congrArg (· ≫ g.ρ) hpb2
    simpa only [Category.assoc, UvPoly.Hom.comp] using congrArg (· ≫ f.ρ) hpb

def Total.ofHom {E' B' : C} (P : UvPoly E B) (Q : UvPoly E' B') (α : P.Hom Q) :
    Total.of P ⟶ Total.of Q := α

namespace UvPoly

variable [HasTerminal C]

instance : SMul C (Total C) where
  smul S P := Total.of (smul S P.poly)

/-- Scaling a polynomial `P` by an object `S` is isomorphic to the product of `const S` and the
polynomial `P`. -/
@[simps!]
def smul_eq_prod_const [HasBinaryCoproducts C] [HasInitial C] (S : C) (P : Total C) :
    S • P ≅ Total.of ((const S).prod P.poly) where
  hom := sorry
  inv := sorry
  hom_inv_id := sorry
  inv_hom_id := sorry

variable {E B : C}

namespace PartialProduct

open CategoryTheory.PartialProduct

/-- The counit of the adjunction `pullback P.p ⊣ pushforward P.p` evaluated `(star E).obj X`. -/
def ε (P : UvPoly E B) (X : C) : pullback (P.fstProj X) P.p ⟶ E ⨯ X :=
  ((ev P.p).app ((star E).obj X)).left

/-- The partial product fan associated to a polynomial `P : UvPoly E B` and an object `X : C`. -/
@[simps -isSimp]
def fan (P : UvPoly E B) (X : C) : PartialProduct.Fan P.p X where
  pt := P @ X
  fst := P.fstProj X
  snd := ε P X ≫ prod.snd -- ((forgetAdjStar E).counit).app X

attribute [simp] fan_pt fan_fst

set_option backward.isDefEq.respectTransparency false in
/--
`P.PartialProduct.fan` is in fact a limit fan; this provides the univeral mapping property of the
polynomial functor.
-/
def isLimitFan (P : UvPoly E B) (X : C) : PartialProduct.IsLimit (PartialProduct.fan P X) where
  lift c := (pushforwardCurry <| overPullbackToStar c.fst c.snd).left
  fac_left := by
    intro c
    exact Over.w (pushforwardCurry (overPullbackToStar c.fst c.snd))
  fac_right := by
    intro c
    simp only [fan_snd, PartialProduct.pullbackMap, ε, ev, ← assoc, ← comp_left]
    simp_rw [homMk_eta]
    erw [← homEquiv_counit]
    simp [← ExponentiableMorphism.homEquiv_apply_eq, overPullbackToStar_prod_snd]
  uniq := by
    intro c m h_left h_right
    dsimp [pushforwardCurry]
    symm
    rw [← homMk_left m (U := Over.mk c.fst) (V := Over.mk (P.fstProj X))]
    congr 1
    apply (Adjunction.homEquiv_apply_eq (adj P.p)
      (overPullbackToStar c.fst c.snd) (Over.homMk m)).mpr
    simp [overPullbackToStar, PartialProduct.Fan.overPullbackToStar, PartialProduct.Fan.over]
    apply (Adjunction.homEquiv_apply_eq _ _ _).mpr
    rw [← h_right]
    rw [Adjunction.homEquiv_counit (forgetAdjStar E)]
    simp [homEquiv_counit, PartialProduct.pullbackMap, fan_snd, ε, ev, Category.assoc]
    rfl

end PartialProduct

open CategoryTheory.UvPoly.PartialProduct

/-- Morphisms `b : Γ ⟶ B` and `e : pullback b P.p ⟶ X` induce a morphism `Γ ⟶ P @ X` which is the
lift of the partial product fan. -/
-- used to be called `pairPoly`
abbrev lift {Γ X : C} (P : UvPoly E B) (b : Γ ⟶ B) (e : pullback b P.p ⟶ X) :
    Γ ⟶ P @ X :=
  partialProd.lift ⟨fan P X, isLimitFan P X⟩ b e

@[simp]
theorem lift_fst {Γ X : C} {P : UvPoly E B} {b : Γ ⟶ B} {e : pullback b P.p ⟶ X} :
    P.lift b e ≫ P.fstProj X = b := partialProd.lift_fst ..

@[reassoc]
theorem lift_snd {Γ X : C} {P : UvPoly E B} {b : Γ ⟶ B} {e : pullback b P.p ⟶ X} :
    PartialProduct.comparison (c := PartialProduct.fan P X) (P.lift b e) ≫ (fan P X).snd =
    (pullback.congrHom (partialProd.lift_fst b e) rfl).hom ≫ e := partialProd.lift_snd ..

theorem hom_ext {Γ X : C} {P : UvPoly E B} {f g : Γ ⟶ P @ X}
    (h₁ : f ≫ P.fstProj X = g ≫ P.fstProj X)
    (h₂ : PartialProduct.comparison f ≫ (fan P X).snd =
      (pullback.congrHom (by exact h₁) rfl).hom ≫ PartialProduct.comparison g ≫ (fan P X).snd) :
    f = g := partialProd.hom_ext ⟨fan P X, isLimitFan P X⟩ h₁ h₂

/-- A morphism `f : Γ ⟶ P @ X` projects to a morphism `b : Γ ⟶ B` and a morphism
`e : pullback b P.p ⟶ X`. -/
-- formerly `polyPair`
def proj {Γ X : C} (P : UvPoly E B) (f : Γ ⟶ P @ X) :
    Σ b : Γ ⟶ B, pullback b P.p ⟶ X :=
  ⟨fan P X |>.extend f |>.fst, fan P X |>.extend f |>.snd⟩

@[simp]
theorem proj_fst {Γ X : C} {P : UvPoly E B} {f : Γ ⟶ P @ X} :
    (proj P f).fst = f ≫ P.fstProj X := rfl

/-- The second component of `proj` is a comparison map of pullbacks composed with `ε P X ≫ prod.snd`
-/
-- formerly `polyPair_snd_eq_comp_u₂'`
@[simp]
theorem proj_snd {Γ X : C} {P : UvPoly E B} {f : Γ ⟶ P @ X} :
    (proj P f).snd = pullback.map _ _ _ _ f (𝟙 E) (𝟙 B) (by simp) (by simp) ≫ (fan P X).snd := by
  rfl

/-- The domain of the composition of two polynomials. See `UvPoly.comp`. -/
def compDom {E B D A : C} (P : UvPoly E B) (Q : UvPoly D A) :=
  Limits.pullback Q.p (fan P A).snd

@[simps!]
def comp
    {E B D A : C} (P : UvPoly E B) (Q : UvPoly D A) : UvPoly (compDom P Q) (P @ A) where
  p := pullback.snd Q.p (fan P A).snd ≫ pullback.fst (fan P A).fst P.p
  exp := by
    have : ExponentiableMorphism (pullback.snd Q.p (fan P A).snd) :=
      ExponentiableMorphism.of_isPullback (.flip <| .of_hasPullback Q.p (fan P A).snd)
    have : ExponentiableMorphism (pullback.fst (fan P A).fst P.p) :=
      ExponentiableMorphism.of_isPullback (.of_hasPullback (fan P A).fst P.p)
    exact ExponentiableMorphism.comp
      (pullback.snd Q.p (fan P A).snd) (pullback.fst (fan P A).fst P.p)

/-- The associated functor of the composition of two polynomials is isomorphic to the composition of
the associated functors. -/
def compFunctorIso
    {E B D C : C} (P : UvPoly E B) (Q : UvPoly D C) :
    P.functor ⋙ Q.functor ≅ (comp P Q).functor := by
  sorry

instance monoidal : MonoidalCategory (UvPoly.Total C) where
  tensorObj X Y := ⟨comp X.poly Y.poly⟩
  whiskerLeft X Y₁ Y₂ := sorry
  whiskerRight := sorry
  tensorUnit := sorry
  associator := sorry
  leftUnitor := sorry
  rightUnitor := sorry

end UvPoly
end CategoryTheory
end

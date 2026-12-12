/-
Copyright (c) 2025 Sina Hazratpour. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sina Hazratpour, Mario Carneiro
-/
module

public import Mathlib.CategoryTheory.Adjunction.Lifting.Right
public import Poly.ForMathlib.CategoryTheory.LocallyCartesianClosed.Basic
public import Poly.ForMathlib.CategoryTheory.NatTrans
public import Poly.ForMathlib.CategoryTheory.LocallyCartesianClosed.BeckChevalley

/-!
# Pentagon distributivity

Given morphims `u : M ⟶ B` and `f : B ⟶ A`, consider the following commutative diagram where
`v = Pi' f u` is the dependent product of `u` along `f`, `w` is the pullback of `v` along `f`,
and `e` is the component of the counit of the adjunction `pullback f ⊣ pushforward f` at `u`:
```
        P ---g--> D
    e / |         |
     M  | w       | v
    u \ |         |
        B ---f--> A
```

We construct a natural isomorphism
`Over.map u ⋙ pushforward f ≅ pullback e ⋙ pushforward g ⋙  Over.map v`
-/


@[expose] public section

noncomputable section
namespace CategoryTheory

open Category CategoryTheory.Functor Adjunction Limits NatTrans Over ExponentiableMorphism Reindex
  LocallyCartesianClosed

universe v u

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [HasFiniteWidePullbacks C]
  [LocallyCartesianClosed C]

variable {A B M : C} (f : B ⟶ A) (u : M ⟶ B)

abbrev v := Pi' f u

abbrev P := Limits.pullback f (v f u)  -- not really needed

def g := pullback.fst (v f u) f

/-- This should not be an instance because it's not usually how we want to construct
exponentiable morphisms, we'll usually prove all morphims are exponential uniformly
from LocallyCartesianClosed structure.
The instance is inferred from the LocallyCartesianClosed structure, but
we should prove this more generally without assuming the LCCC structure. -/
theorem exponentiableMorphism : ExponentiableMorphism (g f u) := by infer_instance

namespace ExponentiableMorphism

def mapPullbackAdj_regularMono {C} [Category C] [HasPullbacks C] {A B : C} (F : A ⟶ B)
    (X : Over A) : RegularMono ((mapPullbackAdj F).unit.app X) := by
  let FU := Over.map F ⋙ Over.pullback F
  set η := (mapPullbackAdj F).unit
  have := congr($((whiskerLeft_comp_whiskerRight η η)).app X)
  refine ⟨_, _, _, this, Fork.IsLimit.mk' _ fun s => ?_⟩
  have hi := (Fork.ι s).w; simp at hi
  have w := congr($(Fork.condition s).left ≫ pullback.fst .. ≫ pullback.snd ..)
  simp [η] at w
  refine ⟨homMk (s.ι.left ≫ pullback.fst ..) (by simp [w, hi]), ?_, ?_⟩
  · ext; simp; ext <;> simp [η]; rw [w]
  · intro m H
    ext
    simpa [η] using congr(($H).left ≫ pullback.fst ..)

/-- The pullback of exponentiable morphisms is exponentiable. -/
theorem of_isPullback {C' : Type u} [Category.{v} C'] [HasPullbacks C'] [HasTerminal C']
  {P I J K : C'} {fst : P ⟶ I} {snd : P ⟶ K} {f : I ⟶ J} {g : K ⟶ J}
    (H : IsPullback fst snd f g) [ExponentiableMorphism g] : ExponentiableMorphism fst :=
  have : IsLeftAdjoint _ :=
    ⟨_, ⟨(mapPullbackAdj f).comp (adj g) |>.ofNatIsoLeft (pullbackMapIsoSquare H.flip).symm⟩⟩
  isLeftAdjoint_triangle_lift (Over.pullback fst) (mapPullbackAdj snd)
    (mapPullbackAdj_regularMono _)

end ExponentiableMorphism

def w := pullback.snd (v f u) f

def e := ((ev f).app (Over.mk u)).left -- ev' (Over.mk f) (Over.mk u)

theorem cellLeftTriangle : e f u ≫ u = w f u := by
  unfold e w v
  have := ((ev f).app (Over.mk u)).w
  aesop_cat

def cellLeft : pullback (e f u) ⋙ map (w f u) ⟶ map u :=
  pullbackMapTriangle _ _ _ (cellLeftTriangle f u)

theorem cellRightCommSq : CommSq (g f u) (w f u) (v f u) f :=
  IsPullback.toCommSq (IsPullback.of_hasPullback _ _)

section Pentagon

def pbPasteIso {Z : Over A} (k : Z.left ⟶ ((pushforward f).obj (Over.mk u)).left)
    (hk : k ≫ v f u = Z.hom) :
    Limits.pullback k (g f u) ≅ Limits.pullback Z.hom f where
  hom := pullback.lift (pullback.fst k (g f u)) (pullback.snd k (g f u) ≫ w f u) (by
    rw [← hk, ← Category.assoc, pullback.condition, Category.assoc, g, w, pullback.condition,
      Category.assoc])
  inv := pullback.lift (pullback.fst Z.hom f)
    (pullback.lift (pullback.fst Z.hom f ≫ k) (pullback.snd Z.hom f) (by
      rw [Category.assoc, hk, pullback.condition]))
    (by simp [g])
  hom_inv_id := by
    apply pullback.hom_ext
    · simp
    · apply pullback.hom_ext
      · simp only [Category.assoc, Category.id_comp, pullback.lift_snd_assoc]
        rw [pullback.lift_fst, pullback.lift_fst_assoc]
        exact pullback.condition
      · simp [w]
  inv_hom_id := by
    apply pullback.hom_ext <;> simp [w]

private lemma pbPasteIso_inv_snd_eq {Z : Over A}
    (k : Z ⟶ (pushforward f).obj (Over.mk u)) :
    (pbPasteIso f u k.left k.w).inv ≫ pullback.snd k.left (g f u) =
      ((Over.pullback f).map k).left := by
  dsimp only [pbPasteIso]
  rw [pullback.lift_snd]
  apply pullback.hom_ext
  · simp [v, Pi', Pi]
  · simp [v, Pi', Pi]

private lemma pbPasteIso_hom_comp_pullback_map {Z : Over A}
    (k : Z ⟶ (pushforward f).obj (Over.mk u)) :
    (pbPasteIso f u k.left k.w).hom ≫ ((Over.pullback f).map k).left =
      pullback.snd k.left (g f u) := by
  rw [← pbPasteIso_inv_snd_eq, Iso.hom_inv_id_assoc]

private lemma pullback_map_comp_e {Z : Over A} (hM : (Over.pullback f).obj Z ⟶ Over.mk u) :
    ((Over.pullback f).map ((adj f).homEquiv Z (Over.mk u) hM)).left ≫ e f u = hM.left := by
  have h1 : ((adj f).homEquiv Z (Over.mk u)).symm ((adj f).homEquiv Z (Over.mk u) hM) = hM :=
    ((adj f).homEquiv Z (Over.mk u)).left_inv hM
  rw [Adjunction.homEquiv_counit] at h1
  exact congrArg Over.Hom.left h1

/-- Helper building the uncurried morphism `g^*(Over.mk k.left) ⟶ e^* X` in `Over P`. -/
def pentagonMkM' {X : Over M} {Z : Over A}
    (k : Z ⟶ (pushforward f).obj (Over.mk u))
    (h : (Over.pullback f).obj Z ⟶ (Over.map u).obj X)
    (he : ((pbPasteIso f u k.left k.w).hom ≫ h.left) ≫ X.hom =
      pullback.snd k.left (g f u) ≫ e f u) :
    (Over.pullback (g f u)).obj (Over.mk k.left) ⟶ (Over.pullback (e f u)).obj X :=
  Over.homMk (pullback.lift ((pbPasteIso f u k.left k.w).hom ≫ h.left)
    (pullback.snd k.left (g f u)) he) (by simp)

/-- Forward direction of the Yoneda equivalence for `pentagonIso`. -/
def pentagonTo {X : Over M} {Z : Over A}
    (φ : Z ⟶ (map u ⋙ pushforward f).obj X) :
    Z ⟶ (pullback (e f u) ⋙ pushforward (g f u) ⋙ map (v f u)).obj X :=
  let h : (Over.pullback f).obj Z ⟶ (Over.map u).obj X :=
    ((adj f).homEquiv Z ((Over.map u).obj X)).symm φ
  let hM : (Over.pullback f).obj Z ⟶ Over.mk u :=
    Over.homMk (h.left ≫ X.hom) (by simpa using h.w)
  let k : Z ⟶ (pushforward f).obj (Over.mk u) :=
    (adj f).homEquiv Z (Over.mk u) hM
  have he : ((pbPasteIso f u k.left k.w).hom ≫ h.left) ≫ X.hom =
      pullback.snd k.left (g f u) ≫ e f u := by
    have hk : ((Over.pullback f).map k).left ≫ e f u = h.left ≫ X.hom :=
      pullback_map_comp_e f u hM
    rw [Category.assoc, ← hk, ← Category.assoc, pbPasteIso_hom_comp_pullback_map]
  let m : Over.mk k.left ⟶ (pushforward (g f u)).obj ((Over.pullback (e f u)).obj X) :=
    (adj (g f u)).homEquiv (Over.mk k.left) ((Over.pullback (e f u)).obj X)
      (pentagonMkM' f u k h he)
  Over.homMk m.left (by
    dsimp only [Functor.comp_obj, Over.map_obj_hom]
    rw [← Category.assoc, m.w]
    exact k.w)

/-- Backward direction of the Yoneda equivalence for `pentagonIso`. -/
def pentagonFrom {X : Over M} {Z : Over A}
    (ψ : Z ⟶ (pullback (e f u) ⋙ pushforward (g f u) ⋙ map (v f u)).obj X) :
    Z ⟶ (map u ⋙ pushforward f).obj X :=
  let k : Z ⟶ (pushforward f).obj (Over.mk u) :=
    Over.homMk (ψ.left ≫ ((pushforward (g f u)).obj ((Over.pullback (e f u)).obj X)).hom)
      (by simpa [Category.assoc, v, Pi', Pi] using ψ.w)
  let m : Over.mk k.left ⟶ (pushforward (g f u)).obj ((Over.pullback (e f u)).obj X) :=
    Over.homMk ψ.left rfl
  let m' : (Over.pullback (g f u)).obj (Over.mk k.left) ⟶ (Over.pullback (e f u)).obj X :=
    ((adj (g f u)).homEquiv (Over.mk k.left) ((Over.pullback (e f u)).obj X)).symm m
  let h : (Over.pullback f).obj Z ⟶ (Over.map u).obj X :=
    Over.homMk ((pbPasteIso f u k.left k.w).inv ≫ m'.left ≫ pullback.fst X.hom (e f u)) (by
      have hm' : m'.left ≫ pullback.snd X.hom (e f u) = pullback.snd k.left (g f u) := by
        simpa using m'.w
      dsimp only [Over.map_obj_hom, Over.pullback_obj_hom]
      rw [Category.assoc, Category.assoc, ← Category.assoc (pullback.fst _ _),
        pullback.condition, Category.assoc, ← Category.assoc m'.left, hm',
        cellLeftTriangle, ← Category.assoc, pbPasteIso_inv_snd_eq]
      simp [w]; exact pullback.lift_snd _ _ _)
  (adj f).homEquiv Z ((Over.map u).obj X) h

private lemma pentagonFrom_pentagonTo {X : Over M} {Z : Over A}
    (φ : Z ⟶ (map u ⋙ pushforward f).obj X) :
    pentagonFrom f u (pentagonTo f u φ) = φ := by
  dsimp only [pentagonFrom, pentagonTo]
  set h := ((adj f).homEquiv Z ((Over.map u).obj X)).symm φ
  set hM : (Over.pullback f).obj Z ⟶ Over.mk u := Over.homMk (h.left ≫ X.hom) (by simpa using h.w)
  set k := (adj f).homEquiv Z (Over.mk u) hM
  have he : ((pbPasteIso f u k.left k.w).hom ≫ h.left) ≫ X.hom =
      pullback.snd k.left (g f u) ≫ e f u := by
    have hk : ((Over.pullback f).map k).left ≫ e f u = h.left ≫ X.hom :=
      pullback_map_comp_e f u hM
    rw [Category.assoc, ← hk, ← Category.assoc, pbPasteIso_hom_comp_pullback_map]
  set m' := pentagonMkM' f u k h he
  set m := (adj (g f u)).homEquiv (Over.mk k.left) ((Over.pullback (e f u)).obj X) m'
  apply ((adj f).homEquiv Z ((Over.map u).obj X)).symm.injective
  rw [Equiv.symm_apply_apply]
  ext
  have hmw : m.left ≫ ((pushforward (g f u)).obj ((Over.pullback (e f u)).obj X)).hom = k.left :=
    m.w
  have htrans : ∀ (k' : Z.left ⟶ ((pushforward f).obj (Over.mk u)).left)
      (hk' : k' ≫ v f u = Z.hom) (_ : k' = k.left)
      (n : Over.mk k' ⟶ (pushforward (g f u)).obj ((Over.pullback (e f u)).obj X)),
      n.left = m.left →
      (pbPasteIso f u k' hk').inv ≫
        (((adj (g f u)).homEquiv (Over.mk k') _).symm n).left ≫
        pullback.fst X.hom (e f u) = h.left := by
    rintro _ _ rfl n hn
    have hnm : n = m := by ext; exact hn
    subst hnm
    have hlm : ((adj (g f u)).homEquiv (Over.mk k.left) _).symm m = m' :=
      ((adj (g f u)).homEquiv (Over.mk k.left) _).left_inv m'
    rw [hlm]
    simp only [m', pentagonMkM', Over.homMk_left, pullback.lift_fst, Iso.inv_hom_id_assoc]
  exact htrans _ _ hmw (Over.homMk m.left rfl) rfl

private lemma pentagonTo_pentagonFrom {X : Over M} {Z : Over A}
    (ψ : Z ⟶ (pullback (e f u) ⋙ pushforward (g f u) ⋙ map (v f u)).obj X) :
    pentagonTo f u (pentagonFrom f u ψ) = ψ := by
  ext
  dsimp only [pentagonTo, pentagonFrom, Over.homMk_left]
  set k : Z ⟶ (pushforward f).obj (Over.mk u) :=
    Over.homMk (ψ.left ≫ ((pushforward (g f u)).obj ((Over.pullback (e f u)).obj X)).hom)
      (by simpa [Category.assoc, v, Pi', Pi] using ψ.w)
  set m : Over.mk k.left ⟶ (pushforward (g f u)).obj ((Over.pullback (e f u)).obj X) :=
    Over.homMk ψ.left rfl
  set m' := ((adj (g f u)).homEquiv (Over.mk k.left) ((Over.pullback (e f u)).obj X)).symm m
  set h : (Over.pullback f).obj Z ⟶ (Over.map u).obj X :=
    Over.homMk ((pbPasteIso f u k.left k.w).inv ≫ m'.left ≫ pullback.fst X.hom (e f u)) (by
      have hm' : m'.left ≫ pullback.snd X.hom (e f u) = pullback.snd k.left (g f u) := by
        simpa using m'.w
      dsimp only [Over.map_obj_hom, Over.pullback_obj_hom]
      rw [Category.assoc, Category.assoc, ← Category.assoc (pullback.fst _ _),
        pullback.condition, Category.assoc, ← Category.assoc m'.left, hm',
        cellLeftTriangle, ← Category.assoc, pbPasteIso_inv_snd_eq]
      simp [w]; exact pullback.lift_snd _ _ _)
  have h1 : ((adj f).homEquiv Z ((Over.map u).obj X)).symm
      ((adj f).homEquiv Z ((Over.map u).obj X) h) = h :=
    ((adj f).homEquiv Z ((Over.map u).obj X)).left_inv h
  have hk_eq : (adj f).homEquiv Z (Over.mk u)
      (Over.homMk ((((adj f).homEquiv Z ((Over.map u).obj X)).symm
        ((adj f).homEquiv Z ((Over.map u).obj X) h)).left ≫ X.hom)
        (by simpa [h1] using h.w)) = k := by
    apply ((adj f).homEquiv Z (Over.mk u)).symm.injective
    rw [Equiv.symm_apply_apply]
    ext
    simp only [Over.homMk_left]
    rw [congrArg Over.Hom.left h1, Adjunction.homEquiv_counit]
    simp only [h, Over.homMk_left, Over.comp_left]
    have hm' : m'.left ≫ pullback.snd X.hom (e f u) = pullback.snd k.left (g f u) := by
      simpa using m'.w
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc m'.left, hm',
      ← Category.assoc, pbPasteIso_inv_snd_eq]
    rfl
  have htrans : ∀ (k' : Z ⟶ (pushforward f).obj (Over.mk u)) (_ : k' = k)
      (h' : (Over.pullback f).obj Z ⟶ (Over.map u).obj X) (_ : h' = h)
      (he : ((pbPasteIso f u k'.left k'.w).hom ≫ h'.left) ≫ X.hom =
        pullback.snd k'.left (g f u) ≫ e f u),
      (((adj (g f u)).homEquiv (Over.mk k'.left) ((Over.pullback (e f u)).obj X))
        (pentagonMkM' f u k' h' he)).left = ψ.left := by
    rintro _ rfl _ rfl he
    have hlift : pentagonMkM' f u k h he = m' := by
      ext
      simp only [pentagonMkM', Over.homMk_left]
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        exact Iso.hom_inv_id_assoc (pbPasteIso f u k.left k.w) _
      · rw [pullback.lift_snd]
        simpa using m'.w.symm
    rw [hlift]
    exact congrArg Over.Hom.left
      (((adj (g f u)).homEquiv (Over.mk k.left) ((Over.pullback (e f u)).obj X)).right_inv m)
  exact htrans _ hk_eq _ h1 _

private lemma pentagonTo_naturality_left {X : Over M} {Z' Z : Over A}
    (q : Z' ⟶ Z) (φ : Z ⟶ (map u ⋙ pushforward f).obj X) :
    pentagonTo f u (q ≫ φ) = q ≫ pentagonTo f u φ := by
  ext
  dsimp only [pentagonTo, Over.comp_left, Over.homMk_left]
  set h := ((adj f).homEquiv Z ((Over.map u).obj X)).symm φ
  set h' := ((adj f).homEquiv Z' ((Over.map u).obj X)).symm (q ≫ φ)
  have hh' : h' = (Over.pullback f).map q ≫ h :=
    (adj f).homEquiv_naturality_left_symm q φ
  set hM : (Over.pullback f).obj Z ⟶ Over.mk u := Over.homMk (h.left ≫ X.hom) (by simpa using h.w)
  set hM' : (Over.pullback f).obj Z' ⟶ Over.mk u :=
    Over.homMk (h'.left ≫ X.hom) (by simpa using h'.w)
  set k := (adj f).homEquiv Z (Over.mk u) hM
  set k' := (adj f).homEquiv Z' (Over.mk u) hM'
  have hk' : k' = q ≫ k := by
    dsimp only [k', k]
    rw [← (adj f).homEquiv_naturality_left q hM]
    congr 1
    ext
    simp [hM', hM, hh']
  have he : ((pbPasteIso f u k.left k.w).hom ≫ h.left) ≫ X.hom =
      pullback.snd k.left (g f u) ≫ e f u := by
    have hk : ((Over.pullback f).map k).left ≫ e f u = h.left ≫ X.hom :=
      pullback_map_comp_e f u hM
    rw [Category.assoc, ← hk, ← Category.assoc, pbPasteIso_hom_comp_pullback_map]
  have htrans : ∀ (k₁ : Z' ⟶ (pushforward f).obj (Over.mk u)) (_ : k₁ = q ≫ k)
      (h₁ : (Over.pullback f).obj Z' ⟶ (Over.map u).obj X) (_ : h₁ = (Over.pullback f).map q ≫ h)
      (he₁ : ((pbPasteIso f u k₁.left k₁.w).hom ≫ h₁.left) ≫ X.hom =
        pullback.snd k₁.left (g f u) ≫ e f u),
      (((adj (g f u)).homEquiv (Over.mk k₁.left) ((Over.pullback (e f u)).obj X))
        (pentagonMkM' f u k₁ h₁ he₁)).left =
      q.left ≫ (((adj (g f u)).homEquiv (Over.mk k.left) ((Over.pullback (e f u)).obj X))
        (pentagonMkM' f u k h he)).left := by
    rintro _ rfl _ rfl he₁
    let qD : Over.mk (q ≫ k).left ⟶ Over.mk k.left := Over.homMk q.left rfl
    have hnat := congrArg Over.Hom.left
      ((adj (g f u)).homEquiv_naturality_left qD (pentagonMkM' f u k h he))
    simp only [Over.comp_left, qD, Over.homMk_left] at hnat
    rw [← hnat]
    congr 2
    ext
    dsimp only [pentagonMkM', Over.homMk_left, Over.comp_left]
    apply pullback.hom_ext
    · simp only [Over.homMk_left, pullback.lift_fst, Category.assoc]
      rw [← Category.assoc ((pbPasteIso ..).hom), ← Category.assoc _ (pbPasteIso ..).hom]
      congr 1
      apply pullback.hom_ext <;> simp [pbPasteIso]
    · simp
  exact htrans k' hk' h' hh' _

private lemma pentagonTo_naturality_right {X X' : Over M} {Z : Over A}
    (r : X ⟶ X') (φ : Z ⟶ (map u ⋙ pushforward f).obj X) :
    pentagonTo f u (φ ≫ (map u ⋙ pushforward f).map r) =
      pentagonTo f u φ ≫ (pullback (e f u) ⋙ pushforward (g f u) ⋙ map (v f u)).map r := by
  ext
  dsimp only [pentagonTo, Functor.comp_map, Over.comp_left, Over.homMk_left]
  set h := ((adj f).homEquiv Z ((Over.map u).obj X)).symm φ
  set h' := ((adj f).homEquiv Z ((Over.map u).obj X')).symm (φ ≫ (pushforward f).map ((Over.map u).map r))
  have hh' : h' = h ≫ (Over.map u).map r :=
    (adj f).homEquiv_naturality_right_symm φ ((Over.map u).map r)
  set hM : (Over.pullback f).obj Z ⟶ Over.mk u := Over.homMk (h.left ≫ X.hom) (by simpa using h.w)
  set hM' : (Over.pullback f).obj Z ⟶ Over.mk u :=
    Over.homMk (h'.left ≫ X'.hom) (by simpa using h'.w)
  have hhM : hM' = hM := by
    ext
    simp [hM', hM, hh', r.w]
  set k := (adj f).homEquiv Z (Over.mk u) hM
  set k' := (adj f).homEquiv Z (Over.mk u) hM'
  have hk' : k' = k := congrArg ((adj f).homEquiv Z (Over.mk u)) hhM
  have he : ((pbPasteIso f u k.left k.w).hom ≫ h.left) ≫ X.hom =
      pullback.snd k.left (g f u) ≫ e f u := by
    have hk : ((Over.pullback f).map k).left ≫ e f u = h.left ≫ X.hom :=
      pullback_map_comp_e f u hM
    rw [Category.assoc, ← hk, ← Category.assoc, pbPasteIso_hom_comp_pullback_map]
  have htrans : ∀ (k₁ : Z ⟶ (pushforward f).obj (Over.mk u)) (_ : k₁ = k)
      (h₁ : (Over.pullback f).obj Z ⟶ (Over.map u).obj X') (_ : h₁ = h ≫ (Over.map u).map r)
      (he₁ : ((pbPasteIso f u k₁.left k₁.w).hom ≫ h₁.left) ≫ X'.hom =
        pullback.snd k₁.left (g f u) ≫ e f u),
      (((adj (g f u)).homEquiv (Over.mk k₁.left) ((Over.pullback (e f u)).obj X'))
        (pentagonMkM' f u k₁ h₁ he₁)).left =
      (((adj (g f u)).homEquiv (Over.mk k.left) ((Over.pullback (e f u)).obj X))
        (pentagonMkM' f u k h he)).left ≫
        ((pushforward (g f u)).map ((Over.pullback (e f u)).map r)).left := by
    rintro _ rfl _ rfl he₁
    have hnat := congrArg Over.Hom.left
      ((adj (g f u)).homEquiv_naturality_right (pentagonMkM' f u k h he)
        ((Over.pullback (e f u)).map r))
    dsimp only [Over.comp_left] at hnat
    rw [← hnat]
    congr 2
    ext
    dsimp only [pentagonMkM', Over.homMk_left, Over.comp_left]
    apply pullback.hom_ext <;> simp
  exact htrans k' hk' h' hh' _

end Pentagon

/-- The pentagon distributivity natural isomorphism
`Over.map u ⋙ pushforward f ≅ pullback e ⋙ pushforward g ⋙ Over.map v`. -/
def pentagonIso : map u ⋙ pushforward f ≅
    pullback (e f u) ⋙ pushforward (g f u) ⋙ map (v f u) :=
  NatIso.ofComponents
    (fun X =>
      { hom := pentagonTo f u (𝟙 _)
        inv := pentagonFrom f u (𝟙 _)
        hom_inv_id := by
          have inj : ∀ (a b : (map u ⋙ pushforward f).obj X ⟶ (map u ⋙ pushforward f).obj X),
              pentagonTo f u a = pentagonTo f u b → a = b := fun a b hab => by
            simpa [pentagonFrom_pentagonTo] using congrArg (pentagonFrom f u) hab
          apply inj
          rw [pentagonTo_naturality_left, pentagonTo_pentagonFrom, Category.comp_id]
        inv_hom_id := by
          rw [← pentagonTo_naturality_left, Category.comp_id, pentagonTo_pentagonFrom] })
    (fun r => by
      dsimp only
      rw [← pentagonTo_naturality_right, Category.id_comp, ← pentagonTo_naturality_left,
        Category.comp_id])

end CategoryTheory

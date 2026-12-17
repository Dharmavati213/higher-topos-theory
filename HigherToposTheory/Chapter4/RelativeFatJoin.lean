/-
Copyright (c) 2026 The higher-topos-theory contributors.
Copyright (c) 2026 The lean-formalizations contributors.
SPDX-License-Identifier: Apache-2.0

The endpoint pushouts and their mapping property adapt the absolute
construction in HigherToposTheory/Chapter4/FatJoin.lean.
-/
module

public import HigherToposTheory.Chapter4.FatJoin
import Mathlib.CategoryTheory.Adhesive.Basic
import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
# The relative fat join

For simplicial sets over a base, the cylinder in the relative fat join is built
on their pullback over the base. Its endpoints glue to the two projections.
See [HTT Definition 4.2.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=260).
-/

public section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace RelativeFatJoin

variable {S : SSet.{u}} (X Y : Over S)

/-- The pairs in the two inputs that lie over the same simplex of the base. -/
abbrev pairs : SSet.{u} := pullback X.hom Y.hom

/-- The left projection of the pairs over the base. -/
abbrev first : pairs X Y ⟶ X.left := pullback.fst X.hom Y.hom

/-- The right projection of the pairs over the base. -/
abbrev second : pairs X Y ⟶ Y.left := pullback.snd X.hom Y.hom

/-- The cylinder in the relative fat join. -/
abbrev cylinder : SSet.{u} := pairs X Y ⊗ Δ[1]

/-- The first gluing of the cylinder, using its zero endpoint. -/
abbrev lower : SSet.{u} :=
  pushout (SSet.ι₀ : pairs X Y ⟶ cylinder X Y) (first X Y)

/-- The other endpoint, now viewed in the first gluing. -/
@[expose]
def upperEnd : pairs X Y ⟶ lower X Y := SSet.ι₁ ≫ pushout.inl _ _

/-- The simplicial set underlying the relative fat join. -/
abbrev carrier : SSet.{u} := pushout (upperEnd X Y) (second X Y)

/-- The inclusion of the left input. -/
def inl : X.left ⟶ carrier X Y := pushout.inr _ _ ≫ pushout.inl _ _

/-- The inclusion of the cylinder. -/
def middle : cylinder X Y ⟶ carrier X Y := pushout.inl _ _ ≫ pushout.inl _ _

/-- The inclusion of the right input. -/
def inr : Y.left ⟶ carrier X Y := pushout.inr _ _

@[reassoc]
theorem ι₀_middle : SSet.ι₀ ≫ middle X Y = first X Y ≫ inl X Y := by
  simp only [middle, inl]
  rw [← Category.assoc, pushout.condition, Category.assoc]

@[reassoc]
theorem ι₁_middle : SSet.ι₁ ≫ middle X Y = second X Y ≫ inr X Y :=
  (Category.assoc _ _ _).symm.trans pushout.condition

variable {X Y} {Z : SSet.{u}}

/-- Descend from the two inputs and the cylinder with compatible endpoint maps. -/
def desc (a : X.left ⟶ Z) (c : cylinder X Y ⟶ Z) (b : Y.left ⟶ Z)
    (h₀ : SSet.ι₀ ≫ c = first X Y ≫ a) (h₁ : SSet.ι₁ ≫ c = second X Y ≫ b) :
    carrier X Y ⟶ Z :=
  pushout.desc (pushout.desc c a h₀) b (by
    rw [upperEnd, Category.assoc, pushout.inl_desc, h₁])

@[reassoc (attr := simp)]
theorem inl_desc (a : X.left ⟶ Z) (c : cylinder X Y ⟶ Z) (b : Y.left ⟶ Z) (h₀) (h₁) :
    inl X Y ≫ desc a c b h₀ h₁ = a := by simp [inl, desc]

@[reassoc (attr := simp)]
theorem middle_desc (a : X.left ⟶ Z) (c : cylinder X Y ⟶ Z) (b : Y.left ⟶ Z) (h₀) (h₁) :
    middle X Y ≫ desc a c b h₀ h₁ = c := by simp [middle, desc]

@[reassoc (attr := simp)]
theorem inr_desc (a : X.left ⟶ Z) (c : cylinder X Y ⟶ Z) (b : Y.left ⟶ Z) (h₀) (h₁) :
    inr X Y ≫ desc a c b h₀ h₁ = b := by simp [inr, desc]

theorem hom_ext {a b : carrier X Y ⟶ Z}
    (hl : inl X Y ≫ a = inl X Y ≫ b) (hc : middle X Y ≫ a = middle X Y ≫ b)
    (hr : inr X Y ≫ a = inr X Y ≫ b) : a = b := by
  apply pushout.hom_ext
  · apply pushout.hom_ext
    · simpa only [middle, Category.assoc] using hc
    · simpa only [inl, Category.assoc] using hl
  · exact hr

variable (X Y)

/-- The cylinder projects through the common base map of the pullback. -/
abbrev cylinderProjection : cylinder X Y ⟶ S := fst _ _ ≫ first X Y ≫ X.hom

/-- The map of the relative fat join to the base. -/
def projection : carrier X Y ⟶ S :=
  desc X.hom (cylinderProjection X Y) Y.hom
    (by simp [cylinderProjection])
    (by simpa [cylinderProjection] using pullback.condition (f := X.hom) (g := Y.hom))

@[reassoc (attr := simp)]
theorem inl_projection : inl X Y ≫ projection X Y = X.hom := by simp [projection]

@[reassoc (attr := simp)]
theorem middle_projection : middle X Y ≫ projection X Y = cylinderProjection X Y := by
  simp [projection]

@[reassoc (attr := simp)]
theorem inr_projection : inr X Y ≫ projection X Y = Y.hom := by simp [projection]

/-- The relative fat join as an object over the base. -/
abbrev obj : Over S := Over.mk (projection X Y)

/-- The cylinder as an object over the base. -/
abbrev cylinderOver : Over S := Over.mk (cylinderProjection X Y)

/-- The left inclusion over the base. -/
@[expose]
def inlOver : X ⟶ obj X Y := Over.homMk (inl X Y) (inl_projection X Y)

/-- The cylinder inclusion over the base. -/
@[expose]
def middleOver : cylinderOver X Y ⟶ obj X Y := Over.homMk (middle X Y) (middle_projection X Y)

@[simp]
theorem middleOver_left : (middleOver X Y).left = middle X Y := rfl

/-- The right inclusion over the base. -/
@[expose]
def inrOver : Y ⟶ obj X Y := Over.homMk (inr X Y) (inr_projection X Y)

@[simp]
theorem inlOver_left : (inlOver X Y).left = inl X Y := rfl

@[simp]
theorem inrOver_left : (inrOver X Y).left = inr X Y := rfl

/-- Assemble compatible maps of the three pieces over the base. -/
def descOver {W : Over S} (a : X ⟶ W) (c : cylinderOver X Y ⟶ W) (b : Y ⟶ W)
    (h₀ : SSet.ι₀ ≫ c.left = first X Y ≫ a.left)
    (h₁ : SSet.ι₁ ≫ c.left = second X Y ≫ b.left) : obj X Y ⟶ W :=
  Over.homMk (desc a.left c.left b.left h₀ h₁) (by
    apply hom_ext
    · exact (inl_desc_assoc a.left c.left b.left h₀ h₁ W.hom).trans
        ((Over.w a).trans (inl_projection X Y).symm)
    · exact (middle_desc_assoc a.left c.left b.left h₀ h₁ W.hom).trans
        ((Over.w c).trans (middle_projection X Y).symm)
    · exact (inr_desc_assoc a.left c.left b.left h₀ h₁ W.hom).trans
        ((Over.w b).trans (inr_projection X Y).symm))

@[reassoc (attr := simp)]
theorem inlOver_descOver {W : Over S} (a : X ⟶ W) (c : cylinderOver X Y ⟶ W) (b : Y ⟶ W)
    (h₀) (h₁) : inlOver X Y ≫ descOver X Y a c b h₀ h₁ = a :=
  Over.OverMorphism.ext (inl_desc a.left c.left b.left h₀ h₁)

@[reassoc (attr := simp)]
theorem middleOver_descOver {W : Over S} (a : X ⟶ W) (c : cylinderOver X Y ⟶ W) (b : Y ⟶ W)
    (h₀) (h₁) : middleOver X Y ≫ descOver X Y a c b h₀ h₁ = c :=
  Over.OverMorphism.ext (middle_desc a.left c.left b.left h₀ h₁)

@[reassoc (attr := simp)]
theorem inrOver_descOver {W : Over S} (a : X ⟶ W) (c : cylinderOver X Y ⟶ W) (b : Y ⟶ W)
    (h₀) (h₁) : inrOver X Y ≫ descOver X Y a c b h₀ h₁ = b :=
  Over.OverMorphism.ext (inr_desc a.left c.left b.left h₀ h₁)

theorem hom_ext_over {W : Over S} {a b : obj X Y ⟶ W}
    (hl : inlOver X Y ≫ a = inlOver X Y ≫ b)
    (hc : middleOver X Y ≫ a = middleOver X Y ≫ b)
    (hr : inrOver X Y ≫ a = inrOver X Y ≫ b) : a = b :=
  Over.OverMorphism.ext
    (hom_ext (congrArg (·.left) hl) (congrArg (·.left) hc) (congrArg (·.left) hr))

section RightMap

variable {Y' : Over S}

/-- A map of the right inputs induces a map on their pairs with the fixed left input. -/
def pairsMapRight (f : Y ⟶ Y') : pairs X Y ⟶ pairs X Y' :=
  pullback.lift (first X Y) (second X Y ≫ f.left) (by
    rw [Category.assoc, Over.w f]
    exact pullback.condition)

@[reassoc (attr := simp)]
theorem pairsMapRight_first (f : Y ⟶ Y') : pairsMapRight X Y f ≫ first X Y' = first X Y :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem pairsMapRight_second (f : Y ⟶ Y') :
    pairsMapRight X Y f ≫ second X Y' = second X Y ≫ f.left :=
  pullback.lift_snd _ _ _

/-- The map on relative join cylinders induced by a map of the right inputs. -/
@[expose]
def cylinderMapRight (f : Y ⟶ Y') : cylinderOver X Y ⟶ cylinderOver X Y' :=
  Over.homMk (pairsMapRight X Y f ▷ Δ[1]) (by
    change (pairsMapRight X Y f ▷ Δ[1]) ≫ fst _ _ ≫ first X Y' ≫ X.hom =
      fst _ _ ≫ first X Y ≫ X.hom
    simp)

@[simp]
theorem cylinderMapRight_left (f : Y ⟶ Y') :
    (cylinderMapRight X Y f).left = pairsMapRight X Y f ▷ Δ[1] := rfl

/-- The map of relative fat joins with the left input fixed. -/
def mapRight (f : Y ⟶ Y') : obj X Y ⟶ obj X Y' :=
  descOver X Y (inlOver X Y') (cylinderMapRight X Y f ≫ middleOver X Y') (f ≫ inrOver X Y')
    (by simp [SSet.ι₀_comp_assoc, ι₀_middle]) (by simp [SSet.ι₁_comp_assoc, ι₁_middle])

@[reassoc (attr := simp)]
theorem inlOver_mapRight (f : Y ⟶ Y') : inlOver X Y ≫ mapRight X Y f = inlOver X Y' := by
  unfold mapRight
  exact inlOver_descOver X Y _ _ _ _ _

@[reassoc (attr := simp)]
theorem middleOver_mapRight (f : Y ⟶ Y') :
    middleOver X Y ≫ mapRight X Y f = cylinderMapRight X Y f ≫ middleOver X Y' := by
  unfold mapRight
  exact middleOver_descOver X Y _ _ _ _ _

@[reassoc (attr := simp)]
theorem inrOver_mapRight (f : Y ⟶ Y') : inrOver X Y ≫ mapRight X Y f = f ≫ inrOver X Y' := by
  unfold mapRight
  exact inrOver_descOver X Y _ _ _ _ _

end RightMap

/-- The comparison of the relative pairs with the ordinary product. -/
@[expose]
def pairsToProduct : pairs X Y ⟶ X.left ⊗ Y.left := lift (first X Y) (second X Y)

private theorem mono_pairsToProduct : Mono (pairsToProduct X Y) := by
  constructor
  intro W f g h
  apply pullback.hom_ext
  · simpa [pairsToProduct] using congrArg (· ≫ fst X.left Y.left) h
  · simpa [pairsToProduct] using congrArg (· ≫ snd X.left Y.left) h

private def lowerToAbsolute : lower X Y ⟶ fatJoinLower X.left Y.left :=
  pushout.map _ _ _ _ (pairsToProduct X Y ▷ Δ[1]) (𝟙 X.left) (pairsToProduct X Y)
    (SSet.ι₀_comp _) (by simp [pairsToProduct])

instance mono_upperEnd : Mono (upperEnd X Y) := by
  have h : upperEnd X Y ≫ lowerToAbsolute X Y =
      pairsToProduct X Y ≫ fatJoinUpperEnd X.left Y.left := by
    simp [upperEnd, lowerToAbsolute, fatJoinUpperEnd]
  let : Mono (pairsToProduct X Y) := mono_pairsToProduct X Y
  exact mono_of_mono_fac h

section BaseChange

variable {T : SSet.{u}} (g : T ⟶ S)

/-- The pairs as an object over their common base. -/
abbrev pairsOver : Over S := Over.mk (first X Y ≫ X.hom)

private def pairsComparison : pairs ((Over.pullback g).obj X) ((Over.pullback g).obj Y) ⟶ pairs X Y :=
  pullback.lift (first _ _ ≫ pullback.fst X.hom g) (second _ _ ≫ pullback.fst Y.hom g) (by
    simp only [Category.assoc, pullback.condition]
    exact pullback.condition_assoc _)

/-- Pulling back the two inputs and then forming their pairs gives the pullback
of the original pairs. -/
def pairsBaseChangeIso :
    pairs ((Over.pullback g).obj X) ((Over.pullback g).obj Y) ≅
      ((Over.pullback g).obj (pairsOver X Y)).left where
  hom := pullback.lift (pairsComparison X Y g) (first _ _ ≫ ((Over.pullback g).obj X).hom) (by
    change (pairsComparison X Y g ≫ first X Y) ≫ X.hom = _
    rw [pairsComparison, pullback.lift_fst, Category.assoc, Category.assoc,
      pullback.condition (f := X.hom) (g := g)]
    rfl)
  inv := pullback.lift
    (pullback.lift (pullback.fst _ _ ≫ first X Y) (pullback.snd _ _)
      (by rw [Category.assoc]
          exact pullback.condition (f := (pairsOver X Y).hom) (g := g)))
    (pullback.lift (pullback.fst _ _ ≫ second X Y) (pullback.snd _ _)
      (by rw [Category.assoc, ← pullback.condition (f := X.hom) (g := Y.hom)]
          exact pullback.condition (f := (pairsOver X Y).hom) (g := g)))
    (by simp [pairsOver])
  hom_inv_id := by
    apply pullback.hom_ext
    · apply pullback.hom_ext <;> simp [pairsComparison, first, second]
    · apply pullback.hom_ext
      · simp [pairsComparison, first, second]
      · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
        exact pullback.condition (f := ((Over.pullback g).obj X).hom)
          (g := ((Over.pullback g).obj Y).hom)
  inv_hom_id := by
    apply pullback.hom_ext
    · apply pullback.hom_ext <;> simp [pairsComparison, first, second]
    · simp [pairsComparison, first, second]

private def pullbackTensorIso {P : SSet.{u}} (p : P ⟶ S) (I : SSet.{u}) :
    pullback p g ⊗ I ≅ pullback (fst P I ≫ p) g where
  hom := pullback.lift
    (pullback.fst p g ▷ I) (fst _ _ ≫ pullback.snd p g)
    (by rw [← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
      Category.assoc, Category.assoc, pullback.condition (f := p) (g := g)])
  inv := lift (pullback.lift (pullback.fst _ _ ≫ fst P I) (pullback.snd _ _)
    (by simpa [Category.assoc] using pullback.condition (f := fst P I ≫ p) (g := g)))
      (pullback.fst _ _ ≫ snd P I)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · apply pullback.hom_ext <;> simp
    · simp
  inv_hom_id := by
    apply pullback.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp
    · simp

/-- Pullback commutes with the cylinder on the relative pairs. -/
def cylinderBaseChangeIso :
    cylinder ((Over.pullback g).obj X) ((Over.pullback g).obj Y) ≅
      ((Over.pullback g).obj (cylinderOver X Y)).left :=
  whiskerRightIso (pairsBaseChangeIso X Y g) Δ[1] ≪≫
    pullbackTensorIso g (first X Y ≫ X.hom) Δ[1]

private theorem baseChangeMap_pullback {A B : Over S} (f : A ⟶ B) :
    IsPullback ((Over.pullback g).map f).left (pullback.fst A.hom g) (pullback.fst B.hom g) f.left := by
  apply IsPullback.of_right (h₁₂ := pullback.snd B.hom g) (v₁₃ := g) (h₂₂ := B.hom)
  · simpa only [Over.pullback_map_left, pullback.lift_snd, Over.w] using
      (IsPullback.of_hasPullback A.hom g).flip
  · simp only [Over.pullback_map_left, pullback.lift_fst]
  · exact (IsPullback.of_hasPullback B.hom g).flip

private theorem baseChangePushout {A B C D : Over S} {f : A ⟶ B} {k : A ⟶ C}
    {l : B ⟶ D} {r : C ⟶ D} [Mono f.left] (h : IsPushout f.left k.left l.left r.left) :
    IsPushout ((Over.pullback g).map f).left ((Over.pullback g).map k).left
      ((Over.pullback g).map l).left ((Over.pullback g).map r).left := by
  have hf := baseChangeMap_pullback g f
  have hk := baseChangeMap_pullback g k
  have hl := baseChangeMap_pullback g l
  have hr := baseChangeMap_pullback g r
  have eq : f ≫ l = k ≫ r := Over.OverMorphism.ext h.w
  have top : CommSq ((Over.pullback g).map f).left ((Over.pullback g).map k).left
      ((Over.pullback g).map l).left ((Over.pullback g).map r).left :=
    ⟨by rw [← Over.comp_left, ← Over.comp_left, ← Functor.map_comp, ← Functor.map_comp, eq]⟩
  exact (Adhesive.van_kampen h _ _ _ _ _ _ _ _ hf hk hl.toCommSq hr.toCommSq top).2 ⟨hl, hr⟩

private def firstOver : pairsOver X Y ⟶ X := Over.homMk (first X Y) rfl

private def secondOver : pairsOver X Y ⟶ Y :=
  Over.homMk (second X Y) pullback.condition.symm

private def zeroOver : pairsOver X Y ⟶ cylinderOver X Y :=
  Over.homMk SSet.ι₀ (by simp [cylinderOver, cylinderProjection])

private def oneOver : pairsOver X Y ⟶ cylinderOver X Y :=
  Over.homMk SSet.ι₁ (by simp [cylinderOver, cylinderProjection])

private def lowerOver : Over S :=
  Over.mk (show lower X Y ⟶ S from
    pushout.desc (cylinderProjection X Y) X.hom (by simp [cylinderProjection]))

private def lowerCylOver : cylinderOver X Y ⟶ lowerOver X Y :=
  Over.homMk (pushout.inl _ _) (by simp [lowerOver, cylinderOver])

private def lowerInlOver : X ⟶ lowerOver X Y :=
  Over.homMk (pushout.inr _ _) (by simp [lowerOver])

private def upperEndOver : pairsOver X Y ⟶ lowerOver X Y := oneOver X Y ≫ lowerCylOver X Y

private def lowerIntoJoinOver : lowerOver X Y ⟶ obj X Y :=
  Over.homMk (pushout.inl _ _) (by simp [lowerOver, obj, projection, desc])

private theorem pairsBaseChangeIso_hom_first :
    (pairsBaseChangeIso X Y g).hom ≫ ((Over.pullback g).map (firstOver X Y)).left =
      first ((Over.pullback g).obj X) ((Over.pullback g).obj Y) := by
  apply pullback.hom_ext <;> simp [pairsBaseChangeIso, pairsComparison, firstOver]

private theorem pairsBaseChangeIso_hom_second :
    (pairsBaseChangeIso X Y g).hom ≫ ((Over.pullback g).map (secondOver X Y)).left =
      second ((Over.pullback g).obj X) ((Over.pullback g).obj Y) := by
  apply pullback.hom_ext
  · simp [pairsBaseChangeIso, pairsComparison, secondOver]
  · simp only [Over.pullback_map_left, Category.assoc, pullback.lift_snd, pairsBaseChangeIso]
    exact pullback.condition (f := ((Over.pullback g).obj X).hom)
      (g := ((Over.pullback g).obj Y).hom)

@[reassoc]
theorem cylinderBaseChangeIso_fst :
    (cylinderBaseChangeIso X Y g).hom ≫ pullback.fst (cylinderOver X Y).hom g =
      ((pairsBaseChangeIso X Y g).hom ≫ pullback.fst (pairsOver X Y).hom g) ▷ Δ[1] := by
  change ((pairsBaseChangeIso X Y g).hom ▷ Δ[1]) ≫
    (pullbackTensorIso g (pairsOver X Y).hom Δ[1]).hom ≫ _ = _
  simp [pullbackTensorIso, comp_whiskerRight]

@[reassoc]
theorem cylinderBaseChangeIso_snd :
    (cylinderBaseChangeIso X Y g).hom ≫ pullback.snd (cylinderOver X Y).hom g =
      fst _ _ ≫ (pairsBaseChangeIso X Y g).hom ≫ pullback.snd (pairsOver X Y).hom g := by
  change ((pairsBaseChangeIso X Y g).hom ▷ Δ[1]) ≫
    (pullbackTensorIso g (pairsOver X Y).hom Δ[1]).hom ≫ _ = _
  simp [pullbackTensorIso]

@[reassoc (attr := simp)]
theorem pairsBaseChangeIso_fst_first :
    (pairsBaseChangeIso X Y g).hom ≫ pullback.fst (pairsOver X Y).hom g ≫ first X Y =
      first ((Over.pullback g).obj X) ((Over.pullback g).obj Y) ≫ pullback.fst X.hom g := by
  simp [pairsBaseChangeIso, pairsComparison, first]

@[reassoc (attr := simp)]
theorem pairsBaseChangeIso_fst_second :
    (pairsBaseChangeIso X Y g).hom ≫ pullback.fst (pairsOver X Y).hom g ≫ second X Y =
      second ((Over.pullback g).obj X) ((Over.pullback g).obj Y) ≫ pullback.fst Y.hom g := by
  simp [pairsBaseChangeIso, pairsComparison, second]

@[reassoc (attr := simp)]
theorem pairsBaseChangeIso_snd :
    (pairsBaseChangeIso X Y g).hom ≫ pullback.snd (pairsOver X Y).hom g =
      first ((Over.pullback g).obj X) ((Over.pullback g).obj Y) ≫ ((Over.pullback g).obj X).hom := by
  simp [pairsBaseChangeIso]

/-- The relative cylinder comparison as an isomorphism over the new base. -/
@[expose]
def cylinderOverBaseChangeIso :
    cylinderOver ((Over.pullback g).obj X) ((Over.pullback g).obj Y) ≅
      (Over.pullback g).obj (cylinderOver X Y) :=
  Over.isoMk (cylinderBaseChangeIso X Y g) (by
    change (cylinderBaseChangeIso X Y g).hom ≫ pullback.snd (cylinderOver X Y).hom g = _
    rw [cylinderBaseChangeIso_snd]
    simp [pairsBaseChangeIso, cylinderProjection])

@[simp]
theorem cylinderOverBaseChangeIso_hom_left :
    (cylinderOverBaseChangeIso X Y g).hom.left = (cylinderBaseChangeIso X Y g).hom := rfl

private theorem zero_cylinderBaseChangeIso :
    SSet.ι₀ ≫ (cylinderBaseChangeIso X Y g).hom =
      (pairsBaseChangeIso X Y g).hom ≫ ((Over.pullback g).map (zeroOver X Y)).left := by
  apply pullback.hom_ext
  · rw [Category.assoc, cylinderBaseChangeIso_fst, SSet.ι₀_comp]
    simp [Over.pullback_map_left, zeroOver]
  · rw [Category.assoc, cylinderBaseChangeIso_snd]
    simp [Over.pullback_map_left]

private theorem one_cylinderBaseChangeIso :
    SSet.ι₁ ≫ (cylinderBaseChangeIso X Y g).hom =
      (pairsBaseChangeIso X Y g).hom ≫ ((Over.pullback g).map (oneOver X Y)).left := by
  apply pullback.hom_ext
  · rw [Category.assoc, cylinderBaseChangeIso_fst, SSet.ι₁_comp]
    simp [Over.pullback_map_left, oneOver]
  · rw [Category.assoc, cylinderBaseChangeIso_snd]
    simp [Over.pullback_map_left]

private theorem lowerBaseChangePushout :
    IsPushout (SSet.ι₀ : pairs ((Over.pullback g).obj X) ((Over.pullback g).obj Y) ⟶ _)
      (first ((Over.pullback g).obj X) ((Over.pullback g).obj Y))
      ((cylinderBaseChangeIso X Y g).hom ≫ ((Over.pullback g).map (lowerCylOver X Y)).left)
      ((Over.pullback g).map (lowerInlOver X Y)).left := by
  let : Mono (zeroOver X Y).left := by
    change Mono (SSet.ι₀ : pairs X Y ⟶ cylinder X Y)
    let : Mono (𝟙 (pairs X Y)) := inferInstance
    exact mono_of_mono_fac (SSet.ι₀_fst (pairs X Y))
  have h := baseChangePushout (g := g) (f := zeroOver X Y) (k := firstOver X Y)
    (l := lowerCylOver X Y) (r := lowerInlOver X Y)
    (IsPushout.of_hasPushout (zeroOver X Y).left (firstOver X Y).left)
  exact h.of_iso' (pairsBaseChangeIso X Y g) (cylinderBaseChangeIso X Y g) (.refl _) (.refl _)
    (zero_cylinderBaseChangeIso X Y g).symm
    (by simpa only [Iso.refl_hom, Category.comp_id] using pairsBaseChangeIso_hom_first X Y g)
    (by simp) (by simp)

private def lowerBaseChangeIso : lower ((Over.pullback g).obj X) ((Over.pullback g).obj Y) ≅
    ((Over.pullback g).obj (lowerOver X Y)).left :=
  (IsPushout.of_hasPushout _ _).isoIsPushout _ _ (lowerBaseChangePushout X Y g)

@[reassoc]
private theorem inl_lowerBaseChangeIso :
    pushout.inl _ _ ≫ (lowerBaseChangeIso X Y g).hom =
      (cylinderBaseChangeIso X Y g).hom ≫ ((Over.pullback g).map (lowerCylOver X Y)).left :=
  IsPushout.inl_isoIsPushout_hom _ _ _ _

@[reassoc]
private theorem inr_lowerBaseChangeIso :
    pushout.inr _ _ ≫ (lowerBaseChangeIso X Y g).hom =
      ((Over.pullback g).map (lowerInlOver X Y)).left :=
  IsPushout.inr_isoIsPushout_hom _ _ _ _

private theorem upperEnd_lowerBaseChangeIso :
    upperEnd ((Over.pullback g).obj X) ((Over.pullback g).obj Y) ≫
        (lowerBaseChangeIso X Y g).hom =
      (pairsBaseChangeIso X Y g).hom ≫ ((Over.pullback g).map (upperEndOver X Y)).left := by
  rw [upperEnd, Category.assoc, inl_lowerBaseChangeIso, ← Category.assoc,
    one_cylinderBaseChangeIso, Category.assoc, upperEndOver, Functor.map_comp, Over.comp_left]

private theorem carrierBaseChangePushout :
    IsPushout (upperEnd ((Over.pullback g).obj X) ((Over.pullback g).obj Y))
      (second ((Over.pullback g).obj X) ((Over.pullback g).obj Y))
      ((lowerBaseChangeIso X Y g).hom ≫ ((Over.pullback g).map (lowerIntoJoinOver X Y)).left)
      ((Over.pullback g).map (inrOver X Y)).left := by
  let : Mono (upperEndOver X Y).left := mono_upperEnd X Y
  have h := baseChangePushout (g := g) (f := upperEndOver X Y) (k := secondOver X Y)
    (l := lowerIntoJoinOver X Y) (r := inrOver X Y)
    (IsPushout.of_hasPushout (upperEndOver X Y).left (secondOver X Y).left)
  exact h.of_iso' (pairsBaseChangeIso X Y g) (lowerBaseChangeIso X Y g) (.refl _) (.refl _)
    (upperEnd_lowerBaseChangeIso X Y g).symm
    (by simpa only [Iso.refl_hom, Category.comp_id] using pairsBaseChangeIso_hom_second X Y g)
    (by simp) (by simp)

private def carrierBaseChangeIso :
    carrier ((Over.pullback g).obj X) ((Over.pullback g).obj Y) ≅
      ((Over.pullback g).obj (obj X Y)).left :=
  (IsPushout.of_hasPushout _ _).isoIsPushout _ _ (carrierBaseChangePushout X Y g)

@[reassoc]
private theorem lower_carrierBaseChangeIso :
    pushout.inl _ _ ≫ (carrierBaseChangeIso X Y g).hom =
      (lowerBaseChangeIso X Y g).hom ≫ ((Over.pullback g).map (lowerIntoJoinOver X Y)).left :=
  IsPushout.inl_isoIsPushout_hom _ _ _ _

@[reassoc]
private theorem inl_carrierBaseChangeIso :
    inl ((Over.pullback g).obj X) ((Over.pullback g).obj Y) ≫ (carrierBaseChangeIso X Y g).hom =
      ((Over.pullback g).map (inlOver X Y)).left := by
  rw [inl, Category.assoc, lower_carrierBaseChangeIso, inr_lowerBaseChangeIso_assoc,
    ← Over.comp_left, ← Functor.map_comp]
  rfl

@[reassoc]
private theorem middle_carrierBaseChangeIso :
    middle ((Over.pullback g).obj X) ((Over.pullback g).obj Y) ≫ (carrierBaseChangeIso X Y g).hom =
      (cylinderBaseChangeIso X Y g).hom ≫ ((Over.pullback g).map (middleOver X Y)).left := by
  rw [middle, Category.assoc, lower_carrierBaseChangeIso, inl_lowerBaseChangeIso_assoc,
    ← Over.comp_left, ← Functor.map_comp]
  rfl

@[reassoc]
private theorem inr_carrierBaseChangeIso :
    inr ((Over.pullback g).obj X) ((Over.pullback g).obj Y) ≫ (carrierBaseChangeIso X Y g).hom =
      ((Over.pullback g).map (inrOver X Y)).left :=
  IsPushout.inr_isoIsPushout_hom _ _ _ _

/-- The actual relative fat join commutes with pullback along any change of base. -/
def baseChangeIso :
    obj ((Over.pullback g).obj X) ((Over.pullback g).obj Y) ≅
      (Over.pullback g).obj (obj X Y) :=
  Over.isoMk (carrierBaseChangeIso X Y g) (by
    apply hom_ext
    · rw [inl_carrierBaseChangeIso_assoc, Over.w]
      exact (inl_projection _ _).symm
    · rw [middle_carrierBaseChangeIso_assoc, Over.w]
      change _ = middle _ _ ≫ projection _ _
      rw [middle_projection]
      change (cylinderBaseChangeIso X Y g).hom ≫ pullback.snd (cylinderOver X Y).hom g = _
      rw [cylinderBaseChangeIso_snd]
      simp [pairsBaseChangeIso, cylinderProjection]
    · rw [inr_carrierBaseChangeIso_assoc, Over.w]
      exact (inr_projection _ _).symm)

@[reassoc]
theorem inl_baseChangeIso :
    inlOver ((Over.pullback g).obj X) ((Over.pullback g).obj Y) ≫ (baseChangeIso X Y g).hom =
      (Over.pullback g).map (inlOver X Y) :=
  Over.OverMorphism.ext (inl_carrierBaseChangeIso X Y g)

@[reassoc]
theorem middle_baseChangeIso :
    middle ((Over.pullback g).obj X) ((Over.pullback g).obj Y) ≫ (baseChangeIso X Y g).hom.left =
      (cylinderBaseChangeIso X Y g).hom ≫ ((Over.pullback g).map (middleOver X Y)).left :=
  middle_carrierBaseChangeIso X Y g

@[reassoc]
theorem inr_baseChangeIso :
    inrOver ((Over.pullback g).obj X) ((Over.pullback g).obj Y) ≫ (baseChangeIso X Y g).hom =
      (Over.pullback g).map (inrOver X Y) :=
  Over.OverMorphism.ext (inr_carrierBaseChangeIso X Y g)

end BaseChange

/-- Over a terminal base, the relative pairs are the ordinary product. -/
@[expose]
def pairsTerminalIso (hS : IsTerminal S) : pairs X Y ≅ X.left ⊗ Y.left where
  hom := pairsToProduct X Y
  inv := pullback.lift (fst _ _) (snd _ _) (hS.hom_ext _ _)
  hom_inv_id := by apply pullback.hom_ext <;> simp [pairsToProduct]
  inv_hom_id := by apply CartesianMonoidalCategory.hom_ext <;> simp [pairsToProduct]

/-- Over a terminal base, the relative fat join recovers the ordinary fat join. -/
def terminalIso (hS : IsTerminal S) : carrier X Y ≅ fatJoin X.left Y.left := by
  let e := pairsTerminalIso X Y hS
  refine ⟨desc (fatJoinInl _ _) ((e.hom ▷ Δ[1]) ≫ fatJoinCylinder _ _) (fatJoinInr _ _) ?_ ?_,
    fatJoin.desc (inl X Y) ((e.inv ▷ Δ[1]) ≫ middle X Y) (inr X Y) ?_ ?_, ?_, ?_⟩
  · rw [SSet.ι₀_comp_assoc, ι₀_fatJoinCylinder, ← Category.assoc]
    simp [e, pairsTerminalIso, pairsToProduct]
  · rw [SSet.ι₁_comp_assoc, ι₁_fatJoinCylinder, ← Category.assoc]
    simp [e, pairsTerminalIso, pairsToProduct]
  · rw [SSet.ι₀_comp_assoc, ι₀_middle, ← Category.assoc]
    simp [e, pairsTerminalIso]
  · rw [SSet.ι₁_comp_assoc, ι₁_middle, ← Category.assoc]
    simp [e, pairsTerminalIso]
  · apply hom_ext <;> simp [← comp_whiskerRight_assoc]
  · apply fatJoin.hom_ext <;> simp [← comp_whiskerRight_assoc]

@[reassoc]
theorem inl_terminalIso (hS : IsTerminal S) :
    inl X Y ≫ (terminalIso X Y hS).hom = fatJoinInl X.left Y.left := by
  simp [terminalIso]

@[reassoc]
theorem middle_terminalIso (hS : IsTerminal S) :
    middle X Y ≫ (terminalIso X Y hS).hom =
      ((pairsTerminalIso X Y hS).hom ▷ Δ[1]) ≫ fatJoinCylinder X.left Y.left := by
  simp [terminalIso]

@[reassoc]
theorem inr_terminalIso (hS : IsTerminal S) :
    inr X Y ≫ (terminalIso X Y hS).hom = fatJoinInr X.left Y.left := by
  simp [terminalIso]

end RelativeFatJoin

end

end HigherToposTheory

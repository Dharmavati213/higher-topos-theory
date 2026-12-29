/-
Copyright (c) 2026 The lean-formalizations contributors.
SPDX-License-Identifier: Apache-2.0

The following pieces are adapted from Keima Akasaka's
`LeanFormalizations/Quasicategories/PointFatJoinComparison.lean` in lean-formalizations at
revision 261fbe0d5ea05b761b6a225f94ef5c19ac00d99f. The adaptation replaces the point block of
the cylinder by a second copy of the simplex.
* `fatJoinCylinderComparison` and its simplicial naturality proof, from `cylinderToPrefixJoin`.
* `ι₀_fatJoinCylinderComparison` and `ι₁_fatJoinCylinderComparison`, from
  `leftCylinderEndpoint_zero_cylinderToPrefixJoin` and
  `leftCylinderEndpoint_one_cylinderToPrefixJoin`.
* `fatJoinCylinderComparison_naturality`, from `cylinderToPrefixJoin_naturality`.
* `simplexGenerator_naturality`, a verbatim copy of the private lemma of the same name.
* `sharedJoin_map_comp`, which mirrors the private `pointJoinMap_comp`.
`fatJoinDeformation` descends a cylinder homotopy through the pushouts tensored with `Δ¹`, as
`pointFatJoinStdDeformation` does in Keima Akasaka's
`LeanFormalizations/Quasicategories/PointFatJoinDeformation.lean` at the same revision.
See LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter1.SimplicialJoin
public import HigherToposTheory.Chapter2.MinimalInnerFibrations
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.PointFatJoinComparison
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import LeanFormalizations.Quasicategories.CategoricalProducts
import LeanFormalizations.Quasicategories.CategoricalPushoutSpanEquivalences
import LeanFormalizations.Quasicategories.GeneralFatPointJoinEquivalence
import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms
import LeanFormalizations.Quasicategories.SimplicialJoinUnit
import all LeanFormalizations.Quasicategories.StandardCylinderPointJoin

/-!
# The fat join

[HTT Definition 4.2.1.1, printed p. 239](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=257)
glues the cylinder `X × Y × Δ¹` to `X` along its lower end and to `Y` along its upper end.
`fatJoin X Y` performs the two gluings as two Mathlib pushouts. `fatJoin.desc` and
`fatJoin.hom_ext` give the universal property of the three-piece pushout in the printed
definition.

Every vertex of `X ⋄ Y` comes from `X` or from `Y` (`fatJoin.vertex_cases`). When `X` and `Y`
have vertices, a map out of `X ⋄ Y` is determined by its restriction to the cylinder
(`fatJoin.hom_ext_of_cylinder`). A homotopy of the cylinder whose ends stay at given maps on
`X` and on `Y` descends to a homotopy `(X ⋄ Y) × Δ¹ ⟶ Z` that is constant in time on `X` and on
`Y` (`fatJoinDeformation`). Its edge at every vertex is degenerate
(`cylinderEdge_fatJoinDeformation`).

On the cylinder, `fatJoinComparison X Y : fatJoin X Y ⟶ simplicialJoin X Y` sends an
`n`-simplex `(x, y, t)` to the join simplex that uses `x` on `t⁻¹(0)` and `y` on `t⁻¹(1)`.
Its value is `fatJoinCylinderComparison_app`, and the vertex description is
`fatJoinCylinderComparison_vertex_of_eq_zero` and `fatJoinCylinderComparison_vertex_of_eq_one`.
It lies over `Δ¹` (`fatJoinCylinderComparison_comp_projection`). The comparison is the identity
on `X` and on `Y`. The projection `p : X ⋄ Y ⟶ Δ¹` of the paragraph before HTT Proposition
4.2.1.2 is `fatJoinProjection`, and the whole comparison lies over `Δ¹`
(`fatJoinComparison_comp_projection`). For `X = Δ⁰`, `fatJoinPointIso` identifies the fat join
with the shared `pointFatJoin`, naturally in `Y` (`fatJoinPointIso_naturality`), and under this
identification the comparison is the shared `pointFatJoinComparison`. The shared proof of HTT
Proposition 4.2.1.2 for a point therefore applies
(`categoricalEquivalences_fatJoinComparison_point`).

The remark after the definition observes that the defining pushouts are homotopy pushouts,
because the ends of the cylinder are monomorphisms. `categoricalEquivalences_fatJoin_map`
proves the consequence for the shared `SSet.categoricalEquivalences`, by left properness
(`SSet.categoricalEquivalences_pushout_map_of_mono_left`) and products
(`SSet.categoricalEquivalences.tensorHom`). The upper end stays a monomorphism after the first
gluing (`mono_fatJoinUpperEnd`), which is checked by mapping to `X × (Δ⁰ ⋆ Y)`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open CartesianMonoidalCategory (fst snd lift)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open LeanFormalizations.Quasicategories (cylinderToJoinBlocks cylinderToJoinBlocks_precomp
  cylinderToJoinBlocks_postcomp leftCylinderEndpoint
  leftCylinderEndpoint_zero_cylinderToJoinBlocks leftCylinderEndpoint_one_cylinderToJoinBlocks
  pointFatJoin pointFatJoinCylinder pointFatJoinPoint pointFatJoinComparison
  pointFatJoinMap pointFatJoinMap_onCylinder pointFatJoinMap_onPoint cylinderToPrefixJoin)

/-- The shared join functor. The Book `simplicialJoinBifunctor` unfolds to it; the shared
lemmas about cylinders are stated with it. -/
local notation "sharedJoin" => LeanFormalizations.Quasicategories.simplicialJoinBifunctor

section Definition

variable (X Y : SSet.{u})

/-- The first gluing `X ⨿_{X × Y × {0}} (X × Y × Δ¹)` in HTT Definition 4.2.1.1. -/
abbrev fatJoinLower : SSet.{u} :=
  pushout (SSet.ι₀ : X ⊗ Y ⟶ (X ⊗ Y) ⊗ Δ[1]) (fst X Y)

/-- The upper end `X × Y × {1}` of the cylinder in the first gluing. -/
@[expose]
def fatJoinUpperEnd : X ⊗ Y ⟶ fatJoinLower X Y :=
  SSet.ι₁ ≫ pushout.inl _ _

/-- **HTT Definition 4.2.1.1.** The fat join
`X ⋄ Y = X ⨿_{X × Y × {0}} (X × Y × Δ¹) ⨿_{X × Y × {1}} Y`. -/
abbrev fatJoin : SSet.{u} :=
  pushout (fatJoinUpperEnd X Y) (snd X Y)

/-- The inclusion `X ⟶ X ⋄ Y`. -/
@[expose]
def fatJoinInl : X ⟶ fatJoin X Y :=
  pushout.inr _ _ ≫ pushout.inl _ _

/-- The inclusion `X × Y × Δ¹ ⟶ X ⋄ Y` of the cylinder. -/
@[expose]
def fatJoinCylinder : (X ⊗ Y) ⊗ Δ[1] ⟶ fatJoin X Y :=
  pushout.inl _ _ ≫ pushout.inl _ _

/-- The inclusion `Y ⟶ X ⋄ Y`. -/
@[expose]
def fatJoinInr : Y ⟶ fatJoin X Y :=
  pushout.inr _ _

/-- The lower end of the cylinder is glued to `X`. -/
@[reassoc]
theorem ι₀_fatJoinCylinder : SSet.ι₀ ≫ fatJoinCylinder X Y = fst X Y ≫ fatJoinInl X Y := by
  simp only [fatJoinCylinder, fatJoinInl]
  rw [← Category.assoc, pushout.condition, Category.assoc]

/-- The upper end of the cylinder is glued to `Y`. -/
@[reassoc]
theorem ι₁_fatJoinCylinder : SSet.ι₁ ≫ fatJoinCylinder X Y = snd X Y ≫ fatJoinInr X Y :=
  (Category.assoc _ _ _).symm.trans pushout.condition

variable {X Y}

/-- The universal property of the three-piece pushout `X ⋄ Y`. -/
def fatJoin.desc {Z : SSet.{u}} (a : X ⟶ Z) (c : (X ⊗ Y) ⊗ Δ[1] ⟶ Z) (b : Y ⟶ Z)
    (h₀ : SSet.ι₀ ≫ c = fst X Y ≫ a) (h₁ : SSet.ι₁ ≫ c = snd X Y ≫ b) : fatJoin X Y ⟶ Z :=
  pushout.desc (pushout.desc c a h₀) b (by
    rw [fatJoinUpperEnd, Category.assoc, pushout.inl_desc, h₁])

section Desc

variable {Z : SSet.{u}} (a : X ⟶ Z) (c : (X ⊗ Y) ⊗ Δ[1] ⟶ Z) (b : Y ⟶ Z)
  (h₀ : SSet.ι₀ ≫ c = fst X Y ≫ a) (h₁ : SSet.ι₁ ≫ c = snd X Y ≫ b)

@[reassoc (attr := simp)]
theorem fatJoin.inl_desc : fatJoinInl X Y ≫ fatJoin.desc a c b h₀ h₁ = a := by
  simp [fatJoinInl, fatJoin.desc]

@[reassoc (attr := simp)]
theorem fatJoin.cylinder_desc : fatJoinCylinder X Y ≫ fatJoin.desc a c b h₀ h₁ = c := by
  simp [fatJoinCylinder, fatJoin.desc]

@[reassoc (attr := simp)]
theorem fatJoin.inr_desc : fatJoinInr X Y ≫ fatJoin.desc a c b h₀ h₁ = b := by
  simp [fatJoinInr, fatJoin.desc]

end Desc

/-- Maps out of `X ⋄ Y` are determined by their restrictions to the three pieces.

Since `fatJoin` is an `abbrev`, the `ext` tactic picks `pushout.hom_ext` and produces nested
pushout goals. Apply `fatJoin.hom_ext` explicitly instead. -/
theorem fatJoin.hom_ext {Z : SSet.{u}} {φ ψ : fatJoin X Y ⟶ Z}
    (hl : fatJoinInl X Y ≫ φ = fatJoinInl X Y ≫ ψ)
    (hc : fatJoinCylinder X Y ≫ φ = fatJoinCylinder X Y ≫ ψ)
    (hr : fatJoinInr X Y ≫ φ = fatJoinInr X Y ≫ ψ) : φ = ψ := by
  apply pushout.hom_ext
  · apply pushout.hom_ext
    · simpa only [fatJoinCylinder, Category.assoc] using hc
    · simpa only [fatJoinInl, Category.assoc] using hl
  · exact hr

end Definition

section Functoriality

variable {X Y X' Y' X'' Y'' : SSet.{u}}

/-- The first gluing is functorial in both factors. -/
@[expose]
def fatJoinLower.map (f : X ⟶ X') (g : Y ⟶ Y') : fatJoinLower X Y ⟶ fatJoinLower X' Y' :=
  pushout.map _ _ _ _ ((f ⊗ₘ g) ▷ Δ[1]) f (f ⊗ₘ g) (SSet.ι₀_comp _)
    (CartesianMonoidalCategory.tensorHom_fst f g).symm

/-- The first gluing map preserves the upper end of the cylinder. -/
@[reassoc]
theorem fatJoinUpperEnd_map (f : X ⟶ X') (g : Y ⟶ Y') :
    fatJoinUpperEnd X Y ≫ fatJoinLower.map f g = (f ⊗ₘ g) ≫ fatJoinUpperEnd X' Y' := by
  simp [fatJoinUpperEnd, fatJoinLower.map]

/-- **Functoriality of the fat join.** -/
@[expose]
def fatJoin.map (f : X ⟶ X') (g : Y ⟶ Y') : fatJoin X Y ⟶ fatJoin X' Y' :=
  pushout.map _ _ _ _ (fatJoinLower.map f g) g (f ⊗ₘ g) (fatJoinUpperEnd_map f g)
    (CartesianMonoidalCategory.tensorHom_snd f g).symm

@[reassoc (attr := simp)]
theorem fatJoin.inl_map (f : X ⟶ X') (g : Y ⟶ Y') :
    fatJoinInl X Y ≫ fatJoin.map f g = f ≫ fatJoinInl X' Y' := by
  simp [fatJoinInl, fatJoin.map, fatJoinLower.map]

@[reassoc (attr := simp)]
theorem fatJoin.cylinder_map (f : X ⟶ X') (g : Y ⟶ Y') :
    fatJoinCylinder X Y ≫ fatJoin.map f g = ((f ⊗ₘ g) ▷ Δ[1]) ≫ fatJoinCylinder X' Y' := by
  simp [fatJoinCylinder, fatJoin.map, fatJoinLower.map]

@[reassoc (attr := simp)]
theorem fatJoin.inr_map (f : X ⟶ X') (g : Y ⟶ Y') :
    fatJoinInr X Y ≫ fatJoin.map f g = g ≫ fatJoinInr X' Y' := by
  simp [fatJoinInr, fatJoin.map]

@[simp]
theorem fatJoin.map_id (X Y : SSet.{u}) : fatJoin.map (𝟙 X) (𝟙 Y) = 𝟙 (fatJoin X Y) := by
  apply fatJoin.hom_ext <;> simp

@[reassoc]
theorem fatJoin.map_comp (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') :
    fatJoin.map (f ≫ f') (g ≫ g') = fatJoin.map f g ≫ fatJoin.map f' g' := by
  apply fatJoin.hom_ext
  · simp
  · rw [fatJoin.cylinder_map, fatJoin.cylinder_map_assoc, fatJoin.cylinder_map,
      ← comp_whiskerRight_assoc, tensorHom_comp_tensorHom]
  · simp

/-- The fat joins of a pair of maps with identities commute. -/
@[reassoc]
theorem fatJoin.map_comm (f : X ⟶ X') (g : Y ⟶ Y') :
    fatJoin.map f (𝟙 Y) ≫ fatJoin.map (𝟙 X') g = fatJoin.map (𝟙 X) g ≫ fatJoin.map f (𝟙 Y') := by
  rw [← fatJoin.map_comp, ← fatJoin.map_comp, Category.comp_id, Category.id_comp,
    Category.id_comp, Category.comp_id]

/-- The fat join as a functor of both factors. -/
@[expose, simps]
def fatJoinBifunctor : SSet.{u} × SSet.{u} ⥤ SSet.{u} where
  obj p := fatJoin p.1 p.2
  map φ := fatJoin.map φ.1 φ.2
  map_id p := fatJoin.map_id p.1 p.2
  map_comp φ ψ := fatJoin.map_comp φ.1 φ.2 ψ.1 ψ.2

end Functoriality

section Cylinder

variable {X Y : SSet.{u}}

/-- When `X` and `Y` have vertices, a map out of `X ⋄ Y` is determined by its restriction to the
cylinder: `X` and `Y` are its two ends. -/
theorem fatJoin.hom_ext_of_cylinder (x₀ : X _⦋0⦌) (y₀ : Y _⦋0⦌) {Z : SSet.{u}}
    {φ ψ : fatJoin X Y ⟶ Z} (h : fatJoinCylinder X Y ≫ φ = fatJoinCylinder X Y ≫ ψ) :
    φ = ψ := by
  have hl : fatJoinInl X Y = lift (𝟙 X) (SSet.const y₀) ≫ SSet.ι₀ ≫ fatJoinCylinder X Y := by
    rw [ι₀_fatJoinCylinder, ← Category.assoc, CartesianMonoidalCategory.lift_fst,
      Category.id_comp]
  have hr : fatJoinInr X Y = lift (SSet.const x₀) (𝟙 Y) ≫ SSet.ι₁ ≫ fatJoinCylinder X Y := by
    rw [ι₁_fatJoinCylinder, ← Category.assoc, CartesianMonoidalCategory.lift_snd,
      Category.id_comp]
  refine fatJoin.hom_ext ?_ h ?_ <;> [rw [hl]; rw [hr]] <;> simp only [Category.assoc, h]

/-- Every vertex of a pushout of simplicial sets comes from one of its two legs. -/
private theorem vertex_cases_of_isPushout {A B C D : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {inl : B ⟶ D} {inr : C ⟶ D} (h : IsPushout f g inl inr) (d : D _⦋0⦌) :
    (∃ b, inl.app _ b = d) ∨ ∃ c, inr.app _ c = d :=
  Types.eq_or_eq_of_isPushout (h.map ((evaluation _ _).obj (op ⦋0⦌))) d

/-- Every vertex of `X ⋄ Y` comes from `X` or from `Y`. A vertex of the cylinder lies over
`t = 0` or `t = 1`, where it is glued to `X` or to `Y`. -/
theorem fatJoin.vertex_cases (a : (fatJoin X Y) _⦋0⦌) :
    (∃ x, (fatJoinInl X Y).app _ x = a) ∨ ∃ y, (fatJoinInr X Y).app _ y = a := by
  obtain ⟨l, rfl⟩ | h := vertex_cases_of_isPushout (IsPushout.of_hasPushout _ _) a
  · obtain ⟨⟨⟨x, y⟩, t⟩, rfl⟩ | ⟨x, rfl⟩ :=
      vertex_cases_of_isPushout (IsPushout.of_hasPushout _ _) l
    · obtain ht | ht : t 0 = 0 ∨ t 0 = 1 := by
        generalize t 0 = k
        fin_cases k <;> simp
      · have hv : (((x, y), t) : ((X ⊗ Y) ⊗ Δ[1]) _⦋0⦌) = (SSet.ι₀ : X ⊗ Y ⟶ _).app _ (x, y) :=
          Prod.ext rfl (SSet.stdSimplex.ext _ _ fun j ↦ by fin_cases j; exact ht)
        refine Or.inl ⟨x, ?_⟩
        rw [hv]
        exact (ConcreteCategory.congr_hom
          (NatTrans.congr_app (ι₀_fatJoinCylinder X Y) (op ⦋0⦌))
          (show (X ⊗ Y) _⦋0⦌ from (x, y))).symm
      · have hv : (((x, y), t) : ((X ⊗ Y) ⊗ Δ[1]) _⦋0⦌) = (SSet.ι₁ : X ⊗ Y ⟶ _).app _ (x, y) :=
          Prod.ext rfl (SSet.stdSimplex.ext _ _ fun j ↦ by fin_cases j; exact ht)
        refine Or.inr ⟨y, ?_⟩
        rw [hv]
        exact (ConcreteCategory.congr_hom
          (NatTrans.congr_app (ι₁_fatJoinCylinder X Y) (op ⦋0⦌))
          (show (X ⊗ Y) _⦋0⦌ from (x, y))).symm
    · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr h

end Cylinder

section Deformation

variable {X Y : SSet.{u}}

private theorem fatJoinLower_whiskerRight_isPushout (X Y : SSet.{u}) :
    IsPushout ((SSet.ι₀ : X ⊗ Y ⟶ _) ▷ Δ[1]) (fst X Y ▷ Δ[1])
      (pushout.inl (SSet.ι₀ : X ⊗ Y ⟶ _) (fst X Y) ▷ Δ[1])
      (pushout.inr (SSet.ι₀ : X ⊗ Y ⟶ _) (fst X Y) ▷ Δ[1]) :=
  (tensorRight (Δ[1] : SSet.{u})).map_isPushout (IsPushout.of_hasPushout _ _)

private theorem fatJoin_whiskerRight_isPushout (X Y : SSet.{u}) :
    IsPushout (fatJoinUpperEnd X Y ▷ Δ[1]) (snd X Y ▷ Δ[1])
      (pushout.inl (fatJoinUpperEnd X Y) (snd X Y) ▷ Δ[1])
      (pushout.inr (fatJoinUpperEnd X Y) (snd X Y) ▷ Δ[1]) :=
  (tensorRight (Δ[1] : SSet.{u})).map_isPushout (IsPushout.of_hasPushout _ _)

variable {Z : SSet.{u}} (a : X ⟶ Z) (K : ((X ⊗ Y) ⊗ Δ[1]) ⊗ Δ[1] ⟶ Z) (b : Y ⟶ Z)
  (h₀ : (SSet.ι₀ ▷ Δ[1]) ≫ K = fst _ _ ≫ fst X Y ≫ a)
  (h₁ : (SSet.ι₁ ▷ Δ[1]) ≫ K = fst _ _ ≫ snd X Y ≫ b)

/-- A homotopy `(X ⋄ Y) × Δ¹ ⟶ Z` that is constant in time on `X` and on `Y`, with values `a`
and `b`. It is glued from a homotopy `K` of the cylinder whose two ends stay at `a` and `b`. -/
def fatJoinDeformation : fatJoin X Y ⊗ Δ[1] ⟶ Z :=
  (fatJoin_whiskerRight_isPushout X Y).desc
    ((fatJoinLower_whiskerRight_isPushout X Y).desc K (fst _ _ ≫ a)
      (by rw [h₀, CartesianMonoidalCategory.whiskerRight_fst_assoc]))
    (fst _ _ ≫ b)
    (by rw [fatJoinUpperEnd, comp_whiskerRight, Category.assoc, IsPushout.inl_desc, h₁,
      CartesianMonoidalCategory.whiskerRight_fst_assoc])

/-- On the cylinder, the deformation is `K`. -/
@[reassoc]
theorem fatJoinCylinder_whiskerRight_fatJoinDeformation :
    (fatJoinCylinder X Y ▷ Δ[1]) ≫ fatJoinDeformation a K b h₀ h₁ = K := by
  rw [fatJoinCylinder, comp_whiskerRight, Category.assoc, fatJoinDeformation,
    IsPushout.inl_desc, IsPushout.inl_desc]

/-- On `X`, the deformation is constant in time with value `a`. -/
theorem fatJoinInl_whiskerRight_fatJoinDeformation :
    (fatJoinInl X Y ▷ Δ[1]) ≫ fatJoinDeformation a K b h₀ h₁ = fst _ _ ≫ a := by
  rw [fatJoinInl, comp_whiskerRight, Category.assoc, fatJoinDeformation,
    IsPushout.inl_desc, IsPushout.inr_desc]

/-- On `Y`, the deformation is constant in time with value `b`. -/
theorem fatJoinInr_whiskerRight_fatJoinDeformation :
    (fatJoinInr X Y ▷ Δ[1]) ≫ fatJoinDeformation a K b h₀ h₁ = fst _ _ ≫ b :=
  IsPushout.inr_desc _ _ _ _

/-- The deformation is constant at each vertex: every vertex comes from `X` or from `Y`. -/
theorem cylinderEdge_fatJoinDeformation (v : (fatJoin X Y) _⦋0⦌) :
    ∃ z, cylinderEdge (fatJoinDeformation a K b h₀ h₁) v = Z.σ 0 z := by
  rcases fatJoin.vertex_cases v with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact ⟨_, by rw [← cylinderEdge_whiskerRight, fatJoinInl_whiskerRight_fatJoinDeformation,
      cylinderEdge_fst]⟩
  · exact ⟨_, by rw [← cylinderEdge_whiskerRight, fatJoinInr_whiskerRight_fatJoinDeformation,
      cylinderEdge_fst]⟩

end Deformation

section Comparison

private theorem sharedJoin_map_comp {A B C A' B' C' : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (f' : A' ⟶ B') (g' : B' ⟶ C') :
    (sharedJoin).map ((f ≫ g) ×ₘ (f' ≫ g')) =
      (sharedJoin).map (f ×ₘ f') ≫ (sharedJoin).map (g ×ₘ g') := by
  rw [← Functor.map_comp]
  rfl

/-- The block map `Δ¹ × Δⁿ ⟶ Δⁿ ⋆ Δⁿ` is natural in `n`. It sends the lower side to the left
copy of `Δⁿ` and the upper side to the right copy. -/
private theorem diagonalBlocks_naturality {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) :
    ((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.map g) ≫ cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) =
      cylinderToJoinBlocks (𝟙 ⦋m⦌) (𝟙 ⦋m⦌) ≫
        (sharedJoin).map (SSet.stdSimplex.map g ×ₘ SSet.stdSimplex.map g) := by
  rw [cylinderToJoinBlocks_precomp, cylinderToJoinBlocks_postcomp]
  simp only [Category.comp_id, Category.id_comp]

private theorem simplexGenerator_naturality {n m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (Δ[n] : SSet.{u}).map f.op (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) =
      (SSet.stdSimplex.map f).app _ (SSet.yonedaEquiv (𝟙 (Δ[m] : SSet.{u}))) := by
  rw [SSet.yonedaEquiv_naturality, Category.comp_id, ← SSet.yonedaEquiv_comp, Category.id_comp]

/-- The value of the cylinder comparison on an `n`-simplex `(x, y, t)`. -/
private abbrev cylinderComparisonValue (X Y : SSet.{u}) (n : ℕ) (x : X _⦋n⦌) (y : Y _⦋n⦌)
    (t : (Δ[1] : SSet.{u}) _⦋n⦌) :
    (LeanFormalizations.Quasicategories.simplicialJoin X Y) _⦋n⦌ :=
  (cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) ≫
    (sharedJoin).map (SSet.yonedaEquiv.symm x ×ₘ SSet.yonedaEquiv.symm y)).app _
      (t, SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))

/-- The comparison on the cylinder: an `n`-simplex `(x, y, t)` of `X × Y × Δ¹` goes to the
join simplex that uses `x` on `t⁻¹(0)` and `y` on `t⁻¹(1)`. -/
def fatJoinCylinderComparison (X Y : SSet.{u}) : (X ⊗ Y) ⊗ Δ[1] ⟶ simplicialJoin X Y where
  app d := ↾fun a ↦ cylinderComparisonValue X Y d.unop.len a.1.1 a.1.2 a.2
  naturality d e g := by
    rcases d with ⟨⟨n⟩⟩
    rcases e with ⟨⟨m⟩⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨x, y⟩, τ⟩
    let g' : ⦋m⦌ ⟶ ⦋n⦌ := g.unop
    let top := SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))
    let bot := SSet.yonedaEquiv (𝟙 (Δ[m] : SSet.{u}))
    let J := (sharedJoin).map (SSet.yonedaEquiv.symm x ×ₘ SSet.yonedaEquiv.symm y)
    have hx : SSet.yonedaEquiv.symm (X.map g x) =
        SSet.stdSimplex.map g' ≫ SSet.yonedaEquiv.symm x :=
      (SSet.yonedaEquiv_symm_naturality_left g' x).symm
    have hy : SSet.yonedaEquiv.symm (Y.map g y) =
        SSet.stdSimplex.map g' ≫ SSet.yonedaEquiv.symm y :=
      (SSet.yonedaEquiv_symm_naturality_left g' y).symm
    let leftPair : ((Δ[1] : SSet.{u}) ⊗ Δ[m]) _⦋m⦌ := ((Δ[1] : SSet.{u}).map g τ, bot)
    let rightPair : ((Δ[1] : SSet.{u}) ⊗ Δ[n]) _⦋n⦌ := (τ, top)
    change (cylinderToJoinBlocks (𝟙 ⦋m⦌) (𝟙 ⦋m⦌) ≫ (sharedJoin).map
        (SSet.yonedaEquiv.symm (X.map g x) ×ₘ SSet.yonedaEquiv.symm (Y.map g y))).app _
        leftPair =
      (LeanFormalizations.Quasicategories.simplicialJoin X Y).map g
        ((cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) ≫ J).app _ rightPair)
    rw [hx, hy, sharedJoin_map_comp, ← Category.assoc, ← diagonalBlocks_naturality,
      Category.assoc]
    have hp : ((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.map g').app _ leftPair =
        ((Δ[1] : SSet.{u}) ⊗ Δ[n]).map g rightPair :=
      Prod.ext rfl (simplexGenerator_naturality g').symm
    change (cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) ≫ J).app _
      (((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.map g').app _ leftPair) = _
    rw [hp]
    have hn := ConcreteCategory.congr_hom
      ((cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) ≫ J).naturality g) rightPair
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hn
    exact hn

/-- The value of the cylinder comparison on an `n`-simplex `(x, y, t)`: the block map
`Δ¹ × Δⁿ ⟶ Δⁿ ⋆ Δⁿ` at `(t, ι)`, followed by the join of the maps `Δⁿ ⟶ X` and `Δⁿ ⟶ Y` that
classify `x` and `y`. -/
theorem fatJoinCylinderComparison_app {X Y : SSet.{u}} {n : ℕ} (x : X _⦋n⦌) (y : Y _⦋n⦌)
    (t : (Δ[1] : SSet.{u}) _⦋n⦌) :
    (fatJoinCylinderComparison X Y).app (op ⦋n⦌) ((x, y), t) =
      (cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) ≫
        (sharedJoin).map (SSet.yonedaEquiv.symm x ×ₘ SSet.yonedaEquiv.symm y)).app _
          (t, SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) := by
  rfl

variable (X Y : SSet.{u})

/-- On the lower end, the cylinder comparison is the left join inclusion. -/
@[reassoc]
theorem ι₀_fatJoinCylinderComparison :
    SSet.ι₀ ≫ fatJoinCylinderComparison X Y = fst X Y ≫ simplicialJoinInl X Y := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨x, y⟩
  let top := SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))
  have h : leftCylinderEndpoint 0 (Δ[n] : SSet.{u}) ≫ cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) ≫
      (sharedJoin).map (SSet.yonedaEquiv.symm x ×ₘ SSet.yonedaEquiv.symm y) =
      SSet.yonedaEquiv.symm x ≫ LeanFormalizations.Quasicategories.simplicialJoinInl X Y := by
    rw [← Category.assoc, leftCylinderEndpoint_zero_cylinderToJoinBlocks,
      CategoryTheory.Functor.map_id, Category.id_comp]
    exact LeanFormalizations.Quasicategories.simplicialJoinInl_naturality _ _
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋n⦌)) top
  change _ = (LeanFormalizations.Quasicategories.simplicialJoinInl X Y).app _
    ((SSet.yonedaEquiv.symm x).app _ top) at he
  rw [SSet.yonedaEquiv_symm_app_id] at he
  exact he

/-- On the upper end, the cylinder comparison is the right join inclusion. -/
@[reassoc]
theorem ι₁_fatJoinCylinderComparison :
    SSet.ι₁ ≫ fatJoinCylinderComparison X Y = snd X Y ≫ simplicialJoinInr X Y := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨x, y⟩
  let top := SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))
  have h : leftCylinderEndpoint 1 (Δ[n] : SSet.{u}) ≫ cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) ≫
      (sharedJoin).map (SSet.yonedaEquiv.symm x ×ₘ SSet.yonedaEquiv.symm y) =
      SSet.yonedaEquiv.symm y ≫ LeanFormalizations.Quasicategories.simplicialJoinInr X Y := by
    rw [← Category.assoc, leftCylinderEndpoint_one_cylinderToJoinBlocks,
      CategoryTheory.Functor.map_id, Category.id_comp]
    exact LeanFormalizations.Quasicategories.simplicialJoinInr_naturality _ _
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋n⦌)) top
  change _ = (LeanFormalizations.Quasicategories.simplicialJoinInr X Y).app _
    ((SSet.yonedaEquiv.symm y).app _ top) at he
  rw [SSet.yonedaEquiv_symm_app_id] at he
  exact he

variable {X Y}

/-- **Vertices of the cylinder comparison, lower side.** If `t(i) = 0`, the comparison sends
vertex `i` of an `n`-simplex `(x, y, t)` to vertex `i` of `x`, in the left factor of the join. -/
theorem fatJoinCylinderComparison_vertex_of_eq_zero {n : ℕ} (x : X _⦋n⦌) (y : Y _⦋n⦌)
    (t : (Δ[1] : SSet.{u}) _⦋n⦌) (i : Fin (n + 1)) (ht : t i = 0) :
    (simplicialJoin X Y).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op
        ((fatJoinCylinderComparison X Y).app (op ⦋n⦌) ((x, y), t)) =
      (simplicialJoinInl X Y).app (op ⦋0⦌) (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x) := by
  let v := (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op
  let a : ((X ⊗ Y) ⊗ Δ[1]) _⦋n⦌ := ((x, y), t)
  let p : (X ⊗ Y) _⦋0⦌ := (X.map v x, Y.map v y)
  have h₁ := NatTrans.naturality_apply (fatJoinCylinderComparison X Y) v a
  have h₂ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (ι₀_fatJoinCylinderComparison X Y) (op ⦋0⦌)) p
  have hv : ((X ⊗ Y) ⊗ Δ[1]).map v a = (SSet.ι₀ : X ⊗ Y ⟶ _).app (op ⦋0⦌) p := by
    refine Prod.ext rfl (SSet.stdSimplex.ext _ _ fun j ↦ ?_)
    fin_cases j
    exact ht
  rw [hv] at h₁
  exact h₁.symm.trans h₂

/-- **Vertices of the cylinder comparison, upper side.** If `t(i) = 1`, the comparison sends
vertex `i` of an `n`-simplex `(x, y, t)` to vertex `i` of `y`, in the right factor of the join. -/
theorem fatJoinCylinderComparison_vertex_of_eq_one {n : ℕ} (x : X _⦋n⦌) (y : Y _⦋n⦌)
    (t : (Δ[1] : SSet.{u}) _⦋n⦌) (i : Fin (n + 1)) (ht : t i = 1) :
    (simplicialJoin X Y).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op
        ((fatJoinCylinderComparison X Y).app (op ⦋n⦌) ((x, y), t)) =
      (simplicialJoinInr X Y).app (op ⦋0⦌) (Y.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op y) := by
  let v := (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op
  let a : ((X ⊗ Y) ⊗ Δ[1]) _⦋n⦌ := ((x, y), t)
  let p : (X ⊗ Y) _⦋0⦌ := (X.map v x, Y.map v y)
  have h₁ := NatTrans.naturality_apply (fatJoinCylinderComparison X Y) v a
  have h₂ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (ι₁_fatJoinCylinderComparison X Y) (op ⦋0⦌)) p
  have hv : ((X ⊗ Y) ⊗ Δ[1]).map v a = (SSet.ι₁ : X ⊗ Y ⟶ _).app (op ⦋0⦌) p := by
    refine Prod.ext rfl (SSet.stdSimplex.ext _ _ fun j ↦ ?_)
    fin_cases j
    exact ht
  rw [hv] at h₁
  exact h₁.symm.trans h₂

/-- The cylinder comparison is natural in both factors. -/
@[reassoc]
theorem fatJoinCylinderComparison_naturality {X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((f ⊗ₘ g) ▷ Δ[1]) ≫ fatJoinCylinderComparison X' Y' =
      fatJoinCylinderComparison X Y ≫ simplicialJoinBifunctor.map (f ×ₘ g) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨x, y⟩, τ⟩
  have hx : SSet.yonedaEquiv.symm (f.app _ x) = SSet.yonedaEquiv.symm x ≫ f :=
    (SSet.yonedaEquiv_symm_comp x f).symm
  have hy : SSet.yonedaEquiv.symm (g.app _ y) = SSet.yonedaEquiv.symm y ≫ g :=
    (SSet.yonedaEquiv_symm_comp y g).symm
  change (cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) ≫ (sharedJoin).map
      (SSet.yonedaEquiv.symm (f.app _ x) ×ₘ SSet.yonedaEquiv.symm (g.app _ y))).app _
      (τ, SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) =
    ((cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) ≫ (sharedJoin).map
      (SSet.yonedaEquiv.symm x ×ₘ SSet.yonedaEquiv.symm y)) ≫ (sharedJoin).map (f ×ₘ g)).app _
      (τ, SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))
  rw [hx, hy, sharedJoin_map_comp, Category.assoc]

variable (X Y)

/-- **The comparison `X ⋄ Y ⟶ X ⋆ Y`** of HTT §4.2.1: the identity on `X` and on `Y`, and
`fatJoinCylinderComparison` on the cylinder. -/
def fatJoinComparison : fatJoin X Y ⟶ simplicialJoin X Y :=
  fatJoin.desc (simplicialJoinInl X Y) (fatJoinCylinderComparison X Y) (simplicialJoinInr X Y)
    (ι₀_fatJoinCylinderComparison X Y) (ι₁_fatJoinCylinderComparison X Y)

@[reassoc (attr := simp)]
theorem fatJoinInl_comparison : fatJoinInl X Y ≫ fatJoinComparison X Y = simplicialJoinInl X Y :=
  fatJoin.inl_desc _ _ _ _ _

@[reassoc (attr := simp)]
theorem fatJoinCylinder_comparison :
    fatJoinCylinder X Y ≫ fatJoinComparison X Y = fatJoinCylinderComparison X Y :=
  fatJoin.cylinder_desc _ _ _ _ _

@[reassoc (attr := simp)]
theorem fatJoinInr_comparison : fatJoinInr X Y ≫ fatJoinComparison X Y = simplicialJoinInr X Y :=
  fatJoin.inr_desc _ _ _ _ _

variable {X Y} in
/-- The comparison `X ⋄ Y ⟶ X ⋆ Y` is natural in both factors. -/
@[reassoc]
theorem fatJoinComparison_naturality {X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    fatJoin.map f g ≫ fatJoinComparison X' Y' =
      fatJoinComparison X Y ≫ simplicialJoinBifunctor.map (f ×ₘ g) := by
  apply fatJoin.hom_ext
  · simp [simplicialJoinInl_naturality]
  · simp [fatJoinCylinderComparison_naturality]
  · simp [simplicialJoinInr_naturality]

end Comparison

/-- The map to the terminal simplicial set `Δ⁰`. -/
private abbrev toPoint (A : SSet.{u}) : A ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from A

private theorem toPoint_ext {A : SSet.{u}} (a b : A ⟶ Δ[0]) : a = b :=
  SSet.stdSimplex.isTerminalObj₀.hom_ext a b

section Point

variable (T : SSet.{u})

/-- Reorder `(Δ⁰ × T) × Δ¹` as the cylinder `Δ¹ × T` of the shared point fat join. -/
private abbrev pointCylinderSwap : ((Δ[0] : SSet.{u}) ⊗ T) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ T :=
  lift (snd _ _) (fst _ _ ≫ snd _ _)

/-- The inverse reordering of `pointCylinderSwap`. -/
private abbrev pointCylinderUnswap : (Δ[1] : SSet.{u}) ⊗ T ⟶ ((Δ[0] : SSet.{u}) ⊗ T) ⊗ Δ[1] :=
  lift (lift (toPoint _) (snd _ _)) (fst _ _)

private theorem ι_pointCylinderSwap (i : Fin 2) :
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ pointCylinderSwap T =
      snd _ _ ≫ leftCylinderEndpoint i T := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [leftCylinderEndpoint]

private theorem leftCylinderEndpoint_pointCylinderUnswap (i : Fin 2) :
    leftCylinderEndpoint i T ≫ pointCylinderUnswap T =
      lift (toPoint T) (𝟙 T) ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · exact toPoint_ext _ _
    · simp [leftCylinderEndpoint]
  · simp [leftCylinderEndpoint]

private theorem pointCylinderSwap_unswap :
    pointCylinderSwap T ≫ pointCylinderUnswap T = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · exact toPoint_ext _ _
    · simp
  · simp

private theorem pointCylinderUnswap_swap :
    pointCylinderUnswap T ≫ pointCylinderSwap T = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

private theorem pointFatJoin_condition :
    leftCylinderEndpoint 0 T ≫ pointFatJoinCylinder T = toPoint T ≫ pointFatJoinPoint T :=
  pushout.condition

private theorem fatJoinPointHom_lower :
    SSet.ι₀ ≫ pointCylinderSwap T ≫ pointFatJoinCylinder T = fst _ _ ≫ pointFatJoinPoint T := by
  rw [show (SSet.ι₀ : (Δ[0] : SSet.{u}) ⊗ T ⟶ _) =
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) from rfl,
    ← Category.assoc, ι_pointCylinderSwap, Category.assoc, pointFatJoin_condition,
    ← Category.assoc, toPoint_ext (snd _ _ ≫ toPoint T) (fst _ _)]

private theorem fatJoinPointHom_upper :
    SSet.ι₁ ≫ pointCylinderSwap T ≫ pointFatJoinCylinder T =
      snd _ _ ≫ leftCylinderEndpoint 1 T ≫ pointFatJoinCylinder T := by
  rw [show (SSet.ι₁ : (Δ[0] : SSet.{u}) ⊗ T ⟶ _) =
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) from rfl,
    ← Category.assoc, ι_pointCylinderSwap, Category.assoc]

/-- The map `Δ⁰ ⋄ T ⟶ pointFatJoin T`. -/
private def fatJoinPointHom : fatJoin Δ[0] T ⟶ pointFatJoin T :=
  fatJoin.desc (pointFatJoinPoint T) (pointCylinderSwap T ≫ pointFatJoinCylinder T)
    (leftCylinderEndpoint 1 T ≫ pointFatJoinCylinder T) (fatJoinPointHom_lower T)
    (fatJoinPointHom_upper T)

/-- The map `pointFatJoin T ⟶ Δ⁰ ⋄ T`. -/
private def fatJoinPointInv : pointFatJoin T ⟶ fatJoin Δ[0] T :=
  pushout.desc (pointCylinderUnswap T ≫ fatJoinCylinder _ _) (fatJoinInl _ _) (by
    rw [← Category.assoc, leftCylinderEndpoint_pointCylinderUnswap, Category.assoc,
      show lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) =
        (SSet.ι₀ : (Δ[0] : SSet.{u}) ⊗ T ⟶ _) from rfl,
      ι₀_fatJoinCylinder, ← Category.assoc, CartesianMonoidalCategory.lift_fst])

private theorem fatJoinInl_pointHom :
    fatJoinInl Δ[0] T ≫ fatJoinPointHom T = pointFatJoinPoint T :=
  fatJoin.inl_desc _ _ _ (fatJoinPointHom_lower T) (fatJoinPointHom_upper T)

private theorem fatJoinCylinder_pointHom :
    fatJoinCylinder Δ[0] T ≫ fatJoinPointHom T = pointCylinderSwap T ≫ pointFatJoinCylinder T :=
  fatJoin.cylinder_desc _ _ _ (fatJoinPointHom_lower T) (fatJoinPointHom_upper T)

private theorem fatJoinInr_pointHom :
    fatJoinInr Δ[0] T ≫ fatJoinPointHom T = leftCylinderEndpoint 1 T ≫ pointFatJoinCylinder T :=
  fatJoin.inr_desc _ _ _ (fatJoinPointHom_lower T) (fatJoinPointHom_upper T)

private theorem pointFatJoinCylinder_pointInv :
    pointFatJoinCylinder T ≫ fatJoinPointInv T = pointCylinderUnswap T ≫ fatJoinCylinder _ _ := by
  unfold pointFatJoinCylinder fatJoinPointInv
  exact pushout.inl_desc _ _ _

private theorem pointFatJoinPoint_pointInv :
    pointFatJoinPoint T ≫ fatJoinPointInv T = fatJoinInl _ _ := by
  unfold pointFatJoinPoint fatJoinPointInv
  exact pushout.inr_desc _ _ _

/-- **The point case of HTT Definition 4.2.1.1.** The fat join `Δ⁰ ⋄ T` is the shared
`pointFatJoin T`, which collapses the lower end of the cylinder `Δ¹ × T` to a point. -/
def fatJoinPointIso : fatJoin Δ[0] T ≅ pointFatJoin T where
  hom := fatJoinPointHom T
  inv := fatJoinPointInv T
  hom_inv_id := by
    apply fatJoin.hom_ext
    · rw [← Category.assoc, fatJoinInl_pointHom, pointFatJoinPoint_pointInv, Category.comp_id]
    · rw [← Category.assoc, fatJoinCylinder_pointHom, Category.assoc,
        pointFatJoinCylinder_pointInv, ← Category.assoc, pointCylinderSwap_unswap,
        Category.id_comp, Category.comp_id]
    · rw [← Category.assoc, fatJoinInr_pointHom, Category.assoc, pointFatJoinCylinder_pointInv,
        ← Category.assoc, leftCylinderEndpoint_pointCylinderUnswap, Category.assoc,
        show lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) =
          (SSet.ι₁ : (Δ[0] : SSet.{u}) ⊗ T ⟶ _) from rfl,
        ι₁_fatJoinCylinder, ← Category.assoc, CartesianMonoidalCategory.lift_snd,
        Category.id_comp, Category.comp_id]
  inv_hom_id := by
    apply pushout.hom_ext
    · change pointFatJoinCylinder T ≫ fatJoinPointInv T ≫ fatJoinPointHom T =
        pointFatJoinCylinder T ≫ 𝟙 _
      rw [← Category.assoc, pointFatJoinCylinder_pointInv, Category.assoc,
        fatJoinCylinder_pointHom, ← Category.assoc, pointCylinderUnswap_swap, Category.id_comp,
        Category.comp_id]
    · change pointFatJoinPoint T ≫ fatJoinPointInv T ≫ fatJoinPointHom T =
        pointFatJoinPoint T ≫ 𝟙 _
      rw [← Category.assoc, pointFatJoinPoint_pointInv, Category.comp_id, fatJoinInl_pointHom]

@[reassoc (attr := simp)]
theorem fatJoinInl_fatJoinPointIso_hom :
    fatJoinInl Δ[0] T ≫ (fatJoinPointIso T).hom =
      pointFatJoinPoint T :=
  fatJoinInl_pointHom T

@[reassoc (attr := simp)]
theorem fatJoinCylinder_fatJoinPointIso_hom :
    fatJoinCylinder Δ[0] T ≫ (fatJoinPointIso T).hom =
      lift (snd _ _) (fst _ _ ≫ snd _ _) ≫ pointFatJoinCylinder T :=
  fatJoinCylinder_pointHom T

@[reassoc (attr := simp)]
theorem fatJoinInr_fatJoinPointIso_hom :
    fatJoinInr Δ[0] T ≫ (fatJoinPointIso T).hom =
      leftCylinderEndpoint 1 T ≫ pointFatJoinCylinder T :=
  fatJoinInr_pointHom T

variable {T} in
/-- The identification `Δ⁰ ⋄ T ≅ pointFatJoin T` is natural in `T`. -/
@[reassoc]
theorem fatJoinPointIso_naturality {U : SSet.{u}} (f : T ⟶ U) :
    fatJoin.map (𝟙 Δ[0]) f ≫ (fatJoinPointIso U).hom =
      (fatJoinPointIso T).hom ≫ pointFatJoinMap f := by
  apply fatJoin.hom_ext
  · simp [pointFatJoinMap_onPoint]
  · rw [fatJoin.cylinder_map_assoc, fatJoinCylinder_fatJoinPointIso_hom,
      fatJoinCylinder_fatJoinPointIso_hom_assoc, pointFatJoinMap_onCylinder,
      ← Category.assoc, ← Category.assoc]
    congr 1
  · rw [fatJoin.inr_map_assoc, fatJoinInr_fatJoinPointIso_hom,
      fatJoinInr_fatJoinPointIso_hom_assoc, pointFatJoinMap_onCylinder, ← Category.assoc,
      ← Category.assoc]
    congr 1

/-- On the point cylinder, the general cylinder comparison is the shared prefix collapse. -/
theorem pointCylinderSwap_cylinderToPrefixJoin :
    lift (snd _ _) (fst _ _ ≫ snd _ _) ≫ cylinderToPrefixJoin T =
      fatJoinCylinderComparison Δ[0] T := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨p, y⟩, τ⟩
  let top := SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))
  let ŷ := SSet.yonedaEquiv.symm y
  have hmap : LeanFormalizations.Quasicategories.cylinderToPrefixPointJoin n ≫
      (sharedJoin).map (𝟙 (Δ[0] : SSet.{u}) ×ₘ ŷ) =
      cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) ≫ (sharedJoin).map (SSet.yonedaEquiv.symm p ×ₘ ŷ) := by
    have h := cylinderToJoinBlocks_postcomp.{u}
      (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) (𝟙 ⦋n⦌)
    simp only [Category.id_comp, CategoryTheory.Functor.map_id] at h
    rw [show SSet.yonedaEquiv.symm p = SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) ≫
        𝟙 _ from toPoint_ext _ _,
      show ŷ = 𝟙 _ ≫ ŷ from (Category.id_comp _).symm, sharedJoin_map_comp, ← Category.assoc]
    exact congrArg (· ≫ _) h.symm
  have hnat := LeanFormalizations.Quasicategories.cylinderToPrefixJoin_naturality ŷ
  rw [LeanFormalizations.Quasicategories.cylinderToPrefixJoin_stdSimplex] at hnat
  let pr : ((Δ[1] : SSet.{u}) ⊗ Δ[n]) _⦋n⦌ := (τ, top)
  have he : (cylinderToPrefixJoin T).app _
      (τ, (SSet.yonedaEquiv.symm y).app _ (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))) =
      (cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) ≫
        (sharedJoin).map (SSet.yonedaEquiv.symm p ×ₘ SSet.yonedaEquiv.symm y)).app _
        (τ, SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (hnat.trans hmap) (op ⦋n⦌)) pr
  rw [SSet.yonedaEquiv_symm_app_id] at he
  exact he

/-- **The cylinder comparison lies over `Δ¹`.** Followed by the projection
`X ⋆ Y ⟶ Δ⁰ ⋆ Δ⁰ ≅ Δ¹`, it is the projection of the cylinder `X × Y × Δ¹` to `Δ¹`. -/
theorem fatJoinCylinderComparison_comp_projection (X Y : SSet.{u}) :
    fatJoinCylinderComparison X Y ≫
        simplicialJoinBifunctor.map
          (SSet.stdSimplex.isTerminalObj₀.from X ×ₘ SSet.stdSimplex.isTerminalObj₀.from Y) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom =
      snd _ _ := by
  let e := (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom
  let w := (SSet.stdSimplex.isTerminalObj₀.from X ⊗ₘ SSet.stdSimplex.isTerminalObj₀.from Y) ▷ Δ[1]
  have h₁ := fatJoinCylinderComparison_naturality (SSet.stdSimplex.isTerminalObj₀.from X)
    (SSet.stdSimplex.isTerminalObj₀.from Y)
  have h₂ := pointCylinderSwap_cylinderToPrefixJoin (Δ[0] : SSet.{u})
  rw [LeanFormalizations.Quasicategories.cylinderToPrefixJoin_stdSimplex] at h₂
  have h₃ : w ≫ lift (snd _ _) (fst _ _ ≫ snd _ _) ≫ fst (Δ[1] : SSet.{u}) Δ[0] = snd _ _ := by
    simp [w]
  calc _ = (w ≫ fatJoinCylinderComparison Δ[0] Δ[0]) ≫ e :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ e) h₁.symm)
    _ = w ≫ lift (snd _ _) (fst _ _ ≫ snd _ _) ≫
          LeanFormalizations.Quasicategories.cylinderToPrefixPointJoin 0 ≫ e :=
        (congrArg (fun z ↦ (w ≫ z) ≫ e) h₂.symm).trans (by simp only [Category.assoc])
    _ = _ := by
      rw [LeanFormalizations.Quasicategories.cylinderToPrefixPointJoin_zero_comp_std]
      exact h₃

/-- **The projection `p : X ⋄ Y ⟶ Δ¹`** of HTT p. 240: constant at the vertex `0` on `X`,
constant at the vertex `1` on `Y`, and the projection to `Δ¹` on the cylinder `X × Y × Δ¹`. -/
def fatJoinProjection (X Y : SSet.{u}) : fatJoin X Y ⟶ Δ[1] :=
  fatJoin.desc (SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm 0)) (snd _ _)
    (SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm 1)) (by simp) (by simp)

@[reassoc (attr := simp)]
theorem fatJoinInl_projection (X Y : SSet.{u}) :
    fatJoinInl X Y ≫ fatJoinProjection X Y = SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm 0) :=
  fatJoin.inl_desc _ _ _ _ _

@[reassoc (attr := simp)]
theorem fatJoinCylinder_projection (X Y : SSet.{u}) :
    fatJoinCylinder X Y ≫ fatJoinProjection X Y = snd _ _ :=
  fatJoin.cylinder_desc _ _ _ _ _

@[reassoc (attr := simp)]
theorem fatJoinInr_projection (X Y : SSet.{u}) :
    fatJoinInr X Y ≫ fatJoinProjection X Y = SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm 1) :=
  fatJoin.inr_desc _ _ _ _ _

/-- **The comparison lies over `Δ¹`.** Followed by the projection `X ⋆ Y ⟶ Δ⁰ ⋆ Δ⁰ ≅ Δ¹`, the
comparison `X ⋄ Y ⟶ X ⋆ Y` is the projection `fatJoinProjection`. -/
theorem fatJoinComparison_comp_projection (X Y : SSet.{u}) :
    fatJoinComparison X Y ≫
        simplicialJoinBifunctor.map
          (SSet.stdSimplex.isTerminalObj₀.from X ×ₘ SSet.stdSimplex.isTerminalObj₀.from Y) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom =
      fatJoinProjection X Y := by
  let e := (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom
  have hl : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ e =
      SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm 0) := by
    refine (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl.{u} 0 0).trans ?_
    apply SSet.yonedaEquiv.injective
    ext i
    fin_cases i
    rfl
  have hr : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ e =
      SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm 1) := by
    refine (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr.{u} 0 0).trans ?_
    apply SSet.yonedaEquiv.injective
    ext i
    fin_cases i
    rfl
  apply fatJoin.hom_ext
  · rw [fatJoinInl_comparison_assoc, fatJoinInl_projection]
    have h := simplicialJoinInl_naturality (SSet.stdSimplex.isTerminalObj₀.from X)
      (SSet.stdSimplex.isTerminalObj₀.from Y) =≫ e
    exact (Category.assoc _ _ _).symm.trans
      (h.trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hl).trans rfl)))
  · rw [fatJoinCylinder_comparison_assoc, fatJoinCylinder_projection]
    exact fatJoinCylinderComparison_comp_projection X Y
  · rw [fatJoinInr_comparison_assoc, fatJoinInr_projection]
    have h := simplicialJoinInr_naturality (SSet.stdSimplex.isTerminalObj₀.from X)
      (SSet.stdSimplex.isTerminalObj₀.from Y) =≫ e
    exact (Category.assoc _ _ _).symm.trans
      (h.trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hr).trans rfl)))

/-- **The comparison at a point.** Under `fatJoinPointIso`, the comparison `Δ⁰ ⋄ T ⟶ Δ⁰ ⋆ T`
is the shared `pointFatJoinComparison`. -/
theorem fatJoinPointIso_hom_comp_pointFatJoinComparison :
    (fatJoinPointIso T).hom ≫ pointFatJoinComparison T = fatJoinComparison Δ[0] T := by
  apply fatJoin.hom_ext
  · have h : fatJoinInl Δ[0] T ≫ (fatJoinPointIso T).hom ≫ pointFatJoinComparison T =
        simplicialJoinInl Δ[0] T := by
      rw [fatJoinInl_fatJoinPointIso_hom_assoc]
      exact LeanFormalizations.Quasicategories.pointFatJoinComparison_onPoint T
    exact h.trans (fatJoinInl_comparison Δ[0] T).symm
  · have h : fatJoinCylinder Δ[0] T ≫ (fatJoinPointIso T).hom ≫ pointFatJoinComparison T =
        fatJoinCylinderComparison Δ[0] T := by
      rw [fatJoinCylinder_fatJoinPointIso_hom_assoc,
        LeanFormalizations.Quasicategories.pointFatJoinComparison_onCylinder]
      exact pointCylinderSwap_cylinderToPrefixJoin T
    exact h.trans (fatJoinCylinder_comparison Δ[0] T).symm
  · have h : fatJoinInr Δ[0] T ≫ (fatJoinPointIso T).hom ≫ pointFatJoinComparison T =
        simplicialJoinInr Δ[0] T := by
      rw [fatJoinInr_fatJoinPointIso_hom_assoc,
        LeanFormalizations.Quasicategories.pointFatJoinComparison_onCylinder]
      exact LeanFormalizations.Quasicategories.leftCylinderEndpoint_one_cylinderToPrefixJoin T
    exact h.trans (fatJoinInr_comparison Δ[0] T).symm

/-- **HTT Proposition 4.2.1.2 for `X = Δ⁰`**, transported from the shared
`categoricalEquivalences_pointFatJoinComparison` along `fatJoinPointIso`. -/
theorem categoricalEquivalences_fatJoinComparison_point :
    SSet.categoricalEquivalences (fatJoinComparison Δ[0] T) := by
  rw [← fatJoinPointIso_hom_comp_pointFatJoinComparison]
  exact SSet.categoricalEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _)
    (LeanFormalizations.Quasicategories.categoricalEquivalences_pointFatJoinComparison T)

end Point

section Invariance

variable {X Y X' Y' : SSet.{u}}

private theorem mono_ι₀ (A : SSet.{u}) : Mono (SSet.ι₀ : A ⟶ A ⊗ Δ[1]) :=
  mono_of_mono_fac (SSet.ι₀_fst A)

/-- The first gluing mapped to `X × (Δ⁰ ⋆ Y)`: the cylinder by the shared prefix collapse,
and `X` to the cone point. -/
private def fatJoinLowerToCone (X Y : SSet.{u}) :
    fatJoinLower X Y ⟶ X ⊗ LeanFormalizations.Quasicategories.simplicialJoin Δ[0] Y :=
  pushout.desc
    (lift (fst _ _ ≫ fst X Y) (lift (snd _ _) (fst _ _ ≫ snd X Y) ≫ cylinderToPrefixJoin Y))
    (lift (𝟙 X) (toPoint X ≫ LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] Y)) (by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · have h : SSet.ι₀ ≫ lift (snd _ _) (fst _ _ ≫ snd X Y) =
            snd X Y ≫ leftCylinderEndpoint 0 Y := by
          apply CartesianMonoidalCategory.hom_ext <;>
            simp [leftCylinderEndpoint]
        simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
        rw [reassoc_of% h,
          LeanFormalizations.Quasicategories.leftCylinderEndpoint_zero_cylinderToPrefixJoin,
          ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ _) (toPoint_ext _ _))

private theorem fatJoinUpperEnd_toCone (X Y : SSet.{u}) :
    fatJoinUpperEnd X Y ≫ fatJoinLowerToCone X Y =
      lift (fst X Y) (snd X Y ≫ LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] Y) := by
  have h : SSet.ι₁ ≫ lift (snd _ _) (fst _ _ ≫ snd X Y) =
      snd X Y ≫ leftCylinderEndpoint 1 Y := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [leftCylinderEndpoint]
  apply CartesianMonoidalCategory.hom_ext
  · simp [fatJoinUpperEnd, fatJoinLowerToCone]
  · simp only [fatJoinUpperEnd, fatJoinLowerToCone, Category.assoc, pushout.inl_desc_assoc,
      CartesianMonoidalCategory.lift_snd]
    rw [reassoc_of% h,
      LeanFormalizations.Quasicategories.leftCylinderEndpoint_one_cylinderToPrefixJoin]

/-- The upper end of the cylinder stays a monomorphism after the first gluing. This makes the
second gluing of HTT Definition 4.2.1.1 a pushout along a monomorphism. -/
instance mono_fatJoinUpperEnd (X Y : SSet.{u}) : Mono (fatJoinUpperEnd X Y) := by
  have : Mono (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Y) := by
    let i := initial.to (Δ[0] : SSet.{u})
    have := LeanFormalizations.Quasicategories.isIso_simplicialJoinInr_initial Y
    have := LeanFormalizations.Quasicategories.simplicialJoin_map_mono i (𝟙 Y)
    have h := LeanFormalizations.Quasicategories.simplicialJoinInr_naturality i (𝟙 Y)
    rw [Category.id_comp] at h
    rw [← h]
    infer_instance
  have : Mono (lift (fst X Y)
      (snd X Y ≫ LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] Y)) := ⟨fun a b h ↦ by
    apply CartesianMonoidalCategory.hom_ext
    · simpa using congrArg (· ≫ fst _ _) h
    · have h' := congrArg (· ≫ snd _ _) h
      simp only [Category.assoc, CartesianMonoidalCategory.lift_snd] at h'
      exact (cancel_mono _).1 (by simpa only [Category.assoc] using h')⟩
  exact mono_of_mono_fac (fatJoinUpperEnd_toCone X Y)

/-- Categorical equivalences of the factors induce one on the first gluing. -/
theorem categoricalEquivalences_fatJoinLower_map {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : SSet.categoricalEquivalences f) (hg : SSet.categoricalEquivalences g) :
    SSet.categoricalEquivalences (fatJoinLower.map f g) := by
  have := mono_ι₀ (X ⊗ Y)
  have := mono_ι₀ (X' ⊗ Y')
  exact SSet.categoricalEquivalences_pushout_map_of_mono_left _ _ _ _ _ _ _
    (SSet.ι₀_comp _) (CartesianMonoidalCategory.tensorHom_fst f g).symm
    (hf.tensorHom hg) ((hf.tensorHom hg).whiskerRight _) hf

/-- **The remark after HTT Definition 4.2.1.1**, for the shared `SSet.categoricalEquivalences`:
categorical equivalences `X ⟶ X'` and `Y ⟶ Y'` induce a categorical equivalence
`X ⋄ Y ⟶ X' ⋄ Y'`. Both gluings are pushouts along monomorphisms, the ends of the cylinder, so
left properness applies. -/
theorem categoricalEquivalences_fatJoin_map {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : SSet.categoricalEquivalences f) (hg : SSet.categoricalEquivalences g) :
    SSet.categoricalEquivalences (fatJoin.map f g) :=
  SSet.categoricalEquivalences_pushout_map_of_mono_left _ _ _ _ _ _ _
    (fatJoinUpperEnd_map f g) (CartesianMonoidalCategory.tensorHom_snd f g).symm
    (hf.tensorHom hg) (categoricalEquivalences_fatJoinLower_map hf hg) hg

/-- The conclusion of `categoricalEquivalences_fatJoin_map` in the sense of HTT
Definition 1.1.5.14, through one direction of HTT Proposition 2.2.5.8. The hypotheses remain
the shared test; the printed hypotheses need the converse direction. -/
theorem isCategoricalEquivalence_fatJoin_map {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : SSet.categoricalEquivalences f) (hg : SSet.categoricalEquivalences g) :
    SimplicialMap.IsCategoricalEquivalence (fatJoin.map f g) :=
  SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (categoricalEquivalences_fatJoin_map hf hg)

end Invariance

end

end HigherToposTheory

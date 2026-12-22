module

public import HigherToposTheory.Chapter5.CollageAdjunctionComparison
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter7.LeftAdjointableSquares

import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import all HigherToposTheory.Chapter7.LeftAdjointableSquares

/-!
# Homotopy categories of an interval correspondence

Let `M` be a correspondence over the walking arrow whose endpoints are the strict fibers, as in
HTT Definition 5.2.2.1 (April 2017). A functor `f` associated to `M` on the left represents the
mixed morphisms in the homotopy category of the total space, and so does a functor `g` associated to
`M` on the right. This gives an adjunction between `hf` and `hg` which is characterized by the
cylinders of `f` and `g`. The strict fibers themselves are treated in
`HigherToposTheory.correspondenceHomotopyAdjunction`; here the endpoints are only isomorphic to
them, as for the collage of HTT Proposition 5.2.4.6.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.CollageComparison
open scoped Simplicial

universe u v₁ v₂ u₁ u₂

namespace HigherToposTheory.IntervalCorrespondence

noncomputable section

/-- Passage to homotopy categories respects composition; the components are identities. -/
def mapHomotopyCategoryCompIso {X Y Z : SSet.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) :
    mapHomotopyCategory (a ≫ b) ≅ mapHomotopyCategory a ⋙ mapHomotopyCategory b :=
  Truncated.HomotopyCategory.mkNatIso (fun _ ↦ Iso.refl _)
    fun _ _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

private theorem mapHomotopyCategory_comp_map {X Y Z : SSet.{u}} (a : X ⟶ Y) (b : Y ⟶ Z)
    {x y : X _⦋0⦌} (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    (mapHomotopyCategory (a ≫ b)).map φ =
      (mapHomotopyCategory b).map ((mapHomotopyCategory a).map φ) :=
  (Category.comp_id _).symm.trans
    (((mapHomotopyCategoryCompIso a b).hom.naturality φ).trans (Category.id_comp _))

variable {C D : SSet.{u}} {M : IntervalCorrespondence C D}

namespace Cylinder

variable {K : SSet.{u}} {left right : K ⟶ M.total}

/-- A cylinder is a homotopy between its two ends. -/
def homotopy (H : M.Cylinder left right) : SSet.Homotopy left right where
  h := H.hom
  h₀ := H.atSource
  h₁ := H.atTarget
  rel := ((Subcomplex.isInitialBot (X := K)).isInitialObj
    (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _

/-- The component of a cylinder at a vertex. -/
def edge (H : M.Cylinder left right) (x : K _⦋0⦌) :
    M.total.Edge (left.app (op ⦋0⦌) x) (right.app (op ⦋0⦌) x) :=
  Edge.ofSimplicialObjectHomotopy H.homotopy.toSimplicialObjectHomotopy x

theorem yonedaEquiv_symm_edge (H : M.Cylinder left right) (x : K _⦋0⦌) :
    SSet.yonedaEquiv.symm (H.edge x).edge = intervalEdge x ≫ H.hom :=
  simplicialHomotopy_component_yoneda H.homotopy x

/-- The natural transformation which a cylinder induces on homotopy categories. -/
def homotopyTrans [M.total.Quasicategory] (H : M.Cylinder left right) :
    mapHomotopyCategory left ⟶ mapHomotopyCategory right :=
  homotopyNatTransOfHomotopy H.homotopy

@[simp]
theorem homotopyTrans_app [M.total.Quasicategory] (H : M.Cylinder left right) (x : K _⦋0⦌) :
    H.homotopyTrans.app (HomotopyCategory.mk x) = HomotopyCategory.homMk (H.edge x) := by
  rfl

end Cylinder

variable [M.total.Quasicategory]

/-- The transformation of homotopy categories given by a cylinder of a left associated functor. -/
def leftHomotopyTrans {f : C ⟶ D} (H : M.Cylinder M.sourceInclusion (f ≫ M.targetInclusion)) :
    mapHomotopyCategory M.sourceInclusion ⟶
      mapHomotopyCategory f ⋙ mapHomotopyCategory M.targetInclusion :=
  H.homotopyTrans ≫ (mapHomotopyCategoryCompIso _ _).hom

theorem leftHomotopyTrans_app {f : C ⟶ D}
    (H : M.Cylinder M.sourceInclusion (f ≫ M.targetInclusion)) (x : C _⦋0⦌) :
    (leftHomotopyTrans H).app (HomotopyCategory.mk x) = HomotopyCategory.homMk (H.edge x) :=
  Category.comp_id _

/-- The transformation of homotopy categories given by a cylinder of a right associated functor. -/
def rightHomotopyTrans {g : D ⟶ C} (H : M.Cylinder (g ≫ M.sourceInclusion) M.targetInclusion) :
    mapHomotopyCategory g ⋙ mapHomotopyCategory M.sourceInclusion ⟶
      mapHomotopyCategory M.targetInclusion :=
  (mapHomotopyCategoryCompIso _ _).inv ≫ H.homotopyTrans

theorem rightHomotopyTrans_app {g : D ⟶ C}
    (H : M.Cylinder (g ≫ M.sourceInclusion) M.targetInclusion) (y : D _⦋0⦌) :
    (rightHomotopyTrans H).app (HomotopyCategory.mk y) = HomotopyCategory.homMk (H.edge y) :=
  Category.id_comp _

private theorem bijective_map_of_isIso {X Y : SSet.{u}} (e : X ⟶ Y) [IsIso e]
    (x y : X.HomotopyCategory) :
    Function.Bijective fun φ : x ⟶ y ↦ (mapHomotopyCategory e).map φ := by
  let E := Cat.equivOfIso (SSet.hoFunctor.mapIso (asIso e))
  have : (mapHomotopyCategory e).IsEquivalence := inferInstanceAs E.functor.IsEquivalence
  exact (Functor.FullyFaithful.ofFullyFaithful (mapHomotopyCategory e)).map_bijective x y

theorem representsLeft [IsIso M.target] [InnerFibration M.projection] {f : C ⟶ D}
    (H : M.Cylinder M.sourceInclusion (f ≫ M.targetInclusion))
    (hH : ∀ x : C _⦋0⦌, IsCocartesianEdge M.projection (intervalEdge x ≫ H.hom)) :
    RepresentsLeft (leftHomotopyTrans H) := by
  intro x y
  induction x using HomotopyCategory.rec with | mk x
  induction y using HomotopyCategory.rec with | mk y
  have h := (bijective_precomp_cocartesianEdge M.projection
    (x := M.source.app (op ⦋0⦌) x) (y := M.target.app (op ⦋0⦌) (f.app (op ⦋0⦌) x)) (H.edge x)
    ((H.yonedaEquiv_symm_edge x).symm ▸ hH x)
    (M.target.app (op ⦋0⦌) y)).comp (bijective_map_of_isIso M.target
      (HomotopyCategory.mk (f.app (op ⦋0⦌) x)) (HomotopyCategory.mk y))
  convert! h using 1
  funext φ
  exact congrArg₂ (· ≫ ·) (leftHomotopyTrans_app H x)
    (mapHomotopyCategory_comp_map M.target _ (x := f.app (op ⦋0⦌) x) φ)

theorem representsRight [IsIso M.source] [InnerFibration M.projection] {g : D ⟶ C}
    (H : M.Cylinder (g ≫ M.sourceInclusion) M.targetInclusion)
    (hH : ∀ y : D _⦋0⦌, IsCartesianEdge M.projection (intervalEdge y ≫ H.hom)) :
    RepresentsRight (rightHomotopyTrans H) := by
  intro x y
  induction x using HomotopyCategory.rec with | mk x
  induction y using HomotopyCategory.rec with | mk y
  have h := (bijective_postcomp_cartesianEdge M.projection
    (x := M.source.app (op ⦋0⦌) (g.app (op ⦋0⦌) y)) (y := M.target.app (op ⦋0⦌) y) (H.edge y)
    ((H.yonedaEquiv_symm_edge y).symm ▸ hH y)
    (M.source.app (op ⦋0⦌) x)).comp (bijective_map_of_isIso M.source
      (HomotopyCategory.mk x) (HomotopyCategory.mk (g.app (op ⦋0⦌) y)))
  convert! h using 1
  funext φ
  exact congrArg₂ (· ≫ ·) (mapHomotopyCategory_comp_map M.source _ (y := g.app (op ⦋0⦌) y) φ)
    (rightHomotopyTrans_app H y)

/-- Comparison of the two functors associated to a correspondence with an adjunction `L ⊣ R`. The
input is a functor `Ψ` on the homotopy category of the total space which restricts to `k ⋙ L` on the
source and to `m` on the target, for equivalences `k` and `m`, and which is bijective on mixed
morphisms. Then `hf` corresponds to `L` and `hg` to `R`, compatibly with the adjunctions. -/
theorem exists_homotopyCategory_comparison [IsIso M.source] [IsIso M.target]
    [InnerFibration M.projection] {A' : Type u₁} [Category.{v₁} A'] {B' : Type u₂}
    [Category.{v₂} B'] {k : C.HomotopyCategory ⥤ A'} {m : D.HomotopyCategory ⥤ B'}
    [k.IsEquivalence] [m.IsEquivalence] {L : A' ⥤ B'} {R : B' ⥤ A'} (adj : L ⊣ R)
    {Ψ : M.total.HomotopyCategory ⥤ B'} (σ : k ⋙ L ≅ mapHomotopyCategory M.sourceInclusion ⋙ Ψ)
    (τ : mapHomotopyCategory M.targetInclusion ⋙ Ψ ≅ m)
    (hΨ : ∀ x y, Function.Bijective fun φ : (mapHomotopyCategory M.sourceInclusion).obj x ⟶
      (mapHomotopyCategory M.targetInclusion).obj y ↦ Ψ.map φ)
    {f : C ⟶ D} {g : D ⟶ C} (hf : M.IsAssociatedLeft f) (hg : M.IsAssociatedRight g) :
    ∃ (α : k ⋙ L ≅ mapHomotopyCategory f ⋙ m) (β : mapHomotopyCategory g ⋙ k ≅ m ⋙ R)
      (B : mapHomotopyCategory f ⊣ mapHomotopyCategory g),
      ∀ (x) (y) (φ : (mapHomotopyCategory f).obj x ⟶ y),
        adj.homEquiv _ _ (α.hom.app x ≫ m.map φ) = k.map (B.homEquiv x y φ) ≫ β.hom.app y := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨J, hJ⟩ := hg
  have hl := representsLeft K hK
  have hr := representsRight J hJ
  have := isIso_leftTrans σ τ hΨ hl
  have := isIso_rightTrans σ τ hΨ adj hr
  exact ⟨asIso (leftTrans σ τ _), asIso (rightTrans σ τ adj _),
    CollageComparison.adjunction hl hr, fun _ _ φ ↦ homEquiv_leftTrans σ τ adj hl hr φ⟩

end

end HigherToposTheory.IntervalCorrespondence

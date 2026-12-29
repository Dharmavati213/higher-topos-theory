module

public import HigherToposTheory.Chapter4.LastVertexMap
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices

/-!
# Weak equivalences detected by strict simplex pullbacks

The category of simplices of the pullback over a simplex of the target is
equivalent to the costructured arrow category for the induced functor on
simplex categories. The dual of Quillen's Theorem A and the last-vertex maps
give the weak homotopy equivalence of the original simplicial sets.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def simplexPullbackToComma {X Y : SSet.{u}} (p : X ⟶ Y) (s : CategoryOfSimplices Y) :
    CategoryOfSimplices (pullback p s.simplex) ⥤ CostructuredArrow (CategoryOfSimplices.map p) s where
  obj a := CostructuredArrow.mk
    (CategoryOfSimplices.homMk (a.simplex ≫ pullback.snd p s.simplex) (by
      rw [Category.assoc, ← pullback.condition]
      rfl) :
      (CategoryOfSimplices.map p).obj (CategoryOfSimplices.mk (a.simplex ≫ pullback.fst p s.simplex)) ⟶ s)
  map {a b} f := CostructuredArrow.homMk
    (CategoryOfSimplices.homMk f.hom.left (by
      change f.hom.left ≫ (b.simplex ≫ pullback.fst p s.simplex) =
        a.simplex ≫ pullback.fst p s.simplex
      rw [← Category.assoc, CategoryOfSimplices.w])) (by
      apply CategoryOfSimplices.hom_ext
      change f.hom.left ≫ b.simplex ≫ pullback.snd p s.simplex =
        a.simplex ≫ pullback.snd p s.simplex
      rw [← Category.assoc, CategoryOfSimplices.w])
  map_id _ := by
    apply CostructuredArrow.hom_ext
    rfl
  map_comp _ _ := by
    apply CostructuredArrow.hom_ext
    rfl

private theorem simplexPullbackToComma_equivalence {X Y : SSet.{u}} (p : X ⟶ Y)
    (s : CategoryOfSimplices Y) : (simplexPullbackToComma p s).IsEquivalence := by
  let F := simplexPullbackToComma p s
  have : F.Full := ⟨fun {a b} f ↦ ⟨CategoryOfSimplices.homMk f.left.hom.left (by
    apply pullback.hom_ext
    · change (f.left.hom.left ≫ b.simplex) ≫ pullback.fst p s.simplex =
        a.simplex ≫ pullback.fst p s.simplex
      rw [Category.assoc]
      exact CategoryOfSimplices.w f.left
    · have h := congrArg (fun g ↦ g.hom.left) (CostructuredArrow.w f)
      change (f.left.hom.left ≫ b.simplex) ≫ pullback.snd p s.simplex =
        a.simplex ≫ pullback.snd p s.simplex
      rw [Category.assoc]
      exact h), by apply CostructuredArrow.hom_ext; rfl⟩⟩
  have : F.Faithful := ⟨fun h ↦ CategoryOfSimplices.hom_ext
    (congrArg (fun f ↦ f.left.hom.left) h)⟩
  have : F.EssSurj := ⟨fun b ↦ by
    let a := CategoryOfSimplices.mk (pullback.lift b.left.simplex b.hom.hom.left
      (CategoryOfSimplices.w b.hom).symm)
    have h1 : a.simplex ≫ pullback.fst p s.simplex = b.left.simplex := pullback.lift_fst _ _ _
    have h2 : a.simplex ≫ pullback.snd p s.simplex = b.hom.hom.left := pullback.lift_snd _ _ _
    refine ⟨a, ⟨CostructuredArrow.isoMk
      ⟨CategoryOfSimplices.homMk (𝟙 _) ((Category.id_comp _).trans h1.symm),
       CategoryOfSimplices.homMk (𝟙 _) ((Category.id_comp _).trans h1),
       CategoryOfSimplices.hom_ext (Category.id_comp _),
       CategoryOfSimplices.hom_ext (Category.id_comp _)⟩ ?_⟩⟩
    apply CategoryOfSimplices.hom_ext
    change (𝟙 _) ≫ b.hom.hom.left = a.simplex ≫ pullback.snd p s.simplex
    rw [Category.id_comp, h2]⟩
  exact ⟨inferInstanceAs F.Faithful, inferInstanceAs F.Full, inferInstanceAs F.EssSurj⟩

/-- A map whose strict pullback over every standard simplex is weakly
contractible is a weak homotopy equivalence. -/
theorem simplicialGeometricWeakEquivalences_of_simplexPullbacks {X Y : SSet.{u}} (p : X ⟶ Y)
    (h : ∀ (n : ℕ) (s : (Δ[n] : SSet.{u}) ⟶ Y), IsWeaklyContractible (pullback p s)) :
    simplicialGeometricWeakEquivalences p := by
  have hNerve := simplicialGeometricWeakEquivalences_nerveMap_of_isWeaklyContractible_nerve_costructuredArrow
    (CategoryOfSimplices.map p) fun s ↦ by
      have := simplexPullbackToComma_equivalence p s
      exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
        (simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence (simplexPullbackToComma p s))).1
        ((isWeaklyContractible_nerve_categoryOfSimplices_iff _).2 (h s.dim s.simplex))
  have h₁ := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hNerve
  have h₂ := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
    (simplicialGeometricWeakEquivalences_categoryOfSimplicesLastVertex X)
  have h₃ := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
    (simplicialGeometricWeakEquivalences_categoryOfSimplicesLastVertex Y)
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map p).2
  have hc := congrArg toKanHomotopyCategory.map (categoryOfSimplicesLastVertex_naturality p)
  simp only [Functor.map_comp] at hc
  have : IsIso (toKanHomotopyCategory.map (categoryOfSimplicesLastVertex X) ≫
      toKanHomotopyCategory.map p) := hc ▸ inferInstance
  exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map (categoryOfSimplicesLastVertex X)) _

end

end HigherToposTheory

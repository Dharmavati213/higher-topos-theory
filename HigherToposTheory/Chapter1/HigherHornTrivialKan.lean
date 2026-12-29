module

public import HigherToposTheory.Chapter1.GeometricKanComparison
public import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherToposTheory.Chapter1.HomotopyGroupoids
import HigherToposTheory.Chapter1.KanComplexes
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.KanQuillenCriterion

/-!
# Recovering the one-dimensional Kan lifts

[HTT Lemma 6.1.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=555),
April 2017, printed pp. 537–538. Lifting higher horns over a Kan complex
first makes the domain a Kan complex. The geometric weak equivalence then
induces an equivalence of homotopy categories. Fullness lifts the homotopy
class of each edge between the prescribed vertices, and a relative outer
2-horn changes the lifted edge to one with the exact required image.
-/

public section

open CategoryTheory Opposite SSet MorphismProperty HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

private theorem liftOneHornOfVertexInjective {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : Function.Injective (f.app (op ⦋0⦌)))
    (hEdge : Function.Surjective (f.app (op ⦋1⦌))) (i : Fin 2) :
    HasLiftingProperty (horn 1 i).ι f := by
  constructor
  intro a b sq
  obtain ⟨e, he⟩ := hEdge (yonedaEquiv b)
  let l : (Δ[1] : SSet.{u}) ⟶ X := yonedaEquiv.symm e
  have hlf : l ≫ f = b := by
    apply yonedaEquiv.injective
    simpa only [yonedaEquiv_comp, l, Equiv.apply_symm_apply] using he
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := hlf }⟩⟩
  apply horn.hom_ext'
  intro j hj
  apply yonedaEquiv.injective
  apply hf
  rw [← yonedaEquiv_comp, ← yonedaEquiv_comp]
  simp only [Category.assoc, hlf, sq.w, horn.ι_ι_assoc]

private theorem kanComplexOfHigherHornLifts {X Y : SSet.{u}} [Y.KanComplex] (f : X ⟶ Y)
    (h : ∀ (n : ℕ) (i : Fin (n + 3)), HasLiftingProperty (horn (n + 2) i).ι f) :
    X.KanComplex := by
  apply (kanComplex_iff_hornFilling X).2
  intro n i a
  cases n with
  | zero =>
    obtain ⟨k, hk⟩ := exists_ne i
    let x := yonedaEquiv (horn.ι i k hk ≫ a)
    refine ⟨SSet.const x, horn.hom_ext' (fun j hj ↦ ?_)⟩
    have hjk : j = k := by omega
    subst j
    rw [horn.ι_ι_assoc, SSet.comp_const]
    exact yonedaEquiv.injective (SSet.yonedaEquiv_const x)
  | succ n =>
    obtain ⟨b, hb⟩ := (kanComplex_iff_hornFilling Y).1 inferInstance (n + 1) i (a ≫ f)
    let := h n i
    let sq : CommSq a (horn (n + 2) i).ι f b := ⟨hb.symm⟩
    exact ⟨sq.lift, sq.fac_left⟩

private theorem surjectiveEdgesOfHomotopyCategoryFull {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y)
    [F : (mapHomotopyCategory f).Full] (hv : Function.Surjective (f.app (op ⦋0⦌)))
    (hTwo : HasLiftingProperty (horn 2 0).ι f) :
    Function.Surjective (f.app (op ⦋1⦌)) := by
  intro e
  obtain ⟨x, hx⟩ := hv (Y.δ 1 e)
  obtain ⟨y, hy⟩ := hv (Y.δ 0 e)
  let k : Y.Edge (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) :=
    SSet.Edge.mk e hx.symm hy.symm
  let t : (mapHomotopyCategory f).obj (SSet.HomotopyCategory.mk x) ⟶
      (mapHomotopyCategory f).obj (SSet.HomotopyCategory.mk y) :=
    SSet.HomotopyCategory.homMk k
  let a : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y :=
    (mapHomotopyCategory f).preimage t
  let E := (homotopyCategoryIsoEdgeHomotopyCategory X).hom.toFunctor
  obtain ⟨g₀, hg₀⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective (E.map a)
  let g : X.Edge x y := SSet.Edge.ofTruncated g₀
  have hg : SSet.HomotopyCategory.homMk g = a := by
    apply (Cat.equivOfIso (homotopyCategoryIsoEdgeHomotopyCategory X)).functor.map_injective
    change E.map (SSet.HomotopyCategory.homMk g) = E.map a
    rw [homotopyCategoryIsoEdgeHomotopyCategory_hom_map]
    exact hg₀
  have ha : (mapHomotopyCategory f).map a = t := (mapHomotopyCategory f).map_preimage t
  have heq : SSet.HomotopyCategory.homMk k = SSet.HomotopyCategory.homMk (g.map f) :=
    ((congrArg (mapHomotopyCategory f).map hg).trans ha).symm
  have hcomp : SSet.Truncated.HomotopyCategory₂.homMk ((SSet.Edge.id x).map f).toTruncated ≫
      SSet.Truncated.HomotopyCategory₂.homMk k.toTruncated =
      SSet.Truncated.HomotopyCategory₂.homMk (g.map f).toTruncated := by
    have eq := congrArg (homotopyCategoryIsoEdgeHomotopyCategory Y).hom.toFunctor.map heq
    rw [homotopyCategoryIsoEdgeHomotopyCategory_hom_map,
      homotopyCategoryIsoEdgeHomotopyCategory_hom_map] at eq
    rw [SSet.Edge.map_id]
    exact (Category.id_comp _).trans eq
  obtain ⟨l, hl, _⟩ := exists_edge_lift_of_leftTwoHorn f hTwo (SSet.Edge.id x) g k
    (SSet.Edge.CompStruct.ofTruncated (SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac hcomp))
  exact ⟨l.edge, congrArg SSet.Edge.edge hl⟩

/-- HTT Lemma 6.1.2.4. A geometric weak equivalence to a Kan complex is
a trivial Kan fibration if it is bijective on vertices and lifts against
every horn in dimensions at least two. -/
theorem trivialKanFibrations_of_bijective_vertices_of_higher_horn_lifts
    {X Y : SSet.{u}} [Y.KanComplex] (f : X ⟶ Y)
    (hv : Function.Bijective (f.app (op ⦋0⦌)))
    (h : ∀ (n : ℕ) (i : Fin (n + 3)), HasLiftingProperty (horn (n + 2) i).ι f)
    (hf : simplicialGeometricWeakEquivalences f) :
    trivialKanFibrations f := by
  have : X.KanComplex := kanComplexOfHigherHornLifts f h
  have hCat : categoricalEquivalences f :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan f).2
      ((isIso_toKanHomotopyCategory_map_iff_of_kan f).1
        (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences f hf))
  let : (mapHomotopyCategory f).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences hCat
  have hl : ∀ i : Fin 2, HasLiftingProperty (horn 1 i).ι f :=
    liftOneHornOfVertexInjective hv.injective
      (surjectiveEdgesOfHomotopyCategoryFull f hv.surjective (h 0 0))
  let : Fibration f := (modelCategoryQuillen.fibration_iff f).2 (by
    intro A B g hg
    simp only [modelCategoryQuillen.J, iSup_iff] at hg
    obtain ⟨n, ⟨i⟩⟩ := hg
    cases n with
    | zero => exact hl i
    | succ n => exact h n i)
  change modelCategoryQuillen.I.rlp f
  rw [← SSet.rlp_monomorphisms]
  exact rlp_monomorphisms_of_simplicialGeometricWeakEquivalences f hf

end HigherToposTheory

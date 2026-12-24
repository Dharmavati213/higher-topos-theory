module

public import HigherToposTheory.Chapter5.SmallKanColimitEquivalences
public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import LeanFormalizations.Quasicategories.DiscreteDiagrams
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter1.RealizedKanComparison
import Mathlib.CategoryTheory.Limits.Connected

/-!
# The equality case of HTT Lemma 5.5.4.3

At an uncountable regular cardinal κ for which the cardinal-power condition
allows κ = τ, the printed conclusion can fail. The transition maps below
collapse a two-point discrete space to its first point at each strict increase.
Every κ-small κ-filtered subposet has a greatest stage, so restriction detects
that stage rather than the eventual collapse in the full colimit.

See [Hub #3104](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3104)
for the source discrepancy and its use in HTT Lemma 5.5.4.4.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory.SmallKanColimitEquivalences

noncomputable section

set_option backward.isDefEq.respectTransparency false

section Counterexample

variable (J : Type u) [LinearOrder J]

private abbrev Bit := ULift.{u} Bool
private abbrev Point := PUnit.{u + 1}
private abbrev discreteSpace := SimplicialObject.const (Type u)

private abbrev pointTypes : J ⥤ Type u :=
  (Functor.const J).obj Point

private def collapseTypes : J ⥤ Type u where
  obj _ := Bit
  map {a b} _ := if a = b then 𝟙 _ else ↾fun _ ↦ ⟨false⟩
  map_id a := ite_eq_left rfl
  map_comp {a b c} e g := by
    by_cases hab : a = b
    · subst b
      rw [ite_eq_left rfl, Category.id_comp]
    by_cases hbc : b = c
    · subst c
      rw [ite_eq_left rfl, Category.comp_id]
    have hac : a ≠ c :=
      (lt_trans (lt_of_le_of_ne (leOfHom e) hab) (lt_of_le_of_ne (leOfHom g) hbc)).ne
    rw [ite_eq_right hac, ite_eq_right hab, ite_eq_right hbc]
    rfl

private theorem collapseTypes_map_of_lt {a b : J} (h : a < b) (x : Bit) :
    (collapseTypes J).map (homOfLE h.le) x = ULift.up false := by
  change (if a = b then 𝟙 _ else ↾fun _ ↦ ⟨false⟩ : Bit ⟶ Bit) x = _
  rw [ite_eq_right h.ne]
  rfl

private def chooseZero : pointTypes J ⟶ collapseTypes J where
  app _ := ↾fun _ ↦ ⟨false⟩
  naturality a b e := by
    apply ConcreteCategory.hom_ext
    intro x
    have ha : a ≤ b := leOfHom e
    rcases ha.eq_or_lt with rfl | h
    · change (ULift.up false : Bit) =
        (if a = a then 𝟙 _ else ↾fun _ ↦ ⟨false⟩ : Bit ⟶ Bit) (ULift.up false)
      rw [ite_eq_left rfl]
      rfl
    · exact (collapseTypes_map_of_lt J h _).symm

/-- The constant point diagram for the equality-case counterexample. -/
def pointDiagram : J ⥤ SSet.{u} :=
  pointTypes J ⋙ discreteSpace

/-- The discrete two-point diagram, with each strict transition collapsing both
points to the distinguished vertex. -/
def collapseDiagram : J ⥤ SSet.{u} :=
  collapseTypes J ⋙ discreteSpace

/-- The original natural transformation selecting the distinguished vertex. -/
def pointIntoCollapse : pointDiagram J ⟶ collapseDiagram J :=
  Functor.whiskerRight (chooseZero J) discreteSpace

/-- The vertex of the original two-point stage represented by the given Boolean. -/
def collapseVertex (a : J) (x : Bool) : ((collapseDiagram J).obj a) _⦋0⦌ :=
  ULift.up x

/-- The actual transition on vertices after a strict increase sends every
vertex, including the second one, to the first. -/
theorem collapseDiagram_map_vertex {a b : J} (h : a < b)
    (x : ((collapseDiagram J).obj a) _⦋0⦌) :
    ((collapseDiagram J).map (homOfLE h.le)).app (op ⦋0⦌) x = collapseVertex J b false :=
  collapseTypes_map_of_lt J h x

/-- Both original diagrams have small Kan values. -/
theorem pointIntoCollapse_values {κ : Cardinal.{v}} (hκ : Cardinal.aleph0 ≤ κ) (a : J) :
    ((pointDiagram J).obj a).KanComplex ∧ ((collapseDiagram J).obj a).KanComplex ∧
      IsKappaSmall ((pointDiagram J).obj a) κ ∧ IsKappaSmall ((collapseDiagram J).obj a) κ :=
  ⟨kanComplex_const _, kanComplex_const _,
    (isKappaSmall_const_iff Point κ).2 (hasCardinalLT_of_finite _ _ hκ),
    (isKappaSmall_const_iff Bit κ).2 (hasCardinalLT_of_finite _ _ hκ)⟩

private def collapseTypesCocone : Cocone (collapseTypes J) where
  pt := Point
  ι :=
    { app _ := ↾fun _ ↦ PUnit.unit
      naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }

private def isColimit_collapseTypesCocone [Nonempty J] [NoMaxOrder J] :
    IsColimit (collapseTypesCocone J) := by
  let j₀ : J := Classical.choice inferInstance
  have sameLeg (s : Cocone (collapseTypes J)) (a : J) (x : Bit) :
      s.ι.app a x = s.ι.app j₀ (ULift.up false : Bit) := by
    obtain ⟨b, hb⟩ := exists_gt (max a j₀)
    have ha := lt_of_le_of_lt (le_max_left a j₀) hb
    have h₀ := lt_of_le_of_lt (le_max_right a j₀) hb
    have hLeft := ConcreteCategory.congr_hom (s.w (homOfLE ha.le)) x
    have hRight := ConcreteCategory.congr_hom (s.w (homOfLE h₀.le)) (ULift.up false : Bit)
    change s.ι.app b ((collapseTypes J).map (homOfLE ha.le) x) = _ at hLeft
    change s.ι.app b ((collapseTypes J).map (homOfLE h₀.le) (ULift.up false)) = _ at hRight
    rw [collapseTypes_map_of_lt J ha] at hLeft
    rw [collapseTypes_map_of_lt J h₀] at hRight
    exact hLeft.symm.trans hRight
  refine ⟨fun s ↦ ↾fun _ ↦ s.ι.app j₀ (ULift.up false : Bit), ?_, ?_⟩
  · intro s a
    exact ConcreteCategory.hom_ext _ _ fun x ↦ (sameLeg s a x).symm
  · intro s m h
    exact ConcreteCategory.hom_ext _ _ fun x ↦ by
      cases x
      exact ConcreteCategory.congr_hom (h j₀) (ULift.up false : Bit)

/-- The original colimit arrow is an isomorphism when the order is nonempty
and has no greatest stage. -/
theorem isIso_colimMap_pointIntoCollapse [Nonempty J] [NoMaxOrder J] [IsFiltered J] :
    IsIso (colimMap (pointIntoCollapse J)) := by
  let c := discreteSpace.mapCocone (constCocone J (PUnit.{u + 1}))
  let d := discreteSpace.mapCocone (collapseTypesCocone J)
  let hc : IsColimit c := isColimitOfPreserves _ (isColimitConstCocone J _)
  let hd : IsColimit d := isColimitOfPreserves _ (isColimit_collapseTypesCocone J)
  let a := (colimit.isColimit (pointDiagram J)).coconePointUniqueUpToIso hc
  let b := (colimit.isColimit (collapseDiagram J)).coconePointUniqueUpToIso hd
  have hT : IsTerminal d.pt := Functor.isTerminalConst _ Types.isTerminalPUnit
  have h : colimMap (pointIntoCollapse J) ≫ b.hom = a.hom := hT.hom_ext _ _
  let : IsIso (colimMap (pointIntoCollapse J) ≫ b.hom) := h.symm ▸ inferInstanceAs (IsIso a.hom)
  exact IsIso.of_isIso_comp_right _ b.hom

private def bitOfComponent : π₀ (discreteSpace.obj (Bit.{u})) → Bit :=
  π₀.lift id (fun _ _ e ↦ e.src_eq.symm.trans e.tgt_eq)

/-- The chosen vertex misses the other connected component at every original stage. -/
theorem not_isIso_stageComponents (a : J) :
    ¬ IsIso (π₀Functor.map ((pointIntoCollapse J).app a)) := by
  intro h
  have hs := (isIso_iff_bijective (π₀Functor.map ((pointIntoCollapse J).app a))).1 h
  obtain ⟨x, hx⟩ := hs.2 (π₀.mk (ULift.up true))
  obtain ⟨x, rfl⟩ := π₀.mk_surjective x
  change mapπ₀ ((pointIntoCollapse J).app a) (π₀.mk x) = π₀.mk (ULift.up true) at hx
  rw [mapπ₀_mk] at hx
  have hh := congrArg bitOfComponent hx
  change (ULift.up false : Bit) = ULift.up true at hh
  exact Bool.false_ne_true (congrArg ULift.down hh)

/-- Every restricted diagram with a greatest stage retains the non-equivalence
of the original inclusion at that very stage. -/
theorem not_hasHomotopyInverse_colimMap_pointIntoCollapse_of_greatest
    (U : Set J) (a : U) (ha : ∀ j : U, j ≤ a) :
    ¬ HasSimplicialHomotopyInverse (colimMap (Functor.whiskerLeft U.mono_coe.functor
      (pointIntoCollapse J))) := by
  intro h
  let inc := U.mono_coe.functor
  let X := inc ⋙ pointDiagram J
  let Y := inc ⋙ collapseDiagram J
  let f := Functor.whiskerLeft inc (pointIntoCollapse J)
  let t : IsTerminal a := IsTerminal.ofUniqueHom (fun j ↦ homOfLE (ha j))
    (fun _ _ ↦ Subsingleton.elim _ _)
  let : IsIso (colimit.ι X a) := (colimit.isColimit X).isIso_ι_app_of_isTerminal a t
  let : IsIso (colimit.ι Y a) := (colimit.isColimit Y).isIso_ι_app_of_isTerminal a t
  let : IsIso (π₀Functor.map (colimMap f)) :=
    simplicialGeometricWeakEquivalences_invertedBy_components _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse h)
  have w := congrArg (π₀Functor.map) (ι_colimMap f a)
  rw [Functor.map_comp, Functor.map_comp] at w
  let : IsIso (π₀Functor.map (f.app a) ≫ π₀Functor.map (colimit.ι Y a)) :=
    w ▸ inferInstanceAs (IsIso (π₀Functor.map (colimit.ι X a) ≫ π₀Functor.map (colimMap f)))
  exact not_isIso_stageComponents J a.val
    (IsIso.of_isIso_comp_right (π₀Functor.map (f.app a)) (π₀Functor.map (colimit.ι Y a)))

end Counterexample

/-- The family consisting of this one transformation satisfies the smallness,
fibrancy and full-colimit equivalence hypotheses at any uncountable regular κ.
When the power bound allows τ = κ, no κ-small κ-filtered subset works. -/
theorem equality_counterexample (κ : Cardinal.{u}) [Fact κ.IsRegular]
    (hκ : Cardinal.aleph0 < κ) :
    let A := κ.ord.ToType
    let X := pointDiagram A
    let Y := collapseDiagram A
    let f := pointIntoCollapse A
    (∀ a, (X.obj a).KanComplex ∧ (Y.obj a).KanComplex ∧
      IsKappaSmall (X.obj a) κ ∧ IsKappaSmall (Y.obj a) κ) ∧
    HasSimplicialHomotopyInverse (colimMap f) ∧
    ∀ (U : Set A), HasCardinalLT U κ → IsCardinalFiltered U κ →
      ¬ HasSimplicialHomotopyInverse (colimMap (Functor.whiskerLeft U.mono_coe.functor f)) := by
  intro A X Y f
  let : Nonempty A := Cardinal.nonempty_ord_toType (c := κ) (Cardinal.IsRegular.ne_zero Fact.out)
  let : NoMaxOrder A := Cardinal.noMaxOrder hκ.le
  let : IsFiltered A := isFiltered_of_isCardinalFiltered A κ
  refine ⟨pointIntoCollapse_values A hκ.le, ?_, fun U hU hFil ↦ ?_⟩
  · let : IsIso (colimMap f) := isIso_colimMap_pointIntoCollapse A
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (MorphismProperty.rlp_of_isIso _ _)
  · let : IsCardinalFiltered U κ := hFil
    let a := IsCardinalFiltered.max (id : U → U) hU
    exact not_hasHomotopyInverse_colimMap_pointIntoCollapse_of_greatest A U a
      (fun j ↦ leOfHom (IsCardinalFiltered.toMax (id : U → U) hU j))

end

end HigherToposTheory.SmallKanColimitEquivalences

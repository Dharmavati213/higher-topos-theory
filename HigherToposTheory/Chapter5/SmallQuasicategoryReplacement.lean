module

public import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
public import HigherToposTheory.Chapter5.SmallInnerHornMaps

import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.SmallObject.Construction

/-!
# Small quasicategory replacement

For (4) ⇒ (3) of HTT Proposition 5.4.1.2 (April 9, 2017, printed p. 420,
[PDF p. 438](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=438)), attach
a simplex along every inner horn at every finite stage. Each pushout is covered
by the images of its old stage and of the attached simplices. The union of
their ranges is small, and finite presentability ensures that every inner horn
in the colimit has a filler. The map out of the starting stage is inner anodyne.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (IsKappaSmall)
open scoped Simplicial

universe u v

namespace HigherToposTheory

private abbrev InnerHornIndex :=
  Σ n : ℕ, {i : Fin (n + 3) // 0 < i ∧ i < Fin.last (n + 2)}

private abbrev innerHornInclusion (i : InnerHornIndex) :
    (Λ[i.1 + 2, i.2.1] : SSet.{u}) ⟶ Δ[i.1 + 2] :=
  Λ[i.1 + 2, i.2.1].ι

private abbrev Cell (X : SSet.{u}) :=
  SmallObject.FunctorObjIndex innerHornInclusion (terminal.from X)

private theorem hasCardinalLT_cells {X : SSet.{u}} {κ : Cardinal.{v}} [Fact κ.IsRegular]
    (hκ : Cardinal.aleph0 < κ) (hX : IsKappaSmall X κ) : HasCardinalLT (Cell X) κ := by
  apply (hasCardinalLT_innerHornMaps hκ hX).of_injective
    (fun c : Cell X ↦ ⟨c.i.1, c.i.2, c.t⟩)
  rintro ⟨⟨n, i⟩, t, b, w⟩ ⟨⟨n', i'⟩, t', b', w'⟩ h
  cases h
  have : b = b' := Subsingleton.elim _ _
  subst b'
  rfl

private noncomputable abbrev attachInnerHorns (X : SSet.{u}) : SSet.{u} :=
  SmallObject.functorObj innerHornInclusion (terminal.from X)

private noncomputable abbrev attachInnerHornsInclusion (X : SSet.{u}) :
    X ⟶ attachInnerHorns X :=
  SmallObject.ιFunctorObj innerHornInclusion (terminal.from X)

private noncomputable abbrev attachInnerHornsCell {X : SSet.{u}} (c : Cell X) :
    (Δ[c.i.1 + 2] : SSet.{u}) ⟶ attachInnerHorns X :=
  Sigma.ι (SmallObject.functorObjTgtFamily innerHornInclusion (terminal.from X)) c ≫
    SmallObject.ρFunctorObj innerHornInclusion (terminal.from X)

private theorem attachInnerHorns_cellular (X : SSet.{u}) :
    (coproducts.{u} innerHornInclusions.{u}).pushouts (attachInnerHornsInclusion X) := by
  refine pushouts_monotone (coproducts_monotone ?_) _
    (SmallObject.attachCellsιFunctorObj innerHornInclusion (terminal.from X)).pushouts_coproducts
  rintro _ _ _ ⟨i⟩
  exact horn_ι_mem_innerHornInclusions i.2.2.1 i.2.2.2

private theorem isKappaSmall_range {X Y : SSet.{u}} {κ : Cardinal.{v}}
    (hX : IsKappaSmall X κ) (f : X ⟶ Y) : IsKappaSmall (Subcomplex.range f).toSSet κ :=
  LeanFormalizations.Quasicategories.hasCardinalLT_nonDegenerate_of_epi (Subcomplex.toRange f) hX

private theorem isKappaSmall_attachInnerHorns {X : SSet.{u}} {κ : Cardinal.{v}}
    [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ) (hX : IsKappaSmall X κ) :
    IsKappaSmall (attachInnerHorns X) κ := by
  let A : Option (Cell X) → (attachInnerHorns X).Subcomplex :=
    fun i ↦ i.elim (Subcomplex.range (attachInnerHornsInclusion X))
      (fun c ↦ Subcomplex.range (attachInnerHornsCell c))
  have hcover : (⨆ i, A i) = ⊤ := by
    ext n x
    simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.top_obj, Set.mem_univ, iff_true]
    have sq := ((evaluation _ _).obj n).map_isPushout
      (SmallObject.functorObj_isPushout innerHornInclusion (terminal.from X))
    obtain ⟨y, hy⟩ | ⟨y, hy⟩ := Types.eq_or_eq_of_isPushout sq x
    · exact ⟨none, y, hy⟩
    · have hy' : x ∈ (Subcomplex.range
          (SmallObject.ρFunctorObj innerHornInclusion (terminal.from X))).obj n := ⟨y, hy⟩
      rw [range_eq_iSup_sigma_ι, Subfunctor.iSup_obj, Set.mem_iUnion] at hy'
      obtain ⟨i, hi⟩ := hy'
      exact ⟨some i, hi⟩
  have hs := IsKappaSmall.iSup A
    ((hasCardinalLT_option_iff _ _ hκ.le).2 (hasCardinalLT_cells hκ hX)) (by
      intro i
      cases i with
      | none => exact isKappaSmall_range hX _
      | some c =>
        exact hasCardinalLT_of_finite (Subcomplex.range (attachInnerHornsCell c)).toSSet.N κ hκ.le)
  rw [hcover] at hs
  exact hs.of_mono (Subcomplex.topIso (attachInnerHorns X)).inv

private noncomputable abbrev replacementStage (K : SSet.{u}) : ℕ → SSet.{u} :=
  Nat.rec K (fun _ X ↦ attachInnerHorns X)

private noncomputable abbrev replacementSequence (K : SSet.{u}) : ℕ ⥤ SSet.{u} :=
  Functor.ofSequence (fun n ↦ attachInnerHornsInclusion (replacementStage K n))

private theorem replacementSequence_map_succ (K : SSet.{u}) (n : ℕ) :
    (replacementSequence K).map (homOfLE (Nat.le_add_right n 1)) =
      attachInnerHornsInclusion (replacementStage K n) :=
  Functor.ofSequence_map_homOfLE_succ (X := replacementStage K) _ n

/-- The quasicategory obtained by attaching an inner-horn filler for each map
into each finite stage, then taking the colimit. -/
noncomputable def smallQuasicategoryReplacement (K : SSet.{u}) : SSet.{u} :=
  colimit (replacementSequence K)

/-- The map into the colimit from stage zero of the replacement sequence. -/
noncomputable def smallQuasicategoryReplacementUnit (K : SSet.{u}) :
    K ⟶ smallQuasicategoryReplacement K :=
  colimit.ι (replacementSequence K) 0

private noncomputable def replacementCellularComposition (K : SSet.{u}) :
    ((coproducts.{u} innerHornInclusions.{u}).pushouts).TransfiniteCompositionOfShape
      ℕ (smallQuasicategoryReplacementUnit K) where
  F := replacementSequence K
  isoBot := Iso.refl K
  incl := (colimit.cocone (replacementSequence K)).ι
  isColimit := colimit.isColimit _
  fac := Category.id_comp _
  map_mem n _ := by
    change (coproducts.{u} innerHornInclusions.{u}).pushouts
      ((replacementSequence K).map (homOfLE (Nat.le_add_right n 1)))
    rw [replacementSequence_map_succ]
    exact attachInnerHorns_cellular _

/-- The replacement unit is the countable composite of inner horn attachments. -/
theorem innerAnodyneExtensions_smallQuasicategoryReplacementUnit (K : SSet.{u}) :
    innerAnodyneExtensions (smallQuasicategoryReplacementUnit K) := by
  rw [innerAnodyneExtensions_eq_retracts_transfiniteCompositionsOfShape]
  exact le_retracts _ _ ⟨replacementCellularComposition K⟩

attribute [local instance] Cardinal.orderBotAleph0OrdToType in
instance (K : SSet.{u}) : Mono (smallQuasicategoryReplacementUnit K) := by
  have h : (coproducts.{u} innerHornInclusions.{u}).pushouts ≤ monomorphisms SSet.{u} := by
    rw [pushouts_le_iff, coproducts_le_iff]
    exact innerHornInclusions_le_monomorphisms
  let e : ℕ ≃o Cardinal.aleph0.{u}.ord.ToType :=
    ULift.orderIso.{u}.symm.trans (OrderIso.ofRelIsoLT (Nonempty.some (by simp [← Ordinal.type_eq])))
  exact transfiniteCompositionsOfShape_le (monomorphisms SSet.{u}) _ _
    ⟨((replacementCellularComposition K).ofLE h).ofOrderIso e.symm⟩

instance (K : SSet.{u}) : (smallQuasicategoryReplacement K).Quasicategory := by
  constructor
  intro n i f hi₀ hiₙ
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsCardinalFiltered ℕ Cardinal.aleph0.{u} := (isCardinalFiltered_aleph0_iff ℕ).2 inferInstance
  obtain ⟨m, g, hg⟩ := IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0.{u}
    (colimit.isColimit (replacementSequence K)) f
  let c : Cell (replacementStage K m) :=
    ⟨⟨n, ⟨i, hi₀, hiₙ⟩⟩, g, terminal.from _, Subsingleton.elim _ _⟩
  refine ⟨attachInnerHornsCell c ≫ colimit.ι (replacementSequence K) (m + 1), ?_⟩
  have hc : Λ[n + 2, i].ι ≫ attachInnerHornsCell c =
      g ≫ attachInnerHornsInclusion (replacementStage K m) := c.comm
  have hm := colimit.w (replacementSequence K) (homOfLE (Nat.le_add_right m 1))
  rw [replacementSequence_map_succ] at hm
  change g ≫ colimit.ι (replacementSequence K) m = f at hg
  have hgm := congrArg (g ≫ ·) hm.symm
  have hgc := congrArg (· ≫ colimit.ι (replacementSequence K) (m + 1)) hc.symm
  refine hg.symm.trans (hgm.trans ?_)
  exact (Category.assoc g _ _).symm.trans (hgc.trans (Category.assoc _ _ _))

/-- For uncountable regular `κ`, the replacement of a `κ`-small simplicial set
is `κ`-small. -/
theorem isKappaSmall_smallQuasicategoryReplacement {K : SSet.{u}} {κ : Cardinal.{v}}
    (hκreg : κ.IsRegular) (hκ : Cardinal.aleph0 < κ) (hK : IsKappaSmall K κ) :
    IsKappaSmall (smallQuasicategoryReplacement K) κ := by
  let : Fact κ.IsRegular := ⟨hκreg⟩
  have hstage (n : ℕ) : IsKappaSmall (replacementStage K n) κ := by
    induction n with
    | zero => exact hK
    | succ n ih => exact isKappaSmall_attachInnerHorns hκ ih
  let c := colimit.cocone (replacementSequence K)
  have hcover : (⨆ n, Subcomplex.range (c.ι.app n)) = ⊤ :=
    iSup_range_eq_top_of_isColimit (colimit.isColimit (replacementSequence K))
  have hs := IsKappaSmall.iSup (fun n ↦ Subcomplex.range (c.ι.app n))
    (show HasCardinalLT ℕ κ by simpa [HasCardinalLT] using hκ)
    (fun n ↦ isKappaSmall_range (hstage n) (c.ι.app n))
  rw [hcover] at hs
  change IsKappaSmall (colimit (replacementSequence K)) κ
  exact hs.of_mono (Subcomplex.topIso (colimit (replacementSequence K))).inv

/-- A categorical equivalence to a quasicategory extends across the replacement
unit to a categorical equivalence. -/
theorem exists_categoricalEquivalence_from_smallQuasicategoryReplacement
    {K C : SSet.{u}} [C.Quasicategory] {f : K ⟶ C}
    (hf : SimplicialMap.IsCategoricalEquivalence f) :
    ∃ g : smallQuasicategoryReplacement K ⟶ C,
      smallQuasicategoryReplacementUnit K ≫ g = f ∧ SimplicialMap.IsCategoricalEquivalence g := by
  have h := innerAnodyneExtensions_smallQuasicategoryReplacementUnit K
  let sq : CommSq f (smallQuasicategoryReplacementUnit K) (terminal.from C)
      (terminal.from (smallQuasicategoryReplacement K)) := ⟨Subsingleton.elim _ _⟩
  have := h _ (mem_innerFibrations (terminal.from C))
  refine ⟨sq.lift, sq.fac_left, ?_⟩
  exact (SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions h).of_precomp
    (sq.fac_left.symm ▸ hf)

/-- **HTT Proposition 5.4.1.2, (3) ↔ (4).** An uncountable regular `κ` allows a
categorical equivalence into `C` from a `κ`-small simplicial set exactly when it
allows one from a `κ`-small quasicategory. -/
theorem exists_isKappaSmall_quasicategory_categoricalEquivalence_iff
    (C : SSet.{u}) [C.Quasicategory] {κ : Cardinal.{v}}
    (hκreg : κ.IsRegular) (hκ : Cardinal.aleph0 < κ) :
    (∃ (Q : SSet.{u}) (g : Q ⟶ C),
      Q.Quasicategory ∧ IsKappaSmall Q κ ∧ SimplicialMap.IsCategoricalEquivalence g) ↔
    (∃ (K : SSet.{u}) (f : K ⟶ C), IsKappaSmall K κ ∧ SimplicialMap.IsCategoricalEquivalence f) := by
  constructor
  · rintro ⟨Q, g, _, hQ, hg⟩
    exact ⟨Q, g, hQ, hg⟩
  · rintro ⟨K, f, hK, hf⟩
    obtain ⟨g, _, hg⟩ := exists_categoricalEquivalence_from_smallQuasicategoryReplacement hf
    exact ⟨_, g, inferInstance, isKappaSmall_smallQuasicategoryReplacement hκreg hκ hK, hg⟩

end HigherToposTheory

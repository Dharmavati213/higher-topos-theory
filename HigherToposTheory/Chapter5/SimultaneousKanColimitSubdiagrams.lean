/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HigherToposTheory.Chapter5.SmallKanColimitSubdiagrams
public import LeanFormalizations.Quasicategories.FilteredColimitKanHomotopyEquivalences
import LeanFormalizations.Quasicategories.KanReplacement
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.Order.ULift

/-!
# A common small subdiagram for a family of Kan colimits

HTT Lemma 5.4.3.2, April 2017, printed p. 429 (PDF p. 447).
We enlarge one seed for all coordinates at each step. For a fixed coordinate,
its increasing family of enlargements covers the common final subposet.
-/

@[expose] public section

noncomputable section

open CategoryTheory HomotopicalAlgebra Limits SSet
open LeanFormalizations.Quasicategories
universe u q w

open scoped SSet.modelCategoryQuillen

namespace HigherToposTheory

section IncreasingCover

private def subsetFunctor {I : Type u} [PartialOrder I] {A B : Set I} (h : A ⊆ B) :
    A ⥤ B :=
  (show Monotone (fun a : A ↦ (⟨a.1, h a.2⟩ : B)) from fun _ _ hab ↦ hab).functor

variable {I N : Type u} [PartialOrder I] [PartialOrder N]
  (F : I ⥤ SSet.{u}) (V : N → Set I) (hV : Monotone V)

private abbrev restriction (A : Set I) : A ⥤ SSet.{u} := A.mono_coe.functor ⋙ F

private def inclusionColimitMap {A B : Set I} (h : A ⊆ B) :
    colimit (restriction F A) ⟶ colimit (restriction F B) :=
  colimit.desc (restriction F A) ((colimit.cocone (restriction F B)).whisker (subsetFunctor h))

private theorem inclusionColimitMap_ι {A B : Set I} (h : A ⊆ B) (a : A) :
    colimit.ι (restriction F A) a ≫ inclusionColimitMap F h =
      colimit.ι (restriction F B) ⟨a.1, h a.2⟩ :=
  colimit.ι_desc _ _

@[implicit_reducible]
private def restrictedDiagram : N ⥤ SSet.{u} where
  obj n := colimit (restriction F (V n))
  map h := inclusionColimitMap F (hV (leOfHom h))
  map_id n := by
    apply colimit.hom_ext
    intro a
    rw [inclusionColimitMap_ι, Category.comp_id]
  map_comp {n m l} f g := by
    apply colimit.hom_ext
    intro a
    rw [inclusionColimitMap_ι, ← Category.assoc, inclusionColimitMap_ι, inclusionColimitMap_ι]

private theorem restrictedDiagram_map_ι {n m : N} (h : n ⟶ m) (a : V n) :
    colimit.ι (restriction F (V n)) a ≫ (restrictedDiagram F V hV).map h =
      colimit.ι (restriction F (V m)) ⟨a.1, hV (leOfHom h) a.2⟩ :=
  inclusionColimitMap_ι F _ a

@[implicit_reducible]
private def restrictedDiagramCocone (U : Set I) (hU : ∀ n, V n ⊆ U) :
    Cocone (restrictedDiagram F V hV) where
  pt := colimit (restriction F U)
  ι.app n := inclusionColimitMap F (hU n)
  ι.naturality n m h := by
    change (restrictedDiagram F V hV).map h ≫ inclusionColimitMap F (hU m) =
      inclusionColimitMap F (hU n) ≫ 𝟙 _
    rw [Category.comp_id]
    apply colimit.hom_ext
    intro a
    rw [← Category.assoc, restrictedDiagram_map_ι, inclusionColimitMap_ι, inclusionColimitMap_ι]

private theorem restrictedDiagramCocone_ι_ι (U : Set I) (hU : ∀ n, V n ⊆ U)
    (n : N) (a : V n) : colimit.ι (restriction F (V n)) a ≫
      (restrictedDiagramCocone F V hV U hU).ι.app n =
      colimit.ι (restriction F U) ⟨a.1, hU n a.2⟩ :=
  inclusionColimitMap_ι F (hU n) a

@[implicit_reducible]
private def stageComparisons (c : Cocone F) :
    restrictedDiagram F V hV ⟶ (Functor.const N).obj c.pt where
  app n := simplicialSubposetColimitComparison c (V n)
  naturality n m h := by
    change (restrictedDiagram F V hV).map h ≫ simplicialSubposetColimitComparison c (V m) =
      simplicialSubposetColimitComparison c (V n) ≫ 𝟙 _
    rw [Category.comp_id]
    apply colimit.hom_ext
    intro a
    rw [← Category.assoc, restrictedDiagram_map_ι, simplicialSubposetColimitComparison_ι, simplicialSubposetColimitComparison_ι]

variable [IsDirectedOrder N]

/-- A cocone on the colimits of the stages extends to the union. -/
private def extendCoconeLegs (U : Set I) (hU : ∀ n, V n ⊆ U)
    (hCover : ∀ a : U, ∃ n, a.1 ∈ V n)
    (s : Cocone (restrictedDiagram F V hV)) :
    { ι : restriction F U ⟶ (Functor.const U).obj s.pt //
      ∀ (n : N) (a : V n),
        ι.app ⟨a.1, hU n a.2⟩ = colimit.ι (restriction F (V n)) a ≫ s.ι.app n } := by
  classical
  choose stage hstage using hCover
  let leg (a : U) : F.obj a.1 ⟶ s.pt :=
    colimit.ι (restriction F (V (stage a))) ⟨a.1, hstage a⟩ ≫ s.ι.app (stage a)
  have advance {n m : N} (h : n ≤ m) (a : V n) :
      colimit.ι (restriction F (V n)) a ≫ s.ι.app n =
        colimit.ι (restriction F (V m)) ⟨a.1, hV h a.2⟩ ≫ s.ι.app m := by
    rw [← restrictedDiagram_map_ι F V hV (homOfLE h) a, Category.assoc, s.w]
  have useStage (a : U) (n : N) (ha : a.1 ∈ V n) :
      leg a = colimit.ι (restriction F (V n)) ⟨a.1, ha⟩ ≫ s.ι.app n := by
    obtain ⟨m, hm, hn⟩ := exists_ge_ge (stage a) n
    exact (advance hm _).trans (advance hn ⟨a.1, ha⟩).symm
  refine ⟨{ app := leg, naturality := ?_ }, ?_⟩
  · intro a b f
    obtain ⟨n, ha, hb⟩ := exists_ge_ge (stage a) (stage b)
    let a' : V n := ⟨a.1, hV ha (hstage a)⟩
    let b' : V n := ⟨b.1, hV hb (hstage b)⟩
    have h : a' ⟶ b' := homOfLE (leOfHom f)
    change (restriction F (V n)).map h ≫ leg b = leg a ≫ 𝟙 _
    rw [Category.comp_id, useStage a n a'.2, useStage b n b'.2,
      ← Category.assoc, colimit.w]
  · intro n a
    exact useStage ⟨a.1, hU n a.2⟩ n a.2

private def isColimitRestrictedDiagramCocone (U : Set I) (hU : ∀ n, V n ⊆ U)
    (hCover : ∀ a : U, ∃ n, a.1 ∈ V n) :
    IsColimit (restrictedDiagramCocone F V hV U hU) where
  desc s := colimit.desc (restriction F U) ⟨s.pt, (extendCoconeLegs F V hV U hU hCover s).1⟩
  fac s n := by
    apply colimit.hom_ext
    intro a
    rw [← Category.assoc, restrictedDiagramCocone_ι_ι, colimit.ι_desc]
    exact (extendCoconeLegs F V hV U hU hCover s).2 n a
  uniq s m hm := by
    apply colimit.hom_ext (F := restriction F U)
    intro a
    obtain ⟨n, ha⟩ := hCover a
    let a' : V n := ⟨a.1, ha⟩
    rw [colimit.ι_desc, ← restrictedDiagramCocone_ι_ι F V hV U hU n a', Category.assoc, hm]
    exact ((extendCoconeLegs F V hV U hU hCover s).2 n a').symm

include hV in
private theorem hasHomotopyInverse_subposetComparison_of_cover [IsFiltered N]
    {c : Cocone F} (hcKan : c.pt.KanComplex) (hKan : ∀ i, (F.obj i).KanComplex)
    (U : Set I) [IsFiltered U] (hU : ∀ n, V n ⊆ U) (hCover : ∀ a : U, ∃ n, a.1 ∈ V n)
    (hDirected : ∀ n, IsFiltered (V n))
    (hEquiv : ∀ n, HasSimplicialHomotopyInverse (simplicialSubposetColimitComparison c (V n))) :
    HasSimplicialHomotopyInverse (simplicialSubposetColimitComparison c U) := by
  let : IsConnected N := IsFiltered.isConnected N
  let D := restrictedDiagram F V hV
  let p := stageComparisons F V hV c
  let hStage := isColimitRestrictedDiagramCocone F V hV U hU hCover
  let e := hStage.coconePointUniqueUpToIso (colimit.isColimit D)
  let hConst := isColimitConstCocone N c.pt
  let e' := (colimit.isColimit ((Functor.const N).obj c.pt)).coconePointUniqueUpToIso hConst
  have hFactor : simplicialSubposetColimitComparison c U = e.hom ≫ colimMap p ≫ e'.hom := by
    apply colimit.hom_ext
    intro a
    obtain ⟨n, ha⟩ := hCover a
    let a' : V n := ⟨a.1, ha⟩
    have h₁ : colimit.ι (restriction F U) a ≫ e.hom =
        colimit.ι (restriction F (V n)) a' ≫ colimit.ι D n := by
      rw [← restrictedDiagramCocone_ι_ι F V hV U hU n a', Category.assoc]
      congr 1
      exact IsColimit.comp_coconePointUniqueUpToIso_hom hStage (colimit.isColimit D) n
    have h₂ : colimit.ι ((Functor.const N).obj c.pt) n ≫ e'.hom = 𝟙 c.pt :=
      IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) hConst n
    rw [simplicialSubposetColimitComparison_ι, ← Category.assoc, h₁, Category.assoc, ι_colimMap_assoc,
      h₂]
    change c.ι.app a.1 = colimit.ι (restriction F (V n)) a' ≫
      simplicialSubposetColimitComparison c (V n) ≫ 𝟙 c.pt
    rw [Category.comp_id, simplicialSubposetColimitComparison_ι]
  have hD (n : N) : (D.obj n).KanComplex := by
    let := hDirected n
    exact kanComplex_colimit_of_filtered _ (fun a ↦ hKan a.1)
  have hp := hasSimplicialHomotopyInverse_colimMap_of_filtered p hD (fun _ ↦ hcKan) hEquiv
  let : (colimit (restriction F U)).KanComplex :=
    kanComplex_colimit_of_filtered _ (fun a ↦ hKan a.1)
  let : (colimit D).KanComplex := kanComplex_colimit_of_filtered D hD
  let : (colimit ((Functor.const N).obj c.pt)).KanComplex :=
    kanComplex_colimit_of_filtered _ (fun _ ↦ hcKan)
  let := hcKan
  let : IsIso (toKanHomotopyCategory.map (colimMap p)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hp
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
  rw [hFactor, Functor.map_comp, Functor.map_comp]
  infer_instance

end IncreasingCover

/-- **HTT Lemma 5.4.3.2.** For a `τ`-small family of diagrams of essentially
`κ`-small Kan complexes, one filtered `τ`-small subposet yields a simplicial
homotopy equivalence to each of the given colimits. The subposet can also be
required to contain any specified `τ`-small subset. -/
theorem exists_smallFilteredSubposet_simultaneousKanColimits
    {I : Type u} [PartialOrder I] {B : Type w} {κ τ : Cardinal.{q}}
    [Fact κ.IsRegular] [Fact τ.IsRegular] [IsCardinalFiltered I τ]
    (hκ : Cardinal.aleph0 < κ) (hκτ : κ < τ) (hB : HasCardinalLT B τ)
    (F : B → I ⥤ SSet.{u}) (c : ∀ b, Cocone (F b)) (hc : ∀ b, IsColimit (c b))
    (hKan : ∀ b k, ((F b).obj k).KanComplex)
    (hModel : ∀ b k, ∃ M : SSet.{u}, M.KanComplex ∧ IsKappaSmall M κ ∧
      ∃ a : M ⟶ (F b).obj k, HasSimplicialHomotopyInverse a)
    (S : Set I) (hS : HasCardinalLT S τ) :
    ∃ U : Set I, S ⊆ U ∧ HasCardinalLT U τ ∧ IsFiltered U ∧
      ∀ b, HasSimplicialHomotopyInverse (simplicialSubposetColimitComparison (c b) U) := by
  classical
  let SmallSubset := { A : Set I // HasCardinalLT A τ }
  choose hull hSub hSize hFiltered hComparison using fun (b : B) (A : SmallSubset) ↦
    exists_smallFilteredSubposet_kanColimit hκ hκτ (hc b) (hKan b) (hModel b) A.1 A.2
  have hτ := hκ.trans hκτ
  let upper (A : SmallSubset) := IsCardinalFiltered.max Subtype.val A.2
  let next (A : SmallSubset) : SmallSubset :=
    ⟨A.1 ∪ ({upper A} ∪ ⋃ b, hull b A),
      hasCardinalLT_union hτ.le A.2
        (hasCardinalLT_union hτ.le
          ((hasCardinalLT_aleph0_iff _).2 inferInstance |>.of_le hτ.le)
          (hasCardinalLT_iUnion (fun b ↦ hull b A) hB (fun b ↦ hSize b A)))⟩
  let stage : ℕ → SmallSubset := Nat.rec ⟨S, hS⟩ (fun _ A ↦ next A)
  have hStage : Monotone (fun n ↦ (stage n).1) :=
    monotone_nat_of_le_succ (fun _ ↦ Set.subset_union_left)
  let U : Set I := ⋃ n, (stage n).1
  have stageSubset (n : ℕ) : (stage n).1 ⊆ U := Set.subset_iUnion (fun m ↦ (stage m).1) n
  have hN : HasCardinalLT ℕ τ := by
    rw [HasCardinalLT, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_id'.{0, q}]
    exact hτ
  have hU : HasCardinalLT U τ := hasCardinalLT_iUnion _ hN (fun n ↦ (stage n).2)
  have upperMem (n : ℕ) : upper (stage n) ∈ U :=
    stageSubset (n + 1) (Or.inr (Or.inl rfl))
  let : Nonempty U := ⟨⟨upper (stage 0), upperMem 0⟩⟩
  let : IsDirectedOrder U := ⟨fun a b ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp a.2
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp b.2
    let n := max i j
    exact ⟨⟨upper (stage n), upperMem n⟩,
      leOfHom (IsCardinalFiltered.toMax Subtype.val (stage n).2 ⟨a.1, hStage (le_max_left _ _) hi⟩),
      leOfHom (IsCardinalFiltered.toMax Subtype.val (stage n).2 ⟨b.1, hStage (le_max_right _ _) hj⟩)⟩⟩
  let : IsFiltered U := inferInstance
  refine ⟨U, stageSubset 0, hU, inferInstance, fun b ↦ ?_⟩
  let V (n : ULift.{u} ℕ) := hull b (stage n.down)
  have hHull (n : ℕ) : hull b (stage n) ⊆ (stage (n + 1)).1 :=
    fun _ ha ↦ Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨b, ha⟩))
  have hV : Monotone V := by
    intro n m h
    rcases eq_or_lt_of_le h with rfl | h'
    · exact Set.Subset.rfl
    · exact (hHull n.down).trans
        ((hStage (Nat.succ_le_of_lt h')).trans (hSub b (stage m.down)))
  let : IsDirectedOrder (ULift.{u} ℕ) :=
    ⟨fun n m ↦ ⟨ULift.up (max n.down m.down), le_max_left _ _, le_max_right _ _⟩⟩
  let : IsFiltered (ULift.{u} ℕ) := inferInstance
  let : IsFiltered I := isFiltered_of_isCardinalFiltered I τ
  let : (colimit (F b)).KanComplex := kanComplex_colimit_of_filtered (F b) (hKan b)
  let e := (colimit.isColimit (F b)).coconePointUniqueUpToIso (hc b)
  have hcKan : (c b).pt.KanComplex := (isFibrant_iff _).2 (by
    have h : Fibration (e.inv ≫ terminal.from (colimit (F b))) := inferInstance
    have he : e.inv ≫ terminal.from (colimit (F b)) = terminal.from (c b).pt :=
      terminalIsTerminal.hom_ext _ _
    exact he ▸ h)
  apply hasHomotopyInverse_subposetComparison_of_cover (F b) V hV hcKan (hKan b) U
      (fun n ↦ (hHull n.down).trans (stageSubset (n.down + 1))) ?_
      (fun n ↦ hFiltered b (stage n.down)) (fun n ↦ hComparison b (stage n.down))
  intro a
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp a.2
  exact ⟨ULift.up n, hSub b (stage n) hn⟩

end HigherToposTheory

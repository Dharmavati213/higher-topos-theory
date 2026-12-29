module

public import HigherToposTheory.Chapter2.OneSidedFibrationDuality
public import HigherToposTheory.Chapter4.DiagramDecompositionPrefixFiltration
import HigherToposTheory.Chapter4.DiagramDecompositionExtension
import Mathlib.Order.Zorn

/-!
# Gluing lifts over the prefix filtration

In the proof of [HTT Proposition 4.2.3.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=270)
(April 2017, printed p. 252), the prefix filtration starts at the nerve of the indexing
category and ends at the whole decomposition. This module assembles a lift along the
actual nerve inclusion from the two local successor lifting properties. At a missing
simplex of least dimension the preceding family contains all its proper faces. The
invariant that all smaller dimensions are present below any admitted simplex also
bounds the dimensions in that family. At a nonempty chain, the strict lifts glue on
the union of the actual simplicial stages.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite
open scoped Simplicial
open LeanFormalizations.Quasicategories (rightAnodyneExtensions)

universe u v

namespace HigherToposTheory.DiagramDecomposition

noncomputable section

variable {K X Y : SSet.{u}} {I : Type u} [SmallCategory I] (F : I ⥤ Over K)

/-- Taking a nonempty union of prefix families takes the union of their actual stages. -/
theorem prefixFiltration_iUnion {J : Type v} [Nonempty J] (L : J → ∀ n, Set (K _⦋n⦌)) :
    prefixFiltration F (fun n ↦ ⋃ j, L j n) = ⨆ j, prefixFiltration F (L j) := by
  have hAdmitted (n : ℕ) (x : (decompositionSSet F).nonDegenerate n)
      (h : PrefixAdmitted F (fun d ↦ ⋃ j, L j d) x.val.shape x.val.data) :
      ∃ j, PrefixAdmitted F (L j) x.val.shape x.val.data := by
    obtain ⟨⟨s, _, d⟩, _⟩ := x
    cases s with
    | leftOnly k => exact Set.mem_iUnion.mp h
    | mixed k l => exact Set.mem_iUnion.mp h
    | rightOnly k => exact ⟨Classical.arbitrary J, trivial⟩
  apply le_antisymm
  · intro d x hx
    simp only [prefixFiltration, Subfunctor.iSup_obj, Set.mem_iUnion] at hx ⊢
    obtain ⟨n, z, hz⟩ := hx
    obtain ⟨j, hj⟩ := hAdmitted n z.val z.property
    exact ⟨j, n, ⟨z.val, hj⟩, hz⟩
  · exact iSup_le fun j ↦ prefixFiltration_mono F (fun n ↦ Set.subset_iUnion (fun i ↦ L i n) j)

/-- The simplicial inclusion induced by an inclusion of prefix families. -/
abbrev prefixFiltrationInclusion {L L' : ∀ n, Set (K _⦋n⦌)} (h : ∀ d, L d ⊆ L' d) :
    (prefixFiltration F L : SSet.{u}) ⟶ (prefixFiltration F L' : SSet.{u}) :=
  SSet.Subcomplex.homOfLE (prefixFiltration_mono F h)

private def nerveToPrefixStage (L : ∀ n, Set (K _⦋n⦌)) :
    nerve I ⟶ (prefixFiltration F L : SSet.{u}) :=
  SSet.Subcomplex.lift (nerveInclusion F) (by
    rw [← prefixFiltration_empty F]
    exact prefixFiltration_mono F (fun _ ↦ Set.empty_subset _))

@[reassoc]
private theorem nerveToPrefixStage_ι (L : ∀ n, Set (K _⦋n⦌)) :
    nerveToPrefixStage F L ≫ (prefixFiltration F L).ι = nerveInclusion F :=
  SSet.Subcomplex.lift_ι _ _

@[reassoc]
private theorem nerveToPrefixStage_inclusion {L L' : ∀ n, Set (K _⦋n⦌)}
    (h : ∀ d, L d ⊆ L' d) :
    nerveToPrefixStage F L ≫ prefixFiltrationInclusion F h = nerveToPrefixStage F L' := by
  apply (cancel_mono (prefixFiltration F L').ι).1
  rw [Category.assoc, SSet.Subcomplex.homOfLE_ι, nerveToPrefixStage_ι, nerveToPrefixStage_ι]

/-- A successor is obtained by adjoining the specified simplex in its degree.
Its literal stage inclusion has the given morphism property. -/
@[expose]
def HasPrefixSuccessor (W : MorphismProperty SSet.{u}) (L : ∀ d, Set (K _⦋d⦌))
    {n : ℕ} (σ : K _⦋n⦌) : Prop :=
  ∃ (L' : ∀ d, Set (K _⦋d⦌)) (h : ∀ d, L d ⊆ L' d),
    (∀ d x, x ∈ L' d ↔ x ∈ L d ∨ (⟨d, x⟩ : Σ m : ℕ, K _⦋m⦌) = ⟨n, σ⟩) ∧
    W (prefixFiltrationInclusion F h)

/-- The two local cases used to assemble the right-anodyne nerve inclusion. Each
input is a fresh prefix with all proper faces present and an upper dimension bound
on the preceding family. -/
structure PrefixSuccessors (W : MorphismProperty SSet.{u}) : Prop where
  nondegenerate : ∀ {L : ∀ d, Set (K _⦋d⦌)} (_hL : PrefixFaceClosed L)
    {n : ℕ} (σ : K _⦋n⦌), σ ∉ L n →
      (∀ {d : ℕ} (f : ⦋d⦌ ⟶ ⦋n⦌) [Mono f], d < n → K.map f.op σ ∈ L d) →
      (∀ d (x : K _⦋d⦌), x ∈ L d → d ≤ n) → σ ∈ K.nonDegenerate n →
      HasPrefixSuccessor F W L σ
  degenerate : ∀ {L : ∀ d, Set (K _⦋d⦌)} (_hL : PrefixFaceClosed L)
    {n : ℕ} (σ : K _⦋n⦌), σ ∉ L n →
      (∀ {d : ℕ} (f : ⦋d⦌ ⟶ ⦋n⦌) [Mono f], d < n → K.map f.op σ ∈ L d) →
      (∀ d (x : K _⦋d⦌), x ∈ L d → d ≤ n) → σ ∈ K.degenerate n →
      HasPrefixSuccessor F W L σ

/-- A weaker morphism property inherits the same successor stages. -/
theorem PrefixSuccessors.of_le {W W' : MorphismProperty SSet.{u}} (h : W ≤ W')
    (s : PrefixSuccessors F W) : PrefixSuccessors F W' where
  nondegenerate := by
    intro L hL n σ hσ hf hc hn
    obtain ⟨L', hi, hm, hW⟩ := s.nondegenerate hL σ hσ hf hc hn
    exact ⟨L', hi, hm, h _ hW⟩
  degenerate := by
    intro L hL n σ hσ hf hc hn
    obtain ⟨L', hi, hm, hW⟩ := s.degenerate hL σ hσ hf hc hn
    exact ⟨L', hi, hm, h _ hW⟩

private def DimensionInitial (L : ∀ d, Set (K _⦋d⦌)) : Prop :=
  ∀ ⦃m n : ℕ⦄ ⦃x : K _⦋n⦌⦄, x ∈ L n → m < n → ∀ y : K _⦋m⦌, y ∈ L m

private theorem DimensionInitial.faceClosed {L : ∀ d, Set (K _⦋d⦌)} (h : DimensionInitial L) :
    PrefixFaceClosed L := by
  intro m n f _ x hx
  obtain hm | hm := (SimplexCategory.len_le_of_mono f).lt_or_eq
  · exact h hx hm _
  · change m = n at hm
    subst m
    rw [SimplexCategory.eq_id_of_mono f, op_id, CategoryTheory.Functor.map_id_apply]
    exact hx

variable {F}

private structure PrefixStageLift (p : X ⟶ Y) (a : nerve I ⟶ X) (b : decompositionSSet F ⟶ Y) where
  family : ∀ d, Set (K _⦋d⦌)
  dimensionInitial : DimensionInitial family
  diagram : (prefixFiltration F family : SSet.{u}) ⟶ X
  nerve_eq : nerveToPrefixStage F family ≫ diagram = a
  base_eq : diagram ≫ p = (prefixFiltration F family).ι ≫ b

namespace PrefixStageLift

variable {p : X ⟶ Y} {a : nerve I ⟶ X} {b : decompositionSSet F ⟶ Y}

private instance : Preorder (PrefixStageLift (F := F) p a b) where
  le s t := ∃ h : ∀ d, s.family d ⊆ t.family d, prefixFiltrationInclusion F h ≫ t.diagram = s.diagram
  le_refl s := ⟨fun _ ↦ le_rfl, Category.id_comp _⟩
  le_trans s t u := fun ⟨h, hf⟩ ⟨k, hg⟩ ↦ ⟨fun d ↦ (h d).trans (k d), by
    rw [← hf, ← hg, ← Category.assoc, SSet.Subcomplex.homOfLE_comp]⟩

private def initial (w : a ≫ p = nerveInclusion F ≫ b) : PrefixStageLift (F := F) p a b := by
  let e := asIso (SSet.Subcomplex.toRange (nerveInclusion F)) ≪≫
    SSet.Subcomplex.eqToIso (prefixFiltration_empty F).symm
  have he : e.hom = nerveToPrefixStage F (fun _ ↦ ∅) := by
    apply (cancel_mono (prefixFiltration F (fun _ ↦ ∅)).ι).1
    rw [nerveToPrefixStage_ι]
    exact SSet.Subcomplex.toRange_ι _
  refine ⟨fun _ ↦ ∅, ?_, e.inv ≫ a, ?_, ?_⟩
  · intro m n x hx
    exact hx.elim
  · rw [← he, Iso.hom_inv_id_assoc]
  · apply (cancel_epi e.hom).1
    rw [Category.assoc e.inv, Iso.hom_inv_id_assoc, he, nerveToPrefixStage_ι_assoc, w]

private theorem union_hom_ext {J : Type v} [Nonempty J] (L : J → ∀ n, Set (K _⦋n⦌))
    {Z : SSet.{u}} {f g : (prefixFiltration F (fun n ↦ ⋃ j, L j n) : SSet.{u}) ⟶ Z}
    (h : ∀ j, prefixFiltrationInclusion F (fun n ↦ Set.subset_iUnion (fun k ↦ L k n) j) ≫ f =
      prefixFiltrationInclusion F (fun n ↦ Set.subset_iUnion (fun k ↦ L k n) j) ≫ g) :
    f = g := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  have hx : x.val ∈ (⨆ j, prefixFiltration F (L j)).obj d := by
    rw [← prefixFiltration_iUnion]
    exact x.property
  rw [Subfunctor.iSup_obj] at hx
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
  exact congrArg (fun k : (prefixFiltration F (L j) : SSet.{u}) ⟶ Z ↦
    k.app d ⟨x.val, hj⟩) (h j)

private theorem bddAbove (c : Set (PrefixStageLift (F := F) p a b)) (hc : IsChain (· ≤ ·) c)
    (hne : c.Nonempty) : BddAbove c := by
  obtain ⟨s₀, hs₀⟩ := hne
  have : Nonempty c := ⟨⟨s₀, hs₀⟩⟩
  let L : c → ∀ n, Set (K _⦋n⦌) := fun s ↦ s.val.family
  let U : ∀ n, Set (K _⦋n⦌) := fun n ↦ ⋃ s, L s n
  have hdir : ∀ s t : c, ∃ r : c, ∃ (h : prefixFiltration F (L s) ≤ prefixFiltration F (L r))
      (k : prefixFiltration F (L t) ≤ prefixFiltration F (L r)),
      SSet.Subcomplex.homOfLE h ≫ r.val.diagram = s.val.diagram ∧
        SSet.Subcomplex.homOfLE k ≫ r.val.diagram = t.val.diagram := by
    intro s t
    by_cases e : s = t
    · subst t
      exact ⟨s, le_rfl, le_rfl, Category.id_comp _, Category.id_comp _⟩
    rcases hc s.property t.property (fun h ↦ e (Subtype.ext h)) with ⟨h, hf⟩ | ⟨h, hf⟩
    · exact ⟨t, prefixFiltration_mono F h, le_rfl, hf, Category.id_comp _⟩
    · exact ⟨s, le_rfl, prefixFiltration_mono F h, Category.id_comp _, hf⟩
  obtain ⟨f, hf⟩ := exists_iSup_desc (fun s ↦ prefixFiltration F (L s))
    (fun s ↦ s.val.diagram) hdir
  let g : (prefixFiltration F U : SSet.{u}) ⟶ X :=
    SSet.Subcomplex.homOfLE (le_of_eq (prefixFiltration_iUnion F L)) ≫ f
  let incl (s : c) (n : ℕ) : L s n ⊆ U n := Set.subset_iUnion (fun t ↦ L t n) s
  have hg (s : c) : prefixFiltrationInclusion F (incl s) ≫ g = s.val.diagram := by
    dsimp only [g]
    rw [← Category.assoc, SSet.Subcomplex.homOfLE_comp]
    exact hf s
  let t : PrefixStageLift (F := F) p a b :=
    { family := U
      dimensionInitial := by
        intro m n x hx hm y
        obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hx
        exact incl s m (s.val.dimensionInitial hs hm y)
      diagram := g
      nerve_eq := by
        let s : c := ⟨s₀, hs₀⟩
        calc
          _ = nerveToPrefixStage F (L s) ≫ prefixFiltrationInclusion F (incl s) ≫ g :=
            (nerveToPrefixStage_inclusion_assoc F (incl s) g).symm
          _ = a := (congrArg (nerveToPrefixStage F (L s) ≫ ·) (hg s)).trans s₀.nerve_eq
      base_eq := by
        apply union_hom_ext L
        intro s
        rw [← Category.assoc, hg s, s.val.base_eq, SSet.Subcomplex.homOfLE_ι_assoc] }
  exact ⟨t, fun s hs ↦ ⟨incl ⟨s, hs⟩, hg ⟨s, hs⟩⟩⟩

private theorem exists_larger (s : PrefixStageLift (F := F) p a b)
    {n : ℕ} (σ : K _⦋n⦌) (hlo : ∀ d < n, ∀ x : K _⦋d⦌, x ∈ s.family d)
    (h : HasPrefixSuccessor F (fun _ _ j ↦ HasLiftingProperty j p) s.family σ) :
    ∃ t : PrefixStageLift (F := F) p a b, s ≤ t ∧ σ ∈ t.family n := by
  obtain ⟨L', hi, hm, hLift⟩ := h
  let j := prefixFiltrationInclusion F hi
  have w : CommSq s.diagram j p ((prefixFiltration F L').ι ≫ b) := ⟨
    s.base_eq.trans (SSet.Subcomplex.homOfLE_ι_assoc (prefixFiltration_mono F hi) b).symm⟩
  let : HasLiftingProperty j p := hLift
  let t : PrefixStageLift (F := F) p a b :=
    { family := L'
      dimensionInitial := by
        intro d m x hx hd y
        rcases (hm m x).1 hx with h | h
        · exact hi d (s.dimensionInitial h hd y)
        · have hmn := congrArg Sigma.fst h
          change m = n at hmn
          exact hi d (hlo d (hmn ▸ hd) y)
      diagram := w.lift
      nerve_eq := by
        calc
          _ = nerveToPrefixStage F s.family ≫ j ≫ w.lift :=
            (nerveToPrefixStage_inclusion_assoc F hi w.lift).symm
          _ = a := (congrArg (nerveToPrefixStage F s.family ≫ ·) w.fac_left).trans s.nerve_eq
      base_eq := w.fac_right }
  exact ⟨t, ⟨hi, w.fac_left⟩, (hm n σ).2 (Or.inr rfl)⟩

end PrefixStageLift

/-- A commutative square against the actual nerve inclusion has a strict lift
if the same map admits lifts against the two kinds of prefix successors. -/
theorem exists_lift_nerveInclusion_of_prefixSuccessors (p : X ⟶ Y)
    (h : PrefixSuccessors F (fun _ _ j ↦ HasLiftingProperty j p))
    (a : nerve I ⟶ X) (b : decompositionSSet F ⟶ Y)
    (w : a ≫ p = nerveInclusion F ≫ b) :
    ∃ f : decompositionSSet F ⟶ X, nerveInclusion F ≫ f = a ∧ f ≫ p = b := by
  classical
  have : Nonempty (PrefixStageLift (F := F) p a b) := ⟨PrefixStageLift.initial w⟩
  obtain ⟨s, hs⟩ := zorn_le_nonempty (α := PrefixStageLift (F := F) p a b) PrefixStageLift.bddAbove
  have hU : s.family = fun _ ↦ Set.univ := by
    by_contra hU
    have hex : ∃ n, ∃ x : K _⦋n⦌, x ∉ s.family n := by
      by_contra! h
      exact hU (funext fun n ↦ Set.eq_univ_of_forall (h n))
    obtain ⟨σ, hσ⟩ := Nat.find_spec hex
    let n := Nat.find hex
    have hlo : ∀ d < n, ∀ x : K _⦋d⦌, x ∈ s.family d := by
      intro d hd x
      by_contra hx
      exact Nat.find_min hex hd ⟨x, hx⟩
    have hcap (d : ℕ) (x : K _⦋d⦌) (hx : x ∈ s.family d) : d ≤ n :=
      le_of_not_gt fun hd ↦ hσ (s.dimensionInitial hx hd σ)
    have hfaces {d : ℕ} (f : ⦋d⦌ ⟶ ⦋n⦌) [Mono f] (hd : d < n) :
        K.map f.op σ ∈ s.family d := hlo d hd _
    have hStep : HasPrefixSuccessor F (fun _ _ j ↦ HasLiftingProperty j p) s.family σ := by
      by_cases hdeg : σ ∈ K.degenerate n
      · exact h.degenerate s.dimensionInitial.faceClosed σ hσ hfaces hcap hdeg
      · exact h.nondegenerate s.dimensionInitial.faceClosed σ hσ hfaces hcap
          ((SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).2 hdeg)
    obtain ⟨t, hst, hσt⟩ := s.exists_larger σ hlo hStep
    obtain ⟨hts, _⟩ := hs hst
    exact hσ (hts n hσt)
  have hle : SSet.Subcomplex.range (𝟙 (decompositionSSet F)) ≤ prefixFiltration F s.family := by
    rw [hU, prefixFiltration_univ F]
    exact le_top
  let k := SSet.Subcomplex.lift (𝟙 (decompositionSSet F)) hle
  refine ⟨k ≫ s.diagram, ?_, ?_⟩
  · have hk : nerveInclusion F ≫ k = nerveToPrefixStage F s.family := by
      apply (cancel_mono (prefixFiltration F s.family).ι).1
      rw [Category.assoc, SSet.Subcomplex.lift_ι, Category.comp_id, nerveToPrefixStage_ι]
    rw [← Category.assoc, hk, s.nerve_eq]
  · rw [Category.assoc, s.base_eq, ← Category.assoc, SSet.Subcomplex.lift_ι, Category.id_comp]

/-- **Assembly for HTT Proposition 4.2.3.8.** If every nondegenerate and
degenerate successor inclusion is right anodyne in the stated local cases,
then the actual nerve inclusion lifts against every right fibration. -/
theorem isRightAnodyne_nerveInclusion_of_prefixSuccessors
    (h : PrefixSuccessors F rightAnodyneExtensions) : IsRightAnodyne (nerveInclusion F) := by
  intro X Y p hp
  have hs : PrefixSuccessors F (fun _ _ j ↦ HasLiftingProperty j p) :=
    h.of_le F (by
      intro A B j hj
      exact hj p ((isRightFibration_iff_rightFibrations p).1 hp))
  constructor
  intro a b w
  obtain ⟨f, hf, hp⟩ := exists_lift_nerveInclusion_of_prefixSuccessors p hs a b w.w
  exact CommSq.HasLift.mk' ⟨f, hf, hp⟩

end

end HigherToposTheory.DiagramDecomposition

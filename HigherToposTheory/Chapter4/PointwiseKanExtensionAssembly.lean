module

public import HigherToposTheory.Chapter4.PointwiseKanExtensionFiltration
import all HigherToposTheory.Chapter4.PointwiseKanExtensionFiltration
import HigherToposTheory.Chapter4.DiagramDecompositionExtension
import Mathlib.Order.Zorn

/-!
# Gluing pointwise left Kan extensions along the suffix filtration

[HTT Lemma 4.3.2.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=300)
(April 2017, printed pp. 282–283) glues compatible maps along a well-order
of the suffix indices that respects dimension. Here we use Zorn's lemma
on dimension-initial sets of indices equipped with strict partial
extensions. A nonempty chain glues on the union of its suffix stages.
Choosing a missing index of least dimension makes all smaller indices
available for the successor construction.

The vertex step follows from the actual suffix-cell pushout and preserves
the entire prescribed comma cone. The assembly theorem takes the
positive-dimensional successor construction as a hypothesis.
-/

public section

open CategoryTheory Limits
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.PointwiseKanExtension

noncomputable section

variable {B D E : SSet.{u}}

-- Stage inclusions and their restrictions

/-- An actual vertex outside the given full subcategory. -/
abbrev OutsideVertex (P : ObjectProperty B.HomotopyCategory) :=
  {x : B _⦋0⦌ // ¬ P (vertexAt x 0)}

/-- The index of the suffix cell attached at an outside vertex. -/
abbrev outsideVertexIndex {P : ObjectProperty B.HomotopyCategory} (x : OutsideVertex P) :
    OutsideSimplex P :=
  ⟨0, x⟩

/-- The prescribed comma cone at each outside vertex, in the actual joined-link model. -/
abbrev OutsideVertexCones (P : ObjectProperty B.HomotopyCategory) (D : SSet.{u}) :=
  ∀ x : OutsideVertex P, simplicialJoin (cellLink P (outsideVertexIndex x)) Δ[0] ⟶ D

/-- The original full simplicial subcategory included in a suffix stage. -/
abbrev suffixStagePrefix (P : ObjectProperty B.HomotopyCategory) (U : Set (OutsideSimplex P)) :
    (fullSubcategory B P : SSet.{u}) ⟶ (suffixStage P U : SSet.{u}) :=
  SSet.Subcomplex.homOfLE (by
    rw [← suffixStage_empty P]
    exact suffixStage_mono P (Set.empty_subset U))

/-- The inclusion of suffix stages induced by inclusion of their index sets. -/
abbrev suffixStageInclusion (P : ObjectProperty B.HomotopyCategory)
    {U V : Set (OutsideSimplex P)} (h : U ⊆ V) :
    (suffixStage P U : SSet.{u}) ⟶ (suffixStage P V : SSet.{u}) :=
  SSet.Subcomplex.homOfLE (suffixStage_mono P h)

@[reassoc (attr := simp)]
theorem suffixStagePrefix_ι (P : ObjectProperty B.HomotopyCategory) (U : Set (OutsideSimplex P)) :
    suffixStagePrefix P U ≫ (suffixStage P U).ι = (fullSubcategory B P).ι :=
  SSet.Subcomplex.homOfLE_ι _

@[reassoc (attr := simp)]
theorem suffixStagePrefix_inclusion (P : ObjectProperty B.HomotopyCategory)
    {U V : Set (OutsideSimplex P)} (h : U ⊆ V) :
    suffixStagePrefix P U ≫ suffixStageInclusion P h = suffixStagePrefix P V :=
  SSet.Subcomplex.homOfLE_comp _ _

/-- The map from an indexed cell into a stage that contains its index. -/
def outsideCellStageMap (P : ObjectProperty B.HomotopyCategory)
    {U : Set (OutsideSimplex P)} {s : OutsideSimplex P} (hs : s ∈ U) :
    simplicialJoin (cellLink P s) Δ[s.1] ⟶ (suffixStage P U : SSet.{u}) :=
  SSet.Subcomplex.lift (outsideCellEvaluation P s) (range_outsideCellEvaluation_le P ⟨s, hs⟩)

@[reassoc (attr := simp)]
theorem outsideCellStageMap_ι (P : ObjectProperty B.HomotopyCategory)
    {U : Set (OutsideSimplex P)} {s : OutsideSimplex P} (hs : s ∈ U) :
    outsideCellStageMap P hs ≫ (suffixStage P U).ι = outsideCellEvaluation P s :=
  SSet.Subcomplex.lift_ι _ _

@[reassoc (attr := simp)]
theorem outsideCellStageMap_inclusion (P : ObjectProperty B.HomotopyCategory)
    {U V : Set (OutsideSimplex P)} {s : OutsideSimplex P} (hs : s ∈ U) (h : U ⊆ V) :
    outsideCellStageMap P hs ≫ suffixStageInclusion P h = outsideCellStageMap P (h hs) := by
  apply (cancel_mono (suffixStage P V).ι).1
  simp

theorem outsideCellStageMap_insert (P : ObjectProperty B.HomotopyCategory)
    (U : Set (OutsideSimplex P)) (s : OutsideSimplex P) :
    outsideCellStageMap P (Set.mem_insert s U) = outsideCellLift P U s := by
  apply (cancel_mono (suffixStage P (insert s U)).ι).1
  rw [outsideCellStageMap_ι, outsideCellLift, SSet.Subcomplex.lift_ι]

/-- Each index in a dimension-initial set is accompanied by every index of smaller dimension. -/
def IsDimensionInitial {P : ObjectProperty B.HomotopyCategory} (U : Set (OutsideSimplex P)) : Prop :=
  ∀ ⦃s t⦄, s ∈ U → t.1 < s.1 → t ∈ U

variable (P : ObjectProperty B.HomotopyCategory)
variable (F₀ : (fullSubcategory B P : SSet.{u}) ⟶ D) (p : D ⟶ E) (G : B ⟶ E)
variable (q : OutsideVertexCones P D)

/-- A strict partial lift over a dimension-initial suffix stage. It extends the given
diagram and agrees with every prescribed comma cone whose vertex index has been attached. -/
structure SuffixExtensionStage where
  indices : Set (OutsideSimplex P)
  dimensionInitial : IsDimensionInitial indices
  diagram : (suffixStage P indices : SSet.{u}) ⟶ D
  prefix_eq : suffixStagePrefix P indices ≫ diagram = F₀
  base_eq : diagram ≫ p = (suffixStage P indices).ι ≫ G
  vertex_eq : ∀ (x : OutsideVertex P) (hx : outsideVertexIndex x ∈ indices),
    outsideCellStageMap P hx ≫ diagram = q x

variable {P F₀ p G q}

namespace SuffixExtensionStage

/-- Partial lifts are ordered by strict extension. -/
instance : Preorder (SuffixExtensionStage P F₀ p G q) where
  le X Y := ∃ h : X.indices ⊆ Y.indices, suffixStageInclusion P h ≫ Y.diagram = X.diagram
  le_refl X := ⟨le_rfl, Category.id_comp _⟩
  le_trans X Y Z := fun ⟨h, hf⟩ ⟨k, hg⟩ ↦ ⟨h.trans k, by
    rw [← hf, ← hg, ← Category.assoc, SSet.Subcomplex.homOfLE_comp]⟩

/-- Start the construction at the original full subcategory. -/
def initial (h : F₀ ≫ p = (fullSubcategory B P).ι ≫ G) :
    SuffixExtensionStage P F₀ p G q where
  indices := ∅
  dimensionInitial := by
    intro s t hs _
    exact hs.elim
  diagram := SSet.Subcomplex.homOfLE (le_of_eq (suffixStage_empty P)) ≫ F₀
  prefix_eq := by rw [← Category.assoc, SSet.Subcomplex.homOfLE_comp]; exact Category.id_comp _
  base_eq := by rw [Category.assoc, h, ← Category.assoc, SSet.Subcomplex.homOfLE_ι]
  vertex_eq _ hx := hx.elim

private theorem union_hom_ext {I : Type*} [Nonempty I] (U : I → Set (OutsideSimplex P))
    {W : SSet.{u}} {f g : (suffixStage P (⋃ i, U i) : SSet.{u}) ⟶ W}
    (h : ∀ i, suffixStageInclusion P (Set.subset_iUnion U i) ≫ f =
      suffixStageInclusion P (Set.subset_iUnion U i) ≫ g) : f = g := by
  apply NatTrans.ext
  funext j
  apply ConcreteCategory.hom_ext
  intro x
  have hx : x.val ∈ (⨆ i, suffixStage P (U i)).obj j := by
    rw [← suffixStage_iUnion]
    exact x.property
  rw [Subfunctor.iSup_obj] at hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  exact congrArg (fun k : (suffixStage P (U i) : SSet.{u}) ⟶ W ↦
    k.app j ⟨x.val, hi⟩) (h i)

/-- Strict maps on a nonempty chain glue on the actual union, including the
fixed base and each chosen comma cone. -/
theorem bddAbove (c : Set (SuffixExtensionStage P F₀ p G q)) (hc : IsChain (· ≤ ·) c)
    (hne : c.Nonempty) : BddAbove c := by
  obtain ⟨X₀, hX₀⟩ := hne
  have : Nonempty c := ⟨⟨X₀, hX₀⟩⟩
  let U : c → Set (OutsideSimplex P) := fun X ↦ X.val.indices
  have hdir : ∀ X Y : c, ∃ Z : c, ∃ (h : suffixStage P (U X) ≤ suffixStage P (U Z))
      (k : suffixStage P (U Y) ≤ suffixStage P (U Z)),
      SSet.Subcomplex.homOfLE h ≫ Z.val.diagram = X.val.diagram ∧
        SSet.Subcomplex.homOfLE k ≫ Z.val.diagram = Y.val.diagram := by
    intro X Y
    by_cases h : X = Y
    · subst Y
      exact ⟨X, le_rfl, le_rfl, Category.id_comp _, Category.id_comp _⟩
    rcases hc X.property Y.property (fun e ↦ h (Subtype.ext e)) with ⟨h, hf⟩ | ⟨h, hf⟩
    · exact ⟨Y, suffixStage_mono P h, le_rfl, hf, Category.id_comp _⟩
    · exact ⟨X, le_rfl, suffixStage_mono P h, Category.id_comp _, hf⟩
  obtain ⟨f, hf⟩ := DiagramDecomposition.exists_iSup_desc
    (fun X ↦ suffixStage P (U X)) (fun X ↦ X.val.diagram) hdir
  let g : (suffixStage P (⋃ i, U i) : SSet.{u}) ⟶ D :=
    SSet.Subcomplex.homOfLE (le_of_eq (suffixStage_iUnion P U)) ≫ f
  have hg (X : c) : suffixStageInclusion P (Set.subset_iUnion U X) ≫ g = X.val.diagram := by
    dsimp only [g]
    rw [← Category.assoc, SSet.Subcomplex.homOfLE_comp]
    exact hf X
  let X' : SuffixExtensionStage P F₀ p G q :=
    { indices := ⋃ i, U i
      dimensionInitial := by
        intro s t hs h
        obtain ⟨X, hX⟩ := Set.mem_iUnion.mp hs
        exact Set.mem_iUnion.mpr ⟨X, X.val.dimensionInitial hX h⟩
      diagram := g
      prefix_eq := by
        let X : c := ⟨X₀, hX₀⟩
        calc
          _ = suffixStagePrefix P (U X) ≫ suffixStageInclusion P (Set.subset_iUnion U X) ≫ g :=
            (suffixStagePrefix_inclusion_assoc P _ _).symm
          _ = F₀ := (congrArg (suffixStagePrefix P (U X) ≫ ·) (hg X)).trans X₀.prefix_eq
      base_eq := by
        apply union_hom_ext U
        intro X
        rw [← Category.assoc, hg X, X.val.base_eq, SSet.Subcomplex.homOfLE_ι_assoc]
      vertex_eq := fun x hx ↦ by
        obtain ⟨X, hX⟩ := Set.mem_iUnion.mp hx
        calc
          _ = outsideCellStageMap P hX ≫ suffixStageInclusion P (Set.subset_iUnion U X) ≫ g :=
            (outsideCellStageMap_inclusion_assoc P hX _ _).symm
          _ = q x := (congrArg (outsideCellStageMap P hX ≫ ·) (hg X)).trans (X.val.vertex_eq x hX) }
  exact ⟨X', fun X hX ↦ ⟨Set.subset_iUnion U ⟨X, hX⟩, hg ⟨X, hX⟩⟩⟩

/-- Adjoin a fresh index using a successor map over the base. Old vertex
cones are preserved by restriction. Every new vertex index equals the
adjoined index, so only that cone must be checked. -/
def prolong (X : SuffixExtensionStage P F₀ p G q) (s : OutsideSimplex P)
    (hlo : ∀ t : OutsideSimplex P, t.1 < s.1 → t ∈ X.indices)
    (f : (suffixStage P (insert s X.indices) : SSet.{u}) ⟶ D)
    (hf : suffixStageInclusion P (Set.subset_insert s X.indices) ≫ f = X.diagram)
    (hp : f ≫ p = (suffixStage P (insert s X.indices)).ι ≫ G)
    (hv : ∀ x : OutsideVertex P, ∀ h : outsideVertexIndex x = s,
      outsideCellStageMap P (Set.mem_insert_iff.mpr (Or.inl h)) ≫ f = q x) :
    SuffixExtensionStage P F₀ p G q where
  indices := insert s X.indices
  dimensionInitial := by
    intro a t hs ht
    rcases Set.mem_insert_iff.mp hs with h | h
    · subst a
      exact Set.mem_insert_of_mem _ (hlo _ ht)
    · exact Set.mem_insert_of_mem _ (X.dimensionInitial h ht)
  diagram := f
  prefix_eq := by
    calc
      _ = suffixStagePrefix P X.indices ≫ suffixStageInclusion P (Set.subset_insert s X.indices) ≫ f :=
        (suffixStagePrefix_inclusion_assoc P _ _).symm
      _ = F₀ := (congrArg (suffixStagePrefix P X.indices ≫ ·) hf).trans X.prefix_eq
  base_eq := hp
  vertex_eq x hx := by
    rcases Set.mem_insert_iff.mp hx with h | h
    · exact hv x h
    · calc
        _ = outsideCellStageMap P h ≫ suffixStageInclusion P (Set.subset_insert s X.indices) ≫ f :=
          (outsideCellStageMap_inclusion_assoc P h _ _).symm
        _ = q x := (congrArg (outsideCellStageMap P h ≫ ·) hf).trans (X.vertex_eq x h)

/-- At a new vertex the entire prescribed comma cone can be used as the
successor map on the cell. The joined boundary is just the left link. -/
theorem exists_vertex_prolongation (X : SuffixExtensionStage P F₀ p G q)
    (x : OutsideVertex P) (hs : outsideVertexIndex x ∉ X.indices)
    (hhi : ∀ t ∈ X.indices, t.1 ≤ 0)
    (hqF : simplicialJoinInl (cellLink P (outsideVertexIndex x)) Δ[0] ≫ q x =
      linkProjection (fullSubcategory B P).ι (SSet.yonedaEquiv.symm x.val) ≫ F₀)
    (hqG : q x ≫ p = outsideCellEvaluation P (outsideVertexIndex x) ≫ G) :
    ∃ Y : SuffixExtensionStage P F₀ p G q, X ≤ Y ∧
      outsideVertexIndex x ∈ Y.indices := by
  let s := outsideVertexIndex x
  let hlo : ∀ t : OutsideSimplex P, t.1 < s.1 → t ∈ X.indices :=
    fun t ht ↦ (Nat.not_lt_zero t.1 ht).elim
  have hnd : s.2.val ∈ B.nonDegenerate s.1 := by
    change x.val ∈ B.nonDegenerate 0
    rw [SSet.nonDegenerate_zero]
    trivial
  let sq := isPushout_outsideCell_successor P s hlo hhi hs hnd
  let L := cellLink P s
  have hleft : simplicialJoinInl L (∂Δ[0] : SSet.{u}) ≫ outsideCellBoundaryLift P s hlo =
      linkProjection (fullSubcategory B P).ι (SSet.yonedaEquiv.symm x.val) ≫
        suffixStagePrefix P X.indices := by
    apply (cancel_mono (suffixStage P X.indices).ι).1
    rw [Category.assoc, Category.assoc, suffixStagePrefix_ι, outsideCellBoundaryLift,
      SSet.Subcomplex.lift_ι, ← Category.assoc, outsideCellBoundary, simplicialJoinInl_naturality,
      Category.id_comp, linkEvaluation_inl]
  have hprev : simplicialJoinInl L (∂Δ[0] : SSet.{u}) ≫
      outsideCellBoundaryLift P s hlo ≫ X.diagram =
        linkProjection (fullSubcategory B P).ι (SSet.yonedaEquiv.symm x.val) ≫ F₀ := by
    rw [← Category.assoc, hleft, Category.assoc, X.prefix_eq]
  obtain ⟨g, hg, hq⟩ := exists_linkVertexPushoutExtension (fullSubcategory B P).ι F₀
    (SSet.yonedaEquiv.symm x.val) (outsideCellBoundaryLift P s hlo) X.diagram hprev (q x) hqF
  let f := sq.isoPushout.hom ≫ g
  have hf : suffixStageInclusion P (Set.subset_insert s X.indices) ≫ f = X.diagram :=
    (sq.inl_isoPushout_hom_assoc g).trans hg
  have hvertex : outsideCellLift P X.indices s ≫ f = q x :=
    (sq.inr_isoPushout_hom_assoc g).trans hq
  have hbase : f ≫ p = (suffixStage P (insert s X.indices)).ι ≫ G := by
    apply sq.hom_ext
    · rw [← Category.assoc, hf, X.base_eq, SSet.Subcomplex.homOfLE_ι_assoc]
    · rw [← Category.assoc, hvertex, hqG, ← Category.assoc, ← outsideCellStageMap_insert,
        outsideCellStageMap_ι]
  have hnew (y : OutsideVertex P) (hy : outsideVertexIndex y = s) :
      outsideCellStageMap P (Set.mem_insert_iff.mpr (Or.inl hy)) ≫ f = q y := by
    have hyx : y = x := eq_of_heq (Sigma.mk.inj_iff.mp hy).2
    subst y
    exact (congrArg (· ≫ f) (outsideCellStageMap_insert P X.indices s)).trans hvertex
  exact ⟨X.prolong s hlo f hf hbase hnew, ⟨Set.subset_insert s X.indices, hf⟩, Set.mem_insert _ _⟩

end SuffixExtensionStage

variable (P F₀ p G q)

/-- **Assembly for HTT Lemma 4.3.2.13.** Given compatible chosen comma cones and strict
positive-dimensional prolongations on the actual successor stages, the partial lifts glue to
a map on the whole ambient simplicial set with the prescribed base, prefix and cones. -/
theorem exists_suffixStageExtension
    (h : F₀ ≫ p = (fullSubcategory B P).ι ≫ G)
    (hqF : ∀ x : OutsideVertex P, simplicialJoinInl (cellLink P (outsideVertexIndex x)) Δ[0] ≫
      q x = linkProjection (fullSubcategory B P).ι (SSet.yonedaEquiv.symm x.val) ≫ F₀)
    (hqG : ∀ x : OutsideVertex P, q x ≫ p = outsideCellEvaluation P (outsideVertexIndex x) ≫ G)
    (hpos : ∀ (X : SuffixExtensionStage P F₀ p G q) (s : OutsideSimplex P),
      s ∉ X.indices →
      (∀ t : OutsideSimplex P, t.1 < s.1 → t ∈ X.indices) →
      (∀ t ∈ X.indices, t.1 ≤ s.1) →
      0 < s.1 →
      ∃ f : (suffixStage P (insert s X.indices) : SSet.{u}) ⟶ D,
        suffixStageInclusion P (Set.subset_insert s X.indices) ≫ f = X.diagram ∧
        f ≫ p = (suffixStage P (insert s X.indices)).ι ≫ G) :
    ∃ f : B ⟶ D, (fullSubcategory B P).ι ≫ f = F₀ ∧ f ≫ p = G ∧
      ∀ x : OutsideVertex P, outsideCellEvaluation P (outsideVertexIndex x) ≫ f = q x := by
  classical
  have : Nonempty (SuffixExtensionStage P F₀ p G q) := ⟨SuffixExtensionStage.initial h⟩
  obtain ⟨X, hX⟩ := zorn_le_nonempty (α := SuffixExtensionStage P F₀ p G q)
    SuffixExtensionStage.bddAbove
  have hU : X.indices = Set.univ := by
    by_contra hU
    have hex : ∃ n, ∃ s : OutsideSimplex P, s.1 = n ∧ s ∉ X.indices := by
      obtain ⟨s, _, hs⟩ := Set.exists_of_ssubset (lt_of_le_of_ne (Set.subset_univ _) hU)
      exact ⟨s.1, s, rfl, hs⟩
    obtain ⟨s, hs_dim, hs⟩ := Nat.find_spec hex
    have hlo : ∀ t : OutsideSimplex P, t.1 < s.1 → t ∈ X.indices := by
      intro t ht
      by_contra hn
      exact Nat.find_min hex (hs_dim ▸ ht) ⟨t, rfl, hn⟩
    have hhi : ∀ t ∈ X.indices, t.1 ≤ s.1 := by
      intro t ht
      exact le_of_not_gt fun hlt ↦ hs (X.dimensionInitial ht hlt)
    have hsucc : ∃ Y : SuffixExtensionStage P F₀ p G q, X ≤ Y ∧ s ∈ Y.indices := by
      rcases s with ⟨n, x⟩
      cases n with
      | zero =>
        exact X.exists_vertex_prolongation x hs hhi (hqF x) (hqG x)
      | succ n =>
        let s : OutsideSimplex P := ⟨n + 1, x⟩
        obtain ⟨g, hg, hp⟩ := hpos X s hs hlo hhi (Nat.zero_lt_succ n)
        have hv (v : OutsideVertex P) (hv : outsideVertexIndex v = s) :
            outsideCellStageMap P (Set.mem_insert_iff.mpr (Or.inl hv)) ≫ g = q v := by
          exact Nat.noConfusion (congrArg Sigma.fst hv)
        exact ⟨X.prolong s hlo g hg hp hv, ⟨Set.subset_insert s X.indices, hg⟩, Set.mem_insert _ _⟩
    obtain ⟨Y, hXY, hsY⟩ := hsucc
    obtain ⟨hYX, _⟩ := hX hXY
    exact hs (hYX hsY)
  have htop : suffixStage P X.indices = ⊤ := by rw [hU, suffixStage_univ]
  have hle : SSet.Subcomplex.range (𝟙 B) ≤ suffixStage P X.indices := by
    rw [htop]
    exact le_top
  let k := SSet.Subcomplex.lift (𝟙 B) hle
  refine ⟨k ≫ X.diagram, ?_, ?_, fun x ↦ ?_⟩
  · have hk : (fullSubcategory B P).ι ≫ k = suffixStagePrefix P X.indices := by
      apply (cancel_mono (suffixStage P X.indices).ι).1
      rw [Category.assoc, SSet.Subcomplex.lift_ι, Category.comp_id, suffixStagePrefix_ι]
    rw [← Category.assoc, hk, X.prefix_eq]
  · rw [Category.assoc, X.base_eq, ← Category.assoc, SSet.Subcomplex.lift_ι, Category.id_comp]
  · have hx : outsideVertexIndex x ∈ X.indices := by rw [hU]; trivial
    have hk : outsideCellEvaluation P (outsideVertexIndex x) ≫ k = outsideCellStageMap P hx := by
      apply (cancel_mono (suffixStage P X.indices).ι).1
      rw [Category.assoc, SSet.Subcomplex.lift_ι, Category.comp_id, outsideCellStageMap_ι]
    rw [← Category.assoc, hk, X.vertex_eq]

end

end HigherToposTheory.PointwiseKanExtension

module

public import HigherToposTheory.Chapter1.GridPrismApproximation
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import all HigherToposTheory.Chapter1.RealizedIntervalGrid
import all HigherToposTheory.Chapter1.RealizedCubicalGrid
import all HigherToposTheory.Chapter1.CubicalBoundaryLifting
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

/-!
# Lifting a grid prism against a Kan fibration

Toward the missing premise of
[HTT Lemma 2.2.3.7, p. 83](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=101),
a strict simplicial homotopy on the incidence grid prism is turned into a
strict lift against a Kan fibration. Each endpoint of the zigzag interval
grid is an anodyne vertex: the grid is obtained from it by attaching its
edges one at a time along one-dimensional horns. The pushout-product with
the boundary of the cubical grid is then anodyne. No Kan hypothesis is
placed on the source or the target of the fibration.
-/

public section

open CategoryTheory Limits SSet Opposite MonoidalCategory CartesianMonoidalCategory MorphismProperty
open HomotopicalAlgebra LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RealizedGrid

noncomputable section

variable {K L : SSet.{u}} {n d : ℕ}

/-! ### The interval grid is built from an endpoint by attaching edges -/

/-- Grid simplices are determined by their nodes. -/
private theorem simplex_ext {m : SimplexCategory} {x y : (intervalGrid.{u} n).obj (op m)}
    (h : ∀ j, intervalSimplexNode x j = intervalSimplexNode y j) : x = y :=
  nerve.ext_of_isThin (funext fun j => ULift.ext (h j))

private theorem nodeVertex_node (a : IntervalNode n) (j : Fin 1) :
    intervalSimplexNode (nodeVertex.{u} a) j = a := rfl

/-- The simplices all of whose nodes satisfy a given condition. -/
private def nodeSubcomplex (n : ℕ) (S : IntervalNode n → Prop) :
    (intervalGrid.{u} n).Subcomplex where
  obj U := {x | ∀ j, S (intervalSimplexNode (m := U.unop) x j)}
  map _ _ hx _ := hx _

private theorem mem_nodeSubcomplex {S : IntervalNode n → Prop} {m : SimplexCategory}
    (x : (intervalGrid.{u} n).obj (op m)) :
    x ∈ (nodeSubcomplex n S).obj (op m) ↔ ∀ j, S (intervalSimplexNode x j) := Iff.rfl

/-- Simplices with all node indices at most `k`. -/
private abbrev lowerPart (n k : ℕ) := nodeSubcomplex.{u} n fun a => a.index.val ≤ k

/-- Simplices with all node indices `k` or `k + 1`. -/
private abbrev edgePart (n k : ℕ) :=
  nodeSubcomplex.{u} n fun a => k ≤ a.index.val ∧ a.index.val ≤ k + 1

/-- Simplices with all node indices equal to `k`. -/
private abbrev vertexPart (n k : ℕ) := nodeSubcomplex.{u} n fun a => a.index.val = k

/-- Attaching the edge from the node `k` to the node `k + 1`. -/
private theorem bicartSq_lowerPart (n k : ℕ) :
    Subcomplex.BicartSq (vertexPart.{u} n k) (lowerPart n k) (edgePart n k)
      (lowerPart n (k + 1)) where
  sup_eq := by
    ext ⟨m⟩ x
    simp only [Subfunctor.max_obj, Set.mem_union, mem_nodeSubcomplex]
    constructor
    · rintro (h | h) j
      · exact (h j).trans (Nat.le_succ k)
      · exact (h j).2
    · intro h
      by_cases h' : ∀ j, (intervalSimplexNode x j).index.val ≤ k
      · exact Or.inl h'
      · push Not at h'
        obtain ⟨j₀, hj₀⟩ := h'
        refine Or.inr fun j => ⟨?_, h j⟩
        have := (intervalSimplexNode_indices_close x j j₀).2
        omega
  inf_eq := by
    ext ⟨m⟩ x
    simp only [Subfunctor.min_obj, Set.mem_inter_iff, mem_nodeSubcomplex]
    constructor
    · rintro ⟨h₁, h₂⟩ j
      exact le_antisymm (h₁ j) (h₂ j).1
    · intro h
      exact ⟨fun j => (h j).le, fun j => ⟨(h j).ge, (h j).le.trans (Nat.le_succ k)⟩⟩

private theorem node_eq_iff {a c : IntervalNode n} : a = c ↔ a.index.val = c.index.val :=
  ⟨fun h => h ▸ rfl, fun h => IntervalNode.ext (Fin.ext h)⟩

/-- The nodes of the incidence edge indexed by `i` are those of index `i` and `i + 1`. -/
private theorem chart_nodes_iff (i : Fin (width n)) (a : IntervalNode n) :
    (a = chartSource i ∨ a = chartTarget i) ↔ (i.val ≤ a.index.val ∧ a.index.val ≤ i.val + 1) := by
  rw [node_eq_iff, node_eq_iff]
  unfold chartSource chartTarget lowerNode upperNode
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega

private theorem chart_node (i : Fin (width n)) {m : ℕ} (f : ⦋m⦌ ⟶ ⦋1⦌) (j : Fin (m + 1)) :
    intervalSimplexNode ((chart.{u} i).app (op ⦋m⦌) (stdSimplex.objEquiv.symm f)) j =
      if f.toOrderHom j = 0 then chartSource i else chartTarget i := by
  rw [chart_app, intervalSimplexNode_map]
  exact chartEdge_node i _

/-- A simplex whose nodes lie on an incidence edge factors through its chart. -/
private theorem exists_chart_of_nodes (i : Fin (width n)) {m : ℕ} (x : (intervalGrid.{u} n) _⦋m⦌)
    (h : ∀ j, intervalSimplexNode x j = chartSource i ∨ intervalSimplexNode x j = chartTarget i) :
    ∃ f : ⦋m⦌ ⟶ ⦋1⦌, (chart.{u} i).app _ (stdSimplex.objEquiv.symm f) = x := by
  classical
  let g : Fin (m + 1) →o Fin 2 :=
    ⟨fun j => if intervalSimplexNode x j = chartSource i then 0 else 1, by
      intro j k hjk
      by_cases hj : intervalSimplexNode x j = chartSource i
      · simp [hj]
      by_cases hk : intervalSimplexNode x k = chartSource i
      · have ht := (h j).resolve_left hj
        have hts := intervalSimplexNode_mono x hjk
        rw [ht, hk] at hts
        exact (chartSource_ne_chartTarget i (le_antisymm (chartSource_le_chartTarget i) hts)).elim
      · simp [hj, hk]⟩
  refine ⟨SimplexCategory.Hom.mk g, simplex_ext fun j => ?_⟩
  rw [chart_node]
  change (if (if intervalSimplexNode x j = chartSource i then (0 : Fin 2) else 1) = 0
    then _ else _) = _
  by_cases hj : intervalSimplexNode x j = chartSource i
  · simp [hj]
  · have h1 : (1 : Fin 2) ≠ 0 := by decide
    simp only [hj, h1, ↓reduceIte]
    exact ((h j).resolve_left hj).symm

/-- The chart of an incidence edge, as a map onto the simplices over that edge. -/
private def edgeLift (i : Fin (width n)) : (Δ[1] : SSet.{u}) ⟶ (edgePart.{u} n i.val : SSet) :=
  Subcomplex.lift (chart i) (by
    rintro ⟨m⟩ _ ⟨z, rfl⟩
    induction m using SimplexCategory.rec with | _ m => ?_
    obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective z
    rw [mem_nodeSubcomplex]
    intro j
    rw [chart_node]
    apply (chart_nodes_iff i _).1
    split_ifs <;> simp)

private instance (i : Fin (width n)) : IsIso (edgeLift.{u} i) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨m⟩
  induction m using SimplexCategory.rec with | _ m => ?_
  rw [isIso_iff_bijective]
  constructor
  · intro z₁ z₂ h
    obtain ⟨f₁, rfl⟩ := stdSimplex.objEquiv.symm.surjective z₁
    obtain ⟨f₂, rfl⟩ := stdSimplex.objEquiv.symm.surjective z₂
    have h' : (chart i).app _ (stdSimplex.objEquiv.symm f₁) =
        (chart i).app _ (stdSimplex.objEquiv.symm f₂) := congrArg Subtype.val h
    congr 1
    ext j
    have hj := (chart_node i f₁ j).symm.trans
      ((congrArg (fun x => intervalSimplexNode x j) h').trans (chart_node i f₂ j))
    have hne := chartSource_ne_chartTarget i
    refine congrArg Fin.val ?_
    split_ifs at hj with h₁ h₂ h₂
    · rw [h₁, h₂]
    · exact (hne hj).elim
    · exact (hne hj.symm).elim
    · exact (Fin.eq_one_of_ne_zero _ h₁).trans (Fin.eq_one_of_ne_zero _ h₂).symm
  · rintro ⟨x, hx⟩
    obtain ⟨f, hf⟩ := exists_chart_of_nodes i x (fun j => (chart_nodes_iff i _).2 (hx j))
    exact ⟨stdSimplex.objEquiv.symm f, Subtype.ext hf⟩

/-- A grid vertex, as a map onto the simplices constant at that vertex. -/
private def vertexLift (c : IntervalNode n) (k : ℕ) (hc : c.index.val = k) :
    (Δ[0] : SSet.{u}) ⟶ (vertexPart.{u} n k : SSet) :=
  Subcomplex.lift (SSet.const (nodeVertex c)) (by
    rintro ⟨m⟩ _ ⟨z, rfl⟩
    rw [mem_nodeSubcomplex]
    intro j
    rw [intervalSimplexNode_const, hc])

private instance (c : IntervalNode n) (k : ℕ) (hc : c.index.val = k) :
    IsIso (vertexLift.{u} c k hc) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨m⟩
  rw [isIso_iff_bijective]
  constructor
  · intro z₁ z₂ _
    apply stdSimplex.objEquiv.injective
    ext j
    have h₁ := (stdSimplex.objEquiv z₁).toOrderHom j |>.isLt
    have h₂ := (stdSimplex.objEquiv z₂).toOrderHom j |>.isLt
    simp only [SimplexCategory.len_mk] at h₁ h₂
    omega
  · rintro ⟨x, hx⟩
    refine ⟨stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0), Subtype.ext ?_⟩
    apply simplex_ext
    intro j
    rw [mem_nodeSubcomplex] at hx
    simp only [vertexLift]
    exact node_eq_iff.2 (hc.trans (hx j).symm)

private theorem δ_one_comp_chart (i : Fin (width n)) :
    stdSimplex.δ 1 ≫ chart.{u} i = SSet.const (nodeVertex (chartSource i)) := by
  rw [chart, stdSimplex.δ_comp_yonedaEquiv_symm, (chartEdge i).src_eq]
  exact SSet.yonedaEquiv_symm_zero (nodeVertex (chartSource i))

private theorem δ_zero_comp_chart (i : Fin (width n)) :
    stdSimplex.δ 0 ≫ chart.{u} i = SSet.const (nodeVertex (chartTarget i)) := by
  rw [chart, stdSimplex.δ_comp_yonedaEquiv_symm, (chartEdge i).tgt_eq]
  exact SSet.yonedaEquiv_symm_zero (nodeVertex (chartTarget i))

private theorem vertexPart_le_edgePart (k : ℕ) : vertexPart.{u} n k ≤ edgePart n k :=
  fun _ _ h j => ⟨(h j).ge, (h j).le.trans (Nat.le_succ k)⟩

/-- The node of index `i` is attached to the incidence edge `i` along a one-dimensional horn. -/
private theorem anodyneExtensions_vertexPart_edgePart (i : Fin (width n)) :
    anodyneExtensions (Subcomplex.homOfLE (vertexPart_le_edgePart.{u} (n := n) i.val)) := by
  obtain ⟨e, c, hc, he⟩ : ∃ (e : Fin 2) (c : IntervalNode n) (_ : c.index.val = i.val),
      stdSimplex.δ e ≫ chart.{u} i = SSet.const (nodeVertex c) := by
    by_cases hi : i.val % 2 = 0
    · refine ⟨1, chartSource i, ?_, δ_one_comp_chart i⟩
      simp [chartSource, hi, lowerNode]
    · refine ⟨0, chartTarget i, ?_, δ_zero_comp_chart i⟩
      simp [chartTarget, hi, lowerNode]
  have hsq : vertexLift.{u} c i.val hc ≫ Subcomplex.homOfLE (vertexPart_le_edgePart i.val) =
      stdSimplex.δ e ≫ edgeLift i := by
    rw [← cancel_mono (edgePart n i.val).ι]
    simp only [Category.assoc, Subcomplex.homOfLE_ι, vertexLift, edgeLift, Subcomplex.lift_ι, he]
  let l : (Δ[0] : SSet.{u}) ≅ (vertexPart.{u} n i.val : SSet) := asIso (vertexLift c i.val hc)
  let r : (Δ[1] : SSet.{u}) ≅ (edgePart.{u} n i.val : SSet) := asIso (edgeLift i)
  exact (anodyneExtensions.arrow_mk_iso_iff
    (Arrow.isoMk (f := Arrow.mk (stdSimplex.δ e)) l r hsq)).1 (endpoint_isAnodyne e)

private theorem vertexPart_zero_le (k : ℕ) : vertexPart.{u} n 0 ≤ lowerPart n k :=
  fun _ _ h j => (h j).trans_le (Nat.zero_le k)

/-- The edges of index below `k` are attached to the initial node one at a time. -/
private theorem anodyneExtensions_lowerPart (k : ℕ) (hk : k ≤ width n) :
    anodyneExtensions (Subcomplex.homOfLE (vertexPart_zero_le.{u} (n := n) k)) := by
  induction k with
  | zero =>
    have h' : lowerPart.{u} n 0 ≤ vertexPart n 0 := fun _ _ h j => Nat.le_zero.mp (h j)
    have : IsIso (Subcomplex.homOfLE (vertexPart_zero_le.{u} (n := n) 0)) :=
      ⟨Subcomplex.homOfLE h', rfl, rfl⟩
    exact .of_isIso _
  | succ k ih =>
    have e : Subcomplex.homOfLE (vertexPart_zero_le.{u} (n := n) (k + 1)) =
        Subcomplex.homOfLE (vertexPart_zero_le k) ≫
          Subcomplex.homOfLE (bicartSq_lowerPart.{u} n k).le₂₄ := rfl
    rw [e]
    refine comp_mem _ _ _ (ih (by omega)) ?_
    exact MorphismProperty.of_isPushout (bicartSq_lowerPart n k).isPushout
      (anodyneExtensions_vertexPart_edgePart ⟨k, by omega⟩)

private theorem anodyneExtensions_endpoint_false (n : ℕ) :
    anodyneExtensions (SSet.const (nodeVertex (endpointNode n false)) :
      (Δ[0] : SSet.{u}) ⟶ intervalGrid n) := by
  have htop : lowerPart.{u} n (width n) = ⊤ := by
    ext ⟨m⟩ x
    simp only [Subfunctor.top_obj, Set.mem_univ, iff_true]
    exact fun j => Nat.le_of_lt_succ (intervalSimplexNode x j).index.isLt
  have : IsIso (lowerPart.{u} n (width n)).ι := (Subfunctor.eq_top_iff_isIso _).mp htop
  have h0 : (endpointNode n false).index.val = 0 := rfl
  have e : SSet.const (nodeVertex (endpointNode n false)) =
      vertexLift.{u} (endpointNode n false) 0 h0 ≫
        Subcomplex.homOfLE (vertexPart_zero_le (width n)) ≫ (lowerPart n (width n)).ι := by
    simp [vertexLift]
  rw [e]
  exact comp_mem _ _ _ (.of_isIso _)
    (comp_mem _ _ _ (anodyneExtensions_lowerPart _ le_rfl) (.of_isIso _))

/-- The reflection of the grid exchanging its two endpoints. -/
private def reflectNode (a : IntervalNode n) : IntervalNode n := ⟨a.index.rev⟩

private theorem reflectNode_monotone :
    Monotone (fun a : ULift.{u} (IntervalNode n) => ULift.up (reflectNode a.down)) := by
  rintro ⟨a⟩ ⟨b⟩ h
  change a ≤ b at h
  change reflectNode a ≤ reflectNode b
  rcases h with rfl | ⟨ha, h⟩
  · exact le_rfl
  · right
    have hw : width n % 2 = 0 := by unfold width; omega
    have := a.index.isLt
    have := b.index.isLt
    simp only [reflectNode, Fin.val_rev]
    omega

private def reflectMap (n : ℕ) : intervalGrid.{u} n ⟶ intervalGrid n :=
  nerveMap (reflectNode_monotone (n := n)).functor

private theorem reflectMap_node {m : SimplexCategory} (x : (intervalGrid.{u} n).obj (op m))
    (j : Fin (m.len + 1)) :
    intervalSimplexNode ((reflectMap n).app _ x) j = reflectNode (intervalSimplexNode x j) := rfl

private instance : IsIso (reflectMap.{u} n) := by
  have h : reflectMap.{u} n ≫ reflectMap n = 𝟙 _ := by
    apply SSet.hom_ext
    rintro ⟨m⟩
    apply ConcreteCategory.hom_ext
    intro x
    apply simplex_ext
    intro j
    simp [reflectMap_node, reflectNode]
  exact ⟨reflectMap n, h, h⟩

/-- Each endpoint vertex of the interval grid is an anodyne extension. -/
theorem anodyneExtensions_endpoint (n : ℕ) (b : Bool) :
    anodyneExtensions (SSet.const (nodeVertex (endpointNode n b)) :
      (Δ[0] : SSet.{u}) ⟶ intervalGrid n) := by
  cases b
  · exact anodyneExtensions_endpoint_false n
  · have e : (SSet.const (nodeVertex (endpointNode n true)) : (Δ[0] : SSet.{u}) ⟶ _) =
        SSet.const (nodeVertex (endpointNode n false)) ≫ reflectMap.{u} n := by
      rw [SSet.const_comp]
      refine congrArg SSet.const (simplex_ext fun j => ?_)
      rw [reflectMap_node, nodeVertex_node, nodeVertex_node]
      exact node_eq_iff.2 (by simp [reflectNode, endpointNode])
    rw [e]
    exact comp_mem _ _ _ (anodyneExtensions_endpoint_false n) (.of_isIso _)

variable {q : K ⟶ L} {a : (simplicialCubeBoundary d : SSet) ⟶ K} {b : simplicialCube d ⟶ L}

/-- A grid prism lifts strictly against a Kan fibration. The lift starts at
the lower corner and agrees with the sides before applying `q`. -/
theorem GridPrism.exists_prismLift [Fibration q] (P : GridPrism n q a b) :
    ∃ M : intervalGrid n ⊗ cubicalGrid n d ⟶ K,
      gridEnd n _ false ≫ M = P.lower ∧
      intervalGrid n ◁ (gridBoundary n d).ι ≫ M = P.sides ≫ a ∧
      M ≫ q = P.prism := by
  let j : (Δ[0] : SSet.{u}) ⟶ intervalGrid n := SSet.const (nodeVertex (endpointNode n false))
  let i := (gridBoundary n d).ι
  let s := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) j i
  have hs : anodyneExtensions s.ι :=
    anodyneExtensions_pushoutObjObjι' s (anodyneExtensions_endpoint n false)
  have hj (X : SSet.{u}) : j ▷ X = snd _ _ ≫ gridEnd n X false := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [j, SSet.comp_const]
    · simp
  have cw : (j ▷ _) ≫ P.sides ≫ a = ((Δ[0] : SSet.{u}) ◁ i) ≫ snd _ _ ≫ P.lower := by
    rw [hj, Category.assoc, P.bottom_corner.symm, whiskerLeft_snd_assoc]
  let top := s.isPushout.desc (P.sides ≫ a) (snd _ _ ≫ P.lower) cw
  have sq : CommSq top s.ι q P.prism := ⟨by
    apply s.isPushout.hom_ext
    · rw [s.isPushout.inl_desc_assoc, Category.assoc, P.side.symm]
      exact (s.inl_ι_assoc P.prism).symm
    · rw [s.isPushout.inr_desc_assoc, Category.assoc, ← P.bottom]
      rw [s.inr_ι_assoc]
      change _ = (j ▷ _) ≫ P.prism
      rw [hj, Category.assoc]⟩
  obtain ⟨l⟩ := ((hs q ((fibration_iff q).mp inferInstance)).sq_hasLift sq).exists_lift
  refine ⟨l.l, ?_, ?_, l.fac_right⟩
  · let e : cubicalGrid n d ⟶ (Δ[0] : SSet.{u}) ⊗ cubicalGrid n d :=
      lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
    have he : gridEnd n _ false = e ≫ s.inr ≫ s.ι := by
      rw [s.inr_ι]
      change _ = e ≫ (j ▷ _)
      rw [hj, ← Category.assoc, lift_snd, Category.id_comp]
    rw [he, Category.assoc, Category.assoc, l.fac_left, s.isPushout.inr_desc, ← Category.assoc,
      lift_snd, Category.id_comp]
  · have h : s.inl ≫ s.ι = intervalGrid n ◁ (gridBoundary n d).ι := s.inl_ι
    rw [← h, Category.assoc, l.fac_left, s.isPushout.inl_desc]

/-- The upper end of a lift of the prism restricts on the boundary to the
upper end of the sides, and lies over the prescribed top. -/
theorem GridPrism.upperEnd_lift (P : GridPrism n q a b) {M : intervalGrid n ⊗ cubicalGrid n d ⟶ K}
    (hside : intervalGrid n ◁ (gridBoundary n d).ι ≫ M = P.sides ≫ a) (hq : M ≫ q = P.prism) :
    (gridBoundary n d).ι ≫ gridEnd n _ true ≫ M = gridEnd n _ true ≫ P.sides ≫ a ∧
      (gridEnd n _ true ≫ M) ≫ q = P.upper ≫ b := by
  refine ⟨?_, ?_⟩
  · rw [← gridEnd_naturality_assoc, hside]
  · rw [Category.assoc, hq, P.top]

/-- The upper end of a strict prism lift. -/
theorem GridPrism.exists_upperLift [Fibration q] (P : GridPrism n q a b) :
    ∃ l : cubicalGrid n d ⟶ K,
      (gridBoundary n d).ι ≫ l = gridEnd n _ true ≫ P.sides ≫ a ∧ l ≫ q = P.upper ≫ b := by
  obtain ⟨M, -, hside, hq⟩ := P.exists_prismLift
  exact ⟨gridEnd n _ true ≫ M, P.upperEnd_lift hside hq⟩

/-- The upper corner equation of a grid prism, in the form of the comparison
of pairs `(gridBoundary n d).ι ⟶ (simplicialCubeBoundary d).ι`. -/
theorem GridPrism.upper_corner (P : GridPrism n q a b) :
    (gridBoundary n d).ι ≫ P.upper =
      (gridEnd n _ true ≫ P.sides) ≫ (simplicialCubeBoundary d).ι := by
  rw [Category.assoc]
  exact P.top_corner

/-- For a Kan fibration between Kan complexes, a grid prism solves the cubical
boundary square once its upper end is a Kan-class comparison of pairs. -/
theorem GridPrism.hasLift_of_kanClass [K.KanComplex] [L.KanComplex] [Fibration q]
    (P : GridPrism n q a b) (sq : CommSq a (simplicialCubeBoundary d).ι q b)
    (hs : IsIso (toKanHomotopyCategory.map (gridEnd n _ true ≫ P.sides)))
    (ht : IsIso (toKanHomotopyCategory.map P.upper)) :
    sq.HasLift := by
  obtain ⟨l, hl, hq⟩ := P.exists_upperLift
  exact hasLift_of_kanClass_pair (simplicialCubeBoundary d).ι (gridBoundary n d).ι q
    (gridEnd n _ true ≫ P.sides) P.upper P.upper_corner hs ht sq
    ⟨l, hl.trans (Category.assoc _ _ _).symm, hq⟩

end
end HigherToposTheory.RealizedGrid

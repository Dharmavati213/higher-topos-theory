module

public import HigherToposTheory.Chapter1.GridPrismApproximation
import all HigherToposTheory.Chapter1.CubicalBoundaryLifting
import all HigherToposTheory.Chapter1.RealizedBooleanCube
import all HigherToposTheory.Chapter1.RealizedCubicalGrid
import all LeanFormalizations.Quasicategories.KanSequentialGluing

/-!
# Face-preserving grid comparisons in the Kan homotopy category

A lift descends along the top corner of a grid prism from `exists_gridPrism`
through `hasLift_of_kanClass_pair` once the comparison from the incidence grid
to the Boolean cube is inverted in the Kan homotopy category, both on the whole
grid and on the boundary. This is an input to the geometric-to-Kan premise of
[HTT Lemma 2.2.3.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=101).

Truncating the indices of the interval grid one step at a time gives a chain
of order comparisons of nerve maps from the identity to a constant map. Hence
the interval grid, the product grid and the Boolean cube are contractible, and
every map from the grid to the cube is inverted. On the boundaries we compare
the covers by the grid faces and by the coordinate faces of the cube. An
intersection that requires both endpoints of a coordinate is empty on both
sides. Any other intersection is a product of interval grids and endpoint
vertices in the grid and an intersection of coordinate faces in the cube, both
contractible.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RealizedGrid

noncomputable section

/-- The cylinder between the nerve maps of two pointwise comparable monotone maps. -/
private def orderCylinder {A B : Type u} [Preorder A] [Preorder B] (f g : A → B)
    (hf : Monotone f) (hg : Monotone g) (h : ∀ a, f a ≤ g a) :
    nerve A ⊗ (Δ[1] : SSet.{u}) ⟶ nerve B where
  app _ := ↾fun x ↦
    let t := (SSet.stdSimplex.objEquiv x.2).toOrderHom
    Monotone.functor (f := fun i ↦ if t i = 0 then f (x.1.obj i) else g (x.1.obj i)) (by
      intro i j hij
      have hA := leOfHom (x.1.map (homOfLE hij))
      have hT : t i ≤ t j := t.monotone hij
      dsimp only
      by_cases hi : t i = 0
      · by_cases hj : t j = 0
        · simpa only [ite_eq_left hi, ite_eq_left hj] using hf hA
        · simpa only [ite_eq_left hi, ite_eq_right hj] using (hf hA).trans (h _)
      · have hj : t j ≠ 0 := fun e ↦ hi (Fin.le_zero_iff.mp (e ▸ hT))
        simpa only [ite_eq_right hi, ite_eq_right hj] using hg hA)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply nerve.ext_of_isThin
    rfl

/-- Pointwise comparable monotone maps have equal nerve maps in the Kan homotopy category. -/
private theorem map_nerveMap_eq_of_le {A B : Type u} [Preorder A] [Preorder B] (f g : A → B)
    (hf : Monotone f) (hg : Monotone g) (h : ∀ a, f a ≤ g a) :
    toKanHomotopyCategory.map (nerveMap hf.functor) =
      toKanHomotopyCategory.map (nerveMap hg.functor) := by
  have h₀ : SSet.ι₀ ≫ orderCylinder f g hf hg h = nerveMap hf.functor := by
    apply SSet.hom_ext
    rintro ⟨⟨m⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    apply nerve.ext_of_isThin
    funext j
    change (if (0 : Fin 2) = 0 then f (x.obj j) else g (x.obj j)) = f (x.obj j)
    rw [ite_eq_left rfl]
  have h₁ : SSet.ι₁ ≫ orderCylinder f g hf hg h = nerveMap hg.functor := by
    apply SSet.hom_ext
    rintro ⟨⟨m⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    apply nerve.ext_of_isThin
    funext j
    change (if (1 : Fin 2) = 0 then f (x.obj j) else g (x.obj j)) = g (x.obj j)
    rw [ite_eq_right (by decide)]
  exact map_eq_of_homotopy_of_inverts_anodyneExtensions _
    (fun _ _ _ hi ↦ isIso_toKanHomotopyCategory_map_of_anodyneExtensions hi)
    (simplicialHomotopyOfCylinder _ h₀ h₁)

/-- A simplicial set whose identity agrees with a constant map in the Kan homotopy category
is contractible there. -/
private theorem kanContractible_of_map_id_eq {X : SSet.{u}} (v : X _⦋0⦌)
    (h : toKanHomotopyCategory.map (𝟙 X) = toKanHomotopyCategory.map (SSet.const v)) :
    IsIso (toKanHomotopyCategory.map (terminal.from X)) := by
  refine ⟨⟨toKanHomotopyCategory.map (SSet.const v : ⊤_ SSet.{u} ⟶ X), ?_, ?_⟩⟩
  · rw [← Functor.map_comp, SSet.comp_const, ← h, CategoryTheory.Functor.map_id]
  · rw [← Functor.map_comp, terminal.hom_ext (SSet.const v ≫ terminal.from X) (𝟙 _),
      CategoryTheory.Functor.map_id]

private theorem kanContractible_of_iso {X Y : SSet.{u}} (e : X ≅ Y)
    (hY : IsIso (toKanHomotopyCategory.map (terminal.from Y))) :
    IsIso (toKanHomotopyCategory.map (terminal.from X)) := by
  rw [terminal.hom_ext (terminal.from X) (e.hom ≫ terminal.from Y), Functor.map_comp]
  infer_instance

private theorem kanContractible_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) :
    IsIso (toKanHomotopyCategory.map (terminal.from X)) := by
  have : IsIso (terminal.from X) := isIso_of_isTerminal hX terminalIsTerminal _
  infer_instance

private theorem kanContractible_stdSimplexZero :
    IsIso (toKanHomotopyCategory.map (terminal.from (Δ[0] : SSet.{u}))) :=
  kanContractible_of_isTerminal stdSimplex.isTerminalObj₀

private theorem kanContractible_tensor {X Y : SSet.{u}}
    (hX : IsIso (toKanHomotopyCategory.map (terminal.from X)))
    (hY : IsIso (toKanHomotopyCategory.map (terminal.from Y))) :
    IsIso (toKanHomotopyCategory.map (terminal.from (X ⊗ Y))) := by
  let T := ⊤_ SSet.{u}
  have : IsIso (terminal.from (T ⊗ T)) := by
    refine ⟨⟨lift (𝟙 T) (𝟙 T), ?_, terminal.hom_ext _ _⟩⟩
    apply CartesianMonoidalCategory.hom_ext <;> exact terminal.hom_ext _ _
  rw [terminal.hom_ext (terminal.from (X ⊗ Y))
      ((terminal.from X ⊗ₘ terminal.from Y) ≫ terminal.from (T ⊗ T)),
    Functor.map_comp, Functor.Monoidal.map_tensor]
  infer_instance

/-- Truncate the indices of the incidence grid at a given index. -/
private def clampNode {n : ℕ} (k : ℕ) (hk : k ≤ width n) (a : IntervalNode n) : IntervalNode n :=
  ⟨⟨min a.index.val k, by have := a.index.isLt; omega⟩⟩

private theorem clampNode_mono {n : ℕ} (k : ℕ) (hk : k ≤ width n) :
    Monotone (clampNode k hk) := by
  intro a b h
  rcases h with rfl | ⟨ha, hab⟩
  · exact le_rfl
  · by_cases hc : min a.index.val k = min b.index.val k
    · exact Or.inl (IntervalNode.ext (Fin.ext hc))
    · refine Or.inr ?_
      change min a.index.val k % 2 = 0 ∧
        (min a.index.val k + 1 = min b.index.val k ∨ min b.index.val k + 1 = min a.index.val k)
      omega

private theorem clampNode_le_succ {n : ℕ} (k : ℕ) (hk : k + 1 ≤ width n) (hk2 : k % 2 = 0)
    (a : IntervalNode n) : clampNode k (by omega) a ≤ clampNode (k + 1) hk a := by
  by_cases hc : min a.index.val k = min a.index.val (k + 1)
  · exact Or.inl (IntervalNode.ext (Fin.ext hc))
  · refine Or.inr ?_
    change min a.index.val k % 2 = 0 ∧
      (min a.index.val k + 1 = min a.index.val (k + 1) ∨ min a.index.val (k + 1) + 1 = min a.index.val k)
    omega

private theorem clampNode_succ_le {n : ℕ} (k : ℕ) (hk : k + 1 ≤ width n) (hk2 : k % 2 = 1)
    (a : IntervalNode n) : clampNode (k + 1) hk a ≤ clampNode k (by omega) a := by
  by_cases hc : min a.index.val (k + 1) = min a.index.val k
  · exact Or.inl (IntervalNode.ext (Fin.ext hc))
  · refine Or.inr ?_
    change min a.index.val (k + 1) % 2 = 0 ∧
      (min a.index.val (k + 1) + 1 = min a.index.val k ∨ min a.index.val k + 1 = min a.index.val (k + 1))
    omega

private def clampLift {n : ℕ} (k : ℕ) (hk : k ≤ width n) :
    ULift.{u} (IntervalNode n) → ULift.{u} (IntervalNode n) :=
  fun a ↦ ULift.up (clampNode k hk a.down)

private theorem clampLift_mono {n : ℕ} (k : ℕ) (hk : k ≤ width n) :
    Monotone (clampLift.{u} k hk) :=
  fun _ _ h ↦ clampNode_mono k hk h

private theorem map_clamp_eq {n : ℕ} (k : ℕ) (hk : k ≤ width n) :
    toKanHomotopyCategory.map (nerveMap (clampLift_mono.{u} k hk).functor) =
      toKanHomotopyCategory.map (nerveMap (clampLift_mono.{u} 0 (Nat.zero_le _)).functor) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih (by omega)]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · exact (map_nerveMap_eq_of_le _ _ _ _
        (fun a : ULift.{u} (IntervalNode n) ↦ clampNode_le_succ k hk h a.down)).symm
    · exact map_nerveMap_eq_of_le _ _ _ _
        (fun a : ULift.{u} (IntervalNode n) ↦ clampNode_succ_le k hk h a.down)

/-- The incidence grid of a subdivided interval is contractible in the Kan homotopy category. -/
theorem intervalGrid_terminal_isIso_kanClass (n : ℕ) :
    IsIso (toKanHomotopyCategory.map (terminal.from (intervalGrid.{u} n))) := by
  apply kanContractible_of_map_id_eq (nodeVertex ⟨0⟩)
  have h₁ : nerveMap (clampLift_mono.{u} (width n) le_rfl).functor = 𝟙 (intervalGrid.{u} n) := by
    apply SSet.hom_ext
    rintro ⟨⟨m⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    apply nerve.ext_of_isThin
    funext j
    change ULift.up (clampNode (width n) le_rfl (x.obj j).down) = x.obj j
    congr 1
    apply IntervalNode.ext
    apply Fin.ext
    exact min_eq_left (Nat.le_of_lt_succ (x.obj j).down.index.isLt)
  have h₀ : nerveMap (clampLift_mono.{u} 0 (Nat.zero_le (width n))).functor =
      SSet.const (nodeVertex ⟨0⟩) := by
    apply SSet.hom_ext
    rintro ⟨⟨m⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    apply nerve.ext_of_isThin
    funext j
    refine Eq.trans ?_ (congrArg ULift.up (intervalSimplexNode_const ⟨0⟩ x j)).symm
    change ULift.up (clampNode 0 (Nat.zero_le (width n)) (x.obj j).down) = _
    congr 1
    apply IntervalNode.ext
    apply Fin.ext
    exact Nat.min_zero _
  rw [← h₁, ← h₀]
  exact map_clamp_eq _ _

/-- The product grid is contractible in the Kan homotopy category. -/
theorem cubicalGrid_terminal_isIso_kanClass (n d : ℕ) :
    IsIso (toKanHomotopyCategory.map (terminal.from (cubicalGrid.{u} n d))) := by
  induction d with
  | zero => exact kanContractible_stdSimplexZero
  | succ d ih => exact kanContractible_tensor (intervalGrid_terminal_isIso_kanClass n) ih

open RealizedBooleanCube

/-- Sets of coordinate faces that never require both endpoints of one coordinate. -/
private def FaceConsistent {d : ℕ} (J : Finset (Fin d × Bool)) : Prop :=
  ∀ i, (i, false) ∈ J → (i, true) ∉ J

/-- The coordinate faces of the Boolean cube, indexed by a coordinate and an endpoint. -/
private abbrev cubeFaceCover {d : ℕ} (p : Fin d × Bool) : (simplicialCube.{u} d).Subcomplex :=
  face p.1 p.2

private theorem mem_cubeFaceInter_iff {d m : ℕ} (J : Finset (Fin d × Bool))
    (x : (simplicialCube.{u} d) _⦋m⦌) :
    x ∈ (J.inf cubeFaceCover).obj (op ⦋m⦌) ↔ ∀ p ∈ J, ∀ j, (ULift.up p.1 ∈ x.obj j ↔ p.2 = true) := by
  rw [mem_finsetInf_subcomplex_iff]
  exact forall₂_congr fun p _ ↦ mem_face p.1 p.2

private theorem cubeFaceInter_hasHomotopyInverse {d : ℕ} (J : Finset (Fin d × Bool))
    (hJ : FaceConsistent J) :
    HasSimplicialHomotopyInverse (terminal.from ((J.inf cubeFaceCover.{u}).toSSet)) := by
  let c : Set (ULift.{u} (Fin d)) := {k | (k.down, true) ∈ J}
  let s : Set (ULift.{u} (Fin d)) → Set (ULift.{u} (Fin d)) := fun x ↦ x ∩ c
  let hs : Monotone s := fun _ _ h ↦ Set.inter_subset_inter_left c h
  let hle : ∀ x, s x ≤ x := fun _ ↦ Set.inter_subset_left
  refine subcomplexTerminal_hasHomotopyInverse _ c ?_ s hs hle ?_ ?_
  · apply (mem_cubeFaceInter_iff J (nerveEquiv.symm c)).mpr
    rintro ⟨i, b⟩ hp j
    change (i, true) ∈ J ↔ b = true
    cases b
    · exact iff_of_false (hJ i hp) (by decide)
    · exact iff_of_true hp rfl
  · intro m x j
    have hx := (mem_cubeFaceInter_iff J x.val).mp x.property
    apply Set.inter_eq_right.mpr
    intro k hk
    exact (hx (k.down, true) hk j).mpr rfl
  · intro m x t
    have hx := (mem_cubeFaceInter_iff J x.val).mp x.property
    apply (mem_cubeFaceInter_iff J _).mpr
    rintro ⟨i, b⟩ hp j
    change ULift.up i ∈ ((nerveTimedMap s hs hle).app _ (x.val, t)).obj j ↔ b = true
    rw [nerveTimedMap_obj]
    split_ifs
    · exact ⟨fun h ↦ (hx _ hp j).mp h.1,
        fun hb ↦ ⟨(hx _ hp j).mpr hb, show (i, true) ∈ J from hb ▸ hp⟩⟩
    · exact hx _ hp j

/-- The Boolean cube is contractible in the Kan homotopy category. -/
theorem _root_.HigherToposTheory.simplicialCube_terminal_isIso_kanClass (d : ℕ) :
    IsIso (toKanHomotopyCategory.map (terminal.from (simplicialCube.{u} d))) := by
  have h := inverted_of_homotopyInverse (cubeFaceInter_hasHomotopyInverse.{u}
    (∅ : Finset (Fin d × Bool)) (fun _ h ↦ absurd h (Finset.notMem_empty _)))
  rw [Finset.inf_empty] at h
  exact kanContractible_of_iso (Subcomplex.topIso _).symm h

/-- Every map from the product grid to the Boolean cube is inverted in the
Kan homotopy category, since both are contractible there. -/
theorem gridComparison_isIso_kanClass {n d : ℕ} (ρ : cubicalGrid.{u} n d ⟶ simplicialCube d) :
    IsIso (toKanHomotopyCategory.map ρ) := by
  have := cubicalGrid_terminal_isIso_kanClass.{u} n d
  have := simplicialCube_terminal_isIso_kanClass.{u} d
  rw [← isIso_comp_right_iff _ (toKanHomotopyCategory.map (terminal.from (simplicialCube d))),
    ← Functor.map_comp, terminal.hom_ext (ρ ≫ _) (terminal.from _)]
  infer_instance

/-- The vertex subcomplex at the chosen endpoint of the interval grid. -/
private def endpointSubcomplex (n : ℕ) (b : Bool) : (intervalGrid.{u} n).Subcomplex :=
  Subcomplex.range (SSet.const (nodeVertex (endpointNode n b)) : (Δ[0] : SSet.{u}) ⟶ intervalGrid n)

private theorem endpointSubcomplex_kanContractible (n : ℕ) (b : Bool) :
    IsIso (toKanHomotopyCategory.map (terminal.from (endpointSubcomplex.{u} n b).toSSet)) := by
  let f : (Δ[0] : SSet.{u}) ⟶ intervalGrid n := SSet.const (nodeVertex (endpointNode n b))
  have : Mono f := ⟨fun g h _ ↦ stdSimplex.isTerminalObj₀.hom_ext g h⟩
  exact kanContractible_of_iso (asIso (Subcomplex.toRange f)).symm kanContractible_stdSimplexZero

private theorem endpointSubcomplex_node {n : ℕ} {b : Bool} {m : ℕ} {x : (intervalGrid.{u} n) _⦋m⦌}
    (hx : x ∈ (endpointSubcomplex n b).obj (op ⦋m⦌)) (j : Fin (m + 1)) :
    intervalSimplexNode x j = endpointNode n b := by
  obtain ⟨y, rfl⟩ := hx
  exact intervalSimplexNode_const _ y j

private theorem not_mem_endpointSubcomplex_both {n : ℕ} {m : ℕ} {x : (intervalGrid.{u} n) _⦋m⦌}
    (h₀ : x ∈ (endpointSubcomplex n false).obj (op ⦋m⦌))
    (h₁ : x ∈ (endpointSubcomplex n true).obj (op ⦋m⦌)) : False := by
  have h := (endpointSubcomplex_node h₀ 0).symm.trans (endpointSubcomplex_node h₁ 0)
  have h' := congrArg (fun a : IntervalNode n ↦ a.index.val) h
  change 0 = 2 * (n + 1) at h'
  omega

/-- The subcomplex of the product grid with prescribed coordinate subcomplexes. -/
private def gridBox (n d : ℕ) (S : Fin d → (intervalGrid.{u} n).Subcomplex) :
    (cubicalGrid.{u} n d).Subcomplex :=
  match d, S with
  | 0, _ => ⊤
  | d + 1, S => (S 0).prod (gridBox n d (fun i ↦ S i.succ))

private theorem mem_gridBox_iff (n : ℕ) {d : ℕ} (S : Fin d → (intervalGrid.{u} n).Subcomplex)
    {m : SimplexCategoryᵒᵖ} (x : (cubicalGrid.{u} n d).obj m) :
    x ∈ (gridBox n d S).obj m ↔ ∀ i, (gridProjection n d i).app m x ∈ (S i).obj m := by
  induction d with
  | zero => exact iff_of_true (Set.mem_univ _) (fun i ↦ i.elim0)
  | succ d ih =>
    rw [Fin.forall_fin_succ]
    change x.1 ∈ (S 0).obj m ∧ x.2 ∈ (gridBox n d _).obj m ↔ _
    rw [ih]
    rfl

private theorem gridBox_kanContractible (n : ℕ) {d : ℕ} (S : Fin d → (intervalGrid.{u} n).Subcomplex)
    (hS : ∀ i, IsIso (toKanHomotopyCategory.map (terminal.from (S i).toSSet))) :
    IsIso (toKanHomotopyCategory.map (terminal.from (gridBox n d S).toSSet)) := by
  induction d with
  | zero => exact kanContractible_of_iso (Subcomplex.topIso _) (cubicalGrid_terminal_isIso_kanClass n 0)
  | succ d ih =>
    exact kanContractible_of_iso (Subcomplex.prodIso _ _)
      (kanContractible_tensor (hS 0) (ih _ fun i ↦ hS i.succ))

private theorem mem_range_gridFace_zero (n d : ℕ) (b : Bool) {m : SimplexCategoryᵒᵖ}
    (x : (cubicalGrid.{u} n (d + 1)).obj m)
    (h : (gridProjection n (d + 1) 0).app m x ∈ (endpointSubcomplex n b).obj m) :
    x ∈ (Subcomplex.range (gridFace n d 0 b)).obj m := by
  obtain ⟨z, hz⟩ := h
  refine ⟨x.2, ?_⟩
  rw [gridFace_first]
  exact Prod.ext hz rfl

private theorem mem_range_gridFace_iff (n d : ℕ) (i : Fin (d + 1)) (b : Bool) {m : SimplexCategoryᵒᵖ}
    (x : (cubicalGrid.{u} n (d + 1)).obj m) :
    x ∈ (Subcomplex.range (gridFace n d i b)).obj m ↔
      (gridProjection n (d + 1) i).app m x ∈ (endpointSubcomplex n b).obj m := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨stdSimplex.const 0 0 m, ?_⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (gridFace_projection_self n d i b) m) y).symm
  · intro h
    induction d with
    | zero => exact Fin.eq_zero i ▸ mem_range_gridFace_zero n 0 b x (Fin.eq_zero i ▸ h)
    | succ d ih =>
      induction i using Fin.cases with
      | zero => exact mem_range_gridFace_zero n (d + 1) b x h
      | succ j =>
        obtain ⟨y, hy⟩ := ih j x.2 h
        refine ⟨(x.1, y), ?_⟩
        change (x.1, (gridFace n d j b).app m y) = x
        rw [hy]
        rfl

/-- The grid faces, indexed by a coordinate and an endpoint. -/
private abbrev gridFaceCover (n d : ℕ) (p : Fin (d + 1) × Bool) :
    (cubicalGrid.{u} n (d + 1)).Subcomplex :=
  Subcomplex.range (gridFace n d p.1 p.2)

/-- The coordinate subcomplexes cut out by a consistent set of grid faces. -/
private def faceBoxFactor (n : ℕ) {d : ℕ} (J : Finset (Fin d × Bool)) (i : Fin d) :
    (intervalGrid.{u} n).Subcomplex :=
  if (i, false) ∈ J then endpointSubcomplex n false
  else if (i, true) ∈ J then endpointSubcomplex n true else ⊤

private theorem faceBoxFactor_kanContractible (n : ℕ) {d : ℕ} (J : Finset (Fin d × Bool)) (i : Fin d) :
    IsIso (toKanHomotopyCategory.map (terminal.from (faceBoxFactor.{u} n J i).toSSet)) := by
  have h : faceBoxFactor.{u} n J i = endpointSubcomplex n false ∨
      faceBoxFactor.{u} n J i = endpointSubcomplex n true ∨ faceBoxFactor.{u} n J i = ⊤ := by
    unfold faceBoxFactor
    split_ifs <;> simp
  rcases h with h | h | h <;> rw [h]
  · exact endpointSubcomplex_kanContractible n false
  · exact endpointSubcomplex_kanContractible n true
  · exact kanContractible_of_iso (Subcomplex.topIso _) (intervalGrid_terminal_isIso_kanClass n)

private theorem gridFaceInter_eq (n d : ℕ) (J : Finset (Fin (d + 1) × Bool)) (hJ : FaceConsistent J) :
    J.inf (gridFaceCover.{u} n d) = gridBox n (d + 1) (faceBoxFactor n J) := by
  ext m x
  rw [mem_finsetInf_subcomplex_iff, mem_gridBox_iff]
  constructor
  · intro h i
    unfold faceBoxFactor
    split_ifs with h₀ h₁
    · exact (mem_range_gridFace_iff n d i false x).mp (h _ h₀)
    · exact (mem_range_gridFace_iff n d i true x).mp (h _ h₁)
    · exact Set.mem_univ _
  · rintro h ⟨i, b⟩ hp
    apply (mem_range_gridFace_iff n d i b x).mpr
    have hi := h i
    unfold faceBoxFactor at hi
    cases b
    · rwa [ite_eq_left hp] at hi
    · rwa [ite_eq_right (hJ i · hp), ite_eq_left hp] at hi

private theorem gridFaceInter_eq_bot {n d : ℕ} {J : Finset (Fin (d + 1) × Bool)} {i : Fin (d + 1)}
    (h₀ : (i, false) ∈ J) (h₁ : (i, true) ∈ J) : J.inf (gridFaceCover.{u} n d) = ⊥ := by
  ext m x
  obtain ⟨⟨k⟩⟩ := m
  rw [mem_finsetInf_subcomplex_iff]
  refine ⟨fun h ↦ ?_, False.elim⟩
  exact (not_mem_endpointSubcomplex_both ((mem_range_gridFace_iff n d i false x).mp (h _ h₀))
    ((mem_range_gridFace_iff n d i true x).mp (h _ h₁))).elim

private theorem cubeFaceInter_eq_bot {d : ℕ} {J : Finset (Fin d × Bool)} {i : Fin d}
    (h₀ : (i, false) ∈ J) (h₁ : (i, true) ∈ J) : J.inf (cubeFaceCover.{u} (d := d)) = ⊥ := by
  ext m x
  obtain ⟨⟨k⟩⟩ := m
  rw [mem_cubeFaceInter_iff]
  refine ⟨fun h ↦ ?_, False.elim⟩
  exact (Bool.false_ne_true ((h _ h₀ 0).mp ((h _ h₁ 0).mpr rfl))).elim

private theorem gridFaceCover_le_preimage {n d : ℕ}
    {ρ : cubicalGrid.{u} n (d + 1) ⟶ simplicialCube (d + 1)}
    (hρ : PreservesGridFaces n (d + 1) ρ) (p : Fin (d + 1) × Bool) :
    gridFaceCover n d p ≤ (cubeFaceCover p).preimage ρ := by
  rintro m _ ⟨y, rfl⟩
  exact (preservesGridFaces_succ ρ).mp hρ p.1 p.2 m ⟨y, rfl⟩

private theorem gridFaceInterComparison_isIso {n d : ℕ}
    {ρ : cubicalGrid.{u} n (d + 1) ⟶ simplicialCube (d + 1)}
    (hρ : PreservesGridFaces n (d + 1) ρ) (J : Finset (Fin (d + 1) × Bool)) :
    IsIso (toKanHomotopyCategory.map (subcomplexComparison ρ
      (finsetInf_le_preimage ρ _ _ (gridFaceCover_le_preimage hρ) J))) := by
  by_cases hJ : FaceConsistent J
  · apply subcomplexComparison_isIso_of_terminal
    · rw [gridFaceInter_eq n d J hJ]
      exact gridBox_kanContractible n _ (faceBoxFactor_kanContractible n J)
    · exact inverted_of_homotopyInverse (cubeFaceInter_hasHomotopyInverse J hJ)
  · obtain ⟨i, h₀, h₁⟩ : ∃ i, (i, false) ∈ J ∧ (i, true) ∈ J := by
      simp only [FaceConsistent, not_forall, not_not, exists_prop] at hJ
      exact hJ
    let g := subcomplexComparison ρ (show (⊥ : (cubicalGrid.{u} n (d + 1)).Subcomplex) ≤
      (⊥ : (simplicialCube.{u} (d + 1)).Subcomplex).preimage ρ from bot_le)
    have : IsIso g := isIso_of_isInitial Subcomplex.isInitialBot Subcomplex.isInitialBot _
    exact subcomplexComparison_isIso_of_eq ρ (inferInstance : IsIso (toKanHomotopyCategory.map g))
      (gridFaceInter_eq_bot h₀ h₁).symm (cubeFaceInter_eq_bot h₀ h₁).symm

private theorem sup_gridFaceCover (n d : ℕ) :
    Finset.univ.sup (gridFaceCover.{u} n d) = gridBoundary n (d + 1) := by
  rw [Finset.sup_univ_eq_iSup, iSup_prod]
  rfl

private theorem sup_cubeFaceCover (d : ℕ) :
    Finset.univ.sup (cubeFaceCover.{u} (d := d)) = simplicialCubeBoundary d := by
  rw [Finset.sup_univ_eq_iSup, iSup_prod, simplicialCubeBoundary, ← iSup_sup_eq]
  congr 1
  funext i
  rw [iSup_bool_eq]
  rfl

/-- A face-preserving grid comparison carries the grid boundary into the
boundary of the Boolean cube. -/
theorem gridBoundary_le_preimage {n d : ℕ} {ρ : cubicalGrid.{u} n d ⟶ simplicialCube d}
    (hρ : PreservesGridFaces n d ρ) :
    gridBoundary n d ≤ (simplicialCubeBoundary d).preimage ρ := by
  cases d with
  | zero => exact bot_le
  | succ d =>
    rw [← sup_gridFaceCover, ← sup_cubeFaceCover]
    exact finsetSup_le_preimage ρ _ _ (gridFaceCover_le_preimage hρ) Finset.univ

/-- The restriction of a face-preserving grid comparison to the boundaries. -/
def gridBoundaryRestriction {n d : ℕ} {ρ : cubicalGrid.{u} n d ⟶ simplicialCube d}
    (hρ : PreservesGridFaces n d ρ) :
    (gridBoundary n d : SSet.{u}) ⟶ (simplicialCubeBoundary d : SSet.{u}) :=
  subcomplexComparison ρ (gridBoundary_le_preimage hρ)

@[reassoc]
theorem gridBoundaryRestriction_ι {n d : ℕ} {ρ : cubicalGrid.{u} n d ⟶ simplicialCube d}
    (hρ : PreservesGridFaces n d ρ) :
    gridBoundaryRestriction hρ ≫ (simplicialCubeBoundary d).ι = (gridBoundary n d).ι ≫ ρ :=
  subcomplexComparison_ι _ _

/-- For a face-preserving comparison from the product grid to the Boolean cube,
every boundary comparison compatible with it is inverted in the Kan homotopy
category. In dimension zero both boundaries are empty. -/
theorem gridBoundaryComparison_isIso_kanClass {n d : ℕ}
    {ρ : cubicalGrid.{u} n d ⟶ simplicialCube d} (hρ : PreservesGridFaces n d ρ)
    (s : (gridBoundary n d : SSet.{u}) ⟶ (simplicialCubeBoundary d : SSet.{u}))
    (hs : (gridBoundary n d).ι ≫ ρ = s ≫ (simplicialCubeBoundary d).ι) :
    IsIso (toKanHomotopyCategory.map s) := by
  obtain rfl : s = gridBoundaryRestriction hρ := by
    apply (cancel_mono (simplicialCubeBoundary d).ι).mp
    rw [gridBoundaryRestriction_ι, hs]
  cases d with
  | zero =>
    let g := subcomplexComparison ρ (show (⊥ : (cubicalGrid.{u} n 0).Subcomplex) ≤
      (⊥ : (simplicialCube.{u} 0).Subcomplex).preimage ρ from bot_le)
    have : IsIso g := isIso_of_isInitial Subcomplex.isInitialBot Subcomplex.isInitialBot _
    exact subcomplexComparison_isIso_of_eq ρ (inferInstance : IsIso (toKanHomotopyCategory.map g))
      rfl (by simp [simplicialCubeBoundary])
  | succ d =>
    exact subcomplexComparison_isIso_of_eq ρ
      (finsetCover_isIso_of_intersections ρ _ _ (gridFaceCover_le_preimage hρ)
        (gridFaceInterComparison_isIso hρ) Finset.univ)
      (sup_gridFaceCover n d) (sup_cubeFaceCover (d + 1))

/-- The top corner of a grid prism is a comparison of pairs inverted in the
Kan homotopy category: on the boundary and on the whole grid. -/
theorem GridPrism.top_isIso_kanClass {K L : SSet.{u}} {n d : ℕ} {q : K ⟶ L}
    {a : (simplicialCubeBoundary d : SSet) ⟶ K} {b : simplicialCube d ⟶ L}
    (R : GridPrism n q a b) :
    IsIso (toKanHomotopyCategory.map (gridEnd n _ true ≫ R.sides)) ∧
      IsIso (toKanHomotopyCategory.map R.upper) :=
  ⟨gridBoundaryComparison_isIso_kanClass R.faces _ (R.top_corner.trans (Category.assoc _ _ _).symm),
    gridComparison_isIso_kanClass R.upper⟩

end
end HigherToposTheory.RealizedGrid

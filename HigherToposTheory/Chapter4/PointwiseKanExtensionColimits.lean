module

public import HigherToposTheory.Chapter4.PointwiseKanExtensionTheorem
import HigherToposTheory.Chapter2.RelativeOvercategoryRightFibration
import HigherToposTheory.Chapter2.StandardHornBoundaryJoin
import all HigherToposTheory.Chapter4.PointwiseKanExtensionAssembly
import all HigherToposTheory.Chapter4.PointwiseKanExtensionDegenerateLink
public import HigherToposTheory.Chapter4.RelativeColimitBaseChange
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter4.RelativeInitialProductBoundary
import HigherToposTheory.Chapter5.RightExactInvariance
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.Quasicategories.UndercategoryRelativeLifting
import LeanFormalizations.Quasicategories.ZeroBoundaryHornJoinPushout

/-!
# Relative colimits along pointwise left Kan extensions

[HTT Lemma 4.3.2.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=292),
printed pp. 274–277. Restriction to the original diagram induces a trivial
Kan fibration of relative undercategories. At a nondegenerate successor,
the two ordinary boundaries join to the boundary of the joined simplex,
and its first vertex is controlled by the given pointwise colimit.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.PointwiseKanExtension

noncomputable section

open LeanFormalizations.Quasicategories
  (boundaryFirstVertex hasLiftingProperty_joinExtensionsRelativeComparison_of_isPushout_of_hasLift
   isIso_simplicialJoinInr_boundary_zero prefixPointJoinBoundary_isPushout
   prefixPointJoinBoundaryToBoundary prefixPointJoinBoundaryToBoundary_ι
   prefixPointJoinStdIso prefixPointJoinStdIso_base prefixPointJoinStdIso_point
   simplicialJoinAssociator simplicialJoinAssociator_naturality simplicialJoinInl_comp_associator)

private abbrev joinBoundaryPredecessor (n m : ℕ) : ℕ :=
  match n with
  | 0 => m
  | a + 1 => a + m + 1

private structure StandardJoinBoundary (n m : ℕ) where
  shape : simplicialJoin (Δ[n] : SSet.{u}) Δ[m] ≅ Δ[joinBoundaryPredecessor n m + 1]
  left : simplicialJoin (∂Δ[n] : SSet.{u}) Δ[m] ⟶ ∂Δ[joinBoundaryPredecessor n m + 1]
  right : simplicialJoin (Δ[n] : SSet.{u}) ∂Δ[m] ⟶ ∂Δ[joinBoundaryPredecessor n m + 1]
  isPushout : IsPushout
    (simplicialJoinBifunctor.map (𝟙 (∂Δ[n] : SSet.{u}) ×ₘ (boundary m).ι))
    (simplicialJoinBifunctor.map ((boundary n).ι ×ₘ 𝟙 (∂Δ[m] : SSet.{u}))) left right
  left_ι : left ≫ (boundary (joinBoundaryPredecessor n m + 1)).ι = simplicialJoinBifunctor.map ((boundary n).ι ×ₘ 𝟙 Δ[m]) ≫ shape.hom
  right_ι : right ≫ (boundary (joinBoundaryPredecessor n m + 1)).ι = simplicialJoinBifunctor.map (𝟙 Δ[n] ×ₘ (boundary m).ι) ≫ shape.hom
  first : firstVertex n ≫ simplicialJoinInl Δ[n] Δ[m] ≫ shape.hom =
    firstVertex (joinBoundaryPredecessor n m + 1)

set_option backward.isDefEq.respectTransparency false in
private def standardJoinBoundary (n m : ℕ) : StandardJoinBoundary.{u} n m := by
  cases n with
  | zero =>
    let j := (boundary.{u} m).ι
    let a := simplicialJoinInr (∂Δ[0] : SSet.{u}) (∂Δ[m] : SSet.{u})
    let b := simplicialJoinInr (∂Δ[0] : SSet.{u}) (Δ[m] : SSet.{u})
    let : IsIso a := isIso_simplicialJoinInr_boundary_zero _
    let : IsIso b := isIso_simplicialJoinInr_boundary_zero _
    refine ⟨prefixPointJoinStdIso m, inv b ≫ boundary.ι (0 : Fin (m + 2)),
      prefixPointJoinBoundaryToBoundary m, ?_, ?_, prefixPointJoinBoundaryToBoundary_ι m, ?_⟩
    · refine (prefixPointJoinBoundary_isPushout.{u} m).of_iso (asIso a) (Iso.refl _) (asIso b)
        (Iso.refl _) ?_ ?_ ?_ ?_ |>.flip
      · dsimp only [a, asIso_hom, Iso.refl_hom]
        rw [simplicialJoinInr_naturality, Category.id_comp, Category.comp_id]
        rfl
      · exact (simplicialJoinInr_naturality (𝟙 (∂Δ[0] : SSet.{u})) j).symm
      · simp
      · change boundary.ι (0 : Fin (m + 2)) ≫ 𝟙 _ = b ≫ (inv b ≫ boundary.ι (0 : Fin (m + 2)))
        simp
    · apply (cancel_epi b).1
      rw [← Category.assoc b, IsIso.hom_inv_id_assoc, boundary.ι_ι, ← Category.assoc b,
        simplicialJoinInr_naturality, Category.id_comp]
      exact (prefixPointJoinStdIso_base m).symm
    · have h : firstVertex.{u} 0 = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [h, Category.id_comp]
      exact prefixPointJoinStdIso_point m
  | succ n =>
    let k := (boundary.{u} (n + 1)).ι
    let j := (boundary.{u} m).ι
    let a := simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[m] : SSet.{u}))
    let b := simplicialJoinBifunctor.map (𝟙 (Δ[n + 1] : SSet.{u}) ×ₘ j)
    let W := Subcomplex.range a ⊔ Subcomplex.range b
    let s := W.lift a le_sup_left
    let t := W.lift b le_sup_right
    have po := simplicialJoin_isPushout k j (Q := W) rfl
    let e := standardBoundaryJoinArrowIso po (Subcomplex.lift_ι _ _) (Subcomplex.lift_ι _ _)
    let l := Arrow.leftFunc.mapIso e.val
    refine ⟨standardHornBoundaryJoinIso n m, s ≫ l.hom, t ≫ l.hom, ?_, ?_, ?_, ?_⟩
    · exact po.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) l
        (by simp [j]) (by simp [k]) (by simp [s, a]) (by simp [t, b])
    · have hw := Arrow.w e.val.hom
      change e.val.hom.left ≫ (boundary (n + m + 2)).ι = W.ι ≫ e.val.hom.right at hw
      rw [e.property] at hw
      change (s ≫ e.val.hom.left) ≫ (boundary (n + m + 2)).ι = _
      rw [Category.assoc, hw, Subcomplex.lift_ι_assoc]
    · have hw := Arrow.w e.val.hom
      change e.val.hom.left ≫ (boundary (n + m + 2)).ι = W.ι ≫ e.val.hom.right at hw
      rw [e.property] at hw
      change (t ≫ e.val.hom.left) ≫ (boundary (n + m + 2)).ι = _
      rw [Category.assoc, hw, Subcomplex.lift_ι_assoc]
    · apply SSet.yonedaEquiv.injective
      simp only [SSet.yonedaEquiv_comp]
      exact standardHornBoundaryJoinIso_inl_zero n m

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_joinedBoundaryExtension_of_firstVertex {L D E : SSet.{u}} (p : D ⟶ E)
    [InnerFibration p] (n m : ℕ) (g : simplicialJoin L (Δ[n] : SSet.{u}) ⟶ D)
    (hg : IsRelativeColimitDiagram p (simplicialJoinBifunctor.map (𝟙 L ×ₘ firstVertex n) ≫ g))
    (a : simplicialJoin (simplicialJoin L Δ[n]) (∂Δ[m] : SSet.{u}) ⟶ D)
    (b : simplicialJoin (simplicialJoin L ∂Δ[n]) (Δ[m] : SSet.{u}) ⟶ D)
    (base : simplicialJoin (simplicialJoin L Δ[n]) (Δ[m] : SSet.{u}) ⟶ E)
    (hab : simplicialJoinBifunctor.map
        (simplicialJoinBifunctor.map (𝟙 L ×ₘ (boundary n).ι) ×ₘ 𝟙 (∂Δ[m] : SSet.{u})) ≫ a =
      simplicialJoinBifunctor.map (𝟙 (simplicialJoin L ∂Δ[n]) ×ₘ (boundary m).ι) ≫ b)
    (ha : simplicialJoinInl (simplicialJoin L Δ[n]) ∂Δ[m] ≫ a = g)
    (hpa : a ≫ p = simplicialJoinBifunctor.map (𝟙 (simplicialJoin L Δ[n]) ×ₘ (boundary m).ι) ≫ base)
    (hpb : b ≫ p = simplicialJoinBifunctor.map
      (simplicialJoinBifunctor.map (𝟙 L ×ₘ (boundary n).ι) ×ₘ 𝟙 (Δ[m] : SSet.{u})) ≫ base) :
    ∃ f : simplicialJoin (simplicialJoin L Δ[n]) (Δ[m] : SSet.{u}) ⟶ D,
      simplicialJoinBifunctor.map (𝟙 (simplicialJoin L Δ[n]) ×ₘ (boundary m).ι) ≫ f = a ∧
      simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (𝟙 L ×ₘ (boundary n).ι) ×ₘ 𝟙 Δ[m]) ≫ f = b ∧
      f ≫ p = base := by
  let J := simplicialJoinFixedLeft L
  let R := joinBoundaryPredecessor n m
  let e := standardJoinBoundary.{u} n m
  let k := J.map (boundary n).ι
  let j := (boundary.{u} m).ι
  let shape := simplicialJoinAssociator L (Δ[n] : SSet.{u}) Δ[m] ≪≫ J.mapIso e.shape
  let left := (simplicialJoinAssociator L Δ[n] ∂Δ[m]).hom ≫ J.map e.right
  let right := (simplicialJoinAssociator L ∂Δ[n] Δ[m]).hom ≫ J.map e.left
  let : PreservesColimitsOfShape WalkingSpan J :=
    simplicialJoinFixedLeft_preservesConnectedColimits WalkingSpan L
  have po : IsPushout (simplicialJoinBifunctor.map (k ×ₘ 𝟙 (∂Δ[m] : SSet.{u})))
      (simplicialJoinBifunctor.map (𝟙 _ ×ₘ j)) left right := by
    refine (e.isPushout.flip.map J).of_iso'
      (simplicialJoinAssociator L ∂Δ[n] ∂Δ[m])
      (simplicialJoinAssociator L Δ[n] ∂Δ[m])
      (simplicialJoinAssociator L ∂Δ[n] Δ[m]) (Iso.refl _) ?_ ?_ ?_ ?_
    · exact (simplicialJoinAssociator_naturality (𝟙 L) (boundary n).ι (𝟙 (∂Δ[m] : SSet.{u}))).symm
    · have h := simplicialJoinAssociator_naturality (𝟙 L) (𝟙 (∂Δ[n] : SSet.{u})) j
      rw [← prod_id, LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id] at h
      exact h.symm
    · simp only [left, Iso.refl_hom, Category.comp_id]
    · simp only [right, Iso.refl_hom, Category.comp_id]
  have left_ι : left ≫ J.map (boundary (R + 1)).ι =
      simplicialJoinBifunctor.map (𝟙 (simplicialJoin L Δ[n]) ×ₘ j) ≫ shape.hom := by
    have h : simplicialJoinBifunctor.map (𝟙 (simplicialJoin L Δ[n]) ×ₘ j) ≫
        (simplicialJoinAssociator L Δ[n] Δ[m]).hom =
        (simplicialJoinAssociator L Δ[n] ∂Δ[m]).hom ≫
          J.map (simplicialJoinBifunctor.map (𝟙 (Δ[n] : SSet.{u}) ×ₘ j)) := by
      have h := simplicialJoinAssociator_naturality (𝟙 L) (𝟙 (Δ[n] : SSet.{u})) j
      rw [← prod_id, LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id] at h
      exact h
    change ((simplicialJoinAssociator L Δ[n] ∂Δ[m]).hom ≫ J.map e.right) ≫
      J.map (boundary (R + 1)).ι = _ ≫ (simplicialJoinAssociator L Δ[n] Δ[m]).hom ≫ J.map e.shape.hom
    rw [Category.assoc, ← J.map_comp, e.right_ι, J.map_comp]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ J.map e.shape.hom) h.symm) |>.trans
      (Category.assoc _ _ _)
  have right_ι : right ≫ J.map (boundary (R + 1)).ι =
      simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[m] : SSet.{u})) ≫ shape.hom := by
    have h : simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[m] : SSet.{u})) ≫
        (simplicialJoinAssociator L Δ[n] Δ[m]).hom =
        (simplicialJoinAssociator L ∂Δ[n] Δ[m]).hom ≫
          J.map (simplicialJoinBifunctor.map ((boundary n).ι ×ₘ 𝟙 (Δ[m] : SSet.{u}))) :=
      simplicialJoinAssociator_naturality (𝟙 L) (boundary n).ι (𝟙 (Δ[m] : SSet.{u}))
    change ((simplicialJoinAssociator L ∂Δ[n] Δ[m]).hom ≫ J.map e.left) ≫
      J.map (boundary (R + 1)).ι = _ ≫ (simplicialJoinAssociator L Δ[n] Δ[m]).hom ≫ J.map e.shape.hom
    rw [Category.assoc, ← J.map_comp, e.left_ι, J.map_comp]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ J.map e.shape.hom) h.symm) |>.trans
      (Category.assoc _ _ _)
  have hleg : simplicialJoinInl (simplicialJoin L Δ[n]) ∂Δ[m] ≫ left ≫ J.map (boundary (R + 1)).ι =
      J.map (simplicialJoinInl Δ[n] Δ[m] ≫ e.shape.hom) := by
    rw [left_ι, ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality, Category.id_comp]
    change simplicialJoinInl (simplicialJoin L Δ[n]) Δ[m] ≫
      (simplicialJoinAssociator L Δ[n] Δ[m]).hom ≫ J.map e.shape.hom = _
    have h : simplicialJoinInl (simplicialJoin L Δ[n]) Δ[m] ≫
        (simplicialJoinAssociator L Δ[n] Δ[m]).hom = J.map (simplicialJoinInl Δ[n] Δ[m]) :=
      simplicialJoinInl_comp_associator L Δ[n] Δ[m]
    rw [← Category.assoc, h, ← J.map_comp]
  have hfirst : J.map (boundaryFirstVertexMap R) =
      J.map (firstVertex n) ≫ simplicialJoinInl (simplicialJoin L Δ[n]) ∂Δ[m] ≫ left := by
    let : Mono (J.map (boundary (R + 1)).ι) := simplicialJoin_map_mono (𝟙 L) (boundary (R + 1)).ι
    apply (cancel_mono (J.map (boundary (R + 1)).ι)).1
    rw [← J.map_comp, boundaryFirstVertexMap_ι, Category.assoc, Category.assoc, hleg,
      ← J.map_comp, e.first]
  let boundaryDiagram := po.desc a b hab
  have hpa' : left ≫ boundaryDiagram = a := po.inl_desc _ _ _
  have hpb' : right ≫ boundaryDiagram = b := po.inr_desc _ _ _
  have hb : boundaryDiagram ≫ p = J.map (boundary (R + 1)).ι ≫ (shape.inv ≫ base) := by
    apply po.hom_ext
    · rw [← Category.assoc, hpa', hpa, ← Category.assoc left, left_ι,
        Category.assoc, Iso.hom_inv_id_assoc]
    · rw [← Category.assoc, hpb', hpb, ← Category.assoc right, right_ι,
        Category.assoc, Iso.hom_inv_id_assoc]
      rfl
  have h0 : J.map (boundaryFirstVertexMap R) ≫ boundaryDiagram = J.map (firstVertex n) ≫ g := by
    rw [hfirst, Category.assoc, Category.assoc, hpa', ha]
  obtain ⟨f, hf, hp⟩ :=
    exists_relativeJoinedBoundaryExtension p R hg boundaryDiagram (shape.inv ≫ base) hb h0
  refine ⟨shape.hom ≫ f, ?_, ?_, ?_⟩
  · rw [← Category.assoc, ← left_ι, Category.assoc]
    exact (congrArg (left ≫ ·) hf).trans hpa'
  · change simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[m] : SSet.{u})) ≫ (shape.hom ≫ f) = b
    rw [← Category.assoc, ← right_ι, Category.assoc]
    exact (congrArg (right ≫ ·) hf).trans hpb'
  · rw [Category.assoc, hp, Iso.hom_inv_id_assoc]

section SuffixMaps

variable {C X Y : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
    (r : X ⟶ Y) (G : C ⟶ Y) (a : (fullSubcategory C P : SSet.{u}) ⟶ X)

private structure SuffixMapStage where
  indices : Set (OutsideSimplex P)
  dimensionInitial : IsDimensionInitial indices
  diagram : (suffixStage P indices : SSet.{u}) ⟶ X
  prefix_eq : suffixStagePrefix P indices ≫ diagram = a
  base_eq : diagram ≫ r = (suffixStage P indices).ι ≫ G

variable {P r G a}

private instance : Preorder (SuffixMapStage P r G a) where
  le X Y := ∃ h : X.indices ⊆ Y.indices, suffixStageInclusion P h ≫ Y.diagram = X.diagram
  le_refl X := ⟨le_rfl, Category.id_comp _⟩
  le_trans X Y Z := fun ⟨h, hf⟩ ⟨k, hg⟩ ↦ ⟨h.trans k, by
    rw [← hf, ← hg, ← Category.assoc, SSet.Subcomplex.homOfLE_comp]⟩

private theorem SuffixMapStage.bddAbove (c : Set (SuffixMapStage P r G a))
    (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) : BddAbove c := by
  obtain ⟨X₀, hX₀⟩ := hne
  let : Nonempty c := ⟨⟨X₀, hX₀⟩⟩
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
  let u := SSet.Subcomplex.homOfLE (le_of_eq (suffixStage_iUnion P U)) ≫ f
  have hu (X : c) : suffixStageInclusion P (Set.subset_iUnion U X) ≫ u = X.val.diagram := by
    dsimp only [u]
    rw [← Category.assoc, SSet.Subcomplex.homOfLE_comp]
    exact hf X
  let X' : SuffixMapStage P r G a :=
    { indices := ⋃ i, U i
      dimensionInitial := by
        intro s t hs h
        obtain ⟨X, hX⟩ := Set.mem_iUnion.mp hs
        exact Set.mem_iUnion.mpr ⟨X, X.val.dimensionInitial hX h⟩
      diagram := u
      prefix_eq := by
        let X : c := ⟨X₀, hX₀⟩
        rw [← suffixStagePrefix_inclusion P (Set.subset_iUnion U X), Category.assoc, hu]
        exact X.val.prefix_eq
      base_eq := by
        apply SuffixExtensionStage.union_hom_ext U
        intro X
        rw [← Category.assoc, hu X, X.val.base_eq, SSet.Subcomplex.homOfLE_ι_assoc] }
  exact ⟨X', fun X hX ↦ ⟨Set.subset_iUnion U ⟨X, hX⟩, hu ⟨X, hX⟩⟩⟩

private theorem exists_suffixMapLift
    (ha : a ≫ r = (fullSubcategory C P).ι ≫ G)
    (hstep : ∀ (M : SuffixMapStage P r G a) (s : OutsideSimplex P),
      s ∉ M.indices → (∀ t : OutsideSimplex P, t.1 < s.1 → t ∈ M.indices) →
      (∀ t ∈ M.indices, t.1 ≤ s.1) →
      ∀ sq : CommSq M.diagram (suffixStageInclusion P (Set.subset_insert s M.indices)) r
        ((suffixStage P (insert s M.indices)).ι ≫ G), sq.HasLift) :
    ∃ f : C ⟶ X, (fullSubcategory C P).ι ≫ f = a ∧ f ≫ r = G := by
  classical
  let start : SuffixMapStage P r G a :=
    { indices := ∅
      dimensionInitial := fun _ _ h _ ↦ h.elim
      diagram := SSet.Subcomplex.homOfLE (le_of_eq (suffixStage_empty P)) ≫ a
      prefix_eq := by rw [← Category.assoc, SSet.Subcomplex.homOfLE_comp]; exact Category.id_comp _
      base_eq := by rw [Category.assoc, ha, ← Category.assoc, SSet.Subcomplex.homOfLE_ι] }
  let : Nonempty (SuffixMapStage P r G a) := ⟨start⟩
  obtain ⟨M, hM⟩ := zorn_le_nonempty (α := SuffixMapStage P r G a) SuffixMapStage.bddAbove
  have hU : M.indices = Set.univ := by
    by_contra hU
    have hex : ∃ n, ∃ s : OutsideSimplex P, s.1 = n ∧ s ∉ M.indices := by
      obtain ⟨s, _, hs⟩ := Set.exists_of_ssubset (lt_of_le_of_ne (Set.subset_univ _) hU)
      exact ⟨s.1, s, rfl, hs⟩
    obtain ⟨s, hs_dim, hs⟩ := Nat.find_spec hex
    have hlo : ∀ t : OutsideSimplex P, t.1 < s.1 → t ∈ M.indices := by
      intro t ht
      by_contra hn
      exact Nat.find_min hex (hs_dim ▸ ht) ⟨t, rfl, hn⟩
    have hhi : ∀ t ∈ M.indices, t.1 ≤ s.1 := by
      intro t ht
      exact le_of_not_gt fun hlt ↦ hs (M.dimensionInitial ht hlt)
    let sq : CommSq M.diagram (suffixStageInclusion P (Set.subset_insert s M.indices)) r
        ((suffixStage P (insert s M.indices)).ι ≫ G) :=
      ⟨by rw [M.base_eq, SSet.Subcomplex.homOfLE_ι_assoc]⟩
    obtain ⟨lift⟩ := (hstep M s hs hlo hhi sq).exists_lift
    let next : SuffixMapStage P r G a :=
      { indices := insert s M.indices
        dimensionInitial := by
          intro t v ht hv
          rcases Set.mem_insert_iff.mp ht with h | h
          · subst t
            exact Set.mem_insert_of_mem _ (hlo _ hv)
          · exact Set.mem_insert_of_mem _ (M.dimensionInitial h hv)
        diagram := lift.l
        prefix_eq := by
          rw [← suffixStagePrefix_inclusion P (Set.subset_insert s M.indices),
            Category.assoc, lift.fac_left, M.prefix_eq]
        base_eq := lift.fac_right }
    have hnext : M ≤ next := ⟨Set.subset_insert _ _, lift.fac_left⟩
    obtain ⟨hOld, _⟩ := hM hnext
    exact hs (hOld (Set.mem_insert _ _))
  have htop : suffixStage P M.indices = ⊤ := by rw [hU, suffixStage_univ]
  have hwhole : SSet.Subcomplex.range (𝟙 C) ≤ suffixStage P M.indices := by
    rw [htop]
    exact le_top
  let k := SSet.Subcomplex.lift (𝟙 C) hwhole
  refine ⟨k ≫ M.diagram, ?_, ?_⟩
  · have hk : (fullSubcategory C P).ι ≫ k = suffixStagePrefix P M.indices := by
      apply (cancel_mono (suffixStage P M.indices).ι).1
      rw [Category.assoc, SSet.Subcomplex.lift_ι, Category.comp_id, suffixStagePrefix_ι]
    rw [← Category.assoc, hk, M.prefix_eq]
  · rw [Category.assoc, M.base_eq, ← Category.assoc, SSet.Subcomplex.lift_ι, Category.id_comp]

end SuffixMaps

section OvercategoryLifts

variable {A B U V D E : SSet.{u}}

private abbrev overProbe {T X W : SSet.{u}} {t : T ⟶ X}
    (a : W ⟶ simplicialOvercategory t) : simplicialJoin W T ⟶ X :=
  (simplicialOvercategoryHomEquiv t W a).val

/-- A square in the relative overcategory is exactly a joined extension problem
with its two given restrictions and its original base. -/
private theorem overcategory_hasLift_iff
    (k : A ⟶ B) (j : U ⟶ V) (t : V ⟶ D) (p : D ⟶ E)
    {a : A ⟶ simplicialOvercategory t} {b : B ⟶ relativeSimplicialOvercategory j t p}
    (sq : CommSq a k (simplicialOvercategoryRelativeComparison j t p) b) :
    sq.HasLift ↔ ∃ f : simplicialJoin B V ⟶ D,
      simplicialJoinBifunctor.map (k ×ₘ 𝟙 V) ≫ f = overProbe a ∧
      simplicialJoinBifunctor.map (𝟙 B ×ₘ j) ≫ f = overProbe (b ≫ pullback.fst _ _) ∧
      f ≫ p = overProbe (b ≫ pullback.snd _ _) := by
  constructor
  · intro hl
    let l := sq.lift
    have hl₀ := congrArg (fun z : A ⟶ simplicialOvercategory t ↦ overProbe z) sq.fac_left
    rw [overProbe, simplicialOvercategoryHomEquiv_naturality] at hl₀
    have h := simplicialOvercategoryRelativeComparison_homEquiv j t p l
    have hr : l ≫ simplicialOvercategoryRelativeComparison j t p = b := sq.fac_right
    simp only [← Category.assoc l (simplicialOvercategoryRelativeComparison j t p), hr] at h
    exact ⟨overProbe l, hl₀, h.1.symm, h.2.symm⟩
  · rintro ⟨f, hf₀, hf₁, hfp⟩
    have ht : simplicialJoinInr B V ≫ f = t := by
      calc
        _ = simplicialJoinInr A V ≫ simplicialJoinBifunctor.map (k ×ₘ 𝟙 V) ≫ f := by
          rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
        _ = _ := by rw [hf₀]; exact (simplicialOvercategoryHomEquiv t _ a).property
    let l := (simplicialOvercategoryHomEquiv t B).symm ⟨f, ht⟩
    have hl : overProbe l = f := by
      change (simplicialOvercategoryHomEquiv t B
        ((simplicialOvercategoryHomEquiv t B).symm ⟨f, ht⟩)).val = _
      rw [Equiv.apply_symm_apply]
    refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
    · apply (simplicialOvercategoryHomEquiv t A).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_naturality]
      exact (congrArg (simplicialJoinBifunctor.map (k ×ₘ 𝟙 V) ≫ ·) hl).trans hf₀
    · have h := simplicialOvercategoryRelativeComparison_homEquiv j t p l
      have hl' : (simplicialOvercategoryHomEquiv t B l).val = f := hl
      rw [hl', hf₁, hfp] at h
      apply pullback.hom_ext
      · rw [Category.assoc]
        exact (simplicialOvercategoryHomEquiv (j ≫ t) B).injective (Subtype.ext h.1)
      · rw [Category.assoc]
        exact (simplicialOvercategoryHomEquiv (t ≫ p) B).injective (Subtype.ext h.2)

end OvercategoryLifts

private theorem overcategory_problem_compatible {A B U V D E : SSet.{u}}
    (k : A ⟶ B) (j : U ⟶ V) (t : V ⟶ D) (p : D ⟶ E)
    {a : A ⟶ simplicialOvercategory t} {b : B ⟶ relativeSimplicialOvercategory j t p}
    (sq : CommSq a k (simplicialOvercategoryRelativeComparison j t p) b) :
    simplicialJoinBifunctor.map (k ×ₘ 𝟙 U) ≫ overProbe (b ≫ pullback.fst _ _) =
        simplicialJoinBifunctor.map (𝟙 A ×ₘ j) ≫ overProbe a ∧
      overProbe (b ≫ pullback.fst _ _) ≫ p =
        simplicialJoinBifunctor.map (𝟙 B ×ₘ j) ≫ overProbe (b ≫ pullback.snd _ _) ∧
      overProbe a ≫ p = simplicialJoinBifunctor.map (k ×ₘ 𝟙 V) ≫ overProbe (b ≫ pullback.snd _ _) := by
  have h₀ := congrArg (fun z ↦ z ≫ pullback.fst _ _) sq.w
  have h₁ := congrArg (fun z ↦ z ≫ pullback.snd _ _) sq.w
  simp only [Category.assoc, simplicialOvercategoryRelativeComparison_fst,
    simplicialOvercategoryRelativeComparison_snd] at h₀ h₁
  have w₀ := congrArg (fun z : A ⟶ simplicialOvercategory (j ≫ t) ↦ overProbe z) h₀
  have w₁ := congrArg (fun z : A ⟶ simplicialOvercategory (t ≫ p) ↦ overProbe z) h₁
  have a₀ := simplicialOvercategoryHomEquiv_restrict (p := t) (r := j ≫ t) j rfl a
  have a₁ := simplicialOvercategoryHomEquiv_postcomp t p a
  have b₀ := simplicialOvercategoryHomEquiv_naturality (j ≫ t) k (b ≫ pullback.fst _ _)
  have b₁ := simplicialOvercategoryHomEquiv_naturality (t ≫ p) k (b ≫ pullback.snd _ _)
  let f := simplicialOvercategoryChange (r := j ≫ t ≫ p) (j ≫ t) (𝟙 U) p (by
    rw [Category.id_comp, Category.assoc])
  let g := simplicialOvercategoryRestrict (p := t ≫ p) (r := j ≫ t ≫ p) j rfl
  have h₂ : (b ≫ pullback.fst f g) ≫ f = (b ≫ pullback.snd f g) ≫ g := by
    simp only [Category.assoc, pullback.condition]
  have w₂ := congrArg (fun z : B ⟶ simplicialOvercategory (j ≫ t ≫ p) ↦ overProbe z) h₂
  have w₂' : overProbe (b ≫ pullback.fst f g) ≫ p =
      simplicialJoinBifunctor.map (𝟙 B ×ₘ j) ≫ overProbe (b ≫ pullback.snd f g) := by
    dsimp only [f, g, overProbe] at w₂ ⊢
    rw [simplicialOvercategoryHomEquiv_change, simplicialOvercategoryHomEquiv_restrict,
      ← prod_id, simplicialJoinBifunctor.map_id, Category.id_comp] at w₂
    exact w₂
  exact ⟨b₀.symm.trans (w₀.symm.trans a₀), w₂', a₁.symm.trans (w₁.trans b₁)⟩

private theorem isRelativeColimitDiagram_outsideCellFirstVertex
    {C D E : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    {P : ObjectProperty C.HomotopyCategory} {p : D ⟶ E} [InnerFibration p]
    {F : C ⟶ D} {F₀ : (fullSubcategory C P : SSet.{u}) ⟶ D} {G : C ⟶ E}
    (hF : IsPointwiseRelativeLeftKanExtension P F₀ p G F) (s : OutsideSimplex P) :
    IsRelativeColimitDiagram p
      (simplicialJoinBifunctor.map (𝟙 (cellLink P s) ×ₘ firstVertex s.1) ≫
        (outsideCellEvaluation P s ≫ F)) := by
  let x := (outsideCellFirstVertex P s).val
  have h := hF.pointwise x
  have he : IsCofinal (outsideCellFirstVertexLink P s) := by
    have hgen {A S T : SSet.{u}} (i : A ⟶ C) (σ : S ⟶ C) (k : T ⟶ S) {τ : T ⟶ C}
        (hk : k ≫ σ = τ) (hA : LeanFormalizations.Quasicategories.leftAnodyneExtensions k) :
        IsCofinal (linkRestriction i k hk) := by
      subst τ
      exact isCofinal_of_trivialKanFibrations (trivialKanFibrations_linkRestrict i σ k hA)
    exact hgen _ _ _ _ (leftAnodyneExtensions_firstVertex s.1)
  rw [← Category.assoc, outsideCellFirstVertexLink_eval]
  have hC := (trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_shared _ _ _).2
    ((isRelativeColimitDiagram_iff_rlp _ _).1 h)
  have hC' := (trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal p he
    (inducedCommaCone P F x)).1 hC
  apply (isRelativeColimitDiagram_iff_rlp _ _).2
  apply (trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_shared _ _ _).1
  rw [Category.assoc]
  exact hC'

private theorem hasLift_rightFibration_over_quasicategory_of_categoricalAnodyne
    {A B C X Y : SSet.{u}} [C.Quasicategory] {r : X ⟶ Y} (hr : IsRightFibration r)
    (G : C ⟶ Y) (j : A ⟶ B) (hj : SSet.categoricalAnodyneExtensions j)
    {a : A ⟶ X} {b : B ⟶ C} (sq : CommSq a j r (b ≫ G)) : sq.HasLift := by
  let q := pullback.snd r G
  have hq : IsRightFibration q := (isRightFibration_iff_rightFibrations q).2
    (LeanFormalizations.Quasicategories.rightFibrations.of_isPullback
      (IsPullback.of_hasPullback r G) ((isRightFibration_iff_rightFibrations r).1 hr))
  have hcat := SSet.categoricalFibrations_of_quasicategoryIsofibrations
    (quasicategoryIsofibrations_of_isRightFibration hq)
  let liftSq : CommSq (pullback.lift a (j ≫ b) (sq.w.trans (Category.assoc _ _ _).symm)) j q b :=
    ⟨pullback.lift_snd _ _ _⟩
  obtain ⟨l⟩ := ((hcat j hj).sq_hasLift liftSq).exists_lift
  refine CommSq.HasLift.mk' ⟨l.l ≫ pullback.fst r G, ?_, ?_⟩
  · rw [← Category.assoc, l.fac_left, pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ G) l.fac_right

set_option backward.isDefEq.respectTransparency false in
private theorem suffixOvercategory_step
    {C D E : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    {P : ObjectProperty C.HomotopyCategory} {p : D ⟶ E} [InnerFibration p]
    {F : C ⟶ D} {F₀ : (fullSubcategory C P : SSet.{u}) ⟶ D} {G : C ⟶ E}
    (hF : IsPointwiseRelativeLeftKanExtension P F₀ p G F)
    (m : ℕ) (t : (Δ[m] : SSet.{u}) ⟶ D)
    (N : C ⟶ relativeSimplicialOvercategory (boundary m).ι t p)
    (hN : N ≫ pullback.fst _ _ ≫ simplicialOvercategoryProjection ((boundary m).ι ≫ t) = F)
    {a : (fullSubcategory C P : SSet.{u}) ⟶ simplicialOvercategory t}
    (M : SuffixMapStage P (simplicialOvercategoryRelativeComparison (boundary m).ι t p) N a)
    (s : OutsideSimplex P) (hs : s ∉ M.indices)
    (hlo : ∀ v : OutsideSimplex P, v.1 < s.1 → v ∈ M.indices)
    (hhi : ∀ v ∈ M.indices, v.1 ≤ s.1)
    (sq : CommSq M.diagram (suffixStageInclusion P (Set.subset_insert s M.indices))
      (simplicialOvercategoryRelativeComparison (boundary m).ι t p)
      ((suffixStage P (insert s M.indices)).ι ≫ N)) : sq.HasLift := by
  let j := (boundary.{u} m).ι
  let r := simplicialOvercategoryRelativeComparison j t p
  by_cases hnd : s.2.val ∈ C.nonDegenerate s.1
  · let old := suffixStage P M.indices
    let new := suffixStage P (insert s M.indices)
    let k := outsideCellBoundary P s
    let e := outsideCellEvaluation P s
    let att := outsideCellBoundaryLift P s hlo
    let po := isPushout_outsideCell_successor P s hlo hhi hs hnd
    have hatt : att ≫ old.ι = k ≫ e := Subcomplex.lift_ι _ _
    let cellSq : CommSq (att ≫ M.diagram) k r (e ≫ N) :=
      ⟨by rw [Category.assoc, M.base_eq, ← Category.assoc, hatt, Category.assoc]⟩
    obtain ⟨hab, hpb, hpa⟩ := overcategory_problem_compatible k j t p cellSq
    have hdiagram : simplicialJoinInl _ _ ≫ overProbe ((e ≫ N) ≫ pullback.fst _ _) =
        e ≫ F := by
      rw [← simplicialOvercategoryProjection_homEquiv, Category.assoc, Category.assoc, hN]
    obtain ⟨f, hf₀, hf₁, hf₂⟩ := exists_joinedBoundaryExtension_of_firstVertex p s.1 m (e ≫ F)
      (isRelativeColimitDiagram_outsideCellFirstVertex hF s)
      (overProbe ((e ≫ N) ≫ pullback.fst _ _)) (overProbe (att ≫ M.diagram))
      (overProbe ((e ≫ N) ≫ pullback.snd _ _)) hab hdiagram hpb hpa
    have hl := (overcategory_hasLift_iff k j t p cellSq).2 ⟨f, hf₁, hf₀, hf₂⟩
    let f' := po.desc M.diagram cellSq.lift cellSq.fac_left.symm
    refine CommSq.HasLift.mk' ⟨f', po.inl_desc _ _ _, ?_⟩
    apply po.hom_ext
    · rw [← Category.assoc, po.inl_desc, M.base_eq, SSet.Subcomplex.homOfLE_ι_assoc]
    · have he : outsideCellLift P M.indices s ≫ new.ι = e := Subcomplex.lift_ι _ _
      rw [← Category.assoc, po.inr_desc, cellSq.fac_right, ← Category.assoc, he]
  · have hdeg := (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).not.mp hnd
    have hcat := categoricalEquivalences_suffixStage_insert_of_degenerate P s hlo hhi hs (not_not.mp hdeg)
    have hr := isRightFibration_simplicialOvercategoryRelativeComparison j t p
    exact hasLift_rightFibration_over_quasicategory_of_categoricalAnodyne hr N _ ⟨inferInstance, hcat⟩ sq

set_option backward.isDefEq.respectTransparency false in
private theorem exists_pointwise_joinedExtension {C D E : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    {P : ObjectProperty C.HomotopyCategory} {F : C ⟶ D}
    {p : D ⟶ E} [InnerFibration p] {F₀ : (fullSubcategory C P : SSet.{u}) ⟶ D} {G : C ⟶ E}
    (hF : IsPointwiseRelativeLeftKanExtension P F₀ p G F) (m : ℕ)
    (a : simplicialJoin C (∂Δ[m] : SSet.{u}) ⟶ D)
    (b : simplicialJoin (fullSubcategory C P : SSet.{u}) (Δ[m] : SSet.{u}) ⟶ D)
    (c : simplicialJoin C (Δ[m] : SSet.{u}) ⟶ E)
    (ha : simplicialJoinInl C ∂Δ[m] ≫ a = F)
    (hab : simplicialJoinBifunctor.map ((fullSubcategory C P).ι ×ₘ 𝟙 (∂Δ[m] : SSet.{u})) ≫ a =
      simplicialJoinBifunctor.map (𝟙 (fullSubcategory C P : SSet.{u}) ×ₘ (boundary m).ι) ≫ b)
    (hpa : a ≫ p = simplicialJoinBifunctor.map (𝟙 C ×ₘ (boundary m).ι) ≫ c)
    (hpb : b ≫ p = simplicialJoinBifunctor.map ((fullSubcategory C P).ι ×ₘ 𝟙 Δ[m]) ≫ c) :
    ∃ f : simplicialJoin C (Δ[m] : SSet.{u}) ⟶ D,
      simplicialJoinBifunctor.map (𝟙 C ×ₘ (boundary m).ι) ≫ f = a ∧
      simplicialJoinBifunctor.map ((fullSubcategory C P).ι ×ₘ 𝟙 Δ[m]) ≫ f = b ∧
      f ≫ p = c := by
  let A := (fullSubcategory C P : SSet.{u})
  let i := (fullSubcategory C P).ι
  let j := (boundary.{u} m).ι
  let t := simplicialJoinInr A Δ[m] ≫ b
  have hAt : simplicialJoinInr C ∂Δ[m] ≫ a = j ≫ t := by
    calc
      _ = simplicialJoinInr A ∂Δ[m] ≫ simplicialJoinBifunctor.map (i ×ₘ 𝟙 (∂Δ[m] : SSet.{u})) ≫ a := by
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
      _ = _ := by
        rw [hab, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
  have hCt : simplicialJoinInr C Δ[m] ≫ c = t ≫ p := by
    calc
      _ = simplicialJoinInr A Δ[m] ≫ simplicialJoinBifunctor.map (i ×ₘ 𝟙 Δ[m]) ≫ c := by
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
      _ = _ := by rw [← hpb, ← Category.assoc]
  let B₀ := (simplicialOvercategoryHomEquiv t A).symm ⟨b, rfl⟩
  let N₀ := (simplicialOvercategoryHomEquiv (j ≫ t) C).symm ⟨a, hAt⟩
  let N₁ := (simplicialOvercategoryHomEquiv (t ≫ p) C).symm ⟨c, hCt⟩
  have hb' : overProbe B₀ = b := by
    change ((simplicialOvercategoryHomEquiv t A) ((simplicialOvercategoryHomEquiv t A).symm _)).val = _
    rw [Equiv.apply_symm_apply]
  have ha' : overProbe N₀ = a := by
    change ((simplicialOvercategoryHomEquiv (j ≫ t) C)
      ((simplicialOvercategoryHomEquiv (j ≫ t) C).symm _)).val = _
    rw [Equiv.apply_symm_apply]
  have hc' : overProbe N₁ = c := by
    change ((simplicialOvercategoryHomEquiv (t ≫ p) C)
      ((simplicialOvercategoryHomEquiv (t ≫ p) C).symm _)).val = _
    rw [Equiv.apply_symm_apply]
  let N : C ⟶ relativeSimplicialOvercategory j t p := pullback.lift N₀ N₁ (by
    apply (simplicialOvercategoryHomEquiv (j ≫ t ≫ p) C).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_change, simplicialOvercategoryHomEquiv_restrict,
      ← prod_id, simplicialJoinBifunctor.map_id, Category.id_comp]
    exact (congrArg (· ≫ p) ha').trans (hpa.trans
      (congrArg (simplicialJoinBifunctor.map (𝟙 C ×ₘ j) ≫ ·) hc').symm))
  have hproj₀ : N ≫ pullback.fst _ _ = N₀ := pullback.lift_fst _ _ _
  have hproj₁ : N ≫ pullback.snd _ _ = N₁ := pullback.lift_snd _ _ _
  have hN : N ≫ pullback.fst _ _ ≫ simplicialOvercategoryProjection (j ≫ t) = F := by
    rw [← Category.assoc, hproj₀, simplicialOvercategoryProjection_homEquiv]
    exact (congrArg (simplicialJoinInl C ∂Δ[m] ≫ ·) ha').trans ha
  let r := simplicialOvercategoryRelativeComparison j t p
  have sq : CommSq B₀ i r N := by
    constructor
    apply pullback.hom_ext
    · change B₀ ≫ simplicialOvercategoryRelativeComparison j t p ≫ pullback.fst _ _ =
        i ≫ N ≫ pullback.fst _ _
      rw [simplicialOvercategoryRelativeComparison_fst, hproj₀]
      apply (simplicialOvercategoryHomEquiv (j ≫ t) A).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_restrict, simplicialOvercategoryHomEquiv_naturality]
      exact (congrArg (simplicialJoinBifunctor.map (𝟙 A ×ₘ j) ≫ ·) hb').trans
        (hab.symm.trans (congrArg (simplicialJoinBifunctor.map (i ×ₘ 𝟙 (∂Δ[m] : SSet.{u})) ≫ ·) ha').symm)
    · change B₀ ≫ simplicialOvercategoryRelativeComparison j t p ≫ pullback.snd _ _ =
        i ≫ N ≫ pullback.snd _ _
      rw [simplicialOvercategoryRelativeComparison_snd, hproj₁]
      apply (simplicialOvercategoryHomEquiv (t ≫ p) A).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_postcomp, simplicialOvercategoryHomEquiv_naturality]
      exact (congrArg (· ≫ p) hb').trans
        (hpb.trans (congrArg (simplicialJoinBifunctor.map (i ×ₘ 𝟙 Δ[m]) ≫ ·) hc').symm)
  obtain ⟨l, hl₀, hl₁⟩ := exists_suffixMapLift sq.w (suffixOvercategory_step hF m t N hN)
  obtain ⟨f, hf₀, hf₁, hf₂⟩ := (overcategory_hasLift_iff i j t p sq).1
    (CommSq.HasLift.mk' ⟨l, hl₀, hl₁⟩)
  rw [hproj₀] at hf₁
  rw [hproj₁] at hf₂
  exact ⟨f, hf₁.trans ha', hf₀.trans hb', hf₂.trans hc'⟩

/-- **HTT Lemma 4.3.2.7.** The actual restriction comparison into the
relative undercategory pullback of a complete pointwise relative left Kan
extension is a trivial Kan fibration. The original diagram is its strict
restriction `hF.prefix_eq`. -/
theorem trivialKanFibrations_relativeComparison_of_pointwiseRelativeLeftKanExtension
    {C D E : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    {P : ObjectProperty C.HomotopyCategory}
    {F₀ : (fullSubcategory C P : SSet.{u}) ⟶ D} {p : D ⟶ E} [InnerFibration p] {G : C ⟶ E}
    {F : C ⟶ D} (hF : IsPointwiseRelativeLeftKanExtension P F₀ p G F) :
    trivialKanFibrations (simplicialUndercategoryRelativeComparison (fullSubcategory C P).ι F p) := by
  rw [trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_shared, SSet.rlp_monomorphisms]
  refine (trivialKanFibrations_iff _).2 fun m ↦ ?_
  let k := (fullSubcategory C P).ι
  let j := (boundary.{u} m).ι
  let W := Subcomplex.range (simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[m] : SSet.{u}))) ⊔
    Subcomplex.range (simplicialJoinBifunctor.map (𝟙 C ×ₘ j))
  let s := W.lift (simplicialJoinBifunctor.map (𝟙 C ×ₘ j)) le_sup_right
  let t := W.lift (simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[m] : SSet.{u}))) le_sup_left
  have po : IsPushout (simplicialJoinBifunctor.map (k ×ₘ 𝟙 (∂Δ[m] : SSet.{u})))
      (simplicialJoinBifunctor.map (𝟙 _ ×ₘ j)) s t :=
    (simplicialJoin_isPushout k j (Q := W) rfl).flip
  have hs : s ≫ W.ι = simplicialJoinBifunctor.map (𝟙 C ×ₘ j) := Subcomplex.lift_ι _ _
  have ht : t ≫ W.ι = simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[m] : SSet.{u})) := Subcomplex.lift_ι _ _
  refine hasLiftingProperty_joinExtensionsRelativeComparison_of_isPushout_of_hasLift
    j k F p po hs ht fun {a b} sq ha ↦ ?_
  have hw : a ≫ p = W.ι ≫ b := sq.w
  have hpa : (s ≫ a) ≫ p = simplicialJoinBifunctor.map (𝟙 C ×ₘ j) ≫ b :=
    (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) hw).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ b) hs)))
  have hpb : (t ≫ a) ≫ p = simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[m] : SSet.{u})) ≫ b :=
    (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) hw).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ b) ht)))
  obtain ⟨f, hf₀, hf₁, hf₂⟩ :=
    exists_pointwise_joinedExtension hF m (s ≫ a) (t ≫ a) b
      ha (by rw [← Category.assoc, ← Category.assoc, po.w]) hpa hpb
  refine CommSq.HasLift.mk' ⟨f, po.hom_ext ?_ ?_, hf₂⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) hs).trans hf₀)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) ht).trans hf₁)

/-- The boundary lifting test for relative initiality, with the original vertex fixed. -/
private def RelativeInitialBoundaryTests {X Y : SSet.{u}} (p : X ⟶ Y) (x : X _⦋0⦌) : Prop :=
  ∀ (n : ℕ) (a : (∂Δ[n + 1] : SSet.{u}) ⟶ X) (b : (Δ[n + 1] : SSet.{u}) ⟶ Y),
    boundaryFirstVertexMap n ≫ a = SSet.const x →
    ∀ sq : CommSq a (boundary (n + 1)).ι p b, sq.HasLift

private theorem isRelativeInitial_iff_boundaryTests {X Y : SSet.{u}} (p : X ⟶ Y) (x : X _⦋0⦌) :
    IsRelativeInitial p x ↔ RelativeInitialBoundaryTests p x := by
  rw [isRelativeInitial_iff_isRelativeColimit_empty, IsRelativeColimit,
    trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_shared,
    ← trivialKanFibrations_eq_rlp_monomorphisms]
  change IsRelativeInitialVertex p x ↔ RelativeInitialBoundaryTests p x
  rw [isRelativeInitialVertex_iff_boundary]
  have first_vertex_eq (n : ℕ) (a : (∂Δ[n + 1] : SSet.{u}) ⟶ X) :
      boundaryFirstVertexMap n ≫ a = SSet.const x ↔ a.app (op ⦋0⦌) (boundaryFirstVertex n) = x := by
    constructor
    · intro h
      simpa only [boundaryFirstVertexMap, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h
    · intro h
      apply SSet.yonedaEquiv.injective
      simpa only [boundaryFirstVertexMap, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        SSet.yonedaEquiv_const] using h
  exact ⟨fun h n a _ ha sq ↦ h n sq ((first_vertex_eq n a).1 ha),
    fun h n {a b} sq ha ↦ h n a b ((first_vertex_eq n a).2 ha) sq⟩

set_option backward.isDefEq.respectTransparency false in
private theorem isRelativeInitial_iff_of_comparison {X X₀ Y Y₀ : SSet.{u}}
    {r : X₀ ⟶ Y₀} {s : Y ⟶ Y₀} (hs : IsLeftFibration s)
    (u : X ⟶ pullback r s) (hu : trivialKanFibrations u) (x : X _⦋0⦌) :
    IsRelativeInitial (u ≫ pullback.snd r s) x ↔
      IsRelativeInitial r ((u ≫ pullback.fst r s).app (op ⦋0⦌) x) := by
  rw [isRelativeInitial_iff_boundaryTests, isRelativeInitial_iff_boundaryTests]
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hu
  let v := u ≫ pullback.fst r s
  let q := u ≫ pullback.snd r s
  let x₀ : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  have hv : v ≫ r = q ≫ s := by simp only [v, q, Category.assoc, pullback.condition]
  constructor
  · intro H n a b hx sq
    let i := (boundary.{u} (n + 1)).ι
    let j := boundaryFirstVertexMap.{u} n
    let k := firstVertex.{u} (n + 1)
    have wk : (x₀ ≫ q) ≫ s = k ≫ b := by
      rw [Category.assoc, ← hv, ← Category.assoc, SSet.const_comp, ← hx, Category.assoc,
        sq.w, ← Category.assoc, boundaryFirstVertexMap_ι]
    let sb : CommSq (x₀ ≫ q) k s b := ⟨wk⟩
    have hs' : LeanFormalizations.Quasicategories.leftFibrations s :=
      fun _ _ _ ⟨i, hi⟩ ↦ hs _ i hi
    let : sb.HasLift := (leftAnodyneExtensions_firstVertex (n + 1) s hs').sq_hasLift sb
    let b' := sb.lift
    have h : a ≫ r = (i ≫ b') ≫ s := by rw [Category.assoc, sb.fac_right, sq.w]
    let a' := pullback.lift a (i ≫ b') h
    let su : CommSq x₀ j u a' := ⟨by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, hx, ← SSet.const_comp]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, ← Category.assoc j i,
          boundaryFirstVertexMap_ι, sb.fac_left]⟩
    let : Mono j := ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    let : su.HasLift := (hu j inferInstance).sq_hasLift su
    let a'' := su.lift
    let sq' : CommSq a'' i q b' := ⟨by
      rw [← Category.assoc, su.fac_right, pullback.lift_snd]⟩
    let : sq'.HasLift := H n a'' b' su.fac_left sq'
    refine CommSq.HasLift.mk' ⟨sq'.lift ≫ v, ?_, ?_⟩
    · rw [← Category.assoc, sq'.fac_left]
      change a'' ≫ u ≫ pullback.fst r s = a
      rw [← Category.assoc, su.fac_right, pullback.lift_fst]
    · rw [Category.assoc, hv, ← Category.assoc, sq'.fac_right, sb.fac_right]
  · intro H n a b hx sq
    let i := (boundary.{u} (n + 1)).ι
    let sq' : CommSq (a ≫ v) i r (b ≫ s) := ⟨by
      rw [Category.assoc, hv, ← Category.assoc a q, sq.w, Category.assoc]⟩
    have hx' := congrArg (· ≫ v) hx
    simp only [Category.assoc, SSet.const_comp] at hx'
    let : sq'.HasLift := H n (a ≫ v) (b ≫ s) hx' sq'
    let c := pullback.lift sq'.lift b sq'.fac_right
    let su : CommSq a i u c := ⟨by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, sq'.fac_left]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, sq.w]⟩
    let : su.HasLift := (hu i inferInstance).sq_hasLift su
    refine CommSq.HasLift.mk' ⟨su.lift, su.fac_left, ?_⟩
    rw [← Category.assoc, su.fac_right, pullback.lift_snd]

set_option backward.isDefEq.respectTransparency false in
private theorem isRelativeColimit_iff_of_trivialKanFibrations_comparison
    {A C D E : SSet.{u}} [E.Quasicategory]
    (i : A ⟶ C) [Mono i] (F : C ⟶ D) (p : D ⟶ E)
    (h : trivialKanFibrations (simplicialUndercategoryRelativeComparison i F p))
    (f : simplicialJoin C (Δ[0] : SSet.{u}) ⟶ D) (hf : simplicialJoinInl C Δ[0] ≫ f = F) :
    IsRelativeColimit p f ↔
      IsRelativeColimit p (simplicialJoinBifunctor.map (i ×ₘ 𝟙 Δ[0]) ≫ f) := by
  subst F
  let F := simplicialJoinInl C Δ[0] ≫ f
  let f₀ := simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ f
  have hf₀ : simplicialJoinInl A Δ[0] ≫ f₀ = i ≫ F := by
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
  let c := (simplicialUndercategoryVertexEquiv F).symm ⟨f, rfl⟩
  let c₀ := (simplicialUndercategoryVertexEquiv (i ≫ F)).symm ⟨f₀, hf₀⟩
  have h₀ : IsRelativeColimit p f₀ ↔ IsRelativeInitial (simplicialUndercategoryPostcomp (i ≫ F) p) c₀ := by
    have hh := isRelativeColimit_iff_isRelativeInitial_undercategory p f₀
    generalize_proofs hleft at hh
    revert hh c₀
    generalize i ≫ F = F₀ at hf₀ ⊢
    intro c₀ hh
    subst F₀
    exact hh
  rw [isRelativeColimit_iff_isRelativeInitial_undercategory, h₀]
  let u := simplicialUndercategoryRelativeComparison i F p
  let r := simplicialUndercategoryChange (r := i ≫ F ≫ p) (i ≫ F) (𝟙 A) p (by simp)
  let s := simplicialUndercategoryChange (r := i ≫ F ≫ p) (F ≫ p) i (𝟙 E) (by simp)
  have hq : u ≫ pullback.snd r s = simplicialUndercategoryPostcomp F p :=
    simplicialUndercategoryRelativeComparison_snd i F p
  have hx : (u ≫ pullback.fst r s).app (op ⦋0⦌) c = c₀ := by
    rw [simplicialUndercategoryRelativeComparison_fst]
    let a := (simplicialUndercategoryHomEquiv F Δ[0]).symm ⟨f, rfl⟩
    let a₀ := (simplicialUndercategoryHomEquiv (i ≫ F) Δ[0]).symm ⟨f₀, hf₀⟩
    have hc : c = SSet.yonedaEquiv a := simplicialUndercategoryVertexEquiv_symm_apply F _
    have hc₀ : c₀ = SSet.yonedaEquiv a₀ := simplicialUndercategoryVertexEquiv_symm_apply (i ≫ F) _
    rw [hc, hc₀, ← SSet.yonedaEquiv_comp]
    apply congrArg SSet.yonedaEquiv
    apply (simplicialUndercategoryHomEquiv (i ≫ F) Δ[0]).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change, Category.comp_id]
    simp only [a, a₀, Equiv.apply_symm_apply]
    rfl
  have hcomp := isRelativeInitial_iff_of_comparison
    (r := r) (s := s) (isLeftFibration_simplicialUndercategoryRestrict i (F ≫ p)) u h c
  rw [hq, hx] at hcomp
  exact hcomp

/-- The prescribed cone is a relative colimit of the pointwise extension if and only
if its strict restriction is a relative colimit of the original diagram. The join
map fixes the cone point and commutes with projection to the base. -/
theorem isRelativeColimit_iff_restrict_of_pointwiseRelativeLeftKanExtension
    {C D E : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    {P : ObjectProperty C.HomotopyCategory}
    {F₀ : (fullSubcategory C P : SSet.{u}) ⟶ D} {p : D ⟶ E} [InnerFibration p] {G : C ⟶ E}
    {F : C ⟶ D} (hF : IsPointwiseRelativeLeftKanExtension P F₀ p G F)
    (f : simplicialJoin C (Δ[0] : SSet.{u}) ⟶ D) (hf : simplicialJoinInl C Δ[0] ≫ f = F) :
    IsRelativeColimit p f ↔ IsRelativeColimit p
      (simplicialJoinBifunctor.map ((fullSubcategory C P).ι ×ₘ 𝟙 Δ[0]) ≫ f) :=
  isRelativeColimit_iff_of_trivialKanFibrations_comparison _ F p
    (trivialKanFibrations_relativeComparison_of_pointwiseRelativeLeftKanExtension hF) f hf

end

end HigherToposTheory.PointwiseKanExtension

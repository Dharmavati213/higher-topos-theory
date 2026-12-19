module

public import HigherToposTheory.Chapter4.PointwiseKanExtensionRelativeCells
import LeanFormalizations.Quasicategories.UndercategoryRelativeLifting
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import LeanFormalizations.Quasicategories.SimplicialJoinMonoidal
import LeanFormalizations.Quasicategories.SimplicialJoinSubcomplexPushout
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.CartesianEdges
import LeanFormalizations.Quasicategories.RelativeSliceOpposite
import LeanFormalizations.Quasicategories.PrefixPointJoinHorn

/-!
# Relative comma colimits at included vertices

The cone at an object of the full subcategory is automatically a relative
colimit, as in [HTT Remark 4.3.2.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=290).
The identity arrow in its comma object detects the relative colimit.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.PointwiseKanExtension

noncomputable section

open LeanFormalizations.Quasicategories
  (rightAnodyneExtensions joinExtensionsRelativeComparison
    hasLift_of_joinExtensionsRelativeComparison
    hasLiftingProperty_joinExtensionsRelativeComparison_of_isPushout_of_hasLift
    simplicialJoinAssociator simplicialJoinAssociator_naturality
    simplicialJoinInl_comp_associator simplicialJoinMapInl_comp_associator)

local notation "Join" => LeanFormalizations.Quasicategories.simplicialJoin
local notation "joinFunctor" => LeanFormalizations.Quasicategories.simplicialJoinBifunctor
local notation "joinInl" => LeanFormalizations.Quasicategories.simplicialJoinInl
local notation "joinInr" => LeanFormalizations.Quasicategories.simplicialJoinInr
local notation "joinInl_naturality" => LeanFormalizations.Quasicategories.simplicialJoinInl_naturality
local notation "joinInr_naturality" => LeanFormalizations.Quasicategories.simplicialJoinInr_naturality

set_option backward.isDefEq.respectTransparency false in
/-- The relative colimit of a cone can be checked after right-anodyne restriction
of the diagram under its apex. -/
theorem isRelativeColimitDiagram_of_rightAnodyne_restrict
    {K L D E : SSet.{u}} (k : K ⟶ L) (hk : rightAnodyneExtensions k)
    (p : D ⟶ E) [SSet.InnerFibration p] (c : Join L Δ[0] ⟶ D)
    (hc : IsRelativeColimitDiagram p
      ((joinFunctor).map (k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c)) :
    IsRelativeColimitDiagram p c := by
  rw [isRelativeColimitDiagram_iff_rlp] at hc ⊢
  intro A B j hj
  let : Mono j := hj
  let P : SSet.{u} := Δ[0]
  let N : SSet.{u} := ⊥_ SSet.{u}
  let a : N ⟶ P := initial.to P
  let W := Functor.PushoutObjObj.ofHasPushout (Functor.curry.obj joinFunctor) a j
  let uA := (LeanFormalizations.Quasicategories.simplicialJoinLeftUnitor A).symm
  let uB := (LeanFormalizations.Quasicategories.simplicialJoinLeftUnitor B).symm
  have huA : uA.hom = joinInr N A := rfl
  have huB : uB.hom = joinInr N B := rfl
  let t : B ⟶ W.pt := uB.hom ≫ W.inr
  have ht : t ≫ W.ι = joinInr P B := by
    dsimp only [t]
    rw [Category.assoc, W.inr_ι, huB]
    change joinInr N B ≫ (joinFunctor).map (a ×ₘ 𝟙 B) = _
    rw [joinInr_naturality, Category.id_comp]
  have hW : IsPushout (joinInr P A) j W.inl t := by
    refine W.isPushout.of_iso' uA (Iso.refl _) uB (Iso.refl _) ?_ ?_ ?_ ?_
    · simp only [huA, Iso.refl_hom, Category.comp_id]
      exact (joinInr_naturality a (𝟙 A)).trans (Category.id_comp _)
    · simp only [huA, huB]
      exact joinInr_naturality (𝟙 N) j
    · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    · exact (Category.comp_id t).symm
  let : Mono W.ι := LeanFormalizations.Quasicategories.mono_of_isPushout_join
    a j W.isPushout.flip W.inr_ι W.inl_ι
  let J (X : SSet.{u}) := (Functor.curry.obj joinFunctor).obj X
  let e := fun X Y : SSet.{u} ↦ simplicialJoinAssociator X P Y
  let left := fun X ↦ (e X A).hom ≫ (J X).map W.inl
  let right := fun X ↦ (J X).map t
  let boundary := fun X ↦ (J X).map W.ι ≫ (e X B).inv
  have po (X : SSet.{u}) : IsPushout
      ((joinFunctor).map (joinInl X P ×ₘ 𝟙 A))
      ((joinFunctor).map (𝟙 X ×ₘ j)) (left X) (right X) := by
    let : PreservesColimitsOfShape WalkingSpan (J X) :=
      LeanFormalizations.Quasicategories.simplicialJoinLeft_preservesPushouts X
    refine (hW.map (J X)).of_iso' (Iso.refl _) (e X A) (Iso.refl _) (Iso.refl _)
      ?_ ?_ ?_ ?_
    · simp only [Iso.refl_hom, Category.id_comp]
      exact (simplicialJoinMapInl_comp_associator X P A).symm
    · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
      rfl
    · simp [left]
    · simp [right]
  have hl (X : SSet.{u}) : left X ≫ boundary X =
      (joinFunctor).map (𝟙 (Join X P) ×ₘ j) := by
    have h := simplicialJoinAssociator_naturality (𝟙 X) (𝟙 P) j
    rw [← prod_id, LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id] at h
    dsimp only [left, boundary]
    rw [Category.assoc, ← Category.assoc ((J X).map W.inl), ← Functor.map_comp, W.inl_ι]
    change (e X A).hom ≫ (joinFunctor).map (𝟙 X ×ₘ (joinFunctor).map (𝟙 P ×ₘ j)) ≫ (e X B).inv = _
    rw [← Category.assoc (e X A).hom, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hr (X : SSet.{u}) : right X ≫ boundary X =
      (joinFunctor).map (joinInl X P ×ₘ 𝟙 B) := by
    dsimp only [right, boundary]
    rw [← Category.assoc, ← Functor.map_comp, ht]
    change (joinFunctor).map (𝟙 X ×ₘ joinInr P B) ≫ (e X B).inv = _
    rw [← simplicialJoinMapInl_comp_associator X P B, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let liftK := fun {M : SSet.{u}} ↦ (joinFunctor).map (k ×ₘ 𝟙 M)
  have hnat (M : SSet.{u}) {V : SSet.{u}} (m : M ⟶ V) :
      (J K).map m ≫ liftK = liftK ≫ (J L).map m := by
    change (joinFunctor).map (𝟙 K ×ₘ m) ≫
      (joinFunctor).map (k ×ₘ 𝟙 V) =
      (joinFunctor).map (k ×ₘ 𝟙 M) ≫ (joinFunctor).map (𝟙 L ×ₘ m)
    simp only [← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
  have hassoc (T : SSet.{u}) :
      (joinFunctor).map (liftK (M := P) ×ₘ 𝟙 T) ≫ (e L T).hom =
        (e K T).hom ≫ liftK := by
    have h := simplicialJoinAssociator_naturality k (𝟙 P) (𝟙 T)
    rw [← prod_id, LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id] at h
    exact h
  have hleftNat :
      left K ≫ liftK = (joinFunctor).map (liftK (M := P) ×ₘ 𝟙 A) ≫ left L := by
    dsimp only [left]
    rw [Category.assoc, hnat (Join P A) W.inl]
    simpa only [Category.assoc] using congrArg (· ≫ (J L).map W.inl) (hassoc A).symm
  apply hasLiftingProperty_joinExtensionsRelativeComparison_of_isPushout_of_hasLift
    j (joinInl L P) c p (po L) (hl L) (hr L)
  intro d g sq hd
  let d' := liftK ≫ d
  let g' := (e K B).hom ≫ liftK ≫ (e L B).inv ≫ g
  have hd' : joinInl (Join K P) A ≫ left K ≫ d' = liftK ≫ c := by
    dsimp only [d']
    rw [← Category.assoc (left K), hleftNat, Category.assoc,
      ← Category.assoc (joinInl (Join K P) A),
      joinInl_naturality, Category.assoc, hd]
  have hbottomK : boundary K ≫ g' = liftK ≫ boundary L ≫ g := by
    simp only [g', boundary, Category.assoc, Iso.inv_hom_id_assoc]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (e L B).inv ≫ g) (hnat W.pt W.ι)).trans (Category.assoc _ _ _))
  have sq' : CommSq d' (boundary K) p g' := ⟨by
    rw [hbottomK, show d' = liftK ≫ d from rfl, Category.assoc, sq.w]⟩
  obtain ⟨small⟩ := (hasLift_of_joinExtensionsRelativeComparison j (joinInl K P)
    p (po K) (hl K) (hr K) sq' (hd'.symm ▸ hc j hj)).exists_lift
  have hsmall : (J K).map W.ι ≫ ((e K B).inv ≫ small.l) = liftK ≫ d := by
    rw [← Category.assoc]
    exact small.fac_left
  have hbase : ((e K B).inv ≫ small.l) ≫ p = liftK ≫ ((e L B).inv ≫ g) := by
    rw [Category.assoc, small.fac_right]
    exact Iso.inv_hom_id_assoc _ _
  obtain ⟨f, hf, hfp⟩ := exists_joinedLift_of_rightAnodyne
    hk W.ι p d ((e L B).inv ≫ g) ((e K B).inv ≫ small.l) hsmall
    (by exact sq.w.trans (Category.assoc _ _ _)) hbase
  refine CommSq.HasLift.mk' ⟨(e L B).hom ≫ f, ?_, ?_⟩
  · calc
      _ = (J L).map W.ι ≫ f := by
        dsimp only [boundary]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
      _ = d := hf
  · rw [Category.assoc, hfp, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The constant edge is a relative colimit of its first vertex, expressed on
the actual join of two points. -/
theorem isRelativeColimitDiagram_constantPoint
    {D E : SSet.{u}} [E.Quasicategory] (p : D ⟶ E) [SSet.InnerFibration p]
    (x : D _⦋0⦌) :
    IsRelativeColimitDiagram p (SSet.const x : Join (Δ[0] : SSet.{u}) Δ[0] ⟶ D) := by
  open LeanFormalizations.Quasicategories in
  let O := SSet.opFunctor.{u}
  let k := joinInl (Δ[0] : SSet.{u}) Δ[0]
  let c : Join (Δ[0] : SSet.{u}) Δ[0] ⟶ D := SSet.const x
  let s := prefixPointJoinStdIso.{u} 0
  let a := (SSet.stdSimplex.opIso.{u} ⦋0⦌).hom
  let b := (O.mapIso s).hom ≫ (SSet.stdSimplex.opIso.{u} ⦋1⦌).hom
  let e := (SSet.const x : (Δ[1] : SSet.{u}) ⟶ D)
  have hks : k ≫ s.hom = SSet.stdSimplex.δ.{u} (1 : Fin 2) := by
    refine (prefixPointJoinStdIso_point 0).trans (congrArg SSet.stdSimplex.{u}.map ?_)
    ext i
    fin_cases i
    rfl
  have hk : a ≫ SSet.stdSimplex.δ (0 : Fin 2) = O.map k ≫ b := by
    dsimp only [b, a, Functor.mapIso_hom]
    rw [← Category.assoc, ← Functor.map_comp, hks]
    exact op_initialEndpoint_hom_eq_terminalEndpoint.symm
  have he : b ≫ opEdgeMap e = O.map c := by
    dsimp only [b, e, opEdgeMap, Functor.mapIso_hom]
    rw [Category.assoc ((O.map s.hom)), Iso.hom_inv_id_assoc,
      ← Functor.map_comp, SSet.comp_const]
  let iso := leftJoinExtensionsRelativeComparisonIsoOfReindex a b (O.map k)
    (SSet.stdSimplex.δ (0 : Fin 2)) hk (O.map c) (opEdgeMap e) he (O.map p)
  apply (isRelativeColimitDiagram_iff_rlp p _).2
  change (monomorphisms SSet.{u}).rlp (joinExtensionsRelativeComparison k c p)
  apply (rlp_monomorphisms_relativeComparison_op_iff k c p).2
  apply ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff iso).1
  exact (isCocartesianEdge_iff_isCartesianEdge_op p e).1 (isCocartesianEdge_const p x)

end

end HigherToposTheory.PointwiseKanExtension

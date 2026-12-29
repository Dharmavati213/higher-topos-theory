module

public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.FirstOuterHornEquivalences
import all HigherToposTheory.Chapter2.CocartesianEdges

/-!
# The prism stages for equivalence cylinders

The initial prism extends across the inner attachments in the prism filtration.
The remaining simplex `σ₀` attaches along its first outer horn. Its first edge
is the original vertical edge over zero, and its missing face is the top of
the prism. These are the prism stages in the proof of
[HTT Lemma 2.4.6.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=155),
April 9, 2017 edition, printed pp. 136–137.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- The inclusion of the initial prism into the stage before `σ₀`. -/
def initialPrismToStageOne (m : ℕ) : (initialPrism m : SSet.{u}) ⟶ prismStage m 1 :=
  Subcomplex.homOfLE (initialPrism_le_prismStage m 1)

/-- The stage-one inclusion agrees with the ambient initial-prism inclusion. -/
@[reassoc]
theorem initialPrismToStageOne_ι (m : ℕ) :
    initialPrismToStageOne.{u} m ≫ (prismStage m 1).ι = (initialPrism m).ι :=
  Subcomplex.homOfLE_ι (initialPrism_le_prismStage m 1)

/-- Fill all of the inner horn attachments preceding `σ₀`, retaining the
prescribed initial prism by equality. -/
theorem exists_extension_initialPrism_stageOne {X : SSet.{u}} [X.Quasicategory]
    (m : ℕ) (f : (initialPrism m : SSet.{u}) ⟶ X) :
    ∃ g : (prismStage m 1 : SSet.{u}) ⟶ X, initialPrismToStageOne m ≫ g = f := by
  let p := terminal.from X
  let : InnerFibration p := (quasicategory_iff_innerFibration X).1 inferInstance
  have h : HasLiftingProperty (initialPrismToStageOne.{u} m) p := by
    change HasLiftingProperty (Subcomplex.homOfLE (initialPrism_le_prismStage.{u} m 1)) p
    have hv := hasLiftingProperty_initialPrism_le_prismStage p m m le_rfl
    rwa [show m + 1 - m = 1 by omega] at hv
  let sq : CommSq f (initialPrismToStageOne m) p (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  obtain ⟨g⟩ := (h.sq_hasLift sq).exists_lift
  exact ⟨g.l, g.fac_left⟩

/-- The attaching map followed by the stage inclusion is the restriction of
its prism simplex to the attaching horn. -/
theorem prismAttachingMap_comp_inclusion {m : ℕ} (k : Fin (m + 1)) :
    prismAttachingMap.{u} k ≫ (prismStage m (k.val + 1)).ι =
      (horn (m + 1) k.castSucc).ι ≫ prismSimplex k := by
  have h := congrArg (· ≫ (prismStage m k.val).ι) (prismStage_isPushout.{u} k).w
  simpa only [Category.assoc, Subcomplex.lift_ι, Subcomplex.homOfLE_ι] using h.symm

/-- On the first edge of the last attaching horn, the attachment factors
through the original vertical edge over vertex zero. -/
theorem prismAttachingMap_zero_initialEdge (n : ℕ) :
    firstOuterHornInitialEdge.{u} n ≫ prismAttachingMap (0 : Fin (0 + n + 2)) =
      initialPrismVerticalEdge (0 + n) ≫ initialPrismToStageOne (0 + n + 1) := by
  let k : Fin (0 + n + 2) := 0
  let A := prismStage.{u} (0 + n + 1) (k.val + 1)
  have hEdge : firstOuterHornInitialEdge.{u} n ≫ (horn (0 + n + 2) k.castSucc).ι =
      stdSimplex.map (SimplexCategory.mkOfLe 0 1 (Fin.zero_le _)) := firstOuterHornInitialEdge_ι n
  apply (cancel_mono A.ι).1
  change (firstOuterHornInitialEdge n ≫ prismAttachingMap k) ≫ A.ι = _
  calc
    _ = firstOuterHornInitialEdge n ≫ prismAttachingMap k ≫ A.ι := Category.assoc _ _ _
    _ = firstOuterHornInitialEdge n ≫ (horn (0 + n + 2) k.castSucc).ι ≫ prismSimplex k :=
      congrArg (firstOuterHornInitialEdge n ≫ ·) (prismAttachingMap_comp_inclusion k)
    _ = (firstOuterHornInitialEdge n ≫ (horn (0 + n + 2) k.castSucc).ι) ≫ prismSimplex k :=
      (Category.assoc _ _ _).symm
    _ = prismVerticalEdge (0 + n + 1) := by rw [hEdge, map_mkOfLe_comp_prismSimplex_zero]
    _ = _ := by
      change _ = (initialPrismVerticalEdge (0 + n) ≫ initialPrismToStageOne (0 + n + 1)) ≫
        (prismStage (0 + n + 1) 1).ι
      rw [Category.assoc, initialPrismToStageOne_ι, initialPrismVerticalEdge_ι]

/-- The face opposite the initial vertex of `σ₀` is the actual top endpoint
of the whole prism. -/
theorem prismSimplex_zero_topFace (m : ℕ) :
    stdSimplex.δ (0 : Fin (m + 2)) ≫ prismSimplex.{u} (0 : Fin (m + 1)) =
      (SSet.ι₁ : (Δ[m] : SSet.{u}) ⟶ Δ[m] ⊗ Δ[1]) := by
  apply hom_ext_prism
  intro j
  have hTop : prodStdSimplex.objEquiv (SSet.yonedaEquiv (SSet.ι₁ :
      (Δ[m] : SSet.{u}) ⟶ Δ[m] ⊗ Δ[1])) j = (j, 1) := by
    apply Prod.ext
    · change SSet.yonedaEquiv ((SSet.ι₁ : (Δ[m] : SSet.{u}) ⟶ Δ[m] ⊗ Δ[1]) ≫
        CartesianMonoidalCategory.fst _ _) j = j
      rw [SSet.ι₁_fst]
      exact congrArg (fun f : ⦋m⦌ ⟶ ⦋m⦌ ↦ f.toOrderHom j)
        (stdSimplex.objEquiv_yonedaEquiv_id.{u} m)
    · change SSet.yonedaEquiv ((SSet.ι₁ : (Δ[m] : SSet.{u}) ⟶ Δ[m] ⊗ Δ[1]) ≫
        CartesianMonoidalCategory.snd _ _) j = 1
      rw [SSet.ι₁_snd]
      rfl
  rw [SSet.yonedaEquiv_comp, prismSimplex_app, hTop]
  change prismWalk (0 : Fin (m + 1)) j.succ = (j, 1)
  simp [prismWalk_apply, Fin.val_succ]

/-- Glue a compatible last simplex to stage one. Restriction recovers the
stage map, the last simplex, and the top face of that simplex. -/
theorem exists_extension_prism_of_stageOne {X : SSet.{u}} (m : ℕ)
    (a : (prismStage m 1 : SSet.{u}) ⟶ X) (b : (Δ[m + 1] : SSet.{u}) ⟶ X)
    (h : (horn (m + 1) 0).ι ≫ b = prismAttachingMap (0 : Fin (m + 1)) ≫ a) :
    ∃ f : (Δ[m] ⊗ Δ[1] : SSet.{u}) ⟶ X,
      (prismStage m 1).ι ≫ f = a ∧ prismSimplex (0 : Fin (m + 1)) ≫ f = b ∧
      SSet.ι₁ ≫ f = stdSimplex.δ (0 : Fin (m + 2)) ≫ b := by
  let k : Fin (m + 1) := 0
  let A := prismStage.{u} m (k.val + 1)
  let B := prismStage.{u} m k.val
  let po := prismStage_isPushout.{u} k
  let g := po.desc b a h
  let : IsIso B.ι := by
    change IsIso (prismStage m 0).ι
    rw [prismStage_end]
    infer_instance
  let f := inv B.ι ≫ g
  have ha : (prismStage m 1).ι ≫ f = a := by
    change A.ι ≫ inv B.ι ≫ g = a
    have hi : Subcomplex.homOfLE (prismStage_step_le k) ≫ B.ι = A.ι :=
      Subcomplex.homOfLE_ι _
    rw [← hi, Category.assoc, IsIso.hom_inv_id_assoc]
    exact po.inr_desc b a h
  have hb : prismSimplex (0 : Fin (m + 1)) ≫ f = b := by
    change prismSimplex k ≫ inv B.ι ≫ g = b
    have hi : B.lift (prismSimplex k) (prismSimplex_range_le_stage k) ≫ B.ι = prismSimplex k :=
      Subcomplex.lift_ι _ _
    rw [← hi, Category.assoc, IsIso.hom_inv_id_assoc]
    exact po.inl_desc b a h
  exact ⟨f, ha, hb, by rw [← prismSimplex_zero_topFace, Category.assoc, hb]⟩

end HigherToposTheory

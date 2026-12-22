module

import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter2.RelativeBifibrationLifting
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.EquivalenceCoreKan
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Examples for HTT Lemma 2.4.7.8 and Proposition 2.4.7.9

Let `B = ∂Δ² × ∂Δ²` and let `J` be the walking isomorphism, a contractible Kan complex with
vertices `x₀` and `x₁`. The projection `B × J ⟶ B` is a bifibration over `∂Δ² × ∂Δ²`.

* The section `B ⟶ B × J` at `x₀` is a homotopy equivalence on every fiber. By Proposition 2.4.7.9
  it is a deformation retract over the base. It is not an isomorphism.
* The inclusion `B × {x₀, x₁} ⟶ B × J` is a monomorphism of bifibrations, but on fibers it is the
  inclusion of two points in a contractible space. It has no retraction, since a retraction would
  join the two points by an edge. So the fiberwise hypothesis cannot be dropped.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)
open HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

private abbrev base : SSet.{0} := (∂Δ[2] : SSet.{0}) ⊗ (∂Δ[2] : SSet.{0})

private theorem exists_vertex_base : Nonempty (base _⦋0⦌) := by
  obtain ⟨x, -⟩ := surjective_vertices_boundary_ι (Nat.succ_pos 1) (stdSimplex.obj₀Equiv.symm 0)
  exact ⟨(x, x)⟩

/-- A constant family of Kan complexes is a bifibration. -/
private theorem isBifibration_constantFamily (K : SSet.{0}) [K.KanComplex] :
    IsBifibration (fst base K) := by
  have hLift (n : ℕ) (k : Fin (n + 2)) : HasLiftingProperty (horn (n + 1) k).ι (fst base K) := by
    refine ⟨fun {a f} sq ↦ ?_⟩
    obtain ⟨l, hl⟩ := KanComplex.hornFilling (a ≫ snd base K)
    refine CommSq.HasLift.mk' ⟨lift f l, ?_, lift_fst _ _⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, sq.w]
    · rw [Category.assoc, lift_snd, ← hl]
  refine ⟨?_, fun n _ _ sq _ ↦ (hLift n 0).sq_hasLift sq,
    fun n _ _ sq _ ↦ (hLift n (Fin.last (n + 1))).sq_hasLift sq⟩
  rw [innerFibration_iff]
  rintro A B i @⟨m, k, _, _⟩
  exact hLift (m + 1) k

private theorem isBifibration_id : IsBifibration (𝟙 base) :=
  ⟨(innerFibration_iff _).2 (innerFibrations.id_mem _),
    fun _ _ f sq _ ↦ CommSq.HasLift.mk'
      ⟨f, sq.w.symm.trans (Category.comp_id _), Category.comp_id f⟩,
    fun _ _ f sq _ ↦ CommSq.HasLift.mk'
      ⟨f, sq.w.symm.trans (Category.comp_id _), Category.comp_id f⟩⟩

/-! ### A deformation retract -/

private abbrev sectionZero : base ⟶ base ⊗ coherentIso.{0} :=
  lift (𝟙 base) (SSet.const coherentIso.x₀)

private theorem sectionZero_vertexFibers (s t : (∂Δ[2] : SSet.{0}) _⦋0⦌) :
    HasSimplicialHomotopyInverse
      (baseChangeMap (r := sectionZero) (q := fst base coherentIso.{0}) rfl
        (lift (SSet.const s : (Δ[0] : SSet.{0}) ⟶ _) (SSet.const t))) := by
  have := coherentIso_kanComplex.{0}
  have hq := isBifibration_constantFamily coherentIso.{0}
  have hpq : IsBifibration (sectionZero ≫ fst base coherentIso.{0}) := by
    rw [lift_fst]
    exact isBifibration_id
  let v : (Δ[0] : SSet.{0}) ⟶ base := lift (SSet.const s) (SSet.const t)
  let : (pullback (sectionZero ≫ fst base coherentIso.{0}) v).KanComplex :=
    hpq.kanComplex_vertexFiber s t
  let : (pullback (fst base coherentIso.{0}) v).KanComplex := hq.kanComplex_vertexFiber s t
  apply (SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
  -- Both fibers are trivially fibered over the point.
  have hY := (monomorphisms SSet.{0}).rlp.of_isPullback
    (IsPullback.of_hasPullback (fst base coherentIso.{0}) v) (coherentIso.rlp_cylinder_fst base)
  have hX : (monomorphisms SSet.{0}).rlp (sectionZero ≫ fst base coherentIso.{0}) := by
    rw [lift_fst]
    exact MorphismProperty.of_isIso _ _
  apply categoricalEquivalences.of_postcomp _ (pullback.snd (fst base coherentIso.{0}) v)
    (categoricalEquivalence_of_rlp_monomorphisms hY)
  rw [baseChangeMap_snd]
  exact categoricalEquivalence_of_rlp_monomorphisms
    ((monomorphisms SSet.{0}).rlp.of_isPullback (IsPullback.of_hasPullback _ v) hX)

example : ∃ (r : base ⊗ coherentIso.{0} ⟶ base) (H : (base ⊗ coherentIso.{0}) ⊗ Δ[1] ⟶ _),
    sectionZero ≫ r = 𝟙 base ∧ ι₀ ≫ H = 𝟙 _ ∧ ι₁ ≫ H = r ≫ sectionZero ∧
      H ≫ fst base coherentIso.{0} = fst _ _ ≫ fst _ _ ∧ ¬ IsIso r := by
  have := coherentIso_kanComplex.{0}
  have : Mono sectionZero := mono_of_mono_fac (lift_fst (𝟙 base) (SSet.const coherentIso.x₀))
  obtain ⟨r, H, hr, -, hs, ht, hH, -⟩ := exists_deformationRetraction_of_bifibration_vertexFibers
    sectionZero (fst base coherentIso.{0}) (by rw [lift_fst]; exact isBifibration_id)
    (isBifibration_constantFamily _) sectionZero_vertexFibers
  refine ⟨r, H, hr, hs, ht, hH, fun hIso ↦ coherentIso_x₀_ne_x₁ ?_⟩
  -- If `r` is an isomorphism, then `r ≫ sectionZero` is the identity, but it misses `x₁`.
  have hrp : r ≫ sectionZero = 𝟙 _ := by
    have h : sectionZero = inv r := by rw [← cancel_mono r, hr, IsIso.inv_hom_id]
    exact (congrArg (r ≫ ·) h).trans (IsIso.hom_inv_id r)
  obtain ⟨b⟩ := exists_vertex_base
  exact congrArg (fun f : base ⊗ coherentIso.{0} ⟶ base ⊗ coherentIso.{0} ↦
    ((f ≫ snd _ _).app (op ⦋0⦌) (b, coherentIso.x₁))) hrp

/-! ### The fiberwise hypothesis is needed -/

private abbrev twoPoints : SSet.{0} := nerve (Discrete Bool)

private instance : twoPoints.KanComplex :=
  kanComplex_of_quasicategory_of_invStruct fun s ↦
    ⟨(Edge.InvStruct.invStructId (twoPoints.δ 1 s)).ofEq (by
      refine ComposableArrows.ext₁ rfl (Discrete.ext (Discrete.eq_of_hom s.hom)) ?_
      exact Subsingleton.elim _ _)⟩

/-- The inclusion of the two vertices of the walking isomorphism. -/
private abbrev endpoints : twoPoints ⟶ coherentIso.{0} :=
  nerveMap (Discrete.functor fun b ↦ WalkingIso.equivBool.symm b)

private instance : Mono endpoints := by
  have (d : SimplexCategoryᵒᵖ) : Mono (endpoints.app d) := by
    rw [mono_iff_injective]
    intro x y h
    refine CategoryTheory.Functor.ext
      (fun i ↦ Discrete.ext (WalkingIso.equivBool.symm.injective ?_))
      fun _ _ _ ↦ Subsingleton.elim _ _
    exact congrArg (fun z : coherentIso.{0}.obj d ↦ z.obj i) h
  exact NatTrans.mono_of_mono_app _

private instance : Mono (base ◁ endpoints) := by
  refine ⟨fun a b h ↦ CartesianMonoidalCategory.hom_ext _ _ ?_ ((cancel_mono endpoints).1 ?_)⟩
  · simpa only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst] using
      congrArg (· ≫ fst _ _) h
  · simpa only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd] using
      congrArg (· ≫ snd _ _) h

example : IsBifibration ((base ◁ endpoints) ≫ fst base coherentIso.{0}) ∧
    IsBifibration (fst base coherentIso.{0}) ∧ Mono (base ◁ endpoints) ∧
    ¬ ∃ r : base ⊗ coherentIso.{0} ⟶ base ⊗ twoPoints, (base ◁ endpoints) ≫ r = 𝟙 _ := by
  have := coherentIso_kanComplex.{0}
  refine ⟨by rw [CartesianMonoidalCategory.whiskerLeft_fst]; exact isBifibration_constantFamily _,
    isBifibration_constantFamily _, inferInstance, ?_⟩
  rintro ⟨r, hr⟩
  obtain ⟨b⟩ := exists_vertex_base
  let c : coherentIso.{0} ⟶ twoPoints := lift (SSet.const b) (𝟙 _) ≫ r ≫ snd _ _
  have hc : endpoints ≫ c = 𝟙 _ := by
    have h : endpoints ≫ lift (SSet.const b) (𝟙 _) =
        lift (SSet.const b) (𝟙 _) ≫ (base ◁ endpoints) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
          lift_fst, SSet.comp_const]
      · rw [Category.assoc, lift_snd, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          CartesianMonoidalCategory.lift_snd_assoc, Category.comp_id, Category.id_comp]
    rw [← Category.assoc, h, Category.assoc, reassoc_of% hr, lift_snd]
  -- The image of the edge `x₀ ⟶ x₁` under `c` joins the two points.
  have hv (i : Bool) : (c.app (op ⦋0⦌) (endpoints.app (op ⦋0⦌) (ComposableArrows.mk₀ ⟨i⟩))).obj 0 =
      (⟨i⟩ : Discrete Bool) :=
    congrArg (fun f : twoPoints ⟶ twoPoints ↦ (f.app (op ⦋0⦌) (ComposableArrows.mk₀ ⟨i⟩)).obj 0) hc
  have hSource : (c.app (op ⦋0⦌) coherentIso.x₀).obj 0 = (⟨false⟩ : Discrete Bool) :=
    (congrArg (fun z ↦ (c.app (op ⦋0⦌) z).obj 0) (ComposableArrows.ext₀ rfl)).trans (hv false)
  have hTarget : (c.app (op ⦋0⦌) coherentIso.x₁).obj 0 = (⟨true⟩ : Discrete Bool) :=
    (congrArg (fun z ↦ (c.app (op ⦋0⦌) z).obj 0) (ComposableArrows.ext₀ rfl)).trans (hv true)
  have hEdge := Discrete.eq_of_hom (nerve.homEquiv (coherentIso.hom.map c))
  change ((c.app (op ⦋0⦌) coherentIso.x₀).obj 0).as = ((c.app (op ⦋0⦌) coherentIso.x₁).obj 0).as
    at hEdge
  rw [hSource, hTarget] at hEdge
  exact Bool.false_ne_true hEdge

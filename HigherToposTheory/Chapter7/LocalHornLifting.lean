module

public import HigherToposTheory.Chapter7.StrictLocalLifting
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Local horn lifting on a small ordinary site

A map with covering-sieve lifts against horns lifts locally against every finite anodyne
extension. The proof uses the Book's path poset and conservative Boolean localization.
Finite test squares commute with Boolean localization, where epimorphisms of sheaves of
sets are surjective on sections.

The horn hypothesis is the local fibration condition of
[Dugger–Hollander–Isaksen, §3](https://arxiv.org/abs/math/0205027).
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.StrictLocalLifting

open LocalModelStructure

/-- The DHI local fibration condition, using the Book's covering-sieve lifting predicate. -/
abbrev LocalHornLifts {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
    {F G : Cᵒᵖ ⥤ SSet.{u}} (f : F ⟶ G) : Prop :=
  ∀ (n : ℕ) (k : Fin (n + 2)), LocallyLift J (SSet.horn (n + 1) k).ι f

private theorem locallyLift_iff_pathTopology {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {F G : Cᵒᵖ ⥤ SSet.{u}} (f : F ⟶ G)
    {K L : SSet.{u}} (i : K ⟶ L) :
    LocallyLift J i f ↔
      LocallyLift (pathTopology J) i (Functor.whiskerLeft (pathEndpoint (C := C)).op f) := by
  rw [locallyLift_iff, locallyLift_iff]
  constructor
  · intro hf p a b w q hq
    have hS := J.pullback_stable (pathEndpoint.map (homOfLE hq)) (hf p.1 a b w)
    refine J.superset_covering ?_ hS
    intro d g hg
    let r := q.extend g
    have hrq : r ≤ q := q.extend_le g
    have he := pathEndpoint_extend q g
    have hcomp : pathEndpoint.map (homOfLE (hrq.trans hq)) =
        g ≫ pathEndpoint.map (homOfLE hq) := by
      rw [show homOfLE (hrq.trans hq) = homOfLE hrq ≫ homOfLE hq from rfl,
        pathEndpoint.map_comp, he]
      rfl
    refine ⟨d, 𝟙 d, g, ⟨r, hrq, ?_, rfl, ?_⟩, Category.id_comp g⟩
    · change (generalStrictLiftSieve f i a b) (pathEndpoint.map (homOfLE (hrq.trans hq)))
      rwa [hcomp]
    · change 𝟙 (pathEndpoint.obj r) ≫ pathEndpoint.map (homOfLE hrq) = g
      exact (Category.id_comp _).trans he
  · intro hf c a b w
    let p : PathPoset C := ⟨c, .nil c⟩
    refine J.superset_covering ?_ (hf p a b w p le_rfl)
    intro d g hg
    obtain ⟨e, j, k, ⟨r, hrp, hrS, he, hk⟩, rfl⟩ := hg
    subst he
    apply (generalStrictLiftSieve f i a b).downward_closed ?_ j
    rw [eqToHom_refl] at hk
    change 𝟙 (pathEndpoint.obj r) ≫ pathEndpoint.map (homOfLE hrp) = k at hk
    rw [Category.id_comp] at hk
    rw [← hk]
    exact hrS

private theorem locallyLift_iff_boolLoc {P : Type u} [PartialOrder P]
    (J : GrothendieckTopology P) {F G : Pᵒᵖ ⥤ SSet.{u}} (f : F ⟶ G)
    {K L : SSet.{u}} [K.Finite] [L.Finite] (i : K ⟶ L) :
    LocallyLift J i f ↔ ∀ b : BoolTarget J,
      HasLiftingProperty i (((sShvToPSh _).map ((boolLocSimplicial J).map f)).app (op b)) := by
  let Φ := boolLoc J
  let p := (boolLocSimplicial J).map f
  obtain ⟨e, he⟩ := exists_iso_sqPresheafComparison Φ i f
  change Φ.map (liftToSq i f) ≫ e.hom =
    homPresheafComparison Φ L F ≫ evalLiftToSq i p at he
  let l := evalLiftToSq i p
  have hEpi : Epi (Φ.map (liftToSq i f)) ↔ Epi l := by
    have : IsIso (homPresheafComparison Φ L F) :=
      inferInstanceAs (IsIso (homPresheafComparison (boolLoc J) L F))
    rw [← epi_comp_iff_of_isIso _ e.hom, he]
    exact epi_comp_iff_of_epi _ _
  rw [LocallyLift, isLocallySurjective_iff_epi_boolLoc, hEpi]
  constructor
  · intro h b
    refine ⟨fun {a d} sq ↦ ⟨?_⟩⟩
    obtain ⟨t, ht⟩ := surjective_app_of_epi l b ⟨⟨a, d⟩, sq.w.symm⟩
    exact ⟨t, congrArg (fun s ↦ s.1.1) ht, congrArg (fun s ↦ s.1.2) ht⟩
  · intro h
    have : Presheaf.IsLocallySurjective (boolTopology J) l.hom := by
      apply Presheaf.isLocallySurjective_of_surjective
      intro b s
      obtain ⟨b⟩ := b
      obtain ⟨⟨a, d⟩, w⟩ := s
      have sq : CommSq a i (((sShvToPSh _).map p).app (op b)) d := ⟨w.symm⟩
      have hsq : sq.HasLift := (h b).sq_hasLift sq
      exact ⟨sq.lift, Subtype.ext (Prod.ext sq.fac_left sq.fac_right)⟩
    exact Sheaf.epi_of_isLocallySurjective l

/-- Covering-sieve horn lifts suffice for every anodyne map of finite simplicial sets. -/
theorem localLift_finite_anodyne {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
    {F G : Cᵒᵖ ⥤ SSet.{u}} {f : F ⟶ G} (hf : LocalHornLifts J f)
    {K L : SSet.{u}} [K.Finite] [L.Finite] (i : K ⟶ L) (hi : anodyneExtensions i) :
    LocallyLift J i f := by
  let := kanQuillenModelCategory.{u}
  let J' := pathTopology J
  let f' := Functor.whiskerLeft (pathEndpoint (C := C)).op f
  apply (locallyLift_iff_pathTopology J f i).2
  apply (locallyLift_iff_boolLoc J' f' i).2
  intro b
  apply hi
  rw [← HomotopicalAlgebra.fibration_iff, SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ j hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨k⟩⟩ := hj
  exact (locallyLift_iff_boolLoc J' f' _).1
    ((locallyLift_iff_pathTopology J f _).1 (hf n k)) b

end HigherToposTheory.StrictLocalLifting

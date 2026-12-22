module

public import HigherToposTheory.Chapter6.CanonicalTopologies
public import HigherToposTheory.Chapter6.DisjointCoproductPullback
public import HigherToposTheory.Chapter6.SheavesOnDisjointFamilies
public import HigherToposTheory.Chapter6.SmallUniversalColimits
import HigherToposTheory.Chapter6.MonomorphismCriteria
import HigherToposTheory.Chapter6.MonomorphismFactorization
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter6.SheavesOnDisjointFamilies
import all HigherToposTheory.Chapter6.TruncatedCoproductMorphisms
import all HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms

/-!
DOC
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SiteSheaves

/-! ### The homotopy category of the lift of a simplicial set -/

/-- An edge of the lift of `C` to the next universe, as an edge of `C`. -/
@[expose] def loweredEdge {C : SSet.{u}} {x y : ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌}
    (e : ((SSet.uliftFunctor.{u + 1, u}).obj C).Edge x y) : C.Edge x.down y.down :=
  Edge.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq)

theorem homMk_loweredEdge_comp {C : SSet.{u}}
    {x y z : ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌}
    {a : ((SSet.uliftFunctor.{u + 1, u}).obj C).Edge x y}
    {b : ((SSet.uliftFunctor.{u + 1, u}).obj C).Edge y z}
    {c : ((SSet.uliftFunctor.{u + 1, u}).obj C).Edge x z} (t : Edge.CompStruct a b c) :
    homMk (loweredEdge a) ≫ homMk (loweredEdge b) = homMk (loweredEdge c) :=
  HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk t.simplex.down
    (congrArg ULift.down t.d₂) (congrArg ULift.down t.d₀) (congrArg ULift.down t.d₁))

/-- The functor from the homotopy category of the lift of `C` to the homotopy category of `C`. -/
@[expose] def loweringFunctor (C : SSet.{u}) :
    ((SSet.uliftFunctor.{u + 1, u}).obj C).HomotopyCategory ⥤ C.HomotopyCategory :=
  Truncated.HomotopyCategory.lift
    (V := (truncation 2).obj ((SSet.uliftFunctor.{u + 1, u}).obj C))
    (fun x ↦ HomotopyCategory.mk (ULift.down x)) (fun e ↦ homMk (loweredEdge (Edge.ofTruncated e)))
    (fun x ↦ HomotopyCategory.homMk_id (ULift.down x))
    (fun h ↦ homMk_loweredEdge_comp (Edge.CompStruct.ofTruncated h))

theorem loweringFunctor_map_homMk {C : SSet.{u}} {x y : ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌}
    (e : ((SSet.uliftFunctor.{u + 1, u}).obj C).Edge x y) :
    (loweringFunctor C).map (homMk e) = homMk (loweredEdge e) :=
  Category.id_comp _

/-- The sieve on the lift of `c` given by a sieve on `c`. -/
@[expose] def liftedSieve {C : SSet.{u}} {c : C _⦋0⦌} (S : Sieve (HomotopyCategory.mk c)) :
    Sieve (HomotopyCategory.mk (X := (SSet.uliftFunctor.{u + 1, u}).obj C) (ULift.up c)) :=
  Sieve.functorPullback (loweringFunctor C)
    (X := HomotopyCategory.mk (X := (SSet.uliftFunctor.{u + 1, u}).obj C) (ULift.up c)) S

theorem liftedSieve_homMk_iff {C : SSet.{u}} {c : C _⦋0⦌} (S : Sieve (HomotopyCategory.mk c))
    {y : ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌}
    (e : ((SSet.uliftFunctor.{u + 1, u}).obj C).Edge y (ULift.up c)) :
    (liftedSieve S).arrows (homMk e) ↔ S.arrows (homMk (loweredEdge e)) :=
  iff_of_eq (congrArg _ (loweringFunctor_map_homMk e))

/-- A Grothendieck topology on the homotopy category of the lift of `C`, as a Grothendieck topology
on the homotopy category of `C`. -/
private def loweredTopology {C : SSet.{u}} [C.Quasicategory]
    (K : GrothendieckTopology ((SSet.uliftFunctor.{u + 1, u}).obj C).HomotopyCategory) :
    GrothendieckTopology C.HomotopyCategory where
  sieves x := {S | liftedSieve (c := HomotopyCategory.objEquiv x) S ∈ K _}
  top_mem' x := K.top_mem _
  pullback_stable' x y S g hS := by
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom g
    have h := K.pullback_stable (homMk (liftedEdge e)) hS
    refine (congrArg (· ∈ K _) ?_).mpr h
    ext Z k
    change S.arrows ((loweringFunctor C).map k ≫ homMk e) ↔
      S.arrows ((loweringFunctor C).map (k ≫ homMk (liftedEdge e)))
    rw [Functor.map_comp, loweringFunctor_map_homMk]
    rfl
  transitive' x S hS R hR := by
    refine K.transitive hS _ fun Y k hk ↦ ?_
    refine (congrArg (· ∈ K _) ?_).mpr (hR hk)
    ext Z l
    change R.arrows ((loweringFunctor C).map (l ≫ k)) ↔
      R.arrows ((loweringFunctor C).map l ≫ (loweringFunctor C).map k)
    rw [Functor.map_comp]

/-! ### The canonical topology on a small ∞-category -/

private theorem quasicategory_lift (C : SSet.{u}) [C.Quasicategory] :
    ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
  (quasicategory_ulift_iff C).2 inferInstance

private theorem small_lift (C : SSet.{u}) :
    FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u + 1, u}).obj C) := fun d ↦
  inferInstanceAs (Small.{u} (ULift.{u + 1} (C.obj d)))

variable {C : SSet.{u}} [C.Quasicategory] {X : SSet.{u + 1}} [X.Quasicategory]
  (f : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ X)
  (hC : IsCartesianFibration (arrowEndpoint ((SSet.uliftFunctor.{u + 1, u}).obj C) 1))
  (hf : ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C,
    IsPullbackSquare σ → IsPullbackSquare (σ ≫ f))
  (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
  (hColim : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
    ∃ v, IsInfinityColimit d v)

/-- **The canonical topology on a small ∞-category.** A sieve on `c` covers when its lift to the
universe of `X` is a canonical covering of `c` relative to `f`. -/
def smallCanonicalTopology : InfinityGrothendieckTopology C :=
  have := quasicategory_lift C
  have := small_lift C
  have := small_simplexCategoryNerve_op.{u}
  (infinityGrothendieckTopologyEquivHomotopy C).symm
    (loweredTopology (canonicalHomotopyGrothendieckTopology.{u} f hC hf (hUniv _)
      (fun d ↦ hColim _ d) (fun A _ ↦ have := small_nerve_discrete A; hUniv _)
      (fun A _ d ↦ have := small_nerve_discrete A; hColim _ d)))

theorem mem_smallCanonicalTopology_iff {c : C _⦋0⦌} (S : ObjectSieve c) :
    S ∈ (smallCanonicalTopology f hC hf hUniv hColim).sieves c ↔
      IsCanonicalCovering.{u} f (liftedSieve ((sieveEquivObjectSieve c).symm S)) := by
  have := quasicategory_lift C
  have := small_lift C
  have := small_simplexCategoryNerve_op.{u}
  exact mem_canonicalHomotopyGrothendieckTopology_iff.{u} f hC hf (hUniv _)
    (fun d ↦ hColim _ d) (fun A _ ↦ have := small_nerve_discrete A; hUniv _)
    (fun A _ d ↦ have := small_nerve_discrete A; hColim _ d) _

omit [C.Quasicategory] in
include hUniv hColim in
theorem isCanonicalCovering_liftedSieve_iff {c : C _⦋0⦌} (S : Sieve (HomotopyCategory.mk c)) :
    IsCanonicalCovering.{u} f (liftedSieve S) ↔
      ∀ m : InfinityMonoOver (f.app (op ⦋0⦌) (ULift.up c)),
        (∀ (y : C _⦋0⦌) (g : C.Edge y c), S.arrows (homMk g) →
          ∃ h : HomotopyCategory.mk (f.app (op ⦋0⦌) (ULift.up y)) ⟶ HomotopyCategory.mk m.source,
            h ≫ homMk m.hom = homMk ((liftedEdge g).map f)) → IsIso (homMk m.hom) := by
  have := small_lift C
  have := small_simplexCategoryNerve_op.{u}
  refine (isCanonicalCovering_iff_forall_isIso.{u} f (hUniv _)
    (fun d ↦ hColim _ d) (fun A _ ↦ have := small_nerve_discrete A; hUniv _)
    (fun A _ d ↦ have := small_nerve_discrete A; hColim _ d) _).trans
    (forall_congr' fun m ↦ imp_congr_left ⟨fun h y g hg ↦ h _ (liftedEdge g)
      ((liftedSieve_homMk_iff S _).2 hg), fun h y g hg ↦ h y.down (loweredEdge g)
        ((liftedSieve_homMk_iff S _).1 hg)⟩)

/-! ### HTT Lemma 6.2.4.4 -/

section Initial

private theorem small_of_isInitial {K : SSet.{u + 1}} (hK : Limits.IsInitial K) :
    FunctorToTypes.Small.{u} K := fun d ↦ by
  have : IsEmpty (K.obj d) := ⟨fun a ↦
    ((hK.to (SSet.uliftFunctor.{u + 1, u}.obj ((SimplicialObject.const (Type u)).obj PEmpty))).app
      d a).down.elim⟩
  infer_instance

include hColim in
omit [X.Quasicategory] in
private theorem hasInitialObject : HasInitialObject X := by
  have := small_of_isInitial.{u} initialIsInitial
  obtain ⟨v, hv⟩ := hColim (⊥_ SSet.{u + 1}) (initial.to X)
  exact ⟨_, (isColimitDiagram_iff_isInitial_of_isInitial (C := X) initialIsInitial _).1
    ((isInfinityColimit_iff_isColimitDiagram _ v).1 hv)⟩

include hColim in
omit [X.Quasicategory] in
private theorem admitsPushouts : AdmitsPushouts X := fun p ↦ by
  have : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{u + 1}) := fun d ↦
    Countable.toSmall _
  obtain ⟨v, hv⟩ := hColim _ p
  exact ⟨_, (simplicialUndercategoryVertexEquiv _ v).property,
    (isInfinityColimit_iff_isColimitDiagram _ v).1 hv⟩

/-- A monomorphism into an initial object is an equivalence. -/
private theorem isIso_of_isMonomorphism_of_isInitial {z x : X _⦋0⦌} {m : X.Edge z x}
    (hm : IsMonomorphism m) (hx : LeanFormalizations.Quasicategories.IsInitial X x) : IsIso (homMk m) := by
  obtain ⟨hI⟩ := ((SimplicialMap.isHInitial_iff_isInitial x).2 hx).isInitial_homotopyCategory
  refine ⟨hI.to _, hm.homMk_cancel ?_, hI.hom_ext _ _⟩
  rw [Category.assoc, hI.hom_ext (hI.to _ ≫ homMk m) (𝟙 _), Category.comp_id, Category.id_comp]

private theorem homMk_map_comp {Y Z : SSet.{u}} {a b c : Y _⦋0⦌} {k : Y.Edge a b} {l : Y.Edge b c}
    {m : Y.Edge a c} (h : homMk k ≫ homMk l = homMk m) (F : Y ⟶ Z) :
    homMk (k.map F) ≫ homMk (l.map F) = homMk (m.map F) := by
  have := congrArg (mapHomotopyCategory F).map h
  rw [Functor.map_comp] at this
  exact this

end Initial

/-- **HTT Lemma 6.2.4.4.** -/
theorem isLimitDiagram_of_isCoproductDiagram_comp (hfull : SimplicialMap.IsFullyFaithful f)
    (hDis : DisjointCoproductPullback.HasDisjointCoproducts X) {A : Type (u + 1)} [Small.{u} A]
    (q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u + 1}) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj C) (hq : IsCoproductDiagram (q ≫ f))
    {F : (SSet.uliftFunctor.{u + 1, u}).obj C.op ⟶ spaces.{u}}
    (hF : functionSpaceVertexEquiv _ _ F ∈
      (sheavesOnSite (smallCanonicalTopology f hC hf hUniv hColim)).obj (op ⦋0⦌)) :
    IsLimitDiagram (liftedOppositeCone q ≫ F) := by
  have := quasicategory_lift C
  have := small_nerve_discrete A
  have := small_simplexCategoryNerve_op.{u}
  have hbot := small_of_isInitial.{u} initialIsInitial
  let c : C _⦋0⦌ := (SSet.yonedaEquiv (simplicialJoinInr _ (Δ[0] : SSet.{u + 1}) ≫ q)).down
  let k (a : A) := joinConeLeg q (SSet.yonedaEquiv (discreteNerveVertex A a))
  let x (a : A) : C _⦋0⦌ :=
    ((simplicialJoinInl _ Δ[0] ≫ q).app _ (SSet.yonedaEquiv (discreteNerveVertex A a))).down
  let g (a : A) : C.Edge (x a) c := loweredEdge (k a)
  have hleg (a : A) : (joinConeLeg (q ≫ f) (SSet.yonedaEquiv (discreteNerveVertex A a))).edge =
      ((liftedEdge (g a)).map f).edge := by
    rw [joinConeLeg_edge, ← Category.assoc, SSet.yonedaEquiv_comp, ← joinConeLeg_edge]
    rfl
  have hsource (a : A) : f.app (op ⦋0⦌) (ULift.up (x a)) =
      SSet.yonedaEquiv (discreteNerveVertex A a ≫ simplicialJoinInl _ Δ[0] ≫ q ≫ f) := by
    rw [← Category.assoc (simplicialJoinInl _ _), SSet.yonedaEquiv_comp]
    rfl
  refine isLimitDiagram_of_disjoint_covering hC g q rfl (fun a ↦ rfl) (fun S hS ↦ ?_)
    (fun a b hab d p r hpr ↦ ?_) (fun a ↦ ?_) ((mem_sheavesOnSite_iff _ _).1 hF)
  · rw [mem_smallCanonicalTopology_iff, OrderIso.symm_apply_apply,
      isCanonicalCovering_liftedSieve_iff f hUniv hColim]
    intro m hm
    have hc : IsIso (homMk (Edge.id (SSet.yonedaEquiv
        (simplicialJoinInr _ (Δ[0] : SSet.{u + 1}) ≫ q ≫ f)))) := by
      rw [HomotopyCategory.homMk_id]; infer_instance
    refine (isEffectiveEpimorphism_iff_forall_joinConeLeg_comp (hUniv _) (fun d ↦ hColim _ d)
      (hUniv _) (fun d ↦ hColim _ d) hq (Edge.id _)).1
        (isEffectiveEpimorphism_of_isIso _ hc) m fun k ↦ ?_
    obtain ⟨a, rfl⟩ : ∃ a, SSet.yonedaEquiv (discreteNerveVertex A a) = k := by
      let k' : ComposableArrows (Discrete A) 0 := k
      exact ⟨(k'.obj 0).as, (Equiv.apply_symm_apply SSet.yonedaEquiv _).trans
        (ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (by subsingleton))⟩
    obtain ⟨h, hh⟩ := hm _ (g a) (hS a)
    refine ⟨h, hh.trans ?_⟩
    rw [HomotopyCategory.homMk_id, Category.comp_id]
    exact congrArg homMk (Edge.ext (hleg a).symm)
  · rw [mem_smallCanonicalTopology_iff, OrderIso.map_bot,
      isCanonicalCovering_liftedSieve_iff f hUniv hColim]
    refine fun m _ ↦ isIso_of_isMonomorphism_of_isInitial m.isMonomorphism ?_
    refine DisjointCoproductPullback.initial_of_off_diagonal_cone (hasInitialObject hColim)
      (admitsPushouts hColim) (hUniv _) hDis (q ≫ f) hq hab
        (((liftedEdge p).map f).ofEq rfl (hsource a)) (((liftedEdge r).map f).ofEq rfl (hsource b))
        ?_
    have h₁ := homMk_map_comp (homMk_liftedEdge_comp_iff.2
      (HomotopyCategory.homMk_comp_homMk (p.compStruct (g a)))) f
    have h₂ := homMk_map_comp (homMk_liftedEdge_comp_iff.2
      (hpr.symm.trans (HomotopyCategory.homMk_comp_homMk (p.compStruct (g a))))) f
    exact (homMk_comp_homMk_congr' (f₃ := (liftedEdge (p.comp (g a))).map f) rfl
      ((hleg a).symm.trans (joinConeLeg_vertex_edge _ a)) rfl h₁).trans
        (homMk_comp_homMk_congr' (f₃ := (liftedEdge (p.comp (g a))).map f) rfl
      ((hleg b).symm.trans (joinConeLeg_vertex_edge _ b)) rfl h₂).symm
  · refine isMonomorphism_of_map hC hfull hf ?_
    refine isMonomorphism_of_isCartesianEdge_minSquare _ ?_
    have h := TruncatedCoproductMorphisms.minSquare_cartesian_of_coproduct
      (fun d ↦ hColim _ d) (hasInitialObject hColim) (admitsPushouts hColim) (hUniv _) (hUniv _)
      hDis (q ≫ f) hq a
    rwa [← SSet.yonedaEquiv.symm_apply_apply (DisjointCoproductPullback.summand (q ≫ f) a),
      ← joinConeLeg_vertex_edge, hleg] at h

end SiteSheaves

end

end HigherToposTheory

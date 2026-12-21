module

public import HigherToposTheory.Chapter6.ZeroTopoiLocales
public import HigherToposTheory.Chapter6.SubterminalPresheaves
public import Mathlib.Order.Nucleus
public import Mathlib.Order.UpperLower.Hom
public import Mathlib.CategoryTheory.Category.GaloisConnection

import all HigherToposTheory.Chapter2.NCategoryTruncation
import all HigherToposTheory.Chapter5.TruncatedObjects
import all HigherToposTheory.Chapter5.FullFactorizationSystem
import all HigherToposTheory.Chapter6.SubterminalPresheaves

/-!
# Zero-topoi and locales

[HTT Corollary 6.4.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=662),
April 2017, printed p. 644. We use the sieve presentation of proposition-valued
presheaves from the proof of Theorem 6.4.2.1. The localization of its poset nerve
is expressed by a Galois insertion whose reflector preserves finite meets.
-/

@[expose] public section

open CategoryTheory Order SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- The preorder of objects of the site, ordered by existence of an arrow. -/
def SieveSupport (C : SSet.{u}) := C.HomotopyCategory

instance (C : SSet.{u}) : Preorder (SieveSupport C) where
  le x y := Nonempty ((show C.HomotopyCategory from x) ⟶ (show C.HomotopyCategory from y))
  le_refl x := ⟨𝟙 (show C.HomotopyCategory from x)⟩
  le_trans _ _ _ h k := ⟨h.some ≫ k.some⟩

/-- Literal sieves and lower sets of the site preorder carry the same inclusion order. -/
def InfinitySieve.lowerSetOrderIso (C : SSet.{u}) :
    InfinitySieve C ≃o LowerSet (SieveSupport C) where
  toFun S := ⟨{x | S.obj x}, fun _ _ h hy ↦ S.closed h.some hy⟩
  invFun S := ⟨fun x ↦ x ∈ S, fun {_ _} f hx ↦ S.lower' ⟨f⟩ hx⟩
  left_inv _ := InfinitySieve.ext fun _ ↦ Iff.rfl
  right_inv _ := SetLike.coe_injective rfl
  map_rel_iff' := Iff.rfl

section PresheafComparison

open Opposite MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

private theorem exists_hom_intervalPresheaf_of_le {K : SSet.{u}}
    {f g : K ⟶ (Δ[1] : SSet.{u})}
    (h : ∀ x : K _⦋0⦌, stdSimplex.obj₀Equiv (g.app (op ⦋0⦌) x) = 0 →
      stdSimplex.obj₀Equiv (f.app (op ⦋0⦌) x) = 0) :
    Nonempty (HomotopyCategory.mk ((functionSpaceVertexEquiv _ _ ) f) ⟶
      HomotopyCategory.mk ((functionSpaceVertexEquiv _ _ ) g)) := by
  let I : SSet.{u} := Δ[1]
  let A := InfinitySieve.ofCharMap (fst K I ≫ g)
  let B := InfinitySieve.ofCharMap (fst K I ≫ f)
  let E := InfinitySieve.ofCharMap (snd K I)
  let S : InfinitySieve (K ⊗ I) :=
    ⟨fun x ↦ A.obj x ∨ B.obj x ∧ E.obj x,
      fun {_ _} a hx ↦ hx.elim (fun ha ↦ Or.inl (A.closed a ha))
        (fun hb ↦ Or.inr ⟨B.closed a hb.1, E.closed a hb.2⟩)⟩
  let F := InfinitySieve.charMapEquiv _ S
  have hzero (x : (K ⊗ I) _⦋0⦌) :
      stdSimplex.obj₀Equiv (F.app (op ⦋0⦌) x) = 0 ↔ S.obj (HomotopyCategory.mk x) := by
    have hs := congrArg (fun T : InfinitySieve (K ⊗ I) ↦ T.obj (HomotopyCategory.mk x))
      ((InfinitySieve.charMapEquiv _).symm_apply_apply S)
    exact Iff.of_eq hs
  have h₀ : lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0 : I _⦋0⦌)) ≫ F = f := by
    apply presheaves.maps_to_interval_eq_of_vertex_zero
    intro x
    change stdSimplex.obj₀Equiv (F.app _ _) = 0 ↔ _
    rw [hzero]
    change (stdSimplex.obj₀Equiv (g.app _ x) = 0 ∨
      stdSimplex.obj₀Equiv (f.app _ x) = 0 ∧
        stdSimplex.obj₀Equiv (stdSimplex.obj₀Equiv.symm 0) = 0) ↔ _
    rw [Equiv.apply_symm_apply]
    exact ⟨fun hx ↦ hx.elim (h x) And.left, fun hx ↦ Or.inr ⟨hx, rfl⟩⟩
  have h₁ : lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 1 : I _⦋0⦌)) ≫ F = g := by
    apply presheaves.maps_to_interval_eq_of_vertex_zero
    intro x
    change stdSimplex.obj₀Equiv (F.app _ _) = 0 ↔ _
    rw [hzero]
    change (stdSimplex.obj₀Equiv (g.app _ x) = 0 ∨
      stdSimplex.obj₀Equiv (f.app _ x) = 0 ∧
        stdSimplex.obj₀Equiv (stdSimplex.obj₀Equiv.symm 1) = 0) ↔ _
    rw [Equiv.apply_symm_apply]
    simp only [show (1 : Fin 2) ≠ 0 by decide, and_false, or_false]
  let e := edgeOfMap (curry F)
  have hs : (curry F).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      (functionSpaceVertexEquiv _ _) f := by
    rw [← Equiv.symm_apply_eq, curry_vertex, h₀]
  have ht : (curry F).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      (functionSpaceVertexEquiv _ _) g := by
    rw [← Equiv.symm_apply_eq, curry_vertex, h₁]
  have he := HomotopyCategory.homMk e
  change HomotopyCategory.mk ((curry F).app _ (stdSimplex.obj₀Equiv.symm 0)) ⟶
    HomotopyCategory.mk ((curry F).app _ (stdSimplex.obj₀Equiv.symm 1)) at he
  rw [hs, ht] at he
  exact ⟨he⟩

/-- For the mounted subterminal presheaves, the existence of an original
presheaf arrow is exactly inclusion of the support sieves. -/
theorem presheaves.supportSieve_le_iff {C : SSet.{u}}
    {U V : (presheaves C) _⦋0⦌} (hU : IsTruncatedObject (-1) U)
    (hV : IsTruncatedObject (-1) V) :
    supportSieve U ≤ supportSieve V ↔
      Nonempty (HomotopyCategory.mk U ⟶ HomotopyCategory.mk V) := by
  constructor
  · intro h
    let K := (SSet.uliftFunctor.{u + 1, u}).obj C.op
    let f := liftSubterminalPresheaf hU
    let g := liftSubterminalPresheaf hV
    have he := exists_hom_intervalPresheaf_of_le (f := f ≫ subterminalClassifier)
      (g := g ≫ subterminalClassifier) (fun v hv ↦ by
        let x : C _⦋0⦌ := opObjEquiv v.down
        have hx : v = liftedVertex x := ULift.ext (Equiv.symm_apply_apply _ _).symm
        rw [hx, liftSubterminalPresheaf_zero] at hv ⊢
        exact fun hu ↦ hv (h _ hu))
    let : (Δ[1] : SSet.{u + 1}).Quasicategory := quasicategory_stdSimplex 1
    let F := SSet.mapHomotopyCategory ((ihom K).map subterminalClassifier)
    have hMap : ∀ T : SSet.{u + 1},
        SimplicialMap.IsCategoricalEquivalence ((ihom T).map subterminalClassifier) :=
      ((categoricalEquivalence_functorSpaces_tfae subterminalClassifier).out 1 2).1
        classifier_categoricalEquivalence
    have hF := hMap K
    let : F.IsEquivalence := hF.isEquivalence_mapHomotopyCategory
    have he' : Nonempty (F.obj (HomotopyCategory.mk ((functionSpaceVertexEquiv _ _) f)) ⟶
        F.obj (HomotopyCategory.mk ((functionSpaceVertexEquiv _ _) g))) := by
      change Nonempty (HomotopyCategory.mk (((ihom K).map subterminalClassifier).app _
          ((functionSpaceVertexEquiv _ _) f)) ⟶ HomotopyCategory.mk
            (((ihom K).map subterminalClassifier).app _ ((functionSpaceVertexEquiv _ _) g)))
      rwa [functionSpaceVertexEquiv_post, functionSpaceVertexEquiv_post]
    let e := (SSet.mapHomotopyCategory ((ihom K).map subterminalInclusion)).map
      (F.preimage he'.some)
    change HomotopyCategory.mk (((ihom K).map subterminalInclusion).app _
        ((functionSpaceVertexEquiv _ _) f)) ⟶ HomotopyCategory.mk
          (((ihom K).map subterminalInclusion).app _ ((functionSpaceVertexEquiv _ _) g)) at e
    rw [functionSpaceVertexEquiv_post, functionSpaceVertexEquiv_post,
      show f ≫ subterminalInclusion = vertexEquiv C U from liftSubterminalPresheaf_inclusion hU,
      show g ≫ subterminalInclusion = vertexEquiv C V from liftSubterminalPresheaf_inclusion hV] at e
    rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      ← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at e
    change HomotopyCategory.mk ((vertexEquiv C).symm ((vertexEquiv C) U)) ⟶
      HomotopyCategory.mk ((vertexEquiv C).symm ((vertexEquiv C) V)) at e
    simpa only [Equiv.symm_apply_apply] using Nonempty.intro e
  · rintro ⟨e⟩ c
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective c
    change Nonempty ((kanValue U x).obj _⦋0⦌) → Nonempty ((kanValue V x).obj _⦋0⦌)
    let E := evalAtVertex (liftedVertex x) spaces.{u}
    have he := (SSet.mapHomotopyCategory E).map e
    change HomotopyCategory.mk (E.app _ U) ⟶ HomotopyCategory.mk (E.app _ V) at he
    dsimp only [E] at he
    rw [eval_presheaf, eval_presheaf] at he
    have hm := spaceNonempty_of_hom he
    change Nonempty ((spaces.vertexEquiv (spaces.ofKan (kanValue U x))).obj _⦋0⦌) →
      Nonempty ((spaces.vertexEquiv (spaces.ofKan (kanValue V x))).obj _⦋0⦌) at hm
    simpa only [spaces.vertexEquiv_ofKan] using hm

/-- The full subcategory of (−1)-truncated presheaves. -/
abbrev SubterminalPresheaves (C : SSet.{u}) := truncatedObjects (-1) (presheaves C)

/-- The map of the literal subterminal presheaf category to the sieve nerve,
taking each presheaf to its support. The lift only aligns ambient universes. -/
noncomputable def presheaves.subterminalSupportMap (C : SSet.{u}) :
    (SubterminalPresheaves C).toSSet ⟶ nerve (ULift.{u + 1} (InfinitySieve C)) :=
  (nervePosetHomEquiv _ _).symm ⟨fun x ↦ ULift.up (supportSieve x.val), fun e ↦ by
    let T := (SubterminalPresheaves C).toSSet
    let x := T.δ 1 e
    let y := T.δ 0 e
    let a : Edge x y := Edge.mk' e
    let i := (SubterminalPresheaves C).ι
    exact (supportSieve_le_iff
      ((mem_fullSubcategory_obj_zero _ _).1 x.property)
      ((mem_fullSubcategory_obj_zero _ _).1 y.property)).2
        ⟨HomotopyCategory.homMk (a.map i)⟩⟩

theorem presheaves.subterminalSupportMap_vertex (C : SSet.{u})
    (x : (SubterminalPresheaves C).toSSet _⦋0⦌) :
    posetNerveEval (subterminalSupportMap C) x = ULift.up (supportSieve x.val) := by
  change (nervePosetHomEquiv _ (ULift.{u + 1} (InfinitySieve C)) (subterminalSupportMap C)).val x = _
  unfold subterminalSupportMap
  rw [Equiv.apply_symm_apply]

private theorem nonempty_rightMappingSpace_iff_hom {D : SSet.{u}} [D.Quasicategory]
    (x y : D _⦋0⦌) :
    Nonempty ((rightMappingSpace x y) _⦋0⦌) ↔
      Nonempty (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) := by
  let e := (Equiv.ofBijective _ (ConcreteCategory.bijective_of_isIso
    ((rightMappingSpaceIso x y).hom.app (op ⦋0⦌)))).trans
      (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y)
  constructor
  · rintro ⟨a⟩
    exact ⟨HomotopyCategory.homMk (e a)⟩
  · rintro ⟨a⟩
    obtain ⟨edge, _⟩ := exists_edge_of_homotopyCategory_hom a
    exact ⟨e.symm edge⟩

private theorem homotopyInverse_of_subterminal {A B : SSet.{u}} [A.KanComplex] [B.KanComplex]
    (f : A ⟶ B) (hA : IsHomotopyTruncated (-1) A) (hB : IsHomotopyTruncated (-1) B)
    (h : Nonempty (B _⦋0⦌) → Nonempty (A _⦋0⦌)) : HasSimplicialHomotopyInverse f := by
  by_cases hb : Nonempty (B _⦋0⦌)
  · let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    have hcontract (T : SSet.{u}) [T.KanComplex]
        (ht : IsHomotopyTruncated (-1) T) (hne : Nonempty (T _⦋0⦌)) :
        HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from T) := by
      rcases isHomotopyTruncated_neg_one_iff.1 ht with hi | hc
      · exact ((nonempty_isInitial_iff_isEmpty.1 hi).false hne.some).elim
      · exact hc
    apply hasSimplicialHomotopyInverse_of_comp_right (f := f) (hcontract B hB hb)
    rw [stdSimplex.isTerminalObj₀.hom_ext
      (f ≫ stdSimplex.isTerminalObj₀.from B) (stdSimplex.isTerminalObj₀.from A)]
    exact hcontract A hA (h hb)
  · obtain ⟨ia⟩ := nonempty_isInitial_iff_isEmpty.2
        (show IsEmpty (A _⦋0⦌) from ⟨fun a ↦ hb ⟨f.app (op ⦋0⦌) a⟩⟩)
    obtain ⟨ib⟩ := nonempty_isInitial_iff_isEmpty.2 (not_nonempty_iff.mp hb)
    rw [show f = (ia.uniqueUpToIso ib).hom from ia.hom_ext _ _]
    exact hasSimplicialHomotopyInverse_of_isIso _

/-- The support comparison is a categorical equivalence with the nerve of
the actual sieve order, including the mapping spaces. -/
theorem presheaves.subterminalSupportMap_categoricalEquivalence (C : SSet.{u}) :
    categoricalEquivalences (subterminalSupportMap C) := by
  let T := (SubterminalPresheaves C).toSSet
  let P := ULift.{u + 1} (InfinitySieve C)
  let f := subterminalSupportMap C
  let i := (SubterminalPresheaves C).ι
  have htr (x : T _⦋0⦌) : IsTruncatedObject (-1) x.val :=
    (mem_fullSubcategory_obj_zero _ _).1 x.property
  have hff : SimplicialMap.IsFullyFaithful f := by
    apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).2
    intro x y
    let x' := f.app (op ⦋0⦌) x
    let y' := f.app (op ⦋0⦌) y
    let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex _ _
    let : (rightMappingSpace x' y').KanComplex := rightMappingSpace_kanComplex _ _
    apply homotopyInverse_of_subterminal
    · exact isTruncatedObject_in_truncatedObjects (-1) y x
    · exact rightMappingSpace_truncated_of_nCategory (isNCategory_zero_nerve P)
        (by decide : (-1 : ℤ) ≤ 0) x' y'
    · intro h
      obtain ⟨e⟩ := h
      have hle := leOfHom (nerveRightMappingSpaceEquiv x' y' 0 e)
      change posetNerveEval f x ≤ posetNerveEval f y at hle
      rw [subterminalSupportMap_vertex, subterminalSupportMap_vertex] at hle
      obtain ⟨a⟩ := (supportSieve_le_iff (htr x) (htr y)).1 hle
      obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι
        (truncatedObjectProperty (-1) (presheaves C))).ordinary
      exact (nonempty_rightMappingSpace_iff_hom x y).2 ⟨ff.preimage a⟩
  apply (LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).2
  refine ⟨⟨fun y ↦ ?_⟩,
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1 hff⟩
  let v := HomotopyCategory.objEquiv y
  let S := (nerveEquiv v : P).down
  let x : T _⦋0⦌ := ⟨ofSieve S, (mem_fullSubcategory_obj_zero _ _).2 (ofSieve_isTruncatedObject S)⟩
  refine ⟨HomotopyCategory.mk x, ⟨eqToIso (HomotopyCategory.objEquiv.injective ?_)⟩⟩
  apply nerveEquiv.injective
  change posetNerveEval f x = nerveEquiv v
  rw [subterminalSupportMap_vertex]
  change ULift.up (supportSieve (ofSieve S)) = nerveEquiv v
  rw [supportSieve_ofSieve]

end PresheafComparison

/-- The actual reflector and inclusion in the poset model of a localization
of proposition-valued presheaves. The last equation is preservation of
binary meets by the reflector, computed in the ambient sieve order. -/
structure SieveReflection (C : SSet.{u}) (P : Type u) [PartialOrder P] where
  reflect : LowerSet (SieveSupport C) → P
  inclusion : P → LowerSet (SieveSupport C)
  adj : GaloisConnection reflect inclusion
  counit (p : P) : reflect (inclusion p) = p
  map_inf (a b : LowerSet (SieveSupport C)) :
    inclusion (reflect (a ⊓ b)) = inclusion (reflect a) ⊓ inclusion (reflect b)

namespace SieveReflection

variable {C : SSet.{u}} {P : Type u} [PartialOrder P]

/-- The adjunction on the original reflector and inclusion. -/
def adjunction (R : SieveReflection C P) :
    R.adj.monotone_l.functor ⊣ R.adj.monotone_u.functor :=
  R.adj.adjunction

/-- The underlying closure sends a sieve to its reflection viewed in the ambient site. -/
def nucleus (R : SieveReflection C P) : Nucleus (LowerSet (SieveSupport C)) where
  toFun := R.inclusion ∘ R.reflect
  map_inf' := R.map_inf
  idempotent' a := by
    change R.inclusion (R.reflect (R.inclusion (R.reflect a))) ≤ R.inclusion (R.reflect a)
    rw [R.counit]
  le_apply' := R.adj.le_u_l

/-- The target of the original reflector is the order of fixed points of its closure. -/
def rangeOrderIso (R : SieveReflection C P) : P ≃o Set.range R.nucleus where
  toFun p := ⟨R.inclusion p, R.inclusion p, congrArg R.inclusion (R.counit p)⟩
  invFun a := R.reflect a.1
  left_inv := R.counit
  right_inv a := Subtype.ext (Nucleus.mem_range.1 a.2)
  map_rel_iff' := by
    intro p q
    change R.inclusion p ≤ R.inclusion q ↔ p ≤ q
    rw [← R.adj, R.counit]

theorem isLocale (R : SieveReflection C P) : IsLocale P :=
  IsLocale.of_orderIso R.rangeOrderIso.symm (Order.Frame.isLocale (Set.range R.nucleus))

/-- The nerve of the given reflector preserves every finite limit cone,
including the empty cone. -/
theorem preservesFiniteLimitDiagram (R : SieveReflection C P)
    {K : SSet.{u}} [K.Finite]
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ nerve (LowerSet (SieveSupport C)))
    (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ nerveMap R.adj.monotone_l.functor) := by
  classical
  let : Fintype (K _⦋0⦌) := Fintype.ofFinite _
  let v := posetNerveEval (simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q)
  have hv : IsGLB (Set.range v) (Finset.univ.inf v) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact Finset.inf_le (Finset.mem_univ x)
    · intro a ha
      exact Finset.le_inf fun x _ ↦ ha ⟨x, rfl⟩
  have hApex : leftConeApex q = Finset.univ.inf v :=
    ((isLimitDiagram_nerve_iff q).1 hq).unique hv
  let J : InfTopHom (LowerSet (SieveSupport C)) (LowerSet (SieveSupport C)) :=
    ⟨R.nucleus.toInfHom, top_unique R.nucleus.le_apply⟩
  have hMeet : R.inclusion (R.reflect (Finset.univ.inf v)) =
      Finset.univ.inf (fun x ↦ R.inclusion (R.reflect (v x))) :=
    map_finset_inf J _ _
  apply (isLimitDiagram_nerve_iff _).2
  change IsGLB (Set.range (fun x ↦ R.reflect (v x))) (R.reflect (leftConeApex q))
  rw [hApex]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact R.adj.monotone_l (Finset.inf_le (Finset.mem_univ x))
  · intro w hw
    have hle : R.inclusion w ≤ R.inclusion (R.reflect (Finset.univ.inf v)) := by
      rw [hMeet]
      exact Finset.le_inf fun x _ ↦ R.adj.monotone_u (hw ⟨x, rfl⟩)
    simpa only [R.counit] using R.adj.monotone_l hle

end SieveReflection

/-- The sieve presentation of HTT Definition 6.4.1.1 at rank zero.
The reflective target is a poset because the proposition-valued presheaf
category is a poset up to categorical equivalence. -/
def IsZeroTopos (X : SSet.{u}) : Prop :=
  ∃ (C : SSet.{u}) (_ : C.Quasicategory) (P : Type u) (_ : PartialOrder P),
    Nonempty (SieveReflection C P) ∧
      ∃ f : X ⟶ nerve P, categoricalEquivalences f

noncomputable def nerveSupportEquiv (P : Type u) [PartialOrder P] :
    (nerve P).HomotopyCategory ≌ P :=
  Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of P)))

/-- The site preorder of a poset nerve is identified by the nerve adjunction. -/
noncomputable def nerveSieveSupportOrderIso (P : Type u) [PartialOrder P] :
    SieveSupport (nerve P) ≃o P where
  toFun x := (nerveSupportEquiv P).functor.obj x
  invFun p := (nerveSupportEquiv P).inverse.obj p
  left_inv x := by
    change (nerveSupportEquiv P).inverse.obj ((nerveSupportEquiv P).functor.obj x) = x
    change (((nerveAdjunction.counit.app (Cat.of P)) ≫
      inv (nerveAdjunction.counit.app (Cat.of P))).toFunctor.obj x) = x
    rw [IsIso.hom_inv_id]
    rfl
  right_inv p := by
    let e := nerveSupportEquiv P
    exact le_antisymm (leOfHom (e.counit.app p)) (leOfHom (e.counitInv.app p))
  map_rel_iff' := by
    intro x y
    change _ ↔ Nonempty ((show (nerve P).HomotopyCategory from x) ⟶ y)
    constructor
    · intro h
      exact ⟨(nerveSupportEquiv P).functor.preimage (homOfLE h)⟩
    · rintro ⟨f⟩
      exact leOfHom ((nerveSupportEquiv P).functor.map f)

noncomputable section

/-- The inclusion of a locale into the sieves of its own nerve takes a
point of the order to its principal sieve. -/
def principalLocaleSieve (P : Type u) [PartialOrder P] (p : P) :
    LowerSet (SieveSupport (nerve P)) :=
  ⟨{x | nerveSieveSupportOrderIso P x ≤ p},
    fun _ _ h hx ↦ ((nerveSieveSupportOrderIso P).monotone h).trans hx⟩

/-- The reflector takes the join of all objects in the input sieve. -/
def localeSieveJoin (P : Type u) [CompleteLattice P]
    (a : LowerSet (SieveSupport (nerve P))) : P :=
  sSup (nerveSieveSupportOrderIso P '' (a : Set (SieveSupport (nerve P))))

/-- Joining a sieve lands below a locale element exactly when the sieve lies in its principal sieve. -/
theorem localeSieveJoin_le_iff {P : Type u} [CompleteLattice P]
    (a : LowerSet (SieveSupport (nerve P))) (p : P) :
    localeSieveJoin P a ≤ p ↔ a ≤ principalLocaleSieve P p := by
  simp only [localeSieveJoin, sSup_le_iff, Set.forall_mem_image]
  rfl

private theorem image_lowerSet_inter {P : Type u} [PartialOrder P]
    (a b : LowerSet (SieveSupport (nerve P))) :
    nerveSieveSupportOrderIso P '' (↑(a ⊓ b) : Set (SieveSupport (nerve P))) =
      (nerveSieveSupportOrderIso P '' (a : Set (SieveSupport (nerve P)))) ∩
        (nerveSieveSupportOrderIso P '' (b : Set (SieveSupport (nerve P)))) := by
  exact Set.image_inter (nerveSieveSupportOrderIso P).injective

private theorem localeSieveJoin_inf {P : Type u} [Order.Frame P]
    (a b : LowerSet (SieveSupport (nerve P))) :
    localeSieveJoin P (a ⊓ b) = localeSieveJoin P a ⊓ localeSieveJoin P b := by
  let e := nerveSieveSupportOrderIso P
  let A := e '' (a : Set (SieveSupport (nerve P)))
  let B := e '' (b : Set (SieveSupport (nerve P)))
  change sSup (e '' (↑(a ⊓ b) : Set (SieveSupport (nerve P)))) = sSup A ⊓ sSup B
  rw [image_lowerSet_inter]
  apply le_antisymm
  · exact le_inf (sSup_le_sSup Set.inter_subset_left) (sSup_le_sSup Set.inter_subset_right)
  · rw [sSup_inf_eq]
    apply iSup₂_le
    intro x hx
    rw [inf_sSup_eq]
    apply iSup₂_le
    intro y hy
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨t, ht, rfl⟩ := hy
    refine le_sSup (Set.mem_inter ?_ ?_)
    · exact ⟨e.symm (e s ⊓ e t), a.lower' (by
        rw [← e.map_rel_iff, e.apply_symm_apply]
        exact inf_le_left) hs, e.apply_symm_apply _⟩
    · exact ⟨e.symm (e s ⊓ e t), b.lower' (by
        rw [← e.map_rel_iff, e.apply_symm_apply]
        exact inf_le_right) ht, e.apply_symm_apply _⟩

/-- Every locale is a left exact reflective target of the sieve category of
its own nerve, with the join and principal-sieve maps. -/
def localeSieveReflection (P : Type u) [Order.Frame P] :
    SieveReflection (nerve P) P where
  reflect := localeSieveJoin P
  inclusion := principalLocaleSieve P
  adj := localeSieveJoin_le_iff
  counit p := by
    apply le_antisymm
    · exact (localeSieveJoin_le_iff _ _).2 le_rfl
    · let e := nerveSieveSupportOrderIso P
      exact le_sSup ⟨e.symm p, (e.apply_symm_apply p).le, e.apply_symm_apply p⟩
  map_inf a b := by
    rw [localeSieveJoin_inf]
    exact SetLike.coe_injective (Set.ext fun _ ↦ le_inf_iff)

/-- HTT Corollary 6.4.2.6. A zero-topos is exactly the nerve of a locale
up to categorical equivalence. -/
theorem isZeroTopos_iff_exists_locale {X : SSet.{u}} :
    IsZeroTopos X ↔ ∃ (P : Type u) (_ : PartialOrder P), IsLocale P ∧
      ∃ f : X ⟶ nerve P, categoricalEquivalences f := by
  constructor
  · rintro ⟨_, _, P, hP, ⟨R⟩, h⟩
    exact ⟨P, hP, R.isLocale, h⟩
  · rintro ⟨P, hP, hL, h⟩
    obtain ⟨F, hF⟩ := hL.exists_frame
    subst hP
    let : Order.Frame P := F
    exact ⟨nerve P, inferInstance, P, F.toPartialOrder, ⟨localeSieveReflection P⟩, h⟩

end

end HigherToposTheory

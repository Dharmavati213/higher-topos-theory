module

public import HigherToposTheory.Chapter1.LabeledSimplicialResolution
public import HigherToposTheory.Chapter1.RealizedPrism
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import Mathlib.Topology.Homotopy.Contractible

/-!
# The labeled resolution over standard simplices

The resolution of a standard simplex is the nerve of the partially ordered
set of labels paired with target vertices. Shifting the labels contracts
the actual realization. This is an input to the relative comparison behind
[HTT Remark 1.2.10.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61).
-/

public section

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial unitInterval

universe u

namespace HigherToposTheory.LabeledSimplicialResolution

noncomputable section

/-- A labeled vertex of the standard simplex of dimension n. -/
@[ext]
structure LabeledVertex (n : ℕ) where
  label : ℕ
  destination : Fin (n + 1)

namespace LabeledVertex

instance (n : ℕ) : PartialOrder (LabeledVertex n) where
  le a b := a = b ∨ a.label < b.label ∧ a.destination ≤ b.destination
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hab hbc := by
    obtain rfl | ⟨hab₁, hab₂⟩ := hab
    · exact hbc
    obtain rfl | ⟨hbc₁, hbc₂⟩ := hbc
    · exact Or.inr ⟨hab₁, hab₂⟩
    exact Or.inr ⟨hab₁.trans hbc₁, hab₂.trans hbc₂⟩
  le_antisymm _ _ hab hba := by
    obtain he | ⟨hab₁, _⟩ := hab
    · exact he
    obtain he | ⟨hba₁, _⟩ := hba
    · exact he.symm
    exact (Nat.lt_asymm hab₁ hba₁).elim

theorem le_iff {n : ℕ} {a b : LabeledVertex n} :
    a ≤ b ↔ a = b ∨ a.label < b.label ∧ a.destination ≤ b.destination :=
  Iff.rfl

theorem label_mono {n : ℕ} : Monotone (label : LabeledVertex n → ℕ) := by
  intro a b h
  obtain rfl | ⟨h, _⟩ := le_iff.mp h
  · exact le_rfl
  · exact h.le

theorem destination_mono {n : ℕ} : Monotone (destination : LabeledVertex n → Fin (n + 1)) := by
  intro a b h
  obtain rfl | ⟨_, h⟩ := le_iff.mp h
  · exact le_rfl
  · exact h

theorem eq_of_le_of_label_eq {n : ℕ} {a b : LabeledVertex n} (h : a ≤ b)
    (e : a.label = b.label) : a = b := by
  obtain h | ⟨h, _⟩ := le_iff.mp h
  · exact h
  · exact (h.ne e).elim

end LabeledVertex

private def labeledChain {n : ℕ} {m : SimplexCategoryᵒᵖ}
    (z : (functor.obj (Δ[n] : SSet.{u})).obj m) :
    Fin (m.unop.len + 1) →o ULift.{u} (LabeledVertex n) where
  toFun i := ULift.up ⟨z.1 i, (stdSimplex.objEquiv z.2).toOrderHom (z.1.projection.toOrderHom i)⟩
  monotone' := by
    intro i j hij
    apply LabeledVertex.le_iff.mpr
    obtain he | hlt := eq_or_lt_of_le (z.1.monotone hij)
    · left
      apply LabeledVertex.ext he
      have hq : z.1.projection.toOrderHom i = z.1.projection.toOrderHom j := by
        apply z.1.ordered.injective
        apply Subtype.ext
        rw [Labeling.ordered_projection, Labeling.ordered_projection]
        exact he
      exact congrArg (stdSimplex.objEquiv z.2).toOrderHom hq
    · exact Or.inr ⟨hlt, (stdSimplex.objEquiv z.2).toOrderHom.monotone
        (z.1.projection.toOrderHom.monotone hij)⟩

/-- The map of simplicial sets sends a labeled simplex in a representable
to its chain of labeled vertices. -/
def representableNerveMap (n : ℕ) :
    functor.obj (Δ[n] : SSet.{u}) ⟶ nerve (ULift.{u} (LabeledVertex n)) where
  app m := ↾fun z => (labeledChain z).toFunctor
  naturality m p f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨l, x⟩
    apply CategoryTheory.Functor.ext
    case h_obj =>
      intro i
      apply ULift.ext
      refine LabeledVertex.ext rfl ?_
      change (stdSimplex.objEquiv x).toOrderHom
        ((l.imageFace f.unop).toOrderHom ((l.restrict f.unop).projection.toOrderHom i)) =
        (stdSimplex.objEquiv x).toOrderHom (l.projection.toOrderHom (f.unop.toOrderHom i))
      exact congrArg (stdSimplex.objEquiv x).toOrderHom
        (SimplexCategory.congr_toOrderHom_apply (Labeling.projection_naturality l f.unop).symm i)
    case h_map =>
      intro _ _ _
      apply Subsingleton.elim

/-- Each position of the chain has the label at that position and the
target vertex at its quotient index. -/
theorem representableNerveMap_app_obj {n : ℕ} {m : SimplexCategoryᵒᵖ}
    (z : (functor.obj (Δ[n] : SSet.{u})).obj m) (i : Fin (m.unop.len + 1)) :
    (((representableNerveMap n).app m z).obj i).down =
      ⟨z.1 i, (stdSimplex.objEquiv z.2).toOrderHom (z.1.projection.toOrderHom i)⟩ := by
  rfl

private theorem representableNerveMap_app_injective (n : ℕ) (m : SimplexCategoryᵒᵖ) :
    Function.Injective ((representableNerveMap.{u} n).app m) := by
  rintro ⟨l, x⟩ ⟨l', x'⟩ h
  have hl : l = l' := by
    apply OrderHom.ext
    funext i
    exact congrArg (fun c : (nerve (ULift.{u} (LabeledVertex n))).obj m =>
      (c.obj i).down.label) h
  subst l'
  refine congrArg (Sigma.mk l) ?_
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  obtain ⟨i, rfl⟩ := (SimplexCategory.epi_iff_surjective.mp (inferInstance : Epi l.projection)) j
  exact congrArg (fun c : (nerve (ULift.{u} (LabeledVertex n))).obj m =>
    (c.obj i).down.destination) h

private theorem representableNerveMap_app_surjective (n : ℕ) (m : SimplexCategoryᵒᵖ) :
    Function.Surjective ((representableNerveMap.{u} n).app m) := by
  intro c
  let l : Labeling m.unop :=
    ⟨fun i => (c.obj i).down.label, fun _ _ h => LabeledVertex.label_mono (c.toOrderHom.monotone h)⟩
  have sameDestination (i j : Fin (m.unop.len + 1)) (h : l i = l j) :
      (c.obj i).down.destination = (c.obj j).down.destination := by
    obtain hij | hji := le_total i j
    · exact congrArg LabeledVertex.destination
        (LabeledVertex.eq_of_le_of_label_eq (c.toOrderHom.monotone hij) h)
    · exact (congrArg LabeledVertex.destination
        (LabeledVertex.eq_of_le_of_label_eq (c.toOrderHom.monotone hji) h.symm)).symm
  have hsurj := SimplexCategory.epi_iff_surjective.mp (inferInstance : Epi l.projection)
  let select (i : Fin (l.shape.len + 1)) := Classical.choose (hsurj i)
  have hselect (i : Fin (l.shape.len + 1)) : l.projection.toOrderHom (select i) = i :=
    Classical.choose_spec (hsurj i)
  let vertices : Fin (l.shape.len + 1) →o Fin (n + 1) :=
    ⟨fun j => (c.obj (select j)).down.destination, by
      intro i j h
      obtain rfl | hlt := eq_or_lt_of_le h
      · exact le_rfl
      have hs : select i ≤ select j := by
        apply le_of_not_gt
        intro hji
        have hle := l.projection.toOrderHom.monotone hji.le
        rw [hselect, hselect] at hle
        exact hlt.not_ge hle
      exact LabeledVertex.destination_mono (c.toOrderHom.monotone hs)⟩
  let x : (Δ[n] : SSet.{u}).obj (op l.shape) :=
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk vertices)
  refine ⟨⟨l, x⟩, ?_⟩
  apply CategoryTheory.Functor.ext
  case h_obj =>
    intro i
    apply ULift.ext
    change LabeledVertex.mk (l i) ((stdSimplex.objEquiv x).toOrderHom (l.projection.toOrderHom i)) =
      (c.obj i).down
    refine LabeledVertex.ext rfl ?_
    change (c.obj (select (l.projection.toOrderHom i))).down.destination = (c.obj i).down.destination
    apply sameDestination
    rw [← Labeling.ordered_projection l (select (l.projection.toOrderHom i)), hselect]
    exact Labeling.ordered_projection _ _
  case h_map =>
    intro _ _ _
    apply Subsingleton.elim

/-- The actual labeled resolution of every standard simplex is the nerve of
its labeled vertices with the strictly increasing label order. -/
def representableNerveIso (n : ℕ) :
    functor.obj (Δ[n] : SSet.{u}) ≅ nerve (ULift.{u} (LabeledVertex n)) := by
  have : IsIso (representableNerveMap.{u} n) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro m
    exact (isIso_iff_bijective _).mpr
      ⟨representableNerveMap_app_injective n m, representableNerveMap_app_surjective n m⟩
  exact asIso (representableNerveMap n)

private def nervePrism {P : Type u} [PartialOrder P] (H : Fin 2 × P →o P) :
    ((Δ[1] : SSet.{u}) ⊗ nerve P) ⟶ nerve P where
  app m := ↾fun z =>
    (H.comp ((stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) (nerve P)).app m z)).toOrderHom.prod
      ((snd (Δ[1] : SSet.{u}) (nerve P)).app m z).toOrderHom)).toFunctor
  naturality m p f := by
    apply ConcreteCategory.hom_ext
    intro z
    apply CategoryTheory.Functor.ext
    case h_obj =>
      intro i
      let front := fst (Δ[1] : SSet.{u}) (nerve P)
      let back := snd (Δ[1] : SSet.{u}) (nerve P)
      change H ((stdSimplex.objEquiv (front.app p (((Δ[1] : SSet.{u}) ⊗ nerve P).map f z))).toOrderHom i,
        (back.app p (((Δ[1] : SSet.{u}) ⊗ nerve P).map f z)).obj i) =
        H ((stdSimplex.objEquiv (front.app m z)).toOrderHom (f.unop.toOrderHom i),
          (back.app m z).obj (f.unop.toOrderHom i))
      exact congrArg H (Prod.ext
        ((congrArg (fun a : (Δ[1] : SSet.{u}).obj p => (stdSimplex.objEquiv a).toOrderHom i)
          (NatTrans.naturality_apply front f z)).symm)
        ((congrArg (fun a : (nerve P).obj p => a.obj i)
          (NatTrans.naturality_apply back f z)).symm))
    case h_map =>
      intro _ _ _
      apply Subsingleton.elim

private def orderHomPrism {P : Type u} [PartialOrder P] (f g : P →o P) (h : ∀ p, f p ≤ g p) :
    Fin 2 × P →o P where
  toFun x := if x.1 = 0 then f x.2 else g x.2
  monotone' := by
    rintro ⟨i, p⟩ ⟨j, q⟩ ⟨hij, hpq⟩
    fin_cases i <;> fin_cases j
    · exact f.monotone hpq
    · exact (f.monotone hpq).trans (h q)
    · exact ((by decide : ¬ (1 : Fin 2) ≤ 0) hij).elim
    · exact g.monotone hpq

private theorem endpointInclusion_app_vertex {m : SimplexCategoryᵒᵖ} (right : Bool)
    (z : (Δ[0] : SSet.{u}).obj m) (i : Fin (m.unop.len + 1)) :
    (stdSimplex.objEquiv ((RealizedPrism.endpointInclusion right).app m z)).toOrderHom i =
      if right then 1 else 0 := by
  have hz : (stdSimplex.objEquiv z).toOrderHom i = (0 : Fin 1) :=
    Subsingleton.elim (α := Fin 1) _ _
  cases right
  · change (SimplexCategory.δ (n := 0) 1).toOrderHom ((stdSimplex.objEquiv z).toOrderHom i) = 0
    rw [hz]
    rfl
  · change (SimplexCategory.δ (n := 0) 0).toOrderHom ((stdSimplex.objEquiv z).toOrderHom i) = 1
    rw [hz]
    rfl

private theorem nervePrism_endpoint {P : Type u} [PartialOrder P] (f g : P →o P)
    (h : ∀ p, f p ≤ g p) (right : Bool) :
    (RealizedPrism.endpointInclusion right ▷ nerve P) ≫ nervePrism (orderHomPrism f g h) =
      snd (Δ[0] : SSet.{u}) (nerve P) ≫ nerveMap (if right then g else f).toFunctor := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro z
  apply CategoryTheory.Functor.ext
  case h_obj =>
    intro i
    let e := RealizedPrism.endpointInclusion.{u} right
    let Z := nerve P
    let z' := (e ▷ Z).app m z
    let left := fst (Δ[1] : SSet.{u}) Z
    let back := snd (Δ[1] : SSet.{u}) Z
    let p := (snd (Δ[0] : SSet.{u}) Z).app m z
    change orderHomPrism f g h ((stdSimplex.objEquiv (left.app m z')).toOrderHom i,
      (back.app m z').obj i) = (if right then g else f) (p.obj i)
    have hl : left.app m z' = e.app m ((fst (Δ[0] : SSet.{u}) Z).app m z) := by
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (whiskerRight_fst e Z) m) z
    have hr : back.app m z' = p := by
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (whiskerRight_snd e Z) m) z
    rw [hl, hr]
    change orderHomPrism f g h ((stdSimplex.objEquiv
      ((RealizedPrism.endpointInclusion right).app m ((fst (Δ[0] : SSet.{u}) Z).app m z))).toOrderHom i,
      p.obj i) = (if right then g else f) (p.obj i)
    rw [endpointInclusion_app_vertex]
    cases right <;> rfl
  case h_map =>
    intro _ _ _
    apply Subsingleton.elim

private def realizedOrderPrism {P : Type u} [PartialOrder P] (f g : P →o P) (h : ∀ p, f p ≤ g p) :
    C(I × |nerve P|, |nerve P|) :=
  (toTop.map (nervePrism (orderHomPrism f g h))).hom.comp (RealizedPrism.homeo (nerve P)).symm

private theorem realizedOrderPrism_endpoint {P : Type u} [PartialOrder P] (f g : P →o P)
    (h : ∀ p, f p ≤ g p) (right : Bool) (x : |nerve P|) :
    realizedOrderPrism f g h (RealizedPrism.endpoint right, x) =
      toTop.map (nerveMap (if right then g else f).toFunctor) x := by
  let Z := nerve P
  obtain ⟨z, hz⟩ := (bijective_prodComparison_toTop (Δ[0] : SSet.{u}) Z).surjective (default, x)
  have hx : toTop.map (snd (Δ[0] : SSet.{u}) Z) z = x := congrArg Prod.snd hz
  have he : (RealizedPrism.homeo Z).symm (RealizedPrism.endpoint right, x) =
      toTop.map (RealizedPrism.endpointInclusion right ▷ Z) z := by
    apply (RealizedPrism.homeo Z).injective
    rw [Homeomorph.apply_symm_apply, RealizedPrism.homeo_endpointInclusion_whiskerRight, hx]
  change toTop.map (nervePrism (orderHomPrism f g h))
    ((RealizedPrism.homeo Z).symm (RealizedPrism.endpoint right, x)) = _
  rw [he]
  have hs := ConcreteCategory.congr_hom (congrArg toTop.map (nervePrism_endpoint f g h right)) z
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hs
  exact hs.trans (congrArg (toTop.map (nerveMap (if right then g else f).toFunctor)) hx)

private def realizedOrderHomotopy {P : Type u} [PartialOrder P] (f g : P →o P) (h : ∀ p, f p ≤ g p) :
    ContinuousMap.Homotopy (toTop.map (nerveMap f.toFunctor)).hom (toTop.map (nerveMap g.toFunctor)).hom where
  toContinuousMap := realizedOrderPrism f g h
  map_zero_left x := realizedOrderPrism_endpoint f g h false x
  map_one_left x := realizedOrderPrism_endpoint f g h true x

private def labelShift (n : ℕ) : ULift.{u} (LabeledVertex n) →o ULift.{u} (LabeledVertex n) where
  toFun x := ULift.up ⟨x.down.label + 1, x.down.destination⟩
  monotone' := by
    intro a b h
    obtain he | ⟨hl, hv⟩ := LabeledVertex.le_iff.mp h
    · exact LabeledVertex.le_iff.mpr (Or.inl (congrArg (fun v : LabeledVertex n => LabeledVertex.mk (v.label + 1) v.destination) he))
    · exact LabeledVertex.le_iff.mpr (Or.inr ⟨Nat.succ_lt_succ hl, hv⟩)

private def firstLabeledVertex (n : ℕ) : ULift.{u} (LabeledVertex n) := ULift.up ⟨0, 0⟩

private theorem le_labelShift {n : ℕ} (x : ULift.{u} (LabeledVertex n)) : x ≤ labelShift n x :=
  LabeledVertex.le_iff.mpr (Or.inr ⟨Nat.lt_succ_self _, le_rfl⟩)

private theorem firstLabeledVertex_le_labelShift {n : ℕ} (x : ULift.{u} (LabeledVertex n)) :
    firstLabeledVertex n ≤ labelShift n x :=
  LabeledVertex.le_iff.mpr (Or.inr ⟨Nat.zero_lt_succ _, Fin.zero_le _⟩)

private theorem nerveMap_orderHom_id (P : Type u) [PartialOrder P] :
    nerveMap (OrderHom.id : P →o P).toFunctor = 𝟙 (nerve P) := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro z
  apply CategoryTheory.Functor.ext
  case h_obj =>
    intro i
    rfl
  case h_map =>
    intro _ _ _
    apply Subsingleton.elim

private theorem nerveMap_orderHom_const {P : Type u} [PartialOrder P] (x : P) :
    nerveMap (OrderHom.const P x).toFunctor = SSet.const (nerveEquiv.symm x) := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro z
  apply CategoryTheory.Functor.ext
  case h_obj =>
    intro i
    rfl
  case h_map =>
    intro _ _ _
    apply Subsingleton.elim

private theorem realizedConstant {A B : SSet.{u}} (b : B _⦋0⦌) :
    (toTop.map (SSet.const (X := A) b)).hom = ContinuousMap.const |A| (realizedVertex b) := by
  let v : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  let f : (Δ[0] : SSet.{u}) ⟶ B := yonedaEquiv.symm b
  have hf : f.app (op ⦋0⦌) v = b := by
    dsimp only [f, v]
    rw [← stdSimplex.map_objEquiv_op_apply, Equiv.apply_symm_apply, op_id, CategoryTheory.Functor.map_id]
    rfl
  have h : SSet.const (X := A) v ≫ f = SSet.const b := by rw [SSet.const_comp, hf]
  rw [← h, CategoryTheory.Functor.map_comp]
  apply ContinuousMap.ext
  intro a
  change toTop.map f (toTop.map (SSet.const (X := A) v) a) = realizedVertex b
  rw [Subsingleton.elim (toTop.map (SSet.const (X := A) v) a) (realizedVertex v),
    realizedVertex_naturality, hf]

private def labeledNerveContraction (n : ℕ) :
    ContinuousMap.Homotopy (ContinuousMap.id |nerve (ULift.{u} (LabeledVertex n))|)
      (ContinuousMap.const |nerve (ULift.{u} (LabeledVertex n))|
        (realizedVertex (nerveEquiv.symm (firstLabeledVertex n)))) :=
  ((realizedOrderHomotopy OrderHom.id (labelShift n) le_labelShift).cast
    (by rw [nerveMap_orderHom_id, CategoryTheory.Functor.map_id]; rfl) rfl).trans
    (((realizedOrderHomotopy (OrderHom.const _ (firstLabeledVertex n)) (labelShift n)
      firstLabeledVertex_le_labelShift).cast
      (by rw [nerveMap_orderHom_const]; exact realizedConstant _) rfl).symm)

@[simp]
theorem representableNerveIso_hom (n : ℕ) :
    (representableNerveIso.{u} n).hom = representableNerveMap n := by
  rfl

/-- Under the nerve comparison the zero-labeled lift of vertex zero is
the chain on the first labeled vertex. -/
theorem representableNerveMap_vertex_zero (n : ℕ) :
    (representableNerveMap.{u} n).app (op ⦋0⦌)
        (vertex (stdSimplex.obj₀Equiv.symm 0)) =
      nerveEquiv.symm (ULift.up (⟨0, 0⟩ : LabeledVertex n)) := by
  apply CategoryTheory.Functor.ext
  case h_obj =>
    intro i
    apply ULift.ext
    change (((representableNerveMap.{u} n).app (op ⦋0⦌)
      (vertex (stdSimplex.obj₀Equiv.symm 0))).obj i).down = ⟨0, 0⟩
    rw [representableNerveMap_app_obj]
    refine LabeledVertex.ext rfl ?_
    change (stdSimplex.objEquiv ((counit.app (Δ[n] : SSet.{u})).app (op ⦋0⦌)
      (vertex (stdSimplex.obj₀Equiv.symm 0)))).toOrderHom i = 0
    rw [counit_vertex]
    rfl
  case h_map =>
    intro _ _ _
    apply Subsingleton.elim

/-- The identity of the actual realization of the labeled resolution of a
standard simplex contracts to the realized zero-labeled lift of vertex zero. -/
def representableContraction (n : ℕ) :
    ContinuousMap.Homotopy (ContinuousMap.id |functor.obj (Δ[n] : SSet.{u})|)
      (ContinuousMap.const |functor.obj (Δ[n] : SSet.{u})|
        (realizedVertex (vertex (stdSimplex.obj₀Equiv.symm 0)))) := by
  let A := functor.obj (Δ[n] : SSet.{u})
  let Z := nerve (ULift.{u} (LabeledVertex n))
  let e : |A| ≃ₜ |Z| := TopCat.homeoOfIso (toTop.mapIso (representableNerveIso n))
  let D := labeledNerveContraction.{u} n
  have hpoint : e (realizedVertex (vertex (stdSimplex.obj₀Equiv.symm 0))) =
      realizedVertex (nerveEquiv.symm (firstLabeledVertex n)) := by
    change toTop.map (representableNerveIso n).hom
      (realizedVertex (vertex (stdSimplex.obj₀Equiv.symm 0))) = _
    rw [representableNerveIso_hom, realizedVertex_naturality, representableNerveMap_vertex_zero]
    rfl
  refine
    { toContinuousMap := (show C(|Z|, |A|) from e.symm).comp
        (D.toContinuousMap.comp ((Homeomorph.refl I).prodCongr e))
      map_zero_left := ?_
      map_one_left := ?_ }
  · intro a
    change e.symm (D (0, e a)) = a
    exact (congrArg e.symm (D.map_zero_left (e a))).trans (e.symm_apply_apply a)
  · intro a
    change e.symm (D (1, e a)) = _
    exact (congrArg e.symm (D.map_one_left (e a))).trans
      ((congrArg e.symm hpoint.symm).trans (e.symm_apply_apply _))

/-- The realization of the labeled resolution of a standard simplex is contractible. -/
theorem representableContractible (n : ℕ) : ContractibleSpace |functor.obj (Δ[n] : SSet.{u})| :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨_, ⟨representableContraction n⟩⟩

end

end HigherToposTheory.LabeledSimplicialResolution

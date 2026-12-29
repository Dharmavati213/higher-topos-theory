module

public import HigherToposTheory.Chapter5.FullFactorizationSystem
import all HigherToposTheory.Chapter4.PointedMappingFiberComparison
import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
public import LeanFormalizations.Quasicategories.FilteredUniverse
import HigherToposTheory.Chapter1.FullSubcategory

/-!
# Factorization systems under simplicial universe lift

The original edge classes are transported along the bijection on standard
edge probes. The triangle and arrow comparisons retain the restrictions to
the two short faces and the long face.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open Opposite SimplexCategory SSet LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

private abbrev Lift := SSet.uliftFunctor.{v, u}

set_option quotPrecheck false
local notation:arg "FunSpace" A:arg C:arg => (ihom A).obj C

/-- Change the universe of a standard-simplex probe using the fully faithful
simplicial lift and the standard-simplex isomorphism. -/
def uliftStdMapEquiv (d : SimplexCategory) (C : SSet.{u}) :
    (SSet.stdSimplex.{u}.obj d ⟶ C) ≃
      (SSet.stdSimplex.{max u v}.obj d ⟶ (SSet.uliftFunctor.{v, u}).obj C) :=
  (fullyFaithfulSSetULift.{u, v}.homEquiv).trans
    (Iso.homCongr (uliftStdIso.{u, v} d) (Iso.refl _))

@[simp]
theorem uliftStdMapEquiv_apply {d : SimplexCategory} {C : SSet.{u}}
    (f : SSet.stdSimplex.{u}.obj d ⟶ C) :
    uliftStdMapEquiv.{u, v} d C f =
      (uliftStdIso.{u, v} d).inv ≫ (SSet.uliftFunctor.{v, u}).map f := by
  simp [uliftStdMapEquiv, Iso.homCongr_apply]

private theorem uliftStdIso_inv_natural {a b : SimplexCategory} (f : a ⟶ b) :
    SSet.stdSimplex.{max u v}.map f ≫ (uliftStdIso.{u, v} b).inv =
      (uliftStdIso.{u, v} a).inv ≫ (Lift.{u, v}).map (SSet.stdSimplex.{u}.map f) := rfl

@[simp]
theorem uliftStdMapEquiv_pre {a b : SimplexCategory} {C : SSet.{u}}
    (i : a ⟶ b) (f : SSet.stdSimplex.{u}.obj b ⟶ C) :
    uliftStdMapEquiv.{u, v} a C (SSet.stdSimplex.{u}.map i ≫ f) =
      SSet.stdSimplex.{max u v}.map i ≫ uliftStdMapEquiv.{u, v} b C f := by
  simp only [uliftStdMapEquiv_apply, Functor.map_comp, ← Category.assoc, uliftStdIso_inv_natural]

private def liftedStdExp (d : SimplexCategory) (C : SSet.{u}) :
    (Lift.{u, v}).obj (FunSpace (SSet.stdSimplex.{u}.obj d) C) ⟶
      FunSpace (SSet.stdSimplex.{max u v}.obj d) ((Lift.{u, v}).obj C) :=
  simplicialULiftExpComparison.{u, v} (SSet.stdSimplex.{u}.obj d) C ≫
    (pre (uliftStdIso.{u, v} d).inv).app ((Lift.{u, v}).obj C)

private theorem isIso_liftedStdExp (d : SimplexCategory) (C : SSet.{u}) :
    IsIso (liftedStdExp.{u, v} d C) := by
  let := isIso_simplicialULiftExpComparison.{u, v} (SSet.stdSimplex.{u}.obj d) C
  let G := MonoidalClosed.internalHom (C := SSet.{max u v})
  let : IsIso ((pre (uliftStdIso.{u, v} d).inv).app ((Lift.{u, v}).obj C)) :=
    inferInstanceAs (IsIso ((G.map (uliftStdIso.{u, v} d).inv.op).app ((Lift.{u, v}).obj C)))
  unfold liftedStdExp
  infer_instance

private theorem liftedStdExp_pre {a b : SimplexCategory} (i : a ⟶ b) (C : SSet.{u}) :
    (Lift.{u, v}).map ((pre (SSet.stdSimplex.{u}.map i)).app C) ≫ liftedStdExp.{u, v} a C =
      liftedStdExp.{u, v} b C ≫
        (pre (SSet.stdSimplex.{max u v}.map i)).app ((Lift.{u, v}).obj C) := by
  unfold liftedStdExp Lift
  rw [← Category.assoc, simplicialULiftExpComparison_pre, Category.assoc, Category.assoc]
  apply congrArg (simplicialULiftExpComparison (SSet.stdSimplex.{u}.obj b) C ≫ ·)
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, ← pre_map, uliftStdIso_inv_natural]

private theorem functionSpaceVertexEquiv_eq_yoneda_curry_fst {A C : SSet.{u}} (f : A ⟶ C) :
    functionSpaceVertexEquiv A C f = SSet.yonedaEquiv (curry (fst A (Δ[0] : SSet.{u}) ≫ f)) := by
  simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply, Iso.homCongr_apply,
    Iso.refl_hom, Category.comp_id, curry', ← curry_natural_left, CartesianMonoidalCategory.rightUnitor_hom,
    whiskerLeft_fst_assoc]

private theorem lift_const_zero {X : SSet.{u}} (x : X _⦋0⦌) :
    (uliftStdIso.{u, v} ⦋0⦌).inv ≫ (Lift.{u, v}).map (SSet.const x : Δ[0] ⟶ X) =
      SSet.const (ULift.up x) := by
  apply SSet.yonedaEquiv.injective
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem liftedStdExp_vertex {d : SimplexCategory} {C : SSet.{u}}
    (f : SSet.stdSimplex.{u}.obj d ⟶ C) :
    (liftedStdExp.{u, v} d C).app (op ⦋0⦌) (ULift.up (functionSpaceVertexEquiv _ _ f)) =
      functionSpaceVertexEquiv _ _ (uliftStdMapEquiv.{u, v} d C f) := by
  let a : (Δ[0] : SSet.{u}) ⟶ FunSpace (SSet.stdSimplex.{u}.obj d) C :=
    curry (fst _ _ ≫ f)
  have ha : (SSet.const (functionSpaceVertexEquiv _ _ f) : Δ[0] ⟶ _) = a := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, functionSpaceVertexEquiv_eq_yoneda_curry_fst]
  let a' := (uliftStdIso.{u, v} ⦋0⦌).inv ≫ (Lift.{u, v}).map a
  have ha' : SSet.yonedaEquiv a' = ULift.up (functionSpaceVertexEquiv _ _ f) := by
    rw [show a' = _ from congrArg (fun p ↦ (uliftStdIso.{u, v} ⦋0⦌).inv ≫ (Lift.{u, v}).map p)
      ha.symm, lift_const_zero, SSet.yonedaEquiv_const]
  calc
    _ = SSet.yonedaEquiv (a' ≫ liftedStdExp.{u, v} d C) := by
      rw [SSet.yonedaEquiv_comp, ha']
    _ = SSet.yonedaEquiv (curry (fst _ _ ≫ uliftStdMapEquiv.{u, v} d C f)) := by
      apply congrArg SSet.yonedaEquiv
      apply uncurry_injective
      unfold liftedStdExp a'
      rw [← Category.assoc, uncurry_pre_app, Category.assoc, uncurry_natural_left,
        uncurry_map_simplicialULiftExpComparison]
      unfold a
      simp only [uncurry_curry, uliftStdMapEquiv_apply, Functor.map_comp]
      simp only [Functor.Monoidal.μ_fst_assoc, whiskerLeft_fst_assoc, whiskerRight_fst_assoc]
    _ = _ := (functionSpaceVertexEquiv_eq_yoneda_curry_fst _).symm

private def downLiftedEdge {X : SSet.{u}} {x y : X _⦋0⦌}
    (e : (Lift.{u, v}.obj X).Edge (ULift.up x) (ULift.up y)) : X.Edge x y :=
  SSet.Edge.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq)

private def downLiftedComp {X : SSet.{u}} {x y z : X _⦋0⦌}
    {f : (Lift.{u, v}.obj X).Edge (ULift.up x) (ULift.up y)}
    {g : (Lift.{u, v}.obj X).Edge (ULift.up y) (ULift.up z)}
    {h : (Lift.{u, v}.obj X).Edge (ULift.up x) (ULift.up z)}
    (σ : SSet.Edge.CompStruct f g h) :
    SSet.Edge.CompStruct (downLiftedEdge f) (downLiftedEdge g) (downLiftedEdge h) :=
  SSet.Edge.CompStruct.mk σ.simplex.down (congrArg ULift.down σ.d₂)
    (congrArg ULift.down σ.d₀) (congrArg ULift.down σ.d₁)

private theorem downLiftedEdge_id {X : SSet.{u}} (x : X _⦋0⦌) :
    downLiftedEdge (SSet.Edge.id (X := Lift.{u, v}.obj X) (ULift.up x)) = SSet.Edge.id x :=
  SSet.Edge.ext rfl

private theorem isIso_homMk_downLiftedEdge {X : SSet.{u}} [(Lift.{u, v}.obj X).Quasicategory]
    {x y : X _⦋0⦌} (e : (Lift.{u, v}.obj X).Edge (ULift.up x) (ULift.up y))
    (he : IsIso (SSet.HomotopyCategory.homMk e)) :
    IsIso (SSet.HomotopyCategory.homMk (downLiftedEdge e)) := by
  obtain ⟨i⟩ := (isIso_homMk_iff_nonempty_invStruct e).1 he
  refine ⟨⟨SSet.HomotopyCategory.homMk (downLiftedEdge i.inv), ?_, ?_⟩⟩
  · rw [SSet.HomotopyCategory.homMk_comp_homMk (downLiftedComp i.homInvId),
      downLiftedEdge_id, SSet.HomotopyCategory.homMk_id]
  · rw [SSet.HomotopyCategory.homMk_comp_homMk (downLiftedComp i.invHomId),
      downLiftedEdge_id, SSet.HomotopyCategory.homMk_id]

private theorem homotopyIso_of_lifted {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌} (i : SSet.HomotopyCategory.mk (X := Lift.{u, v}.obj X) (ULift.up x) ≅
      SSet.HomotopyCategory.mk (ULift.up y)) :
    Nonempty (SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y) := by
  let : (Lift.{u, v}.obj X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom i.hom
  have he' : IsIso (SSet.HomotopyCategory.homMk e) := by
    rw [he]
    exact ⟨⟨i.inv, i.hom_inv_id, i.inv_hom_id⟩⟩
  let := isIso_homMk_downLiftedEdge e he'
  exact ⟨asIso (SSet.HomotopyCategory.homMk (downLiftedEdge e))⟩

/-- Transport an edge class by the bijection on actual standard edge maps. -/
@[expose] def uliftEdgeClass {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    Set ((Δ[1] : SSet.{max u v}) ⟶ (SSet.uliftFunctor.{v, u}).obj C) :=
  uliftStdMapEquiv.{u, v} ⦋1⦌ C '' S

@[simp]
theorem uliftStdMapEquiv_mem_edgeClass_iff {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C))
    (f : (Δ[1] : SSet.{u}) ⟶ C) :
    uliftStdMapEquiv.{u, v} ⦋1⦌ C f ∈ uliftEdgeClass.{u, v} S ↔ f ∈ S := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact (uliftStdMapEquiv.{u, v} ⦋1⦌ C).injective h ▸ hg
  · exact fun h ↦ ⟨f, h, rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem liftedStdExp_arrowVertex {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    (liftedStdExp.{u, v} ⦋1⦌ C).app (op ⦋0⦌) (ULift.up (arrowVertex f)) =
      arrowVertex (uliftStdMapEquiv.{u, v} ⦋1⦌ C f) := by
  simpa only [functionSpaceVertexEquiv_eq_yoneda_curry_fst, arrowVertex] using
    liftedStdExp_vertex.{u, v} f

set_option backward.isDefEq.respectTransparency false in
private theorem stable_uliftEdgeClass {C : SSet.{u}} [C.Quasicategory] {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (hS : EdgeClassStableUnderEquivalence S) : EdgeClassStableUnderEquivalence (uliftEdgeClass.{u, v} S) := by
  rintro f g ⟨h⟩ ⟨a, ha, rfl⟩
  obtain ⟨b, rfl⟩ := (uliftStdMapEquiv.{u, v} ⦋1⦌ C).surjective g
  let := isIso_liftedStdExp.{u, v} ⦋1⦌ C
  let e := asIso (liftedStdExp.{u, v} ⦋1⦌ C)
  have hv (c : (Δ[1] : SSet.{u}) ⟶ C) :
      e.inv.app (op ⦋0⦌) (arrowVertex (uliftStdMapEquiv.{u, v} ⦋1⦌ C c)) =
        ULift.up (arrowVertex c) := by
    rw [← liftedStdExp_arrowVertex.{u, v} c]
    exact e.hom_inv_id_app_apply _ _
  have h' := (mapHomotopyCategory e.inv).mapIso h
  change HomotopyCategory.mk (e.inv.app (op ⦋0⦌) (arrowVertex (uliftStdMapEquiv.{u, v} ⦋1⦌ C a))) ≅
    HomotopyCategory.mk (e.inv.app (op ⦋0⦌) (arrowVertex (uliftStdMapEquiv.{u, v} ⦋1⦌ C b))) at h'
  rw [hv, hv] at h'
  exact (uliftStdMapEquiv_mem_edgeClass_iff S b).2 (hS (homotopyIso_of_lifted h') ha)

set_option backward.isDefEq.respectTransparency false in
private theorem isEquivalenceEdge_of_ulift {C : SSet.{u}} [C.Quasicategory]
    (f : (Δ[1] : SSet.{u}) ⟶ C)
    (h : IsEquivalenceEdge (uliftStdMapEquiv.{u, v} ⦋1⦌ C f)) : IsEquivalenceEdge f := by
  let : (Lift.{u, v}.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  unfold IsEquivalenceEdge at h
  unfold IsEquivalenceEdge
  exact isIso_homMk_downLiftedEdge _ h

private theorem liftedTriangleObjects_iff {C : SSet.{u}} (SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C))
    (x : (FunSpace (Δ[2] : SSet.{u}) C) _⦋0⦌) :
    factorizationTriangleObjects (uliftEdgeClass.{u, v} SL) (uliftEdgeClass.{u, v} SR)
        (HomotopyCategory.mk ((liftedStdExp.{u, v} ⦋2⦌ C).app _ (ULift.up x))) ↔
      factorizationTriangleObjects SL SR (HomotopyCategory.mk x) := by
  obtain ⟨f, rfl⟩ := (functionSpaceVertexEquiv _ _).surjective x
  rw [liftedStdExp_vertex, factorizationTriangleObjects_mk, factorizationTriangleObjects_mk]
  change
    (SSet.stdSimplex.{max u v}.map (SimplexCategory.δ (2 : Fin 3)) ≫
        uliftStdMapEquiv.{u, v} ⦋2⦌ C f ∈ uliftEdgeClass.{u, v} SL ∧
      SSet.stdSimplex.{max u v}.map (SimplexCategory.δ (0 : Fin 3)) ≫
        uliftStdMapEquiv.{u, v} ⦋2⦌ C f ∈ uliftEdgeClass.{u, v} SR) ↔ _
  rw [← uliftStdMapEquiv_pre.{u, v} (SimplexCategory.δ (2 : Fin 3)) f,
    ← uliftStdMapEquiv_pre.{u, v} (SimplexCategory.δ (0 : Fin 3)) f,
    uliftStdMapEquiv_mem_edgeClass_iff, uliftStdMapEquiv_mem_edgeClass_iff]
  rfl

private theorem map_app_naturality {A B : SSet.{w}} (f : A ⟶ B)
    {d d' : SimplexCategoryᵒᵖ} (g : d ⟶ d') (x : A.obj d) :
    f.app d' (A.map g x) = B.map g (f.app d x) :=
  ConcreteCategory.congr_hom (f.naturality g) x

set_option backward.isDefEq.respectTransparency false in
private def liftedFactorizationTrianglesIso {C : SSet.{u}}
    (SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    (Lift.{u, v}).obj (factorizationTriangles SL SR : SSet.{u}) ≅
      (factorizationTriangles (uliftEdgeClass.{u, v} SL) (uliftEdgeClass.{u, v} SR) : SSet.{max u v}) := by
  let P := factorizationTriangles SL SR
  let Q := factorizationTriangles (uliftEdgeClass.{u, v} SL) (uliftEdgeClass.{u, v} SR)
  let f := liftedStdExp.{u, v} ⦋2⦌ C
  let := isIso_liftedStdExp.{u, v} ⦋2⦌ C
  let e := asIso f
  have h (d : SimplexCategoryᵒᵖ) (x : (Lift.{u, v}.obj (FunSpace (Δ[2] : SSet.{u}) C)).obj d) :
      f.app d x ∈ Q.obj d ↔ x.down ∈ P.obj d := by
    rw [mem_fullSubcategory_obj, mem_fullSubcategory_obj]
    refine forall_congr' fun i ↦ ?_
    rw [← NatTrans.naturality_apply]
    exact liftedTriangleObjects_iff SL SR _
  refine NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨f.app d (ULift.up x.down.val), (h d _).2 x.down.property⟩
      invFun := fun y ↦ ULift.up ⟨(e.inv.app d y.val).down, (h d _).1
        (by
          change e.hom.app d (e.inv.app d y.val) ∈ Q.obj d
          rw [e.inv_hom_id_app_apply]
          exact y.property)⟩
      left_inv := ?_
      right_inv := ?_ }) ?_
  · intro x
    apply ULift.ext
    apply Subtype.ext
    change (e.inv.app d (e.hom.app d (ULift.up x.down.val))).down = _
    rw [e.hom_inv_id_app_apply]
  · intro y
    apply Subtype.ext
    exact e.inv_hom_id_app_apply _ _
  · intro d d' g
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    let z : (Lift.{u, v}.obj (FunSpace (Δ[2] : SSet.{u}) C)).obj d :=
      ULift.up (α := (FunSpace (Δ[2] : SSet.{u}) C).obj d) x.down.val
    change (f.app d') ((Lift.{u, v}.obj (FunSpace (Δ[2] : SSet.{u}) C)).map g z) =
      (FunSpace (Δ[2] : SSet.{max u v}) (Lift.{u, v}.obj C)).map g (f.app d z)
    exact @map_app_naturality.{max u v} _ _ f d d' g z

private theorem liftedFactorizationTrianglesIso_inclusion {C : SSet.{u}}
    (SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    (liftedFactorizationTrianglesIso.{u, v} SL SR).hom ≫
        (factorizationTriangles (uliftEdgeClass.{u, v} SL) (uliftEdgeClass.{u, v} SR)).ι =
      (Lift.{u, v}).map (factorizationTriangles SL SR).ι ≫ liftedStdExp.{u, v} ⦋2⦌ C := by
  apply SSet.hom_ext
  intro d
  exact ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

private theorem liftedFactorizationLongEdge {C : SSet.{u}}
    (SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    (Lift.{u, v}).map (factorizationLongEdge SL SR) ≫ liftedStdExp.{u, v} ⦋1⦌ C =
      (liftedFactorizationTrianglesIso.{u, v} SL SR).hom ≫
        factorizationLongEdge (uliftEdgeClass.{u, v} SL) (uliftEdgeClass.{u, v} SR) := by
  simp only [factorizationLongEdge, Functor.map_comp, Category.assoc]
  have h := liftedStdExp_pre.{u, v} (SimplexCategory.δ (1 : Fin 3)) C
  change (Lift.{u, v}).map ((pre (SSet.stdSimplex.δ (1 : Fin 3))).app C) ≫
    liftedStdExp.{u, v} ⦋1⦌ C = _ at h
  rw [h, ← Category.assoc, ← liftedFactorizationTrianglesIso_inclusion, Category.assoc]
  rfl

private def liftedBoundaryIso (n : ℕ) :
    (Lift.{u, v}).obj (boundary.{u} n : SSet.{u}) ≅ (boundary.{max u v} n : SSet.{max u v}) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨ULift.up x.down.val.down, x.down.property⟩
      invFun := fun x ↦ ULift.up ⟨ULift.up x.val.down, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

private theorem trivialKanFibrations_ulift {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : trivialKanFibrations p) : trivialKanFibrations ((Lift.{u, v}).map p) := by
  apply (trivialKanFibrations_iff _).2
  intro n
  let L := Lift.{u, v}
  let a := liftedBoundaryIso.{u, v} n
  let b := uliftStdIso.{u, v} ⦋n⦌
  let k := (boundary.{u} n).ι
  let e : Arrow.mk (L.map k) ≅ Arrow.mk (boundary.{max u v} n).ι := Arrow.isoMk a b rfl
  let ff := fullyFaithfulSSetULift.{u, v}
  apply (HasLiftingProperty.iff_of_arrow_iso_left e _).1
  refine ⟨fun {f g} sq ↦ ?_⟩
  have down : CommSq (ff.preimage f) k p (ff.preimage g) := by
    constructor
    apply ff.map_injective
    rw [Functor.map_comp, Functor.map_comp, ff.map_preimage, ff.map_preimage, sq.w]
  obtain ⟨l⟩ := (((trivialKanFibrations_iff p).1 hp n).sq_hasLift down).exists_lift
  refine CommSq.HasLift.mk' ⟨L.map l.l, ?_, ?_⟩
  · rw [← Functor.map_comp, l.fac_left, ff.map_preimage]
  · rw [← Functor.map_comp, l.fac_right, ff.map_preimage]

/-- Simplicial universe lift preserves a factorization system by transporting
its two original edge classes along the bijection on actual edge probes. -/
theorem IsFactorizationSystem.ulift {C : SSet.{u}} [C.Quasicategory]
    {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)} (F : IsFactorizationSystem SL SR) :
    IsFactorizationSystem (uliftEdgeClass.{u, v} SL) (uliftEdgeClass.{u, v} SR) := by
  let : ((Lift.{u, v}).obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  have sL : EdgeClassStableUnderEquivalence SL := by
    rintro f g ⟨e⟩ hf
    exact F.left_retract ⟨Retract.ofIso e.symm⟩ hf
  have sR : EdgeClassStableUnderEquivalence SR := by
    rintro f g ⟨e⟩ hf
    exact F.right_retract ⟨Retract.ofIso e.symm⟩ hf
  have hL (f : (Δ[1] : SSet.{max u v}) ⟶ (Lift.{u, v}).obj C) (hf : IsEquivalenceEdge f) :
      f ∈ uliftEdgeClass.{u, v} SL := by
    obtain ⟨a, rfl⟩ := (uliftStdMapEquiv.{u, v} ⦋1⦌ C).surjective f
    exact ⟨a, F.left_of_isEquivalenceEdge (isEquivalenceEdge_of_ulift a hf), rfl⟩
  have hR (f : (Δ[1] : SSet.{max u v}) ⟶ (Lift.{u, v}).obj C) (hf : IsEquivalenceEdge f) :
      f ∈ uliftEdgeClass.{u, v} SR := by
    obtain ⟨a, rfl⟩ := (uliftStdMapEquiv.{u, v} ⦋1⦌ C).surjective f
    exact ⟨a, F.right_of_isEquivalenceEdge (isEquivalenceEdge_of_ulift a hf), rfl⟩
  apply (isFactorizationSystem_iff_trivialKanFibrations_factorizationLongEdge
    (stable_uliftEdgeClass sL) (stable_uliftEdgeClass sR) hL hR).2
  let := isIso_liftedStdExp.{u, v} ⦋1⦌ C
  have hp := trivialKanFibrations_ulift.{u, v} (F.trivialKanFibrations_factorizationLongEdge sL sR)
  have h := (trivialKanFibrations.cancel_right_of_respectsIso _ (liftedStdExp.{u, v} ⦋1⦌ C)).2 hp
  rwa [liftedFactorizationLongEdge, trivialKanFibrations.cancel_left_of_respectsIso] at h

end

end HigherToposTheory

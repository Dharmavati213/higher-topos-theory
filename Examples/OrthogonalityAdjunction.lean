module

import HigherToposTheory.Chapter5.OrthogonalityAdjunction
import all HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import all HigherToposTheory.Chapter5.FactorizationSystems
import LeanFormalizations.Quasicategories.RightMappingSpaceStdSimplex
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

/-!
The inclusion of the first two vertices of the three-object chain is
left adjoint to the map sending its last two vertices to 1. We use
the original long edge of the three-object chain and the original
forward edge of the walking arrow.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst)
open scoped Simplicial

namespace HigherToposTheory.OrthogonalityAdjunctionExamples

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
local instance : I.op.Quasicategory := quasicategory_op
private abbrev J := (Δ[2] : SSet.{0})
private abbrev F : I ⟶ J := stdSimplex.δ (2 : Fin 3)
private abbrev G : J ⟶ I := stdSimplex.σ (1 : Fin 2)
private abbrev f : I ⟶ I := 𝟙 I
private abbrev g : I ⟶ J := stdSimplex.δ (1 : Fin 3)

private theorem FG : F ≫ G = 𝟙 I := by
  simp only [CosimplicialObject.δ, CosimplicialObject.σ, ← Functor.map_comp, ← SSet.stdSimplex.map_id]
  congr 1
  exact SimplexCategory.Hom.ext_one_left _ _ rfl rfl

private theorem gG : g ≫ G = f := by
  simp only [CosimplicialObject.δ, CosimplicialObject.σ, ← Functor.map_comp, ← SSet.stdSimplex.map_id]
  congr 1
  exact SimplexCategory.Hom.ext_one_left _ _ rfl rfl

private def unit : AdjunctionUnitTransformation F G where
  h := fst I I
  h₀ := CartesianMonoidalCategory.lift_fst _ _
  h₁ := (CartesianMonoidalCategory.lift_fst _ _).trans FG.symm
  rel := ((Subcomplex.isInitialBot (X := I)).isInitialObj (tensorRight I)).hom_ext _ _

local notation "R" => LeanFormalizations.Quasicategories.rightMappingSpace
local notation "rmap" => LeanFormalizations.Quasicategories.rightMappingSpaceMap

private abbrev v {n : ℕ} (i : Fin (n + 1)) : (Δ[n] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

private theorem opVertex {n : ℕ} (i : Fin (n + 1)) :
    (stdSimplex.opIso ⦋n⦌).hom.app (op ⦋0⦌) (opObjEquiv.symm (v i)) = v i.rev := by
  apply stdSimplex.ext
  intro j
  fin_cases j
  rfl

open LeanFormalizations.Quasicategories in
private theorem isIso_map_originalRight (x : I _⦋0⦌) (y : J _⦋0⦌) :
    IsIso (rmap (opFunctor.map G) (opObjEquiv.symm y) (opObjEquiv.symm (F.app (op ⦋0⦌) x))) := by
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
  let a : J.op _⦋0⦌ := opObjEquiv.symm (v j)
  let b : J.op _⦋0⦌ := opObjEquiv.symm (F.app (op ⦋0⦌) (v i))
  let a' : I.op _⦋0⦌ := (opFunctor.map G).app (op ⦋0⦌) a
  let b' : I.op _⦋0⦌ := (opFunctor.map G).app (op ⦋0⦌) b
  let i' := stdSimplex.obj₀Equiv (F.app (op ⦋0⦌) (v i))
  let j' := stdSimplex.obj₀Equiv (G.app (op ⦋0⦌) (v j))
  have h : j.rev ≤ i'.rev ↔ j'.rev ≤ i.rev := by
    fin_cases i <;> fin_cases j <;> decide
  have : IsIso (rmap (stdSimplex.opIso ⦋2⦌).hom a b) :=
    isIso_rightMappingSpaceMap_of_iso _ _ _
  have : IsIso (rmap (stdSimplex.opIso ⦋1⦌).hom a' b') :=
    isIso_rightMappingSpaceMap_of_iso _ _ _
  have hi' : v i' = F.app (op ⦋0⦌) (v i) := stdSimplex.obj₀Equiv.symm_apply_apply _
  have hj' : v j' = G.app (op ⦋0⦌) (v j) := stdSimplex.obj₀Equiv.symm_apply_apply _
  let e : R a b ≅ R (v j.rev) (v i'.rev) :=
    asIso (rmap (stdSimplex.opIso ⦋2⦌).hom a b) ≪≫ eqToIso (by
      dsimp only [a, b]
      rw [← hi', opVertex, opVertex])
  let e' : R a' b' ≅ R (v j'.rev) (v i.rev) :=
    asIso (rmap (stdSimplex.opIso ⦋1⦌).hom a' b') ≪≫ eqToIso (by
      change R ((stdSimplex.opIso ⦋1⦌).hom.app (op ⦋0⦌)
        (opObjEquiv.symm (G.app (op ⦋0⦌) (v j))))
        ((stdSimplex.opIso ⦋1⦌).hom.app (op ⦋0⦌)
          (opObjEquiv.symm ((F ≫ G).app (op ⦋0⦌) (v i)))) = _
      rw [FG]
      change R _ ((stdSimplex.opIso ⦋1⦌).hom.app (op ⦋0⦌) (opObjEquiv.symm (v i))) = _
      rw [← hj', opVertex, opVertex])
  change IsIso (rmap (opFunctor.map G) a b)
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro d
  obtain ⟨⟨n⟩⟩ := d
  apply (isIso_iff_bijective _).2
  constructor
  · intro p q _
    have := subsingleton_rightMappingSpace_stdSimplex (v j.rev) (v i'.rev) n
    exact (mono_iff_injective (e.hom.app _)).1 inferInstance (Subsingleton.elim _ _)
  · intro p
    have hk : j'.rev ≤ i.rev := (nonempty_rightMappingSpace_stdSimplex_vertices_iff _ _).1
      ⟨(R (v j'.rev) (v i.rev)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op (e'.hom.app _ p)⟩
    obtain ⟨q⟩ := (nonempty_rightMappingSpace_stdSimplex_vertices_iff _ _).2 (h.2 hk)
    refine ⟨e.inv.app _ ((R (v j.rev) (v i'.rev)).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op q), ?_⟩
    have := subsingleton_rightMappingSpace_stdSimplex (v j'.rev) (v i.rev) n
    exact (mono_iff_injective (e'.hom.app _)).1 inferInstance (Subsingleton.elim _ _)

open LeanFormalizations.Quasicategories (rightMappingSpacePostcompose toKanHomotopyCategory) in
private theorem postcompose_unit_isIso (x : I _⦋0⦌) (y : I.op _⦋0⦌) :
    IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose y (opEdge (unit.component x)))) := by
  have h (k : I ⟶ I) (e : Edge x (k.app (op ⦋0⦌) x)) (hk : k = 𝟙 I)
      (he : SSet.yonedaEquiv.symm e.edge = (SSet.const x : I ⟶ I)) :
      IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose y (opEdge e))) := by
    subst k
    have he' : e = Edge.id x := by
      apply Edge.ext
      apply SSet.yonedaEquiv.symm.injective
      rw [he, Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, comp_const]
    rw [he', opEdge_id]
    have w := rightMappingSpacePostcompose_id_in_homotopyCategory (X := I.op) y (opObjEquiv.symm x)
    exact w.symm ▸ (inferInstance : IsIso (𝟙 _))
  apply h (F ≫ G) (unit.component x) FG
  rw [AdjunctionUnitTransformation.component_yoneda]
  exact CartesianMonoidalCategory.lift_fst _ _

set_option backward.isDefEq.respectTransparency false in
private theorem walkingArrowAdjunction : IsQuasicategoryLeftAdjoint F G := by
  refine (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation F G).2 ⟨unit, ?_⟩
  intro x y
  let H := LeanFormalizations.Quasicategories.toKanHomotopyCategory.{0}
  let p := rmap (opFunctor.map G) (opObjEquiv.symm y) (opObjEquiv.symm (F.app (op ⦋0⦌) x))
  let q := LeanFormalizations.Quasicategories.rightMappingSpacePostcompose
    (opObjEquiv.symm (G.app (op ⦋0⦌) y)) (opEdge (unit.component x))
  have : IsIso p := isIso_map_originalRight x y
  have : IsIso (H.map q) := postcompose_unit_isIso x (opObjEquiv.symm (G.app (op ⦋0⦌) y))
  change IsIso (H.map (p ≫ q))
  have : IsIso (H.map p) := H.map_isIso p
  exact (H.map_comp p q).symm ▸ (IsIso.comp_isIso (f := H.map p) (h := H.map q))

/-- The original edges and both whiskered edges have distinct endpoints. -/
example :
    edgeSource f ≠ edgeTarget f ∧ edgeSource g ≠ edgeTarget g ∧
      edgeSource (f ≫ F) ≠ edgeTarget (f ≫ F) ∧ edgeSource (g ≫ G) ≠ edgeTarget (g ≫ G) := by
  rw [gG]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h
  · exact (by decide : (0 : Fin 2) ≠ 1) (congrArg stdSimplex.obj₀Equiv h)
  · exact (by decide : (0 : Fin 3) ≠ 2) (congrArg stdSimplex.obj₀Equiv h)
  · exact (by decide : (0 : Fin 3) ≠ 1) (congrArg stdSimplex.obj₀Equiv h)
  · exact (by decide : (0 : Fin 2) ≠ 1) (congrArg stdSimplex.obj₀Equiv h)

private abbrev c (i : Fin 2) : ULift.{0} (Fin 2) := ULift.up i
private abbrev d (i : Fin 3) : ULift.{0} (Fin 3) := ULift.up i

private def a01 : c 0 ⟶ c 1 := homOfLE (by decide)
private def b01 : d 0 ⟶ d 1 := homOfLE (by decide)
private def b02 : d 0 ⟶ d 2 := homOfLE (by decide)

private theorem f_nerve : f ≫ (stdSimplex.isoNerve 1).hom = nerveEdge a01 := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, yonedaEquiv_nerveEdge]
  exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)

private theorem fF_nerve : (f ≫ F) ≫ (stdSimplex.isoNerve 2).hom = nerveEdge b01 := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, yonedaEquiv_nerveEdge]
  exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)

private theorem g_nerve : g ≫ (stdSimplex.isoNerve 2).hom = nerveEdge b02 := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, yonedaEquiv_nerveEdge]
  exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)

private theorem left_nonorthogonal : ¬ IsOrthogonal f (g ≫ G) := by
  rw [gG, ← isOrthogonal_iff_of_iso (stdSimplex.isoNerve 1), f_nerve]
  intro h
  have sq : CommSq (𝟙 (c 0)) a01 a01 (𝟙 (c 1)) := ⟨by simp⟩
  obtain ⟨⟨l⟩⟩ := (hasLiftingProperty_of_isOrthogonal_nerve h).sq_hasLift sq
  exact (by decide : ¬ c 1 ≤ c 0) (leOfHom l.l)

private theorem right_nonorthogonal : ¬ IsOrthogonal (f ≫ F) g := by
  rw [← isOrthogonal_iff_of_iso (stdSimplex.isoNerve 2), fF_nerve, g_nerve]
  intro h
  have sq : CommSq (𝟙 (d 0)) b01 b02 (homOfLE (by decide : d 1 ≤ d 2)) :=
    ⟨Subsingleton.elim _ _⟩
  obtain ⟨⟨l⟩⟩ := (hasLiftingProperty_of_isOrthogonal_nerve h).sq_hasLift sq
  exact (by decide : ¬ d 1 ≤ d 0) (leOfHom l.l)

/-- Both original-map tests fail for their independently specified nonlifting squares,
and the genuine walking-arrow adjunction relates the two tests. -/
example : ¬ IsOrthogonal f (g ≫ G) ∧ ¬ IsOrthogonal (f ≫ F) g ∧
    (IsOrthogonal f (g ≫ G) ↔ IsOrthogonal (f ≫ F) g) := by
  obtain ⟨A, hF, hG⟩ := walkingArrowAdjunction
  exact ⟨left_nonorthogonal, right_nonorthogonal, A.isOrthogonal_iff F G hF hG f g⟩

open CartesianIntervalCorrespondence
open CartesianMonoidalCategory (lift)

private abbrev M := correspondence G
private abbrev mixedLeft := f ≫ M.sourceInclusion

/-- The triangle with vertex colors 0, 1, 1 and with its last face the
original long edge of the three-object chain. -/
private def triangle : J ⟶ M.total :=
  lift (stdSimplex.σ (0 : Fin 2) ≫ g) (stdSimplex.σ (1 : Fin 2)) ≫
    (associatedRightCylinder G).hom

private theorem triangle_left :
    simplicialJoinInl Δ[0] I ≫ (simplicialJoinStdIso 0 1).hom ≫ triangle =
      SSet.const (edgeSource mixedLeft) := by
  let v0 : (Δ[0] : SSet.{0}) ⟶ J := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
  have hv : simplicialJoinInl Δ[0] I ≫ (simplicialJoinStdIso 0 1).hom = v0 := by
    rw [simplicialJoinStdIso_inl]
    congr 1
    exact SimplexCategory.Hom.ext_zero_left _ _ rfl
  have a : v0 ≫ stdSimplex.σ (0 : Fin 2) ≫ g = SSet.const (edgeSource g) := by
    apply SSet.yonedaEquiv.injective
    rfl
  have b : v0 ≫ stdSimplex.σ (1 : Fin 2) = SSet.const (v (0 : Fin 2)) := by
    apply SSet.yonedaEquiv.injective
    rfl
  rw [← Category.assoc, hv, triangle, ← Category.assoc, CartesianMonoidalCategory.comp_lift, a, b]
  have hc : lift (SSet.const (X := Δ[0]) (edgeSource g)) (SSet.const (v (0 : Fin 2))) =
      SSet.const (edgeSource g) ≫ IntervalCorrespondence.intervalFace J 0 := by
    rw [IntervalCorrespondence.intervalFace, CartesianMonoidalCategory.comp_lift,
      Category.comp_id, SSet.comp_const]
  rw [hc, Category.assoc, (associatedRightCylinder G).atSource, ← Category.assoc,
    SSet.const_comp]
  have hsrc := ConcreteCategory.congr_hom (NatTrans.congr_app gG (op ⦋0⦌)) (v (0 : Fin 2))
  change G.app (op ⦋0⦌) (edgeSource g) = edgeSource f at hsrc
  rw [hsrc, SSet.const_comp]
  rfl

private theorem triangle_right :
    simplicialJoinInr Δ[0] I ≫ (simplicialJoinStdIso 0 1).hom ≫ triangle = g ≫ M.targetInclusion := by
  have hv : simplicialJoinInr Δ[0] I ≫ (simplicialJoinStdIso 0 1).hom = stdSimplex.δ (0 : Fin 3) := by
    rw [simplicialJoinStdIso_inr]
    congr 1
    exact SimplexCategory.Hom.ext_one_left _ _ rfl rfl
  have a : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 I := by
    simp only [CosimplicialObject.δ, CosimplicialObject.σ, ← Functor.map_comp, ← SSet.stdSimplex.map_id]
    congr 1
  have b : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = SSet.const (v (1 : Fin 2)) := by
    apply LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
    intro x
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases i <;> decide
  rw [← Category.assoc, hv, triangle, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
    ← Category.assoc (stdSimplex.δ 0) (stdSimplex.σ 0) g, a, Category.id_comp, b]
  have h : lift g (SSet.const (v (1 : Fin 2))) = g ≫ IntervalCorrespondence.intervalFace J 1 := by
    rw [IntervalCorrespondence.intervalFace, CartesianMonoidalCategory.comp_lift,
      Category.comp_id, SSet.comp_const]
  rw [h, Category.assoc, (associatedRightCylinder G).atTarget]

private def liftedRight :
    I ⟶ simplicialUndercategory (SSet.const (edgeSource mixedLeft) : Δ[0] ⟶ M.total) :=
  (simplicialUndercategoryHomEquiv _ I).symm
    ⟨(simplicialJoinStdIso 0 1).hom ≫ triangle, triangle_left⟩

/-- The parameterized comparison acts on a lift of the original, nonconstant
right edge and on its exact target restriction. -/
example :
    liftedRight ≫ simplicialUndercategoryProjection (SSet.const (edgeSource mixedLeft)) =
      g ≫ M.targetInclusion ∧
    IsIso (orthogonalityFiberMap (sourceCoordinate G) mixedLeft liftedRight) ∧
    IsIso (orthogonalityFiberMap (sourceCoordinate G) mixedLeft (stdSimplex.δ 0 ≫ liftedRight)) := by
  refine ⟨?_, isIso_orthogonalityFiberMap_sourceCoordinate G f _, isIso_orthogonalityFiberMap_sourceCoordinate G f _⟩
  rw [simplicialUndercategoryProjection_homEquiv, liftedRight, Equiv.apply_symm_apply]
  exact triangle_right

end

end HigherToposTheory.OrthogonalityAdjunctionExamples

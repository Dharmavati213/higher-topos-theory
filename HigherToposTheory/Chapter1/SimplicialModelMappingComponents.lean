module

public import HigherToposTheory.Chapter1.SimplicialModelCriterion
public import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import LeanFormalizations.Quasicategories.FinalObjects

/-!
# Mapping objects in simplicial model categories

[HTT Remark A.3.1.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=872).
For a cofibrant source and fibrant target the original enriched hom is Kan,
and its components are the morphisms in the weak-equivalence localization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty SSet
open scoped Simplicial

namespace HigherToposTheory.SimplicialTensorCotensor

universe s v u

set_option backward.isDefEq.respectTransparency false

noncomputable section

variable {C : Type u} [Category.{v} C] [EnrichedOrdinaryCategory SSet.{s} C] [ModelCategory C]
  (T : SimplicialTensorCotensor (C := C)) (hT : T.IsModelCompatible)

open scoped SSet.modelCategoryQuillen in
include hT in
/-- The Kan lifting condition on the supplied simplicial mapping object. -/
theorem mappingKanComplex (x y : C) [IsCofibrant x] [IsFibrant y] :
    KanComplex (x ⟶[SSet.{s}] y) := by
  let F := T.tensor.obj x
  let G := eCoyoneda SSet.{s} x
  let a : F ⊣ G := T.tensorHom.adj x
  let := a.isRightAdjoint
  let p := G.map (terminal.from y)
  have hp : Fibration p := by
    rw [modelCategoryQuillen.fibration_iff, modelCategoryQuillen.J]
    intro A B j hj
    simp only [iSup_iff] at hj
    obtain ⟨n, ⟨i⟩⟩ := hj
    apply (a.hasLiftingProperty_iff _ _).1
    have hC := T.trivialCofibration_tensorAnodyne hT.1 x
      (T.weakEquivalence_simplexProjection hT x) _ (anodyneExtensions.horn_ι i)
    have hY : fibrations C (terminal.from y) := mem_fibrations _
    rw [← trivialCofibrations_rlp] at hY
    exact hY _ hC
  change IsFibrant (G.obj y)
  exact (isFibrant_iff_of_isTerminal p (terminalIsTerminal.isTerminalObj G)).2 hp

variable (X Y : C)

/-- The canonical identification of the actual mapping vertices with original arrows. -/
def mappingVertexEquiv : (X ⟶[SSet.{s}] Y) _⦋0⦌ ≃ (X ⟶ Y) :=
  yonedaEquiv.symm.trans (((T.tensorHom.adj X).homEquiv Δ[0] Y).symm.trans
    (Iso.homCongr (T.tensorPointIso X) (Iso.refl Y)))

omit [ModelCategory C] in
private theorem adjoint_endpoint {Z : C} (g : (T.tensor.obj X).obj Δ[1] ⟶ Z) (i : Fin 2) :
    (T.tensorHom.adj X).homEquiv Δ[0] Z
        ((T.tensor.obj X).map (stdSimplex.δ i) ≫ g) =
      stdSimplex.δ i ≫ (T.tensorHom.adj X).homEquiv Δ[1] Z g := by
  exact (T.tensorHom.adj X).homEquiv_naturality_left _ _

omit [ModelCategory C] in
private theorem projection_endpoint (i : Fin 2) :
    (T.tensor.obj X).map (stdSimplex.δ i) ≫ T.simplexProjection X 1 = 𝟙 _ := by
  rw [← Functor.map_comp, stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 Δ[0])]
  exact (T.tensor.obj X).map_id _

include hT in
/-- The original endpoints of an enriched mapping edge become equal in the localization. -/
theorem map_eq_of_mappingEdge [IsCofibrant X]
    {H : Type*} [Category* H] (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)]
    {x y : (X ⟶[SSet.{s}] Y) _⦋0⦌} (e : SSet.Edge x y) :
    L.map (T.mappingVertexEquiv X Y x) = L.map (T.mappingVertexEquiv X Y y) := by
  let g := ((T.tensorHom.adj X).homEquiv Δ[1] Y).symm (yonedaEquiv.symm e.edge)
  have h₀ : ((T.tensorHom.adj X).homEquiv Δ[0] Y).symm (yonedaEquiv.symm x) =
      (T.tensor.obj X).map (stdSimplex.δ (1 : Fin 2)) ≫ g := by
    apply ((T.tensorHom.adj X).homEquiv Δ[0] Y).injective
    rw [Equiv.apply_symm_apply, T.adjoint_endpoint, Equiv.apply_symm_apply]
    exact e.δ_one_yonedaEquiv_symm.symm
  have h₁ : ((T.tensorHom.adj X).homEquiv Δ[0] Y).symm (yonedaEquiv.symm y) =
      (T.tensor.obj X).map (stdSimplex.δ (0 : Fin 2)) ≫ g := by
    apply ((T.tensorHom.adj X).homEquiv Δ[0] Y).injective
    rw [Equiv.apply_symm_apply, T.adjoint_endpoint, Equiv.apply_symm_apply]
    exact e.δ_zero_yonedaEquiv_symm.symm
  have : WeakEquivalence (T.simplexProjection X 1) :=
    T.weakEquivalence_simplexProjection hT X 1
  have : IsIso (L.map (T.simplexProjection X 1)) :=
    Localization.inverts L (weakEquivalences C) _ (mem_weakEquivalences _)
  have endpoints : L.map ((T.tensor.obj X).map (stdSimplex.δ (1 : Fin 2))) =
      L.map ((T.tensor.obj X).map (stdSimplex.δ (0 : Fin 2))) := by
    rw [← cancel_mono (L.map (T.simplexProjection X 1)), ← L.map_comp, ← L.map_comp,
      T.projection_endpoint, T.projection_endpoint]
  change L.map ((T.tensorPointIso X).inv ≫ _ ≫ 𝟙 _) =
    L.map ((T.tensorPointIso X).inv ≫ _ ≫ 𝟙 _)
  simp only [Category.comp_id]
  erw [h₀, h₁]
  simp only [L.map_comp, endpoints]


omit [ModelCategory C] in
/-- The point tensor transposes the original arrow to its given mapping vertex. -/
theorem homEquiv_tensorPoint_of_mappingVertex (x : (X ⟶[SSet.{s}] Y) _⦋0⦌) :
    (T.tensorHom.adj X).homEquiv Δ[0] Y
      ((T.tensorPointIso X).hom ≫ T.mappingVertexEquiv X Y x) = yonedaEquiv.symm x := by
  change (T.tensorHom.adj X).homEquiv Δ[0] Y ((T.tensorPointIso X).hom ≫
    (T.tensorPointIso X).inv ≫
    ((T.tensorHom.adj X).homEquiv Δ[0] Y).symm (yonedaEquiv.symm x) ≫ 𝟙 _) = _
  rw [Iso.hom_inv_id_assoc, Category.comp_id, Equiv.apply_symm_apply]
  rfl

open LeanFormalizations.Quasicategories in
include hT in
/-- Localized equality of original arrows is represented by an edge in the actual mapping object. -/
theorem mappingEdge_of_map_eq [IsCofibrant X] [IsFibrant Y]
    {H : Type*} [Category* H] (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)]
    {x y : (X ⟶[SSet.{s}] Y) _⦋0⦌}
    (he : L.map (T.mappingVertexEquiv X Y x) = L.map (T.mappingVertexEquiv X Y y)) :
    Nonempty (SSet.Edge x y) := by
  let F := T.tensor.obj X
  let a := T.tensorHom.adj X
  let p₀ := (T.tensorPointIso X).hom
  obtain ⟨Q, hQ⟩ := Cylinder.exists_very_good X
  let H := ((LeftHomotopyRel.iff_map_eq L X Y).2 he).leftHomotopy Q
  let s₀ := a.homEquiv Δ[0] Q.I (p₀ ≫ Q.i₀)
  let s₁ := a.homEquiv Δ[0] Q.I (p₀ ≫ Q.i₁)
  let b := boundaryOneOfVertices (yonedaEquiv s₀) (yonedaEquiv s₁)
  let top := (a.homEquiv (∂Δ[1] : SSet.{s}) Q.I).symm b
  let bot := T.simplexProjection X 1 ≫ p₀
  have top_face (i : Fin 2) :
      F.map (boundary.ι i) ≫ top = p₀ ≫ (if i = 0 then Q.i₁ else Q.i₀) := by
    apply (a.homEquiv Δ[0] Q.I).injective
    rw [a.homEquiv_naturality_left, Equiv.apply_symm_apply]
    rw [boundaryOneOfVertices_face]
    split <;> rfl
  let sq : CommSq top (F.map (boundary 1).ι) Q.π bot := ⟨by
    apply (a.homEquiv (∂Δ[1] : SSet.{s}) X).injective
    apply boundary.hom_ext
    intro i
    rw [← a.homEquiv_naturality_left, ← a.homEquiv_naturality_left]
    congr 1
    calc
      F.map (boundary.ι i) ≫ top ≫ Q.π = p₀ := by
        rw [← Category.assoc, top_face, Category.assoc]
        split <;> simp
      _ = F.map (boundary.ι i) ≫ F.map (boundary 1).ι ≫ bot := by
        dsimp only [bot]
        rw [← Category.assoc, ← F.map_comp, boundary.ι_ι, ← Category.assoc,
          T.projection_endpoint, Category.id_comp]⟩
  let : Cofibration (F.map (boundary 1).ι) :=
    T.cofibration_tensorParameter hT.1 X (boundary 1).ι
  have faces (i : Fin 2) :
      F.map (stdSimplex.δ i) ≫ sq.lift = p₀ ≫ (if i = 0 then Q.i₁ else Q.i₀) := by
    rw [← boundary.ι_ι, F.map_comp, Category.assoc, sq.fac_left, top_face]
  let g := sq.lift ≫ H.h
  let e := yonedaEquiv (a.homEquiv Δ[1] Y g)
  refine ⟨SSet.Edge.mk e ?_ ?_⟩
  · change (X ⟶[SSet.{s}] Y).δ 1 (yonedaEquiv (a.homEquiv Δ[1] Y g)) = x
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← a.homEquiv_naturality_left]
    dsimp only [g]
    rw [← Category.assoc, faces, ite_eq_right (by decide), Category.assoc, H.h₀,
      T.homEquiv_tensorPoint_of_mappingVertex, Equiv.apply_symm_apply]
  · change (X ⟶[SSet.{s}] Y).δ 0 (yonedaEquiv (a.homEquiv Δ[1] Y g)) = y
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← a.homEquiv_naturality_left]
    dsimp only [g]
    rw [← Category.assoc, faces, ite_eq_left rfl, Category.assoc, H.h₁,
      T.homEquiv_tensorPoint_of_mappingVertex, Equiv.apply_symm_apply]

variable {H : Type*} [Category* H] (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)]

/-- Send the component of a mapping vertex to the localization of its original arrow. -/
def mappingComponentsToHom [IsCofibrant X] :
    π₀ (X ⟶[SSet.{s}] Y) → (L.obj X ⟶ L.obj Y) :=
  π₀.lift (fun x ↦ L.map (T.mappingVertexEquiv X Y x))
    (fun _ _ e ↦ T.map_eq_of_mappingEdge hT X Y L e)

@[simp]
theorem mappingComponentsToHom_mk [IsCofibrant X] (x : (X ⟶[SSet.{s}] Y) _⦋0⦌) :
    T.mappingComponentsToHom hT X Y L (π₀.mk x) = L.map (T.mappingVertexEquiv X Y x) :=
  rfl

/-- The point-set comparison in HTT A.3.1.8 is a canonical bijection. -/
def mappingComponentsEquivHom [IsCofibrant X] [IsFibrant Y] :
    π₀ (X ⟶[SSet.{s}] Y) ≃ (L.obj X ⟶ L.obj Y) :=
  Equiv.ofBijective (T.mappingComponentsToHom hT X Y L) ⟨by
    intro a b hab
    obtain ⟨x, rfl⟩ := a.mk_surjective
    obtain ⟨y, rfl⟩ := b.mk_surjective
    obtain ⟨e⟩ := T.mappingEdge_of_map_eq hT X Y L hab
    exact π₀.sound e, by
    intro f
    obtain ⟨g, rfl⟩ := map_surjective_of_isLocalization L (X := X) (Y := Y) f
    exact ⟨π₀.mk ((T.mappingVertexEquiv X Y).symm g), by
      rw [T.mappingComponentsToHom_mk, Equiv.apply_symm_apply]⟩⟩

@[simp]
theorem mappingComponentsEquivHom_mk [IsCofibrant X] [IsFibrant Y]
    (x : (X ⟶[SSet.{s}] Y) _⦋0⦌) :
    T.mappingComponentsEquivHom hT X Y L (π₀.mk x) = L.map (T.mappingVertexEquiv X Y x) :=
  rfl

end

end HigherToposTheory.SimplicialTensorCotensor

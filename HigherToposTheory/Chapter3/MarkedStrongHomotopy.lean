module

public import HigherToposTheory.Chapter3.MarkedMappingSpaces
public import HigherToposTheory.Chapter1.WeakContractibility
public import LeanFormalizations.Quasicategories.Isofibrations
import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherToposTheory.Chapter4.QuillenTheoremA
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import LeanFormalizations.Quasicategories.FinalObjects
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence

/-!
# Strong homotopy in the marked slice

[HTT Proposition 3.1.3.5, printed p. 156](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=174)
uses strong homotopies between the vertices of the flat mapping object over a fixed base.
-/

public section

open CategoryTheory Limits CartesianMonoidalCategory SSet MorphismProperty
open LeanFormalizations.Quasicategories
  (boundaryOneOfVertices boundaryOneOfVertices_face anodyneExtensions_coherentIso_forwardEdge)
open HomotopicalAlgebra
open scoped Simplicial MonoidalCategory SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.MarkedSSet

private noncomputable def vertexTensorIso (X : MarkedSSet.{u}) :
    flat.obj (Δ[0] : SSet.{u}) ⊗ X ≅ X where
  hom := snd _ _
  inv := lift (isTerminalFlatStdSimplexZero.from X) (𝟙 X)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · exact isTerminalFlatStdSimplexZero.hom_ext _ _
    · simp
  inv_hom_id := by simp

/-- A marked map over the base is a vertex of the flat mapping object in the slice. -/
noncomputable def flatMapOverVertexEquiv {S : SSet.{u}} (X Y : MarkedSSetOver S) :
    (X ⟶ Y) ≃ ((Δ[0] : SSet.{u}) ⟶ (flatMapOver X Y : SSet.{u})) := by
  let e := vertexTensorIso X.left
  let E := flatMapOverEquiv (Δ[0] : SSet.{u}) X Y
  refine
    { toFun := fun f ↦ E.symm ⟨e.hom ≫ f.left, by rw [Category.assoc, Over.w f]; rfl⟩
      invFun := fun v ↦ Over.homMk (e.inv ≫ (E v).1) (by
        rw [Category.assoc, (E v).2]
        change e.inv ≫ e.hom ≫ X.hom = X.hom
        simp)
      left_inv := fun f ↦ Over.OverMorphism.ext (by
        dsimp only
        rw [Equiv.apply_symm_apply]
        simp)
      right_inv := fun v ↦ E.injective (by
        rw [Equiv.apply_symm_apply]
        apply Subtype.ext
        change e.hom ≫ e.inv ≫ (E v).1 = (E v).1
        simp) }

/-- The family at the vertex represented by a slice map is constant in the point parameter. -/
theorem flatMapOverEquiv_vertex {S : SSet.{u}} {X Y : MarkedSSetOver S} (f : X ⟶ Y) :
    (flatMapOverEquiv (Δ[0] : SSet.{u}) X Y (flatMapOverVertexEquiv X Y f)).1 =
      snd _ _ ≫ f.left := by
  simp only [flatMapOverVertexEquiv, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
  rfl

/-- Restricting the parameter of a map into the flat mapping object restricts its transpose. -/
theorem flatMapOverEquiv_comp_parameter {S : SSet.{u}} {K L : SSet.{u}}
    (X Y : MarkedSSetOver S) (a : L ⟶ K) (h : K ⟶ (flatMapOver X Y : SSet.{u})) :
    (flatMapOverEquiv L X Y (a ≫ h)).1 =
      flat.map a ▷ X.left ≫ (flatMapOverEquiv K X Y h).1 := by
  have ha : (flatHomEquiv L (markedMapOver X Y)).symm (a ≫ h) =
      flat.map a ≫ (flatHomEquiv K (markedMapOver X Y)).symm h := hom_ext rfl
  change (β_ X.left (flat.obj L)).inv ≫
      (markedMapOverEquiv X Y _ ((flatHomEquiv L _).symm (a ≫ h))).1 ≫ 𝟙 _ =
    flat.map a ▷ X.left ≫ (β_ X.left (flat.obj K)).inv ≫
      (markedMapOverEquiv X Y _ ((flatHomEquiv K _).symm h)).1 ≫ 𝟙 _
  rw [ha, markedMapOverEquiv_comp, BraidedCategory.braiding_inv_naturality_left_assoc, Category.assoc]

/-- Two marked slice maps are strongly homotopic if their vertices lie in the image
of a weakly contractible Kan complex mapping into the flat mapping object. -/
def StronglyHomotopic {S : SSet.{u}} {X Y : MarkedSSetOver S} (f g : X ⟶ Y) : Prop :=
  ∃ (K : SSet.{u}) (_ : K.KanComplex) (_ : HigherToposTheory.IsWeaklyContractible K)
    (k : K ⟶ (flatMapOver X Y : SSet.{u})) (x y : (Δ[0] : SSet.{u}) ⟶ K),
    x ≫ k = flatMapOverVertexEquiv X Y f ∧ y ≫ k = flatMapOverVertexEquiv X Y g

private theorem coherentIso_lift_vertices {K : SSet.{u}} [K.KanComplex]
    (hK : HigherToposTheory.IsWeaklyContractible K) (x y : (Δ[0] : SSet.{u}) ⟶ K) :
    ∃ (k : coherentIso.{u} ⟶ K), SSet.const coherentIso.x₀ ≫ k = x ∧
      SSet.const coherentIso.x₁ ≫ k = y := by
  let i : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.hom.edge
  have : Mono i := anodyneExtensions_le_monomorphisms _ anodyneExtensions_coherentIso_forwardEdge
  let b := boundaryOneOfVertices (SSet.yonedaEquiv x) (SSet.yonedaEquiv y)
  let sq : CommSq b ((boundary 1).ι ≫ i) (terminal.from K) (terminal.from coherentIso.{u}) :=
    ⟨terminal.hom_ext _ _⟩
  have h := (LeanFormalizations.Quasicategories.isWeaklyContractible_iff_rlp_monomorphisms K).1
    ((HigherToposTheory.isWeaklyContractible_iff_shared K).1 hK)
  obtain ⟨l⟩ := ((h _ inferInstance).sq_hasLift sq).exists_lift
  refine ⟨l.l, ?_, ?_⟩
  · have hl := congrArg (fun h : (∂Δ[1] : SSet.{u}) ⟶ K ↦ boundary.ι (1 : Fin 2) ≫ h)
      l.fac_left
    rw [boundaryOneOfVertices_face, ← Category.assoc, reassoc_of% (boundary.ι_ι (1 : Fin 2))] at hl
    rw [show stdSimplex.δ (1 : Fin 2) ≫ i = SSet.const coherentIso.x₀ by
      change stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm coherentIso.hom.edge = _
      rw [coherentIso.hom.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]] at hl
    exact hl
  · have hl := congrArg (fun h : (∂Δ[1] : SSet.{u}) ⟶ K ↦ boundary.ι (0 : Fin 2) ≫ h)
      l.fac_left
    rw [boundaryOneOfVertices_face, ← Category.assoc, reassoc_of% (boundary.ι_ι (0 : Fin 2))] at hl
    rw [show stdSimplex.δ (0 : Fin 2) ≫ i = SSet.const coherentIso.x₁ by
      change stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm coherentIso.hom.edge = _
      rw [coherentIso.hom.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]] at hl
    exact hl

/-- Strong homotopies can be parametrized by the walking coherent isomorphism,
with the given maps at its two named endpoints. -/
theorem stronglyHomotopic_iff_coherentIso {S : SSet.{u}} {X Y : MarkedSSetOver S}
    (f g : X ⟶ Y) : StronglyHomotopic f g ↔
      ∃ (k : coherentIso.{u} ⟶ (flatMapOver X Y : SSet.{u})),
        SSet.const coherentIso.x₀ ≫ k = flatMapOverVertexEquiv X Y f ∧
        SSet.const coherentIso.x₁ ≫ k = flatMapOverVertexEquiv X Y g := by
  constructor
  · rintro ⟨K, hKan, hK, k, x, y, hx, hy⟩
    obtain ⟨l, hl₀, hl₁⟩ := coherentIso_lift_vertices hK x y
    exact ⟨l ≫ k, by rw [← Category.assoc, hl₀, hx], by rw [← Category.assoc, hl₁, hy]⟩
  · rintro ⟨k, h₀, h₁⟩
    let : coherentIso.{u}.KanComplex := (isFibrant_iff _).2
      ((SSet.modelCategoryQuillen.fibration_iff _).2
        (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _
          coherentIso.rlp_terminal_from))
    have hK : HigherToposTheory.IsWeaklyContractible coherentIso.{u} :=
      (HigherToposTheory.isWeaklyContractible_iff_shared _).2
        ((LeanFormalizations.Quasicategories.isWeaklyContractible_iff_rlp_monomorphisms _).2
          coherentIso.rlp_terminal_from)
    exact ⟨coherentIso, inferInstance, hK, k, SSet.const coherentIso.x₀, SSet.const coherentIso.x₁, h₀, h₁⟩

/-- When the flat mapping object is a quasicategory, strong homotopy means that
the corresponding vertices are isomorphic in its homotopy category. This applies
in particular to a naturally marked Cartesian fibration as target. -/
theorem stronglyHomotopic_iff_isomorphic_vertices {S : SSet.{u}} {X Y : MarkedSSetOver S}
    [(flatMapOver X Y : SSet.{u}).Quasicategory] (f g : X ⟶ Y) :
    StronglyHomotopic f g ↔ Nonempty
      (HomotopyCategory.mk (SSet.yonedaEquiv (flatMapOverVertexEquiv X Y f)) ≅
        HomotopyCategory.mk (SSet.yonedaEquiv (flatMapOverVertexEquiv X Y g))) := by
  rw [stronglyHomotopic_iff_coherentIso]
  constructor
  · rintro ⟨k, h₀, h₁⟩
    have eq₀ : k.app _ coherentIso.x₀ = SSet.yonedaEquiv (flatMapOverVertexEquiv X Y f) := by
      simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h₀
    have eq₁ : k.app _ coherentIso.x₁ = SSet.yonedaEquiv (flatMapOverVertexEquiv X Y g) := by
      simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h₁
    rw [← eq₀, ← eq₁]
    let edge := coherentIso.hom.map k
    let inverse := coherentIso.invStructHom.map k
    refine ⟨⟨HomotopyCategory.homMk edge, HomotopyCategory.homMk inverse.inv, ?_, ?_⟩⟩
    · simpa using HomotopyCategory.homMk_comp_homMk inverse.homInvId
    · simpa using HomotopyCategory.homMk_comp_homMk inverse.invHomId
  · rintro ⟨e⟩
    obtain ⟨k, eq₀, eq₁⟩ := LeanFormalizations.Quasicategories.exists_coherentIso_of_isomorphic_vertices e
    refine ⟨k, SSet.yonedaEquiv.injective ?_, SSet.yonedaEquiv.injective ?_⟩
    · simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using eq₀
    · simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using eq₁

end HigherToposTheory.MarkedSSet

module

public import HigherToposTheory.Chapter3.CartesianEquivalences
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import LeanFormalizations.Quasicategories.CartesianInverseEdges

/-!
# Marking a fiberwise equivalence

In the proof of HTT Proposition 3.1.3.7(1), the extra marking on the finite detector
does not change the sharp mapping space into a naturally marked Cartesian fibration.
The comparison applies to any edge with inverse triangles in a source over a vertex.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

private theorem isCartesianEdge_comp_of_const {A Z S : SSet.{u}} {p : Z ⟶ S}
    (hp : IsCartesianFibration p) (s : (Δ[0] : SSet.{u}) ⟶ S) {f : A ⟶ Z}
    (hf : f ≫ p = stdSimplex.isTerminalObj₀.from A ≫ s)
    (e : (Δ[1] : SSet.{u}) ⟶ A)
    (he : Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct) :
    IsCartesianEdge p (e ≫ f) := by
  have : InnerFibration p := hp.innerFibration
  let F := pullback.lift f (stdSimplex.isTerminalObj₀.from A) hf
  have hF : IsCartesianEdge (pullback.snd p s) (e ≫ F) := by
    rw [isCartesianEdge_iff_shared]
    exact LeanFormalizations.Quasicategories.isCartesianEdge_of_invStruct _ _
      ⟨(he.some.map F).ofEq (by
        rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, SSet.yonedaEquiv_comp])⟩
  have h := (isLocallyCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p s) _).1
    hF.isLocallyCartesianEdge
  rw [Category.assoc, pullback.lift_fst] at h
  exact hp.isCartesianEdge_of_isLocallyCartesianEdge h

private def extendProductMarking {A Z S : SSet.{u}} {p : Z ⟶ S}
    (hp : IsCartesianFibration p) (s : (Δ[0] : SSet.{u}) ⟶ S)
    (e : (Δ[1] : SSet.{u}) ⟶ A)
    (he : Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct)
    {T : MarkedSSet.{u}} (φ : flat.obj A ⊗ T ⟶ natural p hp)
    (hφ : φ.hom ≫ p = fst A T.obj ≫ stdSimplex.isTerminalObj₀.from A ≫ s) :
    ofEdges A {e} ⊗ T ⟶ natural p hp where
  hom := φ.hom
  map_mem {g} hg := by
    let f : A ⊗ T.obj ⟶ Z := φ.hom
    let g' : (Δ[1] : SSet.{u}) ⟶ A ⊗ T.obj := g
    have hf : f ≫ p = fst A T.obj ≫ stdSimplex.isTerminalObj₀.from A ≫ s := hφ
    obtain ⟨hA, hT⟩ := (mem_tensorObj_marked_iff (ofEdges A {e}) T g).1 hg
    rcases hA with hA | hA
    · have heq : g' ≫ fst A T.obj = e := hA
      let k := g' ≫ snd A T.obj
      -- Move along e at the source of k, then along k at the target of e.
      let τ : (Δ[2] : SSet.{u}) ⟶ A ⊗ T.obj :=
        lift (stdSimplex.σ 1 ≫ e) (stdSimplex.σ 0 ≫ k)
      let j : A ⟶ A ⊗ T.obj :=
        lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A ≫ stdSimplex.δ 1 ≫ k)
      have hδ₀σ₁ : stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
          stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) :=
        CosimplicialObject.δ_comp_σ_of_le stdSimplex (i := 0) (j := 0) (by decide)
      have hδ₁σ₁ : stdSimplex.δ.{u} (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ :=
        CosimplicialObject.δ_comp_σ_self' stdSimplex rfl
      have hδ₂σ₁ : stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ :=
        CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl
      have hfirst : stdSimplex.δ 2 ≫ τ = e ≫ j := by
        have h : e ≫ stdSimplex.isTerminalObj₀.from A = stdSimplex.σ (0 : Fin 1) :=
          stdSimplex.isTerminalObj₀.hom_ext _ _
        simp only [τ, j, comp_lift, ← Category.assoc, hδ₂σ₁, Category.id_comp,
          stdSimplex_δ_two_comp_σ_zero, h, Category.comp_id]
      have hlong : stdSimplex.δ 1 ≫ τ = g' := by
        simp only [τ, comp_lift, ← Category.assoc, hδ₁σ₁, stdSimplex_δ_one_comp_σ_zero,
          Category.id_comp, k, ← heq]
        rw [← comp_lift, lift_fst_snd, Category.comp_id]
      have hlast : stdSimplex.δ 0 ≫ τ =
          lift (stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) ≫ e) k := by
        simp only [τ, comp_lift, ← Category.assoc, hδ₀σ₁, stdSimplex_δ_zero_comp_σ_zero,
          Category.id_comp]
      have hcFirst : IsCartesianEdge p (stdSimplex.δ 2 ≫ τ ≫ f) := by
        rw [← Category.assoc, hfirst, Category.assoc]
        apply isCartesianEdge_comp_of_const hp s _ e he
        simp [Category.assoc, hf, j]
      have hcLast : IsCartesianEdge p (stdSimplex.δ 0 ≫ τ ≫ f) := by
        rw [← Category.assoc, hlast]
        apply (mem_natural_marked_iff hp _).1 (φ.map_mem ?_)
        apply (mem_tensorObj_marked_iff (flat.obj A) T _).2
        let d := stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) ≫ e
        change lift d k ≫ fst A T.obj ∈ (flat.obj A).marked ∧
          lift d k ≫ snd A T.obj ∈ T.marked
        rw [lift_fst, lift_snd]
        exact ⟨(flat.obj A).comp_vertex_mem _ _, hT⟩
      change IsCartesianEdge p (g' ≫ f)
      rw [← hlong, Category.assoc]
      exact (hp.isCartesianEdge_first_iff_long (τ ≫ f) hcLast).1 hcFirst
    · exact φ.map_mem ((mem_tensorObj_marked_iff (flat.obj A) T g).2 ⟨hA, hT⟩)

/-- Mark the specified edge of a simplicial set lying over a vertex of the base. -/
@[expose]
def markEdgeOverVertex {A S : SSet.{u}} (s : (Δ[0] : SSet.{u}) ⟶ S)
    (e : (Δ[1] : SSet.{u}) ⟶ A) :
    MarkedSSetOver.mk (flat.obj A) (stdSimplex.isTerminalObj₀.from A ≫ s) ⟶
      MarkedSSetOver.mk (ofEdges A {e}) (stdSimplex.isTerminalObj₀.from A ≫ s) :=
  Over.homMk (show flat.obj A ⟶ ofEdges A {e} from
    ⟨𝟙 A, fun {g} h ↦ by
      change g ≫ 𝟙 A ∈ (ofEdges A {e}).marked
      rw [Category.comp_id]
      exact Or.inr h⟩) (hom_ext (Category.id_comp _))

@[simp]
theorem markEdgeOverVertex_left_hom {A S : SSet.{u}} (s : (Δ[0] : SSet.{u}) ⟶ S)
    (e : (Δ[1] : SSet.{u}) ⟶ A) :
    (markEdgeOverVertex s e).left.hom = 𝟙 A := rfl

/-- The marked mapping object into a naturally marked Cartesian fibration is unchanged by
marking an edge with inverse triangles in a source lying over a vertex of the base. -/
theorem isIso_markedMapOverPrecomp_markEdgeOverVertex {A Z S : SSet.{u}} {p : Z ⟶ S}
    (hp : IsCartesianFibration p) (s : (Δ[0] : SSet.{u}) ⟶ S)
    (e : (Δ[1] : SSet.{u}) ⟶ A)
    (he : Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct) :
    IsIso (markedMapOverPrecomp (markEdgeOverVertex s e) (MarkedSSetOver.mk (natural p hp) p)) := by
  let q := stdSimplex.isTerminalObj₀.from A ≫ s
  let X := MarkedSSetOver.mk (flat.obj A) q
  let X' := MarkedSSetOver.mk (ofEdges A {e}) q
  let Y := MarkedSSetOver.mk (natural p hp) p
  let i : X ⟶ X' := markEdgeOverVertex s e
  let r := markedMapOverPrecomp i Y
  change IsIso r
  apply isIso_of_yoneda_map_bijective
  intro T
  have hrest (g : T ⟶ markedMapOver X' Y) :
      (markedMapOverEquiv X Y T (g ≫ r)).1.hom =
        (markedMapOverEquiv X' Y T g).1.hom := by
    rw [markedMapOverEquiv_comp_precomp, comp_hom, whiskerRight_hom]
    let f : A ⊗ T.obj ⟶ Z := (markedMapOverEquiv X' Y T g).1.hom
    change (markEdgeOverVertex s e).left.hom ▷ T.obj ≫ f = f
    calc
      (markEdgeOverVertex s e).left.hom ▷ T.obj ≫ f = 𝟙 A ▷ T.obj ≫ f :=
        congrArg (fun h : A ⟶ A ↦ (h ▷ T.obj) ≫ f) (markEdgeOverVertex_left_hom s e)
      _ = f := by rw [id_whiskerRight, Category.id_comp]
  constructor
  · intro g h hgh
    apply (markedMapOverEquiv X' Y T).injective
    apply Subtype.ext
    apply hom_ext
    exact (hrest g).symm.trans ((congrArg (fun a ↦
      (markedMapOverEquiv X Y T a).1.hom) hgh).trans (hrest h))
  · intro g
    let φ := markedMapOverEquiv X Y T g
    have hφ : φ.1.hom ≫ p = fst A T.obj ≫ stdSimplex.isTerminalObj₀.from A ≫ s :=
      congrArg Hom.hom φ.2
    let ψ := extendProductMarking hp s e he φ.1 hφ
    have hψ : ψ ≫ Y.hom = fst X'.left T ≫ X'.hom := hom_ext hφ
    refine ⟨(markedMapOverEquiv X' Y T).symm ⟨ψ, hψ⟩, ?_⟩
    apply (markedMapOverEquiv X Y T).injective
    apply Subtype.ext
    apply hom_ext
    rw [hrest, Equiv.apply_symm_apply]
    rfl

/-- The marking generator used in HTT Proposition 3.1.3.7(1) is a Cartesian equivalence
as soon as its distinguished edge has inverse triangles. -/
theorem isCartesianEquivalence_markEdgeOverVertex {A S : SSet.{u}}
    (s : (Δ[0] : SSet.{u}) ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ A)
    (he : Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct) :
    IsCartesianEquivalence (markEdgeOverVertex s e) := by
  intro Z p hp
  let r := markedMapOverPrecomp (markEdgeOverVertex s e) (MarkedSSetOver.mk (natural p hp) p)
  let : IsIso r := isIso_markedMapOverPrecomp_markEdgeOverVertex hp s e he
  let : IsIso (forget.map r) := inferInstance
  exact SimplicialMap.IsCategoricalEquivalence.of_isIso (forget.map r)

private noncomputable def mapMarkedCore {M N : MarkedSSet.{u}} (f : M ⟶ N) :
    (markedCore M : SSet.{u}) ⟶ (markedCore N : SSet.{u}) :=
  sharpHomEquivMarkedCore _ _
    ((sharpHomEquivMarkedCore _ _).symm (𝟙 (markedCore M : SSet.{u})) ≫ f)

@[reassoc]
private theorem mapMarkedCore_ι {M N : MarkedSSet.{u}} (f : M ⟶ N) :
    mapMarkedCore f ≫ (markedCore N).ι = (markedCore M).ι ≫ f.hom := by
  let g := (sharpHomEquivMarkedCore _ _).symm (𝟙 (markedCore M : SSet.{u})) ≫ f
  change SSet.Subcomplex.lift g.hom (range_le_markedCore g) ≫ (markedCore N).ι = _
  rw [SSet.Subcomplex.lift_ι]
  change ((𝟙 (markedCore M : SSet.{u})) ≫ (markedCore M).ι) ≫ f.hom = _
  rw [Category.id_comp]

section

variable {A Z S : SSet.{u}} {p : Z ⟶ S} (hp : IsCartesianFibration p)
  (s : (Δ[0] : SSet.{u}) ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ A)

local notation "A₀" => MarkedSSetOver.mk (flat.obj A) (stdSimplex.isTerminalObj₀.from A ≫ s)
local notation "A₁" => MarkedSSetOver.mk (ofEdges A (Set.singleton e)) (stdSimplex.isTerminalObj₀.from A ≫ s)
local notation "Z♮" => MarkedSSetOver.mk (natural p hp) p

/-- The sharp mapping-space comparison for the additional marking in HTT
Proposition 3.1.3.7(1), with the inverse triangles supplied on the distinguished edge. -/
noncomputable def sharpMapOverIso_markEdgeOverVertex
    (he : Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct) :
    (sharpMapOver A₁ Z♮ : SSet.{u}) ≅ (sharpMapOver A₀ Z♮ : SSet.{u}) := by
  letI := isIso_markedMapOverPrecomp_markEdgeOverVertex hp s e he
  let M := markedMapOver A₁ Z♮
  let N := markedMapOver A₀ Z♮
  let r : M ≅ N := asIso (markedMapOverPrecomp (markEdgeOverVertex s e) Z♮)
  change (markedCore M : SSet.{u}) ≅ (markedCore N : SSet.{u})
  refine ⟨mapMarkedCore r.hom, mapMarkedCore r.inv, ?_, ?_⟩
  · apply (cancel_mono (markedCore M).ι).1
    rw [Category.assoc, mapMarkedCore_ι, mapMarkedCore_ι_assoc, ← comp_hom, r.hom_inv_id,
      id_hom, Category.comp_id, Category.id_comp]
  · apply (cancel_mono (markedCore N).ι).1
    rw [Category.assoc, mapMarkedCore_ι, mapMarkedCore_ι_assoc, ← comp_hom, r.inv_hom_id,
      id_hom, Category.comp_id, Category.id_comp]

/-- The sharp comparison restricts actual precomposition on the flat mapping space. -/
@[reassoc]
theorem sharpMapOverIso_markEdgeOverVertex_hom_ι
    (he : Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct) :
    (sharpMapOverIso_markEdgeOverVertex hp s e he).hom ≫ (sharpMapOver A₀ Z♮).ι =
      (sharpMapOver A₁ Z♮).ι ≫ flatMapOverPrecomp (markEdgeOverVertex s e) Z♮ :=
  mapMarkedCore_ι _

end

end HigherToposTheory.MarkedSSet

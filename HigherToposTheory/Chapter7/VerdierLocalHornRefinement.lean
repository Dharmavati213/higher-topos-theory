module

public import HigherToposTheory.Chapter7.HypercoverLocalHornRefinement
public import HigherToposTheory.Chapter7.VerdierRelativeLifting
import all HigherToposTheory.Chapter1.SimplicialMappingPathComparison
import LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration

/-!
# Relative horn refinement for locally fibrant coefficients

Covering-sieve horn lifts of the two coefficients give covering-sieve horn lifts of the
actual mapping-path projection. A finite anodyne parameter can therefore be extended at
one common bounded split stage, with both homotopy endpoints and the entire fixed side
specified. This is the anodyne-parameter part of the relative lifting mechanism in
[Dugger–Hollander–Isaksen, Proposition 5.6](https://doi.org/10.1017/S0305004103007175).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint curry_arrowEndpoint endpointPair
  endpointInclusion discreteEndpoint discreteEndpoint_whisker_endpointInclusion)
open scoped Simplicial

universe u

namespace HigherToposTheory.VerdierRelativeLifting

open StrictLocalLifting HypercoverFiniteRefinement BoundedSplitHypercover

noncomputable section

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
  {F G : Cᵒᵖ ⥤ SSet.{u}}

private theorem localPathSections (hG : LocalHornLifts J (terminal.from G))
    {A B : SSet.{u}} [B.Finite] {i : A ⟶ B} (hi : anodyneExtensions i)
    {T : C} (p : A ⟶ SimplicialMappingPath.paths (G.obj (op T)))
    (l r : B ⟶ G.obj (op T))
    (hl : p ≫ arrowEndpoint _ 0 = i ≫ l) (hr : p ≫ arrowEndpoint _ 1 = i ≫ r) :
    ∃ S ∈ J T, ∀ ⦃V : C⦄ (g : V ⟶ T), S g →
      ∃ t : B ⟶ SimplicialMappingPath.paths (G.obj (op V)),
        i ≫ t = p ≫ (ihom Δ[1]).map (G.map g.op) ∧
        t ≫ arrowEndpoint _ 0 = l ≫ G.map g.op ∧
        t ≫ arrowEndpoint _ 1 = r ≫ G.map g.op := by
  let e := SimplicialMappingPath.endpointFamily l r
  let Q := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u})
    endpointInclusion.{u} i
  have hQ : anodyneExtensions Q.ι := anodyneExtensions_pushoutObjObjι Q hi
  let : Mono Q.ι := (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1 hQ |>.1
  let : (((curriedTensor SSet.{u}).obj Δ[1]).obj B).Finite :=
    inferInstanceAs (((Δ[1] : SSet.{u}) ⊗ B).Finite)
  let : Q.pt.Finite := SSet.finite_of_mono Q.ι
  have w : endpointInclusion ▷ A ≫ uncurry p = endpointPair.{u} ◁ i ≫ e := by
    rw [SimplicialMappingPath.bothBoundary, hl, hr, SimplicialMappingPath.endpointFamily_pre]
  let a : Q.pt ⟶ G.obj (op T) := Q.isPushout.desc (uncurry p) e w
  let hterm := IsTerminal.isTerminalObj ((evaluation Cᵒᵖ SSet.{u}).obj (op T)) _
    (terminalIsTerminal (C := Cᵒᵖ ⥤ SSet.{u}))
  obtain ⟨S, hS, h⟩ := (locallyLift_iff_exists J Q.ι (terminal.from G)).1
    (localLift_finite_anodyne J hG Q.ι hQ) T a (hterm.from _) (hterm.hom_ext _ _)
  refine ⟨S, hS, fun V g hg ↦ ?_⟩
  obtain ⟨d, hd, _⟩ := h g hg
  have hA : ((Δ[1] : SSet.{u}) ◁ i) ≫ d = uncurry p ≫ G.map g.op := by
    rw [← show Q.inl ≫ Q.ι = (Δ[1] : SSet.{u}) ◁ i from Q.inl_ι,
      Category.assoc, hd, ← Category.assoc, Q.isPushout.inl_desc]
  have hE : endpointInclusion ▷ B ≫ d = e ≫ G.map g.op := by
    rw [← show Q.inr ≫ Q.ι = endpointInclusion ▷ B from Q.inr_ι,
      Category.assoc, hd, ← Category.assoc, Q.isPushout.inr_desc]
  refine ⟨curry d, ?_, ?_, ?_⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right, hA]
  · have h := congrArg (discreteEndpoint false B ≫ ·) hE
    simp only [e, ← Category.assoc, discreteEndpoint_whisker_endpointInclusion,
      SimplicialMappingPath.endpointFamily_false] at h
    rw [curry_arrowEndpoint]
    exact h
  · have h := congrArg (discreteEndpoint true B ≫ ·) hE
    simp only [e, ← Category.assoc, discreteEndpoint_whisker_endpointInclusion,
      SimplicialMappingPath.endpointFamily_true] at h
    rw [curry_arrowEndpoint]
    exact h

/-- The actual mapping-path projection is a local fibration for locally fibrant coefficients. -/
theorem localHornLifts_pathTarget (f : F ⟶ G)
    (hF : LocalHornLifts J (terminal.from F)) (hG : LocalHornLifts J (terminal.from G)) :
    LocalHornLifts J (pathTarget f) := by
  intro n k
  let i := (SSet.horn (n + 1) k).ι
  change LocallyLift J i (pathTarget f)
  rw [locallyLift_iff]
  intro T a b w
  let hterm := IsTerminal.isTerminalObj ((evaluation Cᵒᵖ SSet.{u}).obj (op T)) _
    (terminalIsTerminal (C := Cᵒᵖ ⥤ SSet.{u}))
  have hS := (locallyLift_iff J i (terminal.from F)).1 (hF n k) T
    (a ≫ (pathSource f).app (op T)) (hterm.from _) (hterm.hom_ext _ _)
  refine J.transitive hS _ ?_
  intro V g hg
  obtain ⟨x, hx, _⟩ := hg
  let aV : _ ⟶ SimplicialMappingPath.obj (f.app (op V)) := a ≫ (mappingPath f).map g.op
  let bV := b ≫ G.map g.op
  have hxV : i ≫ x = aV ≫ (pathSource f).app (op V) := by
    rw [hx, Category.assoc, ← (pathSource f).naturality, ← Category.assoc]
    rfl
  have wV : i ≫ bV = aV ≫ (pathTarget f).app (op V) := by
    rw [← Category.assoc, w, Category.assoc, ← (pathTarget f).naturality, ← Category.assoc]
    rfl
  let pV := aV ≫ SimplicialMappingPath.path (f.app (op V))
  have hp0 : pV ≫ arrowEndpoint _ 0 = i ≫ x ≫ f.app (op V) := by
    dsimp only [pV]
    rw [Category.assoc, SimplicialMappingPath.path_initial, ← Category.assoc]
    exact congrArg (· ≫ f.app (op V)) hxV.symm
  have hp1 : pV ≫ arrowEndpoint _ 1 = i ≫ bV := by
    exact (Category.assoc _ _ _).trans wV.symm
  obtain ⟨R, hR, ht⟩ := localPathSections J hG (anodyneExtensions.horn_ι k)
    pV (x ≫ f.app (op V)) bV hp0 hp1
  refine J.superset_covering ?_ hR
  intro D d hd
  obtain ⟨t, hta, ht0, ht1⟩ := ht d hd
  have htx : t ≫ arrowEndpoint _ 0 = (x ≫ F.map d.op) ≫ f.app (op D) := by
    rw [ht0, Category.assoc, ← f.naturality, ← Category.assoc]
  let s : Δ[n + 1] ⟶ SimplicialMappingPath.obj (f.app (op D)) :=
    pullback.lift t (x ≫ F.map d.op) htx
  refine ⟨s, ?_, ?_⟩
  · change i ≫ s = a ≫ (mappingPath f).map (d ≫ g).op
    rw [op_comp, Functor.map_comp, ← Category.assoc]
    apply pullback.hom_ext
    · change (i ≫ s) ≫ (pathCoordinate f).app (op D) =
        (aV ≫ (mappingPath f).map d.op) ≫ (pathCoordinate f).app (op D)
      erw [Category.assoc, Category.assoc aV, (pathCoordinate f).naturality]
      change i ≫ (s ≫ SimplicialMappingPath.path (f.app (op D))) = _
      rw [pullback.lift_fst, hta]
      exact Category.assoc _ _ _
    · change (i ≫ s) ≫ (pathSource f).app (op D) =
        (aV ≫ (mappingPath f).map d.op) ≫ (pathSource f).app (op D)
      erw [Category.assoc, Category.assoc aV, (pathSource f).naturality]
      change i ≫ (s ≫ SimplicialMappingPath.source (f.app (op D))) = _
      rw [pullback.lift_snd, ← Category.assoc, hxV]
      exact Category.assoc _ _ _
  · change s ≫ (SimplicialMappingPath.path (f.app (op D)) ≫ arrowEndpoint _ 1) =
      b ≫ G.map (d ≫ g).op
    rw [← Category.assoc, pullback.lift_fst, ht1, op_comp, G.map_comp, Category.assoc]

variable {U : Cᵒᵖ ⥤ SSet.{u}} {X : C} {K L : SSet.{u}} {i : K ⟶ L}

/-- For locally fibrant coefficients, a finite anodyne parameter admits one bounded split
refinement with the prescribed restriction, both homotopy ends, and the entire fixed side. -/
theorem exists_common_representative_relativeHornLift [Mono i] [L.Finite]
    (p : U ⟶ representableSSet X) (hp : StrictLocalAcyclic J p)
    (f : F ⟶ G) (hF : LocalHornLifts J (terminal.from F)) (hG : LocalHornLifts J (terminal.from G))
    (hi : anodyneExtensions i) (a : presheafTensor U K ⟶ F) (b : presheafTensor U L ⟶ G)
    (w : a ≫ f = presheafTensorMapRight U i ≫ b)
    {n : ℕ} (V : Fin n → (Cᵒᵖ ⥤ SSet.{u})) (q : ∀ k, V k ⟶ representableSSet X)
    (hq : ∀ k, StrictLocalAcyclic J (q k)) :
    ∃ (j : Index J X) (r : family J X j ⟶ U)
      (ℓ : presheafTensor (family J X j) L ⟶ F)
      (H : presheafTensor (family J X j) (relativeCylinder i) ⟶ G),
      r ≫ p = j.val.aug ∧
      presheafTensorMapRight (family J X j) i ≫ ℓ = presheafTensorMapLeft r K ≫ a ∧
      presheafTensorMapRight (family J X j) (initialEnd i) ≫ H = ℓ ≫ f ∧
      presheafTensorMapRight (family J X j) (terminalEnd i) ≫ H = presheafTensorMapLeft r L ≫ b ∧
      presheafTensorMapRight (family J X j) (fixedSide i) ≫ H = presheafTensorMapLeft r K ≫ a ≫ f ∧
      ∀ k, ∃ v : family J X j ⟶ V k, v ≫ q k = j.val.aug := by
  have hpw : (a ≫ pathInclusion f) ≫ pathTarget f = presheafTensorMapRight U i ≫ b := by
    rw [Category.assoc, pathInclusion_target, w]
  obtain ⟨j, r, t, hr, ht, hb, hv⟩ := exists_common_representative_anodyne_lift J p hp hi
    (localHornLifts_pathTarget J f hF hG) (a ≫ pathInclusion f) b hpw V q hq
  obtain ⟨ℓ, H, hℓ, h₀, h₁, hK⟩ := exists_relativeLift_of_path i
    (presheafTensorMapLeft r K ≫ a) (presheafTensorMapLeft r L ≫ b) t
    (by simpa only [Category.assoc] using ht) hb
  exact ⟨j, r, ℓ, H, hr, hℓ, h₀, h₁, by simpa only [Category.assoc] using hK, hv⟩

end

end HigherToposTheory.VerdierRelativeLifting

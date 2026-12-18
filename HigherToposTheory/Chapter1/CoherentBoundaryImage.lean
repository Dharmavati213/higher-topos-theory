module

public import HigherToposTheory.Chapter1.CoherentRealization
public import LeanFormalizations.Quasicategories.SimplicialNerve.HornThickening.Basic
import all LeanFormalizations.Quasicategories.SimplicialNerve.HornThickening.Gluing

/-!
# The image of coherent simplex-boundary realization

A chain of paths omitting one vertex lifts from that face of the boundary.
If the chain passes through a fixed interior vertex, its two halves lift from
faces and compose. The coface lifts and splitting use the Tau Ceti contributors'
Apache-2.0 horn gluing proof, imported from the shared library. See
[the original proof](https://github.com/TauCetiProject/TauCeti/blob/38562b7210f11a7569af0bf99309755482b1108c/TauCeti/AlgebraicTopology/SimplicialNerve/HornThickening/Gluing.lean).
This gives the image statement
needed for the reverse implication of HTT Proposition 2.3.4.18
(April 2017 edition, printed p. 113).
-/

public section

open CategoryTheory EnrichedCategory Opposite SSet
open scoped Simplicial
open TauCeti.HornThickening (Arr arrMap arrMap_comp
  exists_arrMap_δF_eq exists_comp_eq fst_le_of_mem_paths le_snd_of_mem_paths monotone_paths paths)

universe u

namespace HigherToposTheory

noncomputable section

/-- The actual coherent boundary inclusion, with target expressed as an ordinal thickening. -/
@[expose]
def coherentBoundaryToThickening (m : ℕ) :
    coherentRealization.obj (∂Δ[m + 1] : SSet.{u}) ⟶ cosimplicialThickening.obj ⦋m + 1⦌ :=
  coherentRealization.map (boundary (m + 1)).ι ≫
    coherentRealizationStdSimplexIso.hom.app ⦋m + 1⦌

/-- The actual coherent boundary inclusion retains the ordinal label of each vertex. -/
theorem coherentBoundaryToThickening_obj_label (m : ℕ)
    (a : coherentRealization.obj (∂Δ[m + 1] : SSet.{u})) :
    ((coherentBoundaryToThickening m).obj a).as.down =
      (coherentRealizationObjectsIso.hom.app (∂Δ[m + 1] : SSet.{u}) a).val 0 := by
  let j : (∂Δ[m + 1] : SSet.{u}) ⟶ Δ[m + 1] := (boundary (m + 1)).ι
  have h := coherentRealizationObjectsIso.{u}.hom.naturality_apply j a
  change coherentRealizationObjectsIso.hom.app (Δ[m + 1]) ((coherentRealization.map j).obj a) =
    j.app (op ⦋0⦌) (coherentRealizationObjectsIso.hom.app (∂Δ[m + 1]) a) at h
  rw [coherentRealizationObjectsIso_stdSimplex] at h
  exact congrArg (fun x : (Δ[m + 1] : SSet.{u}) _⦋0⦌ ↦ x 0) h

private theorem coherentBoundaryToThickening_objects_injective (m : ℕ) :
    Function.Injective (coherentBoundaryToThickening.{u} m).obj := by
  let j : (∂Δ[m + 1] : SSet.{u}) ⟶ Δ[m + 1] := (boundary (m + 1)).ι
  let e := coherentRealizationObjectsIso.{u}
  intro a b h
  have h' : (coherentRealization.map j).obj a = (coherentRealization.map j).obj b := by
    apply injective_of_mono (simplicialCategoryObjects.map
      (coherentRealizationStdSimplexIso.hom.app ⦋m + 1⦌))
    exact h
  apply injective_of_mono (e.hom.app (∂Δ[m + 1]))
  apply Subtype.val_injective
  have w (x : coherentRealization.obj (∂Δ[m + 1] : SSet.{u})) :
      j.app (op ⦋0⦌) (e.hom.app (∂Δ[m + 1]) x) =
        e.hom.app (Δ[m + 1]) ((coherentRealization.map j).obj x) :=
    (e.hom.naturality_apply j x).symm
  change j.app _ (e.hom.app _ a) = j.app _ (e.hom.app _ b)
  rw [w, w, h']

private theorem face_to_boundary_to_thickening {m : ℕ} (j : Fin (m + 2)) :
    coherentRealizationStdSimplexIso.{u}.inv.app ⦋m⦌ ≫ coherentRealization.map (boundary.ι j) ≫
      coherentBoundaryToThickening m = cosimplicialThickening.map (SimplexCategory.δ j) := by
  rw [coherentBoundaryToThickening, ← Category.assoc (coherentRealization.map (boundary.ι j)),
    ← coherentRealization.map_comp, boundary.ι_ι]
  change _ ≫ (SSet.stdSimplex ⋙ coherentRealization).map (SimplexCategory.δ j) ≫
    coherentRealizationStdSimplexIso.hom.app ⦋m + 1⦌ = _
  rw [coherentRealizationStdSimplexIso.hom.naturality, ← Category.assoc,
    Iso.inv_hom_id_app, Category.id_comp]

private theorem coherentBoundary_lift_of_omits {m : ℕ} {q : SimplexCategoryᵒᵖ} (j : Fin (m + 2))
    (s : Arr (cosimplicialThickening.{u}.obj ⦋m + 1⦌) q)
    (hs : ∀ t, ULift.up j ∉ paths s t) :
    s ∈ Set.range (arrMap (q := q) (coherentBoundaryToThickening m)) := by
  obtain ⟨w, hw⟩ := exists_arrMap_δF_eq j s hs
  let e := coherentRealizationStdSimplexIso.{u}.inv.app ⦋m⦌
  let f := coherentRealization.map (boundary.ι j)
  let g := coherentBoundaryToThickening.{u} m
  have he : (e ≫ f) ≫ g = cosimplicialThickening.map (SimplexCategory.δ j) :=
    (Category.assoc e f g).trans (face_to_boundary_to_thickening j)
  exact ⟨arrMap (e ≫ f) w, (congrArg (fun F ↦ arrMap F w) he).trans hw⟩

private theorem coherentBoundary_lift {m : ℕ} {q : SimplexCategoryᵒᵖ}
    {x y : ULift.{u} (Fin (m + 2))}
    (s : (SimplicialThickening.mk x ⟶[SSet.{u}] SimplicialThickening.mk y).obj q)
    (hs : s ∈ (TauCeti.hornHom ⊥ x y).obj q) :
    (⟨.mk x, .mk y, s⟩ : Arr (cosimplicialThickening.{u}.obj ⦋m + 1⦌) q) ∈
      Set.range (arrMap (q := q) (coherentBoundaryToThickening m)) := by
  let p : Arr (cosimplicialThickening.{u}.obj ⦋m + 1⦌) q := ⟨.mk x, .mk y, s⟩
  change p ∈ _
  by_cases hx : x = ⊥
  · by_cases hy : y = ⊤
    · subst x y
      rw [TauCeti.hornHom_bot_top, TauCeti.mem_hornPaths_iff] at hs
      rcases hs with ⟨k, _, _, _, hk⟩ | ⟨k, hk₀, hk₁, hk⟩
      · exact coherentBoundary_lift_of_omits k.down p
          (fun t ht ↦ hk (monotone_paths p (Fin.le_last t) ht))
      · obtain ⟨a, b, hab, hak, hcomp⟩ := exists_comp_eq p (k := k)
          (fun t ↦ monotone_paths p (Fin.zero_le t) hk)
        obtain ⟨a', ha'⟩ := coherentBoundary_lift_of_omits (Fin.last _) a
          (fun _ ht ↦ (not_le.2 hk₁) ((le_snd_of_mem_paths ht).trans_eq hak))
        obtain ⟨b', hb'⟩ := coherentBoundary_lift_of_omits 0 b (fun _ ht ↦ by
          have h := fst_le_of_mem_paths ht
          rw [← hab, hak] at h
          exact not_le.2 hk₀ h)
        have hw : a'.2.1 = b'.1 := coherentBoundaryToThickening_objects_injective m
          ((congrArg (fun z ↦ z.2.1) ha').trans (hab.trans (congrArg Sigma.fst hb').symm))
        exact ⟨Arr.comp a' b', (arrMap_comp _ hw).trans ((congrArg₂ Arr.comp ha' hb').trans hcomp)⟩
    · exact coherentBoundary_lift_of_omits (Fin.last _) p
        (fun _ ht ↦ hy (top_le_iff.1 (le_snd_of_mem_paths ht)))
  · exact coherentBoundary_lift_of_omits 0 p
      (fun _ ht ↦ hx (le_bot_iff.1 (fst_le_of_mem_paths ht)))

/-- Every simplex of the boundary path subcomplex has a preimage in the actual
coherent Hom. Here `TauCeti.hornHom ⊥` is the whole ordinal Hom away from the
extreme endpoints. At those endpoints it consists of chains for which some
interior vertex is either in all paths or in none of them. -/
theorem coherentBoundaryToThickening_hornHom_le_range (m : ℕ)
    (a b : coherentRealization.obj (∂Δ[m + 1] : SSet.{u})) :
    TauCeti.hornHom ⊥ ((coherentBoundaryToThickening m).obj a).as
        ((coherentBoundaryToThickening m).obj b).as ≤
      Subcomplex.range ((coherentBoundaryToThickening m).map a b) := by
  intro q s hs
  obtain ⟨⟨a', b', t⟩, ht⟩ := coherentBoundary_lift s hs
  have ha : a' = a := coherentBoundaryToThickening_objects_injective m (congrArg Sigma.fst ht)
  have hb : b' = b := coherentBoundaryToThickening_objects_injective m (congrArg (fun z ↦ z.2.1) ht)
  subst a' b'
  exact ⟨t, Arr.mk_injective ht⟩

end

end HigherToposTheory

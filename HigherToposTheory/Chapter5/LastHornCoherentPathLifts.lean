module

public import HigherToposTheory.Chapter1.CoherentRealization
public import LeanFormalizations.Quasicategories.SimplicialNerve.HornThickening.Basic
import all LeanFormalizations.Quasicategories.SimplicialNerve.HornThickening.Gluing

/-!
# Lifting path chains to the coherent realization of the last horn

A path chain omitting a vertex other than the last lifts through the corresponding
coface. A chain passing through a fixed earlier interior vertex splits into two
chains that lift through the penultimate and first cofaces. The common ordinal
endpoint determines the same coherent vertex for both lifts.

This supplies the corresponding inclusions into the actual coherent hom image
for HTT Proposition 5.3.1.15 (April 2017 edition, printed p. 385). The object
comparison and lifting argument follow the Book's coherent boundary comparison.
They use the Tau Ceti contributors' Apache-2.0 splitting and coface lemmas from
[the horn gluing proof](https://github.com/TauCetiProject/TauCeti/blob/38562b7210f11a7569af0bf99309755482b1108c/TauCeti/AlgebraicTopology/SimplicialNerve/HornThickening/Gluing.lean)
as mounted in the shared library.
-/

public section

open CategoryTheory EnrichedCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.LastHornCoherentPathLifts

open TauCeti.HornThickening (Arr arrMap arrMap_comp exists_arrMap_δF_eq
  exists_comp_eq fst_le_of_mem_paths le_snd_of_mem_paths paths)

noncomputable section

/-- The actual coherent horn inclusion with target expressed as the ordinal thickening. -/
@[expose]
def toThickening (m : ℕ) :
    coherentRealization.obj (Λ[m + 2, Fin.last (m + 2)] : SSet.{u}) ⟶
      cosimplicialThickening.obj ⦋m + 2⦌ :=
  coherentRealization.map (horn (m + 2) (Fin.last (m + 2))).ι ≫
    coherentRealizationStdSimplexIso.hom.app ⦋m + 2⦌

/-- The comparison preserves the ordinal label of an actual horn vertex. -/
theorem toThickening_obj_label (m : ℕ)
    (a : coherentRealization.obj (Λ[m + 2, Fin.last (m + 2)] : SSet.{u})) :
    ((toThickening m).obj a).as.down =
      (coherentRealizationObjectsIso.hom.app (Λ[m + 2, Fin.last (m + 2)] : SSet.{u}) a).val 0 := by
  let j : (Λ[m + 2, Fin.last (m + 2)] : SSet.{u}) ⟶ Δ[m + 2] :=
    (horn (m + 2) (Fin.last (m + 2))).ι
  have h := coherentRealizationObjectsIso.{u}.hom.naturality_apply j a
  change coherentRealizationObjectsIso.hom.app (Δ[m + 2]) ((coherentRealization.map j).obj a) =
    j.app (op ⦋0⦌) (coherentRealizationObjectsIso.hom.app (Λ[m + 2, Fin.last (m + 2)]) a) at h
  rw [coherentRealizationObjectsIso_stdSimplex] at h
  exact congrArg (fun x : (Δ[m + 2] : SSet.{u}) _⦋0⦌ ↦ x 0) h

/-- The actual coherent horn inclusion is injective on objects. -/
theorem toThickening_obj_injective (m : ℕ) : Function.Injective (toThickening.{u} m).obj := by
  let j : (Λ[m + 2, Fin.last (m + 2)] : SSet.{u}) ⟶ Δ[m + 2] :=
    (horn (m + 2) (Fin.last (m + 2))).ι
  let e := coherentRealizationObjectsIso.{u}
  intro a b h
  have hab : (coherentRealization.map j).obj a = (coherentRealization.map j).obj b := by
    apply injective_of_mono (simplicialCategoryObjects.map
      (coherentRealizationStdSimplexIso.hom.app ⦋m + 2⦌))
    exact h
  apply injective_of_mono (e.hom.app (Λ[m + 2, Fin.last (m + 2)]))
  apply Subtype.val_injective
  have w (x : coherentRealization.obj (Λ[m + 2, Fin.last (m + 2)] : SSet.{u})) :
      j.app (op ⦋0⦌) (e.hom.app (Λ[m + 2, Fin.last (m + 2)]) x) =
        e.hom.app (Δ[m + 2]) ((coherentRealization.map j).obj x) :=
    (e.hom.naturality_apply j x).symm
  change j.app _ (e.hom.app _ a) = j.app _ (e.hom.app _ b)
  rw [w, w, hab]

/-- Every ordinal vertex belongs to the last horn in dimensions at least two. -/
theorem toThickening_obj_surjective (m : ℕ) : Function.Surjective (toThickening.{u} m).obj := by
  intro x
  let v := stdSimplex.obj₀Equiv.{u}.symm x.as.down
  have hv : v 0 = x.as.down := stdSimplex.obj₀Equiv.{u}.apply_symm_apply x.as.down
  have hhorn : v ∈ (horn.{u} (m + 2) (Fin.last (m + 2))).obj (op ⦋0⦌) := by
    apply (mem_horn_iff_notMem_range v _).2
    have absent (j : Fin (m + 3)) (hj : j ≠ x.as.down) : j ∉ Set.range v := by
      rintro ⟨i, rfl⟩
      have hi : i = 0 := by
        apply Fin.ext
        have hb := i.isLt
        change i.val < 1 at hb
        change i.val = 0
        omega
      exact hj ((congrArg v hi).trans hv)
    by_cases hx : x.as.down = 0
    · refine ⟨1, ?_, absent 1 ?_⟩
      · intro he
        have he' := congrArg Fin.val he
        change 1 = m + 2 at he'
        omega
      · rw [hx]
        intro he
        have he' := congrArg Fin.val he
        change 1 = 0 at he'
        omega
    · exact ⟨0, Fin.last_pos.ne, absent 0 (Ne.symm hx)⟩
  let w : (Λ[m + 2, Fin.last (m + 2)] : SSet.{u}) _⦋0⦌ := ⟨v, hhorn⟩
  let e := coherentRealizationObjectsIso.{u}
  refine ⟨e.inv.app _ w, ?_⟩
  have he : e.hom.app (Λ[m + 2, Fin.last (m + 2)]) (e.inv.app _ w) = w :=
    ConcreteCategory.congr_hom (e.inv_hom_id_app (Λ[m + 2, Fin.last (m + 2)])) w
  have hlabel := toThickening_obj_label m (e.inv.app _ w)
  rw [he] at hlabel
  exact congrArg (fun i ↦ SimplicialThickening.mk (ULift.up i)) (hlabel.trans hv)

/-- The comparison for an allowed coface is the corresponding ordinal functor. -/
theorem coface_toThickening {m : ℕ} (j : Fin (m + 3)) (hj : j ≠ Fin.last (m + 2)) :
    coherentRealizationStdSimplexIso.{u}.inv.app ⦋m + 1⦌ ≫
      coherentRealization.map (horn.ι (Fin.last (m + 2)) j hj) ≫ toThickening m =
    cosimplicialThickening.map (SimplexCategory.δ j) := by
  rw [toThickening, ← coherentRealization.map_comp_assoc, horn.ι_ι]
  change _ ≫ (stdSimplex ⋙ coherentRealization).map (SimplexCategory.δ j) ≫
    coherentRealizationStdSimplexIso.hom.app ⦋m + 2⦌ = _
  rw [coherentRealizationStdSimplexIso.hom.naturality, ← Category.assoc,
    Iso.inv_hom_id_app, Category.id_comp]

private theorem lift_omitting {m : ℕ} {q : SimplexCategoryᵒᵖ}
    (j : Fin (m + 3)) (hj : j ≠ Fin.last (m + 2))
    (p : Arr (cosimplicialThickening.{u}.obj ⦋m + 2⦌) q)
    (hp : ∀ t, ULift.up j ∉ paths p t) :
    p ∈ Set.range (arrMap (q := q) (toThickening m)) := by
  obtain ⟨w, hw⟩ := exists_arrMap_δF_eq j p hp
  let e := coherentRealizationStdSimplexIso.{u}.inv.app ⦋m + 1⦌
  let f := coherentRealization.map (horn.ι (Fin.last (m + 2)) j hj)
  have h : (e ≫ f) ≫ toThickening m = cosimplicialThickening.map (SimplexCategory.δ j) :=
    (Category.assoc e f (toThickening m)).trans (coface_toThickening j hj)
  exact ⟨arrMap (e ≫ f) w, (congrArg (fun F ↦ arrMap F w) h).trans hw⟩

private theorem hom_range_of_arr_range {m : ℕ} {q : SimplexCategoryᵒᵖ}
    {a b : coherentRealization.obj (Λ[m + 2, Fin.last (m + 2)] : SSet.{u})}
    {s : ((toThickening m).obj a ⟶[SSet.{u}] (toThickening m).obj b).obj q}
    (hs : ⟨(toThickening m).obj a, (toThickening m).obj b, s⟩ ∈
      Set.range (arrMap (q := q) (toThickening m))) :
    s ∈ Set.range (((toThickening m).map a b).app q) := by
  obtain ⟨⟨a', b', t⟩, ht⟩ := hs
  have ha : a' = a := toThickening_obj_injective m (congrArg Sigma.fst ht)
  have hb : b' = b := toThickening_obj_injective m (congrArg (fun z ↦ z.2.1) ht)
  subst a' b'
  exact ⟨t, Arr.mk_injective ht⟩

/-- A chain omitting any vertex other than the last is in the image of the
actual coherent horn hom map at its given endpoints. -/
theorem mem_hom_range_of_omits {m : ℕ} {q : SimplexCategoryᵒᵖ}
    {a b : coherentRealization.obj (Λ[m + 2, Fin.last (m + 2)] : SSet.{u})}
    (s : (SimplicialThickening.mk ((toThickening m).obj a).as ⟶[SSet.{u}]
      SimplicialThickening.mk ((toThickening m).obj b).as).obj q)
    (j : Fin (m + 3)) (hj : j ≠ Fin.last (m + 2))
    (hs : ∀ t : Fin (q.unop.len + 1), ULift.up j ∉ (s.obj t).I) :
    s ∈ Set.range (((toThickening m).map a b).app q) :=
  hom_range_of_arr_range (lift_omitting j hj _ hs)

/-- A fixed vertex strictly between the first and the penultimate vertices
allows the chain to lift as a composite through actual coherent horn homs. -/
theorem mem_hom_range_of_fixed {m : ℕ} {q : SimplexCategoryᵒᵖ}
    {a b : coherentRealization.obj (Λ[m + 2, Fin.last (m + 2)] : SSet.{u})}
    (s : (SimplicialThickening.mk ((toThickening m).obj a).as ⟶[SSet.{u}]
      SimplicialThickening.mk ((toThickening m).obj b).as).obj q)
    {k : ULift.{u} (Fin (m + 3))} (hfirst : ⊥ < k)
    (hpenultimate : k < ULift.up (Fin.last (m + 1)).castSucc)
    (hs : ∀ t : Fin (q.unop.len + 1), k ∈ (s.obj t).I) :
    s ∈ Set.range (((toThickening m).map a b).app q) := by
  let p : Arr (cosimplicialThickening.{u}.obj ⦋m + 2⦌) q :=
    ⟨(toThickening m).obj a, (toThickening m).obj b, s⟩
  obtain ⟨l, r, hlr, hl, hp⟩ := exists_comp_eq p (k := k) hs
  obtain ⟨l', hl'⟩ := lift_omitting (Fin.last (m + 1)).castSucc
    (Fin.castSucc_lt_last _).ne l (fun _ ht ↦
      (not_le.2 hpenultimate) ((le_snd_of_mem_paths ht).trans_eq hl))
  obtain ⟨r', hr'⟩ := lift_omitting (m := m) 0 Fin.last_pos.ne r (fun _ ht ↦ by
    have h := fst_le_of_mem_paths ht
    rw [← hlr, hl] at h
    exact (not_le.2 hfirst) h)
  have hmatch : l'.2.1 = r'.1 := toThickening_obj_injective m
    ((congrArg (fun z ↦ z.2.1) hl').trans (hlr.trans (congrArg Sigma.fst hr').symm))
  exact hom_range_of_arr_range
    ⟨Arr.comp l' r', (arrMap_comp _ hmatch).trans ((congrArg₂ Arr.comp hl' hr').trans hp)⟩

end

end HigherToposTheory.LastHornCoherentPathLifts

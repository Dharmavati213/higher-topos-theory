module

public import HigherToposTheory.Chapter1.SimplicialNerve
public import LeanFormalizations.Quasicategories.SimplicialNerve.OrdinalThickening
public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal
import LeanFormalizations.Quasicategories.EnrichedJoin

/-!
# Appending an enriched arrow to an ordinal simplex

The final object of an enriched ordinal diagram can be followed by a given
arrow. On a path to the new vertex, first collapse that vertex back to the
previous final vertex and then postcompose by the given arrow. These are
the coherent extensions used to compare the composition maps in
[HTT Proposition 2.4.1.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=137)
(April 9, 2017, printed pp. 119–120).
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The collapse of the new last vertex onto the previous last vertex. -/
abbrev enrichedOrdinalTailCollapse (n : ℕ) : ⦋n + 1⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.σ (Fin.last n)

/-- The face containing all vertices except the new last vertex. -/
abbrev enrichedOrdinalTailFace (n : ℕ) : ⦋n⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.δ (Fin.last (n + 1))

/-- Extend an ordinal map by sending the new vertex to the new vertex. -/
abbrev enrichedOrdinalTailMap {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) : ⦋m + 1⦌ ⟶ ⦋n + 1⦌ :=
  AugmentedSimplexCategory.tensorHomOf a (𝟙 ⦋0⦌)

private theorem enrichedOrdinalTailMap_castSucc {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    (enrichedOrdinalTailMap a).toOrderHom i.castSucc = (a.toOrderHom i).castSucc := by
  have h := congrArg WithInitial.down (AugmentedSimplexCategory.inl_comp_tensorHom
    (AugmentedSimplexCategory.inclusion.map a) (𝟙 (WithInitial.of ⦋0⦌)))
  change AugmentedSimplexCategory.inl' ⦋m⦌ ⦋0⦌ ≫ enrichedOrdinalTailMap a =
    a ≫ AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌ at h
  exact congrArg (fun t ↦ SimplexCategory.Hom.toOrderHom t i) h

private theorem enrichedOrdinalTailMap_last {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) :
    (enrichedOrdinalTailMap a).toOrderHom (Fin.last (m + 1)) = Fin.last (n + 1) := by
  have h := congrArg WithInitial.down (AugmentedSimplexCategory.inr_comp_tensorHom
    (AugmentedSimplexCategory.inclusion.map a) (𝟙 (WithInitial.of ⦋0⦌)))
  change AugmentedSimplexCategory.inr' ⦋m⦌ ⦋0⦌ ≫ enrichedOrdinalTailMap a =
    𝟙 _ ≫ AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌ at h
  rw [Category.id_comp] at h
  exact congrArg (fun t ↦ SimplexCategory.Hom.toOrderHom t 0) h

theorem enrichedOrdinalTailFace_comp_collapse (n : ℕ) :
    enrichedOrdinalTailFace n ≫ enrichedOrdinalTailCollapse n = 𝟙 _ :=
  SimplexCategory.δ_comp_σ_succ' (by rfl)

/-- The last vertex as an object of the actual simplicial ordinal thickening. -/
abbrev enrichedOrdinalLast (n : ℕ) : cosimplicialThickening.{u}.obj ⦋n⦌ :=
  SimplicialThickening.mk (ULift.up (Fin.last n))

/-- Collapsing the new last vertex gives the previous last vertex. -/
theorem enrichedOrdinalTailCollapse_obj_last (n : ℕ) :
    (cosimplicialThickening.{u}.map (enrichedOrdinalTailCollapse n)).obj
      (enrichedOrdinalLast (n + 1)) = enrichedOrdinalLast n := by
  change SimplicialThickening.mk (ULift.up.{u} ((Fin.last n).predAbove (Fin.last (n + 1)))) =
    SimplicialThickening.mk (ULift.up.{u} (Fin.last n))
  apply congrArg (fun i : Fin (n + 1) ↦ SimplicialThickening.mk (ULift.up.{u} i))
  rw [Fin.predAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last _)]
  rfl

private theorem enrichedOrdinalTailCollapse_castSucc (n : ℕ) (i : Fin (n + 1)) :
    (enrichedOrdinalTailCollapse n).toOrderHom i.castSucc = i := by
  change (Fin.last n).predAbove i.castSucc = i
  rw [Fin.predAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i)),
    Fin.castPred_castSucc]

private theorem enrichedOrdinalTailCollapse_last (n : ℕ) :
    (enrichedOrdinalTailCollapse n).toOrderHom (Fin.last (n + 1)) = Fin.last n :=
  congrArg (fun i : SimplicialThickening (ULift.{0} (Fin (n + 1))) ↦ i.as.down)
    (enrichedOrdinalTailCollapse_obj_last.{0} n)

/-- Parameter maps preserving the old last vertex commute with the collapse. -/
theorem enrichedOrdinalTailMap_comp_collapse {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌)
    (ha : a.toOrderHom (Fin.last m) = Fin.last n) :
    enrichedOrdinalTailMap a ≫ enrichedOrdinalTailCollapse n = enrichedOrdinalTailCollapse m ≫ a := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  change (enrichedOrdinalTailCollapse n).toOrderHom ((enrichedOrdinalTailMap a).toOrderHom i) =
    a.toOrderHom ((enrichedOrdinalTailCollapse m).toOrderHom i)
  induction i using Fin.lastCases with
  | last => rw [enrichedOrdinalTailMap_last, enrichedOrdinalTailCollapse_last,
      enrichedOrdinalTailCollapse_last, ha]
  | cast i => rw [enrichedOrdinalTailMap_castSucc, enrichedOrdinalTailCollapse_castSucc,
      enrichedOrdinalTailCollapse_castSucc]

section AdjustLast

variable {A C : Type u} [EnrichedCategory SSet.{u} A] [EnrichedCategory SSet.{u} C]
  (G : EnrichedFunctor SSet.{u} A C) (last : A) (T : C)

private def tailObj (i : A) : C := by
  classical
  exact if i = last then T else G.obj i

private theorem tailObj_eq {i : A} (hi : i ≠ last) : tailObj G last T i = G.obj i := by
  classical
  simp [tailObj, hi]

private theorem tailObj_last : tailObj G last T last = T := by
  classical
  simp [tailObj]

variable (e : ForgetEnrichment.of SSet.{u} (G.obj last) ⟶ ForgetEnrichment.of SSet.{u} T)
  (back : ∀ i, i ≠ last → IsInitial (last ⟶[SSet.{u}] i))
  [IsIso (eId SSet.{u} last)]

private def tailWhisker (i : A) : (G.obj i ⟶[SSet.{u}] G.obj last) ⟶ (G.obj i ⟶[SSet.{u}] T) :=
  eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} (G.obj i)) e

private def tailMap (i j : A) :
    (i ⟶[SSet.{u}] j) ⟶ (tailObj G last T i ⟶[SSet.{u}] tailObj G last T j) := by
  classical
  by_cases hi : i = last
  · subst i
    by_cases hj : j = last
    · subst j
      exact inv (eId SSet.{u} last) ≫ eId SSet.{u} (tailObj G last T last)
    · exact (back j hj).to _
  · by_cases hj : j = last
    · subst j
      exact G.map i last ≫ tailWhisker G last T e i ≫
        eqToHom (by rw [tailObj_eq G last T hi, tailObj_last G last T])
    · exact G.map i j ≫ eqToHom (by rw [tailObj_eq G last T hi, tailObj_eq G last T hj])

private theorem tailMap_old_old {i j : A} (hi : i ≠ last) (hj : j ≠ last) :
    tailMap G last T e back i j =
      G.map i j ≫ eqToHom (by rw [tailObj_eq G last T hi, tailObj_eq G last T hj]) := by
  simp [tailMap, hi, hj]

private theorem tailMap_old_last {i : A} (hi : i ≠ last) :
    tailMap G last T e back i last =
      G.map i last ≫ tailWhisker G last T e i ≫
        eqToHom (by rw [tailObj_eq G last T hi, tailObj_last G last T]) := by
  simp [tailMap, hi]

private theorem tailMap_last_last :
    tailMap G last T e back last last =
      inv (eId SSet.{u} last) ≫ eId SSet.{u} (tailObj G last T last) := by
  simp [tailMap]

private theorem eId_transport {a b : C} (h : a = b) :
    eId SSet.{u} a ≫ eqToHom (congrArg (fun z ↦ z ⟶[SSet.{u}] z) h) = eId SSet.{u} b := by
  subst b
  simp

private theorem tailMap_id (i : A) :
    eId SSet.{u} i ≫ tailMap G last T e back i i = eId SSet.{u} (tailObj G last T i) := by
  by_cases hi : i = last
  · subst i
    rw [tailMap_last_last, IsIso.hom_inv_id_assoc]
  · rw [tailMap_old_old G last T e back hi hi, ← Category.assoc, G.map_id]
    exact eId_transport (tailObj_eq G last T hi).symm

private theorem eComp_transport {a b c a' b' c' : C} (ha : a = a') (hb : b = b') (hc : c = c') :
    eComp SSet.{u} a b c ≫ eqToHom (by rw [ha, hc]) =
      (eqToHom (by rw [ha, hb]) ⊗ₘ eqToHom (by rw [hb, hc])) ≫ eComp SSet.{u} a' b' c' := by
  subst a' b' c'
  simp

private theorem tailMap_comp_last (i : A) :
    eComp SSet.{u} i last last ≫ tailMap G last T e back i last =
      (tailMap G last T e back i last ⊗ₘ tailMap G last T e back last last) ≫
        eComp SSet.{u} (tailObj G last T i) (tailObj G last T last) (tailObj G last T last) := by
  let m := tailMap G last T e back i last
  apply (cancel_epi ((ρ_ (i ⟶[SSet.{u}] last)).inv ≫
    (𝟙 (i ⟶[SSet.{u}] last) ⊗ₘ eId SSet.{u} last))).1
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp, tailMap_id]
  rw [id_tensorHom, e_comp_id_assoc]
  have h : (ρ_ (i ⟶[SSet.{u}] last)).inv ≫
      (m ⊗ₘ eId SSet.{u} (tailObj G last T last)) =
      m ≫ (ρ_ (tailObj G last T i ⟶[SSet.{u}] tailObj G last T last)).inv ≫
        _ ◁ eId SSet.{u} (tailObj G last T last) := by
    rw [tensorHom_def, ← Category.assoc, ← rightUnitor_inv_naturality, Category.assoc]
  change m = (ρ_ (i ⟶[SSet.{u}] last)).inv ≫
    (m ⊗ₘ eId SSet.{u} (tailObj G last T last)) ≫
      eComp SSet.{u} (tailObj G last T i) (tailObj G last T last) (tailObj G last T last)
  rw [← Category.assoc, h]
  simp only [Category.assoc, e_comp_id, Category.comp_id]

private theorem tailMap_comp (i j k : A) :
    eComp SSet.{u} i j k ≫ tailMap G last T e back i k =
      (tailMap G last T e back i j ⊗ₘ tailMap G last T e back j k) ≫
        eComp SSet.{u} (tailObj G last T i) (tailObj G last T j) (tailObj G last T k) := by
  by_cases hi : i = last
  · subst i
    by_cases hj : j = last
    · subst j
      by_cases hk : k = last
      · subst k
        exact tailMap_comp_last G last T e back last
      · exact (IsInitial.ofStrict (CartesianMonoidalCategory.snd _ _) (back k hk)).hom_ext _ _
    · exact (IsInitial.ofStrict (CartesianMonoidalCategory.fst _ _) (back j hj)).hom_ext _ _
  · by_cases hj : j = last
    · subst j
      by_cases hk : k = last
      · subst k
        exact tailMap_comp_last G last T e back i
      · exact (IsInitial.ofStrict (CartesianMonoidalCategory.snd _ _) (back k hk)).hom_ext _ _
    · by_cases hk : k = last
      · subst k
        have hWhisker :
            eComp SSet.{u} (G.obj i) (G.obj j) (G.obj last) ≫ tailWhisker G last T e i =
              _ ◁ tailWhisker G last T e j ≫ eComp SSet.{u} (G.obj i) (G.obj j) T :=
          eComp_eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} (G.obj i))
            (ForgetEnrichment.of SSet.{u} (G.obj j)) e
        rw [tailMap_old_last G last T e back hi, tailMap_old_last G last T e back hj,
          tailMap_old_old G last T e back hi hj, ← Category.assoc, G.map_comp, Category.assoc]
        rw [reassoc_of% hWhisker, ← id_tensorHom,
          tensorHom_comp_tensorHom_assoc, Category.comp_id]
        rw [← Category.assoc (G.map j last) (tailWhisker G last T e j) _,
          ← tensorHom_comp_tensorHom_assoc,
          ← eComp_transport (tailObj_eq G last T hi).symm (tailObj_eq G last T hj).symm
            (tailObj_last G last T).symm]
      · rw [tailMap_old_old G last T e back hi hk, tailMap_old_old G last T e back hi hj,
          tailMap_old_old G last T e back hj hk, ← Category.assoc, G.map_comp, Category.assoc,
          ← tensorHom_comp_tensorHom_assoc,
          ← eComp_transport (tailObj_eq G last T hi).symm (tailObj_eq G last T hj).symm
            (tailObj_eq G last T hk).symm]

private def tailFunctor : EnrichedFunctor SSet.{u} A C where
  obj := tailObj G last T
  map := tailMap G last T e back
  map_id := tailMap_id G last T e back
  map_comp := tailMap_comp G last T e back

private theorem comp_tailFunctor_of_avoids {Z : Type u} [EnrichedCategory SSet.{u} Z]
    (K : EnrichedFunctor SSet.{u} Z A) (hK : ∀ z, K.obj z ≠ last) :
    K.comp SSet.{u} (tailFunctor G last T e back) = K.comp SSet.{u} G := by
  refine EnrichedFunctor.ext _ (fun z ↦ tailObj_eq G last T (hK z)) ?_
  intro i j
  change (K.map i j ≫ tailMap G last T e back (K.obj i) (K.obj j)) ≫ eqToHom _ =
    K.map i j ≫ G.map (K.obj i) (K.obj j)
  rw [tailMap_old_old G last T e back (hK i) (hK j)]
  simp only [Category.assoc]
  erw [eqToHom_trans]
  simp

private theorem comp_tailFunctor_of_last {Z : Type u} [EnrichedCategory SSet.{u} Z]
    (K : EnrichedFunctor SSet.{u} Z A) (z : Z) [IsIso (eId SSet.{u} z)]
    (hLast : K.obj z = last) (hOld : ∀ w, w ≠ z → K.obj w ≠ last)
    (zBack : ∀ w, w ≠ z → IsInitial (z ⟶[SSet.{u}] w)) :
    K.comp SSet.{u} (tailFunctor G last T e back) =
      tailFunctor (K.comp SSet.{u} G) z T
        (eqToHom (congrArg (fun a ↦ ForgetEnrichment.of SSet.{u} (G.obj a)) hLast) ≫ e) zBack := by
  subst last
  let G' := K.comp SSet.{u} G
  let e' : ForgetEnrichment.of SSet.{u} (G'.obj z) ⟶ ForgetEnrichment.of SSet.{u} T := e
  change K.comp SSet.{u} (tailFunctor G (K.obj z) T e back) =
    tailFunctor G' z T (𝟙 _ ≫ e') zBack
  rw [Category.id_comp]
  have hObj (w : Z) : tailObj G (K.obj z) T (K.obj w) = tailObj G' z T w := by
    by_cases hw : w = z
    · subst w
      exact (tailObj_last G (K.obj z) T).trans (tailObj_last G' z T).symm
    · exact (tailObj_eq G (K.obj z) T (hOld w hw)).trans (tailObj_eq G' z T hw).symm
  refine EnrichedFunctor.ext _ hObj ?_
  intro i j
  change (K.map i j ≫ tailMap G (K.obj z) T e back (K.obj i) (K.obj j)) ≫ eqToHom _ =
    tailMap G' z T e' zBack i j
  by_cases hi : i = z
  · subst i
    by_cases hj : j = z
    · subst j
      apply (cancel_epi (eId SSet.{u} z)).1
      simp only [← Category.assoc, K.map_id, tailMap_id]
      exact eId_transport (hObj z)
    · exact (zBack j hj).hom_ext _ _
  · by_cases hj : j = z
    · subst j
      rw [tailMap_old_last G (K.obj z) T e back (hOld i hi), tailMap_old_last G' z T e' zBack hi]
      simp only [Category.assoc]
      erw [eqToHom_trans]
      rfl
    · rw [tailMap_old_old G (K.obj z) T e back (hOld i hi) (hOld j hj),
        tailMap_old_old G' z T e' zBack hi hj]
      simp only [Category.assoc]
      erw [eqToHom_trans]
      rfl

private theorem tailFunctor_congr {G' : EnrichedFunctor SSet.{u} A C} (h : G = G')
    {e' : ForgetEnrichment.of SSet.{u} (G'.obj last) ⟶ ForgetEnrichment.of SSet.{u} T}
    (he : eqToHom (congrArg (fun H : EnrichedFunctor SSet.{u} A C ↦
        ForgetEnrichment.of SSet.{u} (H.obj last)) h) ≫ e' = e) :
    tailFunctor G last T e back = tailFunctor G' last T e' back := by
  subst G'
  simp only [eqToHom_refl, Category.id_comp] at he
  subst e'
  rfl

end AdjustLast

private theorem enrichedOrdinalTailFace_avoids_last (n : ℕ) (i : cosimplicialThickening.{u}.obj ⦋n⦌) :
    (cosimplicialThickening.{u}.map (enrichedOrdinalTailFace n)).obj i ≠
      enrichedOrdinalLast (n + 1) := by
  intro h
  have heq := congrArg (fun j : SimplicialThickening (ULift.{u} (Fin (n + 2))) ↦ j.as.down) h
  change (Fin.last (n + 1)).succAbove i.as.down = Fin.last (n + 1) at heq
  exact Fin.succAbove_ne _ _ heq

private def enrichedOrdinalTailBack (n : ℕ) (i : cosimplicialThickening.{u}.obj ⦋n + 1⦌)
    (hi : i ≠ enrichedOrdinalLast (n + 1)) :
    IsInitial (enrichedOrdinalLast (n + 1) ⟶[SSet.{u}] i) := by
  apply simplicialThickening_isInitial_of_lt
  exact Fin.lt_last_iff_ne_last.2 (fun h ↦ hi (congrArg (fun j : Fin (n + 2) ↦
    SimplicialThickening.mk (ULift.up.{u} j)) h))

private theorem isIso_eId_enrichedOrdinalLast (n : ℕ) :
    IsIso (eId SSet.{u} (enrichedOrdinalLast n)) :=
  SimplicialThickening.isIso_eId (enrichedOrdinalLast n)

variable {n : ℕ} {C : SmallSimplicialCategory.{u}}

private abbrev enrichedOrdinalTailBase (F : cosimplicialThickening.{u}.obj ⦋n⦌ ⟶ C) :
    cosimplicialThickening.{u}.obj ⦋n + 1⦌ ⟶ C :=
  cosimplicialThickening.map (enrichedOrdinalTailCollapse n) ≫ F

private abbrev enrichedOrdinalTailArrow (F : cosimplicialThickening.{u}.obj ⦋n⦌ ⟶ C) {T : C}
    (e : ForgetEnrichment.of SSet.{u} (F.obj (enrichedOrdinalLast n)) ⟶
      ForgetEnrichment.of SSet.{u} T) :
    ForgetEnrichment.of SSet.{u} ((enrichedOrdinalTailBase F).obj (enrichedOrdinalLast (n + 1))) ⟶
      ForgetEnrichment.of SSet.{u} T :=
  eqToHom (congrArg (fun i ↦ ForgetEnrichment.of SSet.{u} (F.obj i))
    (enrichedOrdinalTailCollapse_obj_last n)) ≫ e

/-- Append an arrow out of the last object of an actual enriched ordinal simplex. -/
def appendEnrichedOrdinalArrow (F : cosimplicialThickening.{u}.obj ⦋n⦌ ⟶ C) {T : C}
    (e : ForgetEnrichment.of SSet.{u} (F.obj (enrichedOrdinalLast n)) ⟶
      ForgetEnrichment.of SSet.{u} T) : cosimplicialThickening.{u}.obj ⦋n + 1⦌ ⟶ C := by
  letI := isIso_eId_enrichedOrdinalLast (n + 1)
  exact tailFunctor (enrichedOrdinalTailBase F) (enrichedOrdinalLast (n + 1)) T
    (enrichedOrdinalTailArrow F e) (enrichedOrdinalTailBack n)

/-- The last vertex of the extension has the specified new label. -/
theorem appendEnrichedOrdinalArrow_last (F : cosimplicialThickening.{u}.obj ⦋n⦌ ⟶ C) {T : C}
    (e : ForgetEnrichment.of SSet.{u} (F.obj (enrichedOrdinalLast n)) ⟶
      ForgetEnrichment.of SSet.{u} T) :
    (appendEnrichedOrdinalArrow F e).obj (enrichedOrdinalLast (n + 1)) = T :=
  tailObj_last _ _ _

/-- The labels before the new last vertex come from the original simplex. -/
theorem appendEnrichedOrdinalArrow_obj_of_ne_last (F : cosimplicialThickening.{u}.obj ⦋n⦌ ⟶ C)
    {T : C} (e : ForgetEnrichment.of SSet.{u} (F.obj (enrichedOrdinalLast n)) ⟶
      ForgetEnrichment.of SSet.{u} T) {i : cosimplicialThickening.{u}.obj ⦋n + 1⦌}
    (hi : i ≠ enrichedOrdinalLast (n + 1)) :
    (appendEnrichedOrdinalArrow F e).obj i =
      F.obj ((cosimplicialThickening.map (enrichedOrdinalTailCollapse n)).obj i) :=
  tailObj_eq _ _ _ hi

/-- The map of Hom objects to the new vertex is collapse followed by the original
simplex and enriched postcomposition by the given arrow. -/
theorem appendEnrichedOrdinalArrow_map_last (F : cosimplicialThickening.{u}.obj ⦋n⦌ ⟶ C)
    {T : C} (e : ForgetEnrichment.of SSet.{u} (F.obj (enrichedOrdinalLast n)) ⟶
      ForgetEnrichment.of SSet.{u} T) {i : cosimplicialThickening.{u}.obj ⦋n + 1⦌}
    (hi : i ≠ enrichedOrdinalLast (n + 1)) :
    (appendEnrichedOrdinalArrow F e).map i (enrichedOrdinalLast (n + 1)) ≫
        eqToHom (by rw [appendEnrichedOrdinalArrow_obj_of_ne_last F e hi,
          appendEnrichedOrdinalArrow_last F e]; rfl) =
      let R := cosimplicialThickening.map (enrichedOrdinalTailCollapse n)
      R.map i (enrichedOrdinalLast (n + 1)) ≫ F.map (R.obj i) (R.obj (enrichedOrdinalLast (n + 1))) ≫
        eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} (F.obj (R.obj i)))
          (eqToHom (congrArg (fun j ↦ ForgetEnrichment.of SSet.{u} (F.obj j))
            (enrichedOrdinalTailCollapse_obj_last n)) ≫ e) := by
  let := isIso_eId_enrichedOrdinalLast (n + 1)
  change tailMap (enrichedOrdinalTailBase F) (enrichedOrdinalLast (n + 1)) T
    (enrichedOrdinalTailArrow F e) (enrichedOrdinalTailBack n) i (enrichedOrdinalLast (n + 1)) ≫
      eqToHom _ = _
  rw [tailMap_old_last _ _ _ _ _ hi]
  simp only [Category.assoc]
  erw [eqToHom_trans]
  erw [eqToHom_refl, Category.comp_id]
  rfl

/-- The face omitting the new vertex is the original enriched simplex. -/
theorem appendEnrichedOrdinalArrow_face (F : cosimplicialThickening.{u}.obj ⦋n⦌ ⟶ C) {T : C}
    (e : ForgetEnrichment.of SSet.{u} (F.obj (enrichedOrdinalLast n)) ⟶
      ForgetEnrichment.of SSet.{u} T) :
    cosimplicialThickening.map (enrichedOrdinalTailFace n) ≫ appendEnrichedOrdinalArrow F e = F := by
  let := isIso_eId_enrichedOrdinalLast (n + 1)
  have h := comp_tailFunctor_of_avoids (enrichedOrdinalTailBase F) (enrichedOrdinalLast (n + 1))
    T (enrichedOrdinalTailArrow F e) (enrichedOrdinalTailBack n)
    (cosimplicialThickening.map (enrichedOrdinalTailFace n)) (enrichedOrdinalTailFace_avoids_last n)
  change cosimplicialThickening.map (enrichedOrdinalTailFace n) ≫ appendEnrichedOrdinalArrow F e =
    cosimplicialThickening.map (enrichedOrdinalTailFace n) ≫
      cosimplicialThickening.map (enrichedOrdinalTailCollapse n) ≫ F at h
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp,
    enrichedOrdinalTailFace_comp_collapse, CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact h

/-- An ordinal map preserving the last index preserves the last thickening object. -/
theorem enrichedOrdinalMap_obj_last {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌)
    (ha : a.toOrderHom (Fin.last m) = Fin.last n) :
    (cosimplicialThickening.{u}.map a).obj (enrichedOrdinalLast m) = enrichedOrdinalLast n :=
  congrArg (fun i : Fin (n + 1) ↦ SimplicialThickening.mk (ULift.up.{u} i)) ha

private theorem enrichedOrdinalTailMap_avoids_last {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌)
    (i : cosimplicialThickening.{u}.obj ⦋m + 1⦌) (hi : i ≠ enrichedOrdinalLast (m + 1)) :
    (cosimplicialThickening.{u}.map (enrichedOrdinalTailMap a)).obj i ≠
      enrichedOrdinalLast (n + 1) := by
  rcases i with ⟨⟨i⟩⟩
  induction i using Fin.lastCases with
  | last => exact (hi rfl).elim
  | cast i =>
    intro h
    have h' := congrArg (fun j : SimplicialThickening (ULift.{u} (Fin (n + 2))) ↦ j.as.down) h
    change (enrichedOrdinalTailMap a).toOrderHom i.castSucc = Fin.last (n + 1) at h'
    rw [enrichedOrdinalTailMap_castSucc] at h'
    exact Fin.castSucc_ne_last _ h'

/-- Appending the given arrow commutes with precomposition by ordinal maps
that preserve the previous last vertex. -/
theorem appendEnrichedOrdinalArrow_naturality {m : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌)
    (ha : a.toOrderHom (Fin.last m) = Fin.last n)
    (F : cosimplicialThickening.{u}.obj ⦋n⦌ ⟶ C) {T : C}
    (e : ForgetEnrichment.of SSet.{u} (F.obj (enrichedOrdinalLast n)) ⟶
      ForgetEnrichment.of SSet.{u} T) :
    cosimplicialThickening.map (enrichedOrdinalTailMap a) ≫ appendEnrichedOrdinalArrow F e =
      appendEnrichedOrdinalArrow (cosimplicialThickening.map a ≫ F)
        (eqToHom (congrArg (fun i ↦ ForgetEnrichment.of SSet.{u} (F.obj i))
          (enrichedOrdinalMap_obj_last a ha)) ≫ e) := by
  let K := cosimplicialThickening.{u}.map (enrichedOrdinalTailMap a)
  let G := enrichedOrdinalTailBase F
  let z := enrichedOrdinalLast (m + 1)
  let last := enrichedOrdinalLast (n + 1)
  let := isIso_eId_enrichedOrdinalLast (m + 1)
  let := isIso_eId_enrichedOrdinalLast (n + 1)
  have hK : K.obj z = last := enrichedOrdinalMap_obj_last _ (enrichedOrdinalTailMap_last a)
  have hMain := comp_tailFunctor_of_last G last T (enrichedOrdinalTailArrow F e)
    (enrichedOrdinalTailBack n) K z hK (enrichedOrdinalTailMap_avoids_last a)
    (enrichedOrdinalTailBack m)
  have hBase : K ≫ G = enrichedOrdinalTailBase (cosimplicialThickening.map a ≫ F) := by
    change cosimplicialThickening.map (enrichedOrdinalTailMap a) ≫
        cosimplicialThickening.map (enrichedOrdinalTailCollapse n) ≫ F =
      cosimplicialThickening.map (enrichedOrdinalTailCollapse m) ≫ cosimplicialThickening.map a ≫ F
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, enrichedOrdinalTailMap_comp_collapse a ha,
      CategoryTheory.Functor.map_comp, Category.assoc]
  refine hMain.trans (tailFunctor_congr _ _ _ _ _ hBase ?_)
  simp only [enrichedOrdinalTailArrow]
  erw [eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_trans_assoc]

private theorem eId_comp_whiskerLeft {E : Type u} [Category.{u} E]
    [EnrichedOrdinaryCategory SSet.{u} E] {a b : E} (g : a ⟶ b) :
    eId SSet.{u} a ≫ eHomWhiskerLeft SSet.{u} a g = eHomEquiv SSet.{u} g := by
  unfold eHomWhiskerLeft
  rw [rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc, ← unitors_inv_equal,
    ← eHomEquiv_id, ← eHomEquiv_comp, Category.id_comp]

/-- The previous last vertex included in the larger ordinal. -/
abbrev enrichedOrdinalPenultimate (n : ℕ) : cosimplicialThickening.{u}.obj ⦋n + 1⦌ :=
  (cosimplicialThickening.map (enrichedOrdinalTailFace n)).obj (enrichedOrdinalLast n)

/-- Collapse sends the previous last vertex to itself. -/
theorem enrichedOrdinalTailCollapse_obj_penultimate (n : ℕ) :
    (cosimplicialThickening.{u}.map (enrichedOrdinalTailCollapse n)).obj (enrichedOrdinalPenultimate n) =
      enrichedOrdinalLast n := by
  have h := congrArg (cosimplicialThickening.{u}.map) (enrichedOrdinalTailFace_comp_collapse n)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h
  exact congrArg (fun F ↦ F.obj (enrichedOrdinalLast n)) h

/-- The previous last vertex still precedes the new last vertex. -/
theorem enrichedOrdinalPenultimate_le_last (n : ℕ) :
    (enrichedOrdinalPenultimate.{u} n).as ≤ (enrichedOrdinalLast (n + 1)).as :=
  Fin.le_last _

private theorem whisker_of_identity_vertex
    {B E : Type u} [EnrichedCategory SSet.{u} B] [EnrichedCategory SSet.{u} E]
    (F : EnrichedFunctor SSet.{u} B E) {a b c : B} (ha : a = c) (hb : b = c)
    (q : 𝟙_ SSet.{u} ⟶ (a ⟶[SSet.{u}] b))
    (hq : q ≫ eqToHom (by rw [ha, hb]) = eId SSet.{u} c)
    {T : E} (e : ForgetEnrichment.of SSet.{u} (F.obj c) ⟶ ForgetEnrichment.of SSet.{u} T) :
    q ≫ F.map a b ≫
        eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} (F.obj a))
          (eqToHom (congrArg (fun s ↦ ForgetEnrichment.of SSet.{u} (F.obj s)) hb) ≫ e) ≫
        eqToHom (by rw [ha]) = eHomEquiv SSet.{u} e := by
  subst a b
  simp only [eqToHom_refl, Category.comp_id] at hq
  simp only [hq, eqToHom_refl]
  rw [← Category.assoc, F.map_id]
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact eId_comp_whiskerLeft e

/-- The last edge of the extension acts by the specified arrow. -/
theorem appendEnrichedOrdinalArrow_last_edge (F : cosimplicialThickening.{u}.obj ⦋n⦌ ⟶ C)
    {T : C} (e : ForgetEnrichment.of SSet.{u} (F.obj (enrichedOrdinalLast n)) ⟶
      ForgetEnrichment.of SSet.{u} T) :
    SimplicialThickening.pathVertex (enrichedOrdinalPenultimate_le_last n) ≫
        (appendEnrichedOrdinalArrow F e).map (enrichedOrdinalPenultimate n)
          (enrichedOrdinalLast (n + 1)) ≫
        eqToHom (by
          rw [appendEnrichedOrdinalArrow_obj_of_ne_last F e
                (enrichedOrdinalTailFace_avoids_last n _),
              enrichedOrdinalTailCollapse_obj_penultimate, appendEnrichedOrdinalArrow_last F e]
          rfl) = eHomEquiv SSet.{u} e := by
  let i := enrichedOrdinalPenultimate.{u} n
  let j := enrichedOrdinalLast.{u} (n + 1)
  let R := cosimplicialThickening.{u}.map (enrichedOrdinalTailCollapse n)
  let q := SimplicialThickening.pathVertex (enrichedOrdinalPenultimate_le_last.{u} n)
  have hi := enrichedOrdinalTailCollapse_obj_penultimate.{u} n
  have hj := enrichedOrdinalTailCollapse_obj_last.{u} n
  have hq : (q ≫ R.map i j) ≫ eqToHom (by rw [hi, hj]) = eId SSet.{u} (enrichedOrdinalLast n) :=
    SimplicialThickening.hom_ext_of_subsingleton _ _
  let P := appendEnrichedOrdinalArrow F e
  let a : (P.obj i ⟶[SSet.{u}] P.obj j) ⟶ (F.obj (R.obj i) ⟶[SSet.{u}] T) :=
    eqToHom (by rw [appendEnrichedOrdinalArrow_obj_of_ne_last F e
      (enrichedOrdinalTailFace_avoids_last n _), appendEnrichedOrdinalArrow_last F e])
  let b : (F.obj (R.obj i) ⟶[SSet.{u}] T) ⟶
      (F.obj (enrichedOrdinalLast n) ⟶[SSet.{u}] T) := eqToHom (by rw [hi])
  have hm := appendEnrichedOrdinalArrow_map_last F e (enrichedOrdinalTailFace_avoids_last n
    (enrichedOrdinalLast n))
  change P.map i j ≫ a = _ at hm
  change q ≫ P.map i j ≫ eqToHom _ = _
  calc
    _ = q ≫ P.map i j ≫ (a ≫ b) :=
      congrArg (fun h ↦ q ≫ P.map i j ≫ h) (eqToHom_trans _ _).symm
    _ = q ≫ (P.map i j ≫ a) ≫ b := congrArg (q ≫ ·) (Category.assoc _ _ _).symm
    _ = _ := by
      refine (congrArg (fun h ↦ q ≫ h ≫ b) hm).trans ?_
      let M := F.map (R.obj i) (R.obj j)
      let W := eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} (F.obj (R.obj i)))
        (eqToHom (congrArg (fun k ↦ ForgetEnrichment.of SSet.{u} (F.obj k)) hj) ≫ e)
      have hFinal : (q ≫ R.map i j) ≫ M ≫ W ≫ b = eHomEquiv SSet.{u} e :=
        whisker_of_identity_vertex F hi hj (q ≫ R.map i j) hq e
      change q ≫ (R.map i j ≫ M ≫ W) ≫ b = _
      have hAssoc : q ≫ (R.map i j ≫ M ≫ W) ≫ b = (q ≫ R.map i j) ≫ M ≫ W ≫ b := by
        calc
          _ = q ≫ R.map i j ≫ (M ≫ W) ≫ b :=
            congrArg (q ≫ ·) (Category.assoc (R.map i j) (M ≫ W) b)
          _ = q ≫ R.map i j ≫ M ≫ W ≫ b :=
            congrArg (fun p ↦ q ≫ R.map i j ≫ p) (Category.assoc M W b)
          _ = _ := (Category.assoc _ _ _).symm
      exact Eq.trans hAssoc hFinal

end

end HigherToposTheory

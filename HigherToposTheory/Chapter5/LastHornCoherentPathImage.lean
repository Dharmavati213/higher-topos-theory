module

public import HigherToposTheory.Chapter1.CoherentHornFactorization
public import HigherToposTheory.Chapter5.LastHornCoherentPathLifts
public import HigherToposTheory.Chapter5.LastHornPathCategory

/-!
# The coherent last horn in ordinal path coordinates

This identifies each simplicial hom image of the actual last-horn inclusion
in the converse proof of
[HTT Proposition 5.3.1.15, April 9, 2017, printed p. 385](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=403).
At the extreme endpoints the coface omitting the penultimate vertex
contributes its zero face. The other chains in that hom have an earlier
coordinate fixed at zero or one.
-/

public section

open CategoryTheory EnrichedCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.LastHornCoherentPathLifts

open LastHornPathCategory

noncomputable section

private theorem map_eq_of_functor_eq {A B : SmallSimplicialCategory.{u}}
    {F G : A ⟶ B} (h : F = G) (x y : A) :
    F.map x y ≫ eqToHom (by rw [h]) = G.map x y := by
  subst G
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The restricted hom inclusions and the original ordinal object labels
give a monomorphism of simplicial categories. -/
instance inclusion_mono (m : ℕ) :
    Mono (C := SmallSimplicialCategory.{u})
      (X := EnrichedCat.of SSet.{u} (PathModel.{u} m)) (inclusion m) where
  right_cancellation {T} F G e := by
    let h (a : T) : F.obj a = G.obj a :=
      congrArg (fun K : T ⟶ cosimplicialThickening.obj ⦋m + 2⦌ ↦
        PathModel.mk (K.obj a).as) e
    refine EnrichedFunctor.ext _ h fun a b ↦ ?_
    let I := inclusion.{u} m
    have hm : Mono (I.map (G.obj a) (G.obj b)) := by
      rw [inclusion_map_eq]
      infer_instance
    apply (cancel_mono (I.map (G.obj a) (G.obj b))).mp
    rw [Category.assoc]
    have natural {x x' y y' : PathModel.{u} m} (hx : x = x') (hy : y = y') :
        eqToHom (congrArg₂ (fun v w : PathModel.{u} m ↦ v ⟶[SSet.{u}] w) hx hy) ≫
            I.map x' y' =
          I.map x y ≫ eqToHom (congrArg₂
            (fun v w : PathModel.{u} m ↦ I.obj v ⟶[SSet.{u}] I.obj w) hx hy) := by
      subst x' y'
      simp
    rw [natural (h a) (h b), ← Category.assoc]
    exact map_eq_of_functor_eq e a b

private theorem earlier_of_lt_top {m : ℕ} {k : Vertex.{u} m}
    (hk : k < ⊤) (hp : k ≠ penultimate m) : k < penultimate m := by
  change k.down.val < m + 2 at hk
  have hne : k.down.val ≠ m + 1 := fun he ↦ hp (ULift.ext (Fin.ext he))
  change k.down.val < m + 1
  omega

private theorem mem_pathHom_of_omits {m : ℕ} {x y : Vertex.{u} m}
    {q : SimplexCategoryᵒᵖ} (s : (ambientHom x y).obj q)
    (k : Vertex.{u} m) (hk : k ≠ ⊤) (hs : k ∉ (s.obj (Fin.last _)).I) :
    s ∈ (pathHom x y).obj q := by
  by_cases hp : x = ⊥ ∧ y = penultimate m
  · obtain ⟨rfl, rfl⟩ := hp
    apply (mem_pathHom_penultimate_iff m s).2
    have hbot : k ≠ ⊥ := fun h ↦ hs (h.symm ▸ (s.obj _).left)
    have hpen : k ≠ penultimate m := fun h ↦ hs (h.symm ▸ (s.obj _).right)
    exact ⟨k, bot_lt_iff_ne_bot.2 hbot, earlier_of_lt_top (lt_top_iff_ne_top.2 hk) hpen,
      Or.inl hs⟩
  by_cases he : x = ⊥ ∧ y = ⊤
  · obtain ⟨rfl, rfl⟩ := he
    apply (mem_pathHom_extreme_iff m s).2
    by_cases h : k = penultimate m
    · exact Or.inr (h ▸ hs)
    · exact Or.inl ⟨k, bot_lt_iff_ne_bot.2 (fun h ↦ hs (h.symm ▸ (s.obj _).left)),
        earlier_of_lt_top (lt_top_iff_ne_top.2 hk) h, Or.inl hs⟩
  rw [pathHom_eq_top hp he]
  trivial

private theorem coface_range_le {m : ℕ} (j : Fin (m + 3)) (hj : j ≠ Fin.last (m + 2))
    (x y : cosimplicialThickening.{u}.obj ⦋m + 1⦌) :
    let F := cosimplicialThickening.{u}.map (SimplexCategory.δ j)
    Subcomplex.range (F.map x y) ≤ pathHom (F.obj x).as (F.obj y).as := by
  dsimp only
  rintro q _ ⟨s, rfl⟩
  apply mem_pathHom_of_omits _ (ULift.up j) (fun h ↦ hj (congrArg ULift.down h))
  let t : (SimplicialThickening.mk x.as ⟶[SSet.{u}] SimplicialThickening.mk y.as).obj q := s
  change ULift.up j ∉ (SimplexCategory.δ j).toOrderHom.uliftMap '' (t.obj (Fin.last _)).I
  rintro ⟨v, _, hv⟩
  exact Fin.succAbove_ne j v.down (congrArg ULift.down hv)

set_option backward.isDefEq.respectTransparency false in
/-- Every allowed ordinal coface has an actual enriched lift to the restricted
path category. On each hom the lift is induced by the image of the ordinal map. -/
def ordinalCoface {m : ℕ} (j : Fin (m + 3)) (hj : j ≠ Fin.last (m + 2)) :
    cosimplicialThickening.{u}.obj ⦋m + 1⦌ ⟶ EnrichedCat.of SSet.{u} (PathModel.{u} m) where
  obj x := ⟨((cosimplicialThickening.map (SimplexCategory.δ j)).obj x).as⟩
  map x y := Subcomplex.lift _ (coface_range_le j hj x y)
  map_id x := by
    let F := cosimplicialThickening.{u}.map (SimplexCategory.δ j)
    change _ = Subcomplex.lift _ (range_id_le_pathHom (F.obj x).as)
    apply (cancel_mono (pathHom (F.obj x).as (F.obj x).as).ι).mp
    rw [Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι]
    exact F.map_id x
  map_comp x y z := by
    let F := cosimplicialThickening.{u}.map (SimplexCategory.δ j)
    change _ = _ ≫ Subcomplex.lift _
      (range_comp_le_pathHom (F.obj x).as (F.obj y).as (F.obj z).as)
    apply (cancel_mono (pathHom (F.obj x).as (F.obj z).as).ι).mp
    rw [Category.assoc, Subcomplex.lift_ι, Category.assoc, Subcomplex.lift_ι,
      ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      Subcomplex.lift_ι, Subcomplex.lift_ι]
    exact F.map_comp x y z

set_option backward.isDefEq.respectTransparency false in
/-- The lift of an allowed coface followed by the restricted inclusion is the
original ordinal coface map. -/
theorem ordinalCoface_comp {m : ℕ} (j : Fin (m + 3)) (hj : j ≠ Fin.last (m + 2)) :
    ordinalCoface.{u} j hj ≫ inclusion m = cosimplicialThickening.map (SimplexCategory.δ j) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ ?_
  rw [eqToHom_refl, Category.comp_id]
  exact Subcomplex.lift_ι _ (coface_range_le j hj x y)

private theorem modelFactorization (m : ℕ) :
    ∃! l, l ≫ inclusion.{u} m = toThickening m ∧
      ∀ j hj, coherentRealization.map (horn.ι (Fin.last (m + 2)) j hj) ≫ l =
        coherentRealizationStdSimplexIso.hom.app ⦋m + 1⦌ ≫ ordinalCoface j hj :=
  coherentLastHornToThickening_factorization (n := m + 1)
    (inclusion m) (fun j hj ↦ ordinalCoface j hj) ordinalCoface_comp

/-- The actual coherent last horn maps to the restricted ordinal path category. -/
def toPathModel (m : ℕ) :
    coherentRealization.obj (Λ[m + 2, Fin.last (m + 2)] : SSet.{u}) ⟶
      EnrichedCat.of SSet.{u} (PathModel.{u} m) :=
  (modelFactorization m).exists.choose

/-- The restricted comparison recovers the actual coherent horn inclusion. -/
theorem toPathModel_comp (m : ℕ) :
    toPathModel.{u} m ≫ inclusion m = toThickening m :=
  (modelFactorization m).exists.choose_spec.1

/-- The restricted comparison assembles the given allowed ordinal coface lifts. -/
theorem coface_toPathModel {m : ℕ} (j : Fin (m + 3)) (hj : j ≠ Fin.last (m + 2)) :
    coherentRealization.map (horn.ι (Fin.last (m + 2)) j hj) ≫ toPathModel.{u} m =
      coherentRealizationStdSimplexIso.hom.app ⦋m + 1⦌ ≫ ordinalCoface j hj :=
  (modelFactorization m).exists.choose_spec.2 j hj

private theorem range_le_pathHom (m : ℕ)
    (a b : coherentRealization.obj (Λ[m + 2, Fin.last (m + 2)] : SSet.{u})) :
    Subcomplex.range ((toThickening m).map a b) ≤
      pathHom ((toThickening m).obj a).as ((toThickening m).obj b).as := by
  rw [← toPathModel_comp]
  rintro q _ ⟨t, rfl⟩
  exact ((toPathModel m).map a b |>.app q t).property

private theorem pathHom_cases {m : ℕ} {x y : Vertex.{u} m} {q : SimplexCategoryᵒᵖ}
    (s : (ambientHom x y).obj q) (hs : s ∈ (pathHom x y).obj q) :
    (∃ k : Vertex.{u} m, k ≠ ⊤ ∧ k ∉ (s.obj (Fin.last _)).I) ∨
      (∃ k : Vertex.{u} m, ⊥ < k ∧ k < penultimate m ∧ k ∈ (s.obj 0).I) := by
  have hpen : penultimate.{u} m < ⊤ := Fin.castSucc_lt_last _
  have split (h : ∃ k : Vertex.{u} m, ⊥ < k ∧ k < penultimate m ∧
      (k ∉ (s.obj (Fin.last _)).I ∨ k ∈ (s.obj 0).I)) :
      (∃ k : Vertex.{u} m, k ≠ ⊤ ∧ k ∉ (s.obj (Fin.last _)).I) ∨
        (∃ k : Vertex.{u} m, ⊥ < k ∧ k < penultimate m ∧ k ∈ (s.obj 0).I) := by
    rcases h with ⟨k, hk, hk', h | h⟩
    · exact Or.inl ⟨k, (hk'.trans hpen).ne, h⟩
    · exact Or.inr ⟨k, hk, hk', h⟩
  by_cases hx : x = ⊥
  swap
  · exact Or.inl ⟨⊥, bot_ne_top,
      fun h ↦ hx (le_bot_iff.1 ((s.obj _).left_le _ h))⟩
  subst x
  by_cases hp : y = penultimate m
  · subst y
    exact split ((mem_pathHom_penultimate_iff m s).1 hs)
  by_cases hy : y = ⊤
  · subst y
    rcases (mem_pathHom_extreme_iff m s).1 hs with h | h
    · exact split h
    · exact Or.inl ⟨penultimate m, hpen.ne, h⟩
  · exact Or.inl ⟨penultimate m, hpen.ne, fun h ↦
      (earlier_of_lt_top (lt_top_iff_ne_top.2 hy) hp).not_ge ((s.obj _).le_right _ h)⟩

/-- For every pair of actual coherent horn vertices, the simplicial hom image
in the ordinal thickening is exactly the corresponding restricted path hom. -/
theorem range_toThickening_map (m : ℕ)
    (a b : coherentRealization.obj (Λ[m + 2, Fin.last (m + 2)] : SSet.{u})) :
    Subcomplex.range ((toThickening m).map a b) =
      pathHom ((toThickening m).obj a).as ((toThickening m).obj b).as := by
  refine le_antisymm (range_le_pathHom m a b) ?_
  intro q s hs
  let t : (ambientHom ((toThickening m).obj a).as ((toThickening m).obj b).as).obj q := s
  rcases pathHom_cases t hs with ⟨k, hk, hs⟩ | ⟨k, hk, hk', hs⟩
  · exact mem_hom_range_of_omits t k.down (fun h ↦ hk (ULift.ext h))
      (fun i hi ↦ hs (SimplicialThickening.monotone_chain t (Fin.le_last i) hi))
  · exact mem_hom_range_of_fixed t hk hk'
      (fun i ↦ SimplicialThickening.monotone_chain t (Fin.zero_le i) hs)

end

end HigherToposTheory.LastHornCoherentPathLifts

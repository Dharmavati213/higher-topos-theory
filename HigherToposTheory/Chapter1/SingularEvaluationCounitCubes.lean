module

public import HigherToposTheory.Chapter1.SingularEvaluationCounit
public import HigherToposTheory.Chapter1.RealizationProductProbes

/-!
# Relative cube lifts for singular evaluation

For the geometric comparison in [HTT p. 19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=37)
and [Remark 1.2.10.2, p. 43](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61),
the actual evaluation map lifts based cubes at realized singular vertices.
Iterated products of `Δ[1]` realize to topological cubes with their endpoint
faces. Adjunction and the face equations keep the entire boundary at the
chosen vertex.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite
open scoped unitInterval Topology Topology.Homotopy

universe u

namespace HigherToposTheory
noncomputable section

private abbrev simplicialCube (n : ℕ) : SSet.{u} :=
  match n with
  | 0 => Δ[0]
  | n + 1 => Δ[1] ⊗ simplicialCube n

private def cubeCons (n : ℕ) : (Fin (n + 1) → I) ≃ₜ I × (Fin n → I) where
  toFun t := (t 0, Fin.tail t)
  invFun p := Fin.cons p.1 p.2
  left_inv := Fin.cons_self_tail
  right_inv p := by
    obtain ⟨x, t⟩ := p
    let s : Fin (n + 1) → I := Fin.cons x t
    change (s 0, Fin.tail s) = (x, t)
    simp only [s, Fin.cons_zero, Fin.tail_cons]
  continuous_toFun := (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ)
  continuous_invFun := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using (continuous_fst : Continuous (Prod.fst : I × (Fin n → I) → I))
    · simpa only [Fin.cons_succ, Function.comp_def] using (continuous_apply j).comp
        (continuous_snd : Continuous (Prod.snd : I × (Fin n → I) → (Fin n → I)))

private def intervalHomeo : |(Δ[1] : SSet.{u})| ≃ₜ I :=
  (TopCat.homeoOfIso stdSimplex.toTopObjIsoI).trans Homeomorph.ulift

private def simplicialCubeHomeo (n : ℕ) : |simplicialCube.{u} n| ≃ₜ (Fin n → I) :=
  match n with
  | 0 => by
    change |(Δ[0] : SSet.{u})| ≃ₜ (Fin 0 → I)
    letI : Unique (Fin 0 → I) := ⟨⟨fun _ => 0⟩, fun f => funext fun i => i.elim0⟩
    exact { toEquiv := Equiv.ofUnique _ _
            continuous_toFun := continuous_of_const fun _ _ => Subsingleton.elim _ _
            continuous_invFun := continuous_of_const fun _ _ => Subsingleton.elim _ _ }
  | n + 1 =>
    haveI := isIso_prodComparison_stdSimplex_left 1 (simplicialCube.{u} n)
    let productHomeo := TopCat.homeoOfIso (asIso (prodComparison toTop (Δ[1] : SSet.{u}) (simplicialCube n)))
    productHomeo.trans ((intervalHomeo.prodCongr (simplicialCubeHomeo n)).trans (cubeCons n).symm)

private theorem simplicialCubeHomeo_succ (n : ℕ) (t : |simplicialCube.{u} (n + 1)|) :
    simplicialCubeHomeo (n + 1) t =
      Fin.cons (intervalHomeo (toTop.map (fst (Δ[1] : SSet.{u}) (simplicialCube n)) t))
        (simplicialCubeHomeo n (toTop.map (snd (Δ[1] : SSet.{u}) (simplicialCube n)) t)) := by
  rfl

private def endpoint (right : Bool) : I := if right then 1 else 0

private def endpointInclusion (right : Bool) : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  if right then stdSimplex.δ 0 else stdSimplex.δ 1

private def endpointMap (right : Bool) {Y : SSet.{u}} : Y ⟶ Δ[1] :=
  SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ endpointInclusion right

private theorem intervalHomeo_endpointMap {Y : SSet.{u}} (right : Bool) (t : |Y|) :
    intervalHomeo (toTop.map (endpointMap right) t) = endpoint right := by
  have evalInclusion : toTop.map (endpointInclusion.{u} right) ≫ stdSimplex.toTopObjIsoI.hom =
      TopCat.const (X := |(Δ[0] : SSet.{u})|) (ULift.up (endpoint right)) := by
    apply (sSetTopAdj.homEquiv (Δ[0] : SSet.{u}) TopCat.I.{u}).injective
    rw [Adjunction.homEquiv_naturality_left, sSetTopAdj_homEquiv_stdSimplex_zero]
    change endpointInclusion right ≫ stdSimplex.toSSetObjI = _
    cases right
    · exact stdSimplex.δ_one_toSSetObjI.{u}
    · exact stdSimplex.δ_zero_toSSetObjI.{u}
  unfold endpointMap
  rw [Functor.map_comp]
  change ULift.down ((toTop.map _ ≫ stdSimplex.toTopObjIsoI.hom) (toTop.map _ t)) = _
  rw [evalInclusion]
  rfl

private def cubeFace (n : ℕ) (i : Fin (n + 1)) (right : Bool) :
    simplicialCube.{u} n ⟶ simplicialCube (n + 1) :=
  match n with
  | 0 => lift (endpointMap right) (𝟙 _)
  | n + 1 => Fin.cases (lift (endpointMap right) (𝟙 _))
      (fun j => 𝟙 (Δ[1] : SSet.{u}) ⊗ₘ cubeFace n j right) i

private theorem cubeFace_zero (n : ℕ) (right : Bool) :
    cubeFace.{u} n 0 right = lift (endpointMap right) (𝟙 _) := by
  cases n <;> rfl

private theorem cubeFace_succ (n : ℕ) (i : Fin (n + 1)) (right : Bool) :
    cubeFace.{u} (n + 1) i.succ right = 𝟙 (Δ[1] : SSet.{u}) ⊗ₘ cubeFace n i right := rfl

private theorem simplicialCubeHomeo_face_zero (n : ℕ) (right : Bool) (t : |simplicialCube.{u} n|) :
    simplicialCubeHomeo (n + 1) (toTop.map (cubeFace n 0 right) t) =
      Fin.cons (endpoint right) (simplicialCubeHomeo n t) := by
  rw [simplicialCubeHomeo_succ]
  change Fin.cons (α := fun _ : Fin (n + 1) => I)
    (intervalHomeo ((toTop.map (cubeFace n 0 right) ≫ toTop.map (fst _ _)) t))
    (simplicialCubeHomeo n ((toTop.map (cubeFace n 0 right) ≫ toTop.map (snd _ _)) t)) = _
  rw [← Functor.map_comp, ← Functor.map_comp, cubeFace_zero, lift_fst, lift_snd]
  rw [show toTop.map (𝟙 (simplicialCube n)) = 𝟙 |simplicialCube n| from toTop.map_id _]
  exact congrArg (fun z : I => Fin.cons (α := fun _ : Fin (n + 1) => I) z (simplicialCubeHomeo n t))
    (intervalHomeo_endpointMap right t)

private theorem simplicialCubeHomeo_face_succ (n : ℕ) (i : Fin (n + 1)) (right : Bool)
    (t : |simplicialCube.{u} (n + 1)|) :
    simplicialCubeHomeo (n + 2) (toTop.map (cubeFace (n + 1) i.succ right) t) =
      Fin.cons (intervalHomeo (toTop.map (fst (Δ[1] : SSet.{u}) (simplicialCube n)) t))
        (simplicialCubeHomeo (n + 1)
          (toTop.map (cubeFace n i right) (toTop.map (snd (Δ[1] : SSet.{u}) (simplicialCube n)) t))) := by
  rw [simplicialCubeHomeo_succ]
  change Fin.cons (α := fun _ : Fin (n + 2) => I)
    (intervalHomeo ((toTop.map (cubeFace (n + 1) i.succ right) ≫ toTop.map (fst _ _)) t))
    (simplicialCubeHomeo (n + 1) ((toTop.map (cubeFace (n + 1) i.succ right) ≫ toTop.map (snd _ _)) t)) = _
  rw [← Functor.map_comp, ← Functor.map_comp, cubeFace_succ, tensorHom_fst, tensorHom_snd,
    Category.comp_id, Functor.map_comp]
  rfl

private theorem simplicialCubeHomeo_face_boundary (n : ℕ) (i : Fin (n + 1)) (right : Bool)
    (t : |simplicialCube.{u} n|) :
    simplicialCubeHomeo (n + 1) (toTop.map (cubeFace n i right) t) ∈ Cube.boundary (Fin (n + 1)) := by
  refine ⟨i, ?_⟩
  induction n with
  | zero =>
    rw [Fin.eq_zero i, simplicialCubeHomeo_face_zero, Fin.cons_zero]
    cases right <;> simp [endpoint]
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [simplicialCubeHomeo_face_zero, Fin.cons_zero]
      cases right <;> simp [endpoint]
    · rw [simplicialCubeHomeo_face_succ, Fin.cons_succ]
      exact ih j _

private theorem simplicialCubeHomeo_mem_face_zero (n : ℕ) (t : Fin (n + 1) → I) (right : Bool)
    (h : t 0 = endpoint right) :
    ∃ p : |simplicialCube.{u} n|, simplicialCubeHomeo (n + 1) (toTop.map (cubeFace n 0 right) p) = t := by
  refine ⟨(simplicialCubeHomeo n).symm (Fin.tail t), ?_⟩
  rw [simplicialCubeHomeo_face_zero, Homeomorph.apply_symm_apply, ← h, Fin.cons_self_tail]

private theorem simplicialCubeHomeo_boundary_covered (n : ℕ) (t : Fin (n + 1) → I)
    (h : t ∈ Cube.boundary (Fin (n + 1))) :
    ∃ (i : Fin (n + 1)) (right : Bool) (p : |simplicialCube.{u} n|),
      simplicialCubeHomeo (n + 1) (toTop.map (cubeFace n i right) p) = t := by
  obtain ⟨i, hi⟩ := h
  induction n with
  | zero =>
    rw [Fin.eq_zero i] at hi
    obtain h | h := hi
    · exact ⟨0, false, simplicialCubeHomeo_mem_face_zero 0 t false h⟩
    · exact ⟨0, true, simplicialCubeHomeo_mem_face_zero 0 t true h⟩
  | succ n ih =>
    revert hi
    refine Fin.cases (fun hi => ?_) (fun j hj => ?_) i
    · obtain h | h := hi
      · exact ⟨0, false, simplicialCubeHomeo_mem_face_zero (n + 1) t false h⟩
      · exact ⟨0, true, simplicialCubeHomeo_mem_face_zero (n + 1) t true h⟩
    · obtain ⟨k, right, q, hq⟩ := ih (Fin.tail t) j hj
      let p : |simplicialCube.{u} (n + 1)| := (simplicialCubeHomeo (n + 1)).symm
        (Fin.cons (t 0) (simplicialCubeHomeo n q))
      have hp : simplicialCubeHomeo (n + 1) p = Fin.cons (t 0) (simplicialCubeHomeo n q) :=
        Homeomorph.apply_symm_apply _ _
      have hfirst := congrFun hp 0
      rw [simplicialCubeHomeo_succ, Fin.cons_zero, Fin.cons_zero] at hfirst
      have htail := congrArg Fin.tail hp
      rw [simplicialCubeHomeo_succ, Fin.tail_cons, Fin.tail_cons] at htail
      refine ⟨k.succ, right, p, ?_⟩
      rw [simplicialCubeHomeo_face_succ, hfirst, (simplicialCubeHomeo n).injective htail, hq,
        Fin.cons_self_tail]

private theorem toTop_const_apply {A B : SSet.{u}} (v : B _⦋0⦌) (p : |A|) :
    toTop.map (SSet.const v) p = realizedVertex v := by
  let z := stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 1)
  let k : (Δ[0] : SSet.{u}) ⟶ B := SSet.yonedaEquiv.symm v
  have hk : k = SSet.const v := SSet.yonedaEquiv_symm_zero v
  have h : (SSet.const z : A ⟶ Δ[0]) ≫ k = SSet.const v := by
    rw [hk, SSet.comp_const]
  rw [← h, Functor.map_comp]
  change toTop.map k (toTop.map (SSet.const z) p) = _
  rw [Subsingleton.elim (toTop.map (SSet.const z) p) (realizedVertex z), realizedVertex_naturality, hk]
  congr 1
  change B.map (⦋0⦌.const ⦋0⦌ 0).op v = v
  simp [SimplexCategory.const_eq_id]

/-- Every finite based cube at the evaluation of a realized singular vertex lifts
through the actual evaluation map with its whole boundary at the chosen vertex. -/
theorem singularEvaluationCounit_genLoop_surjective {X : TopCat.{u}}
    (v : (TopCat.toSSet.obj X) _⦋0⦌) (n : ℕ) :
    Function.Surjective (postcomposeGenLoop (N := Fin n) (sSetTopAdj.counit.app X).hom
      (x := realizedVertex v)) := by
  intro p
  let g : |simplicialCube.{u} n| ⟶ X := TopCat.ofHom (p.val.comp (simplicialCubeHomeo n))
  let e : simplicialCube.{u} n ⟶ TopCat.toSSet.obj X := sSetTopAdj.homEquiv _ _ g
  have liftFace (m : ℕ) (i : Fin (m + 1)) (right : Bool)
      (r : GenLoop (Fin (m + 1)) X ((sSetTopAdj.counit.app X) (realizedVertex v))) :
      cubeFace m i right ≫ (sSetTopAdj.homEquiv _ X
        (TopCat.ofHom (r.val.comp (simplicialCubeHomeo (m + 1))))) =
          SSet.const v := by
    rw [← Adjunction.homEquiv_naturality_left]
    have hr : toTop.map (cubeFace m i right) ≫
        TopCat.ofHom (r.val.comp (simplicialCubeHomeo (m + 1))) =
          TopCat.const ((sSetTopAdj.counit.app X) (realizedVertex v)) := by
      ext t
      exact GenLoop.boundary r _ (simplicialCubeHomeo_face_boundary m i right t)
    rw [hr, Adjunction.homEquiv_unit, TopCat.toSSet_map_const, SSet.comp_const,
      singularEvaluationCounit_realizedVertex, Equiv.symm_apply_apply]
  let q : GenLoop (Fin n) |TopCat.toSSet.obj X| (realizedVertex v) :=
    ⟨(toTop.map e).hom.comp (simplicialCubeHomeo n).symm, by
      intro t ht
      cases n with
      | zero => exact (ht.choose.elim0)
      | succ m =>
        obtain ⟨i, right, z, hz⟩ := simplicialCubeHomeo_boundary_covered m t ht
        change toTop.map e ((simplicialCubeHomeo (m + 1)).symm t) = _
        rw [← hz, Homeomorph.symm_apply_apply]
        change (toTop.map (cubeFace m i right) ≫ toTop.map e) z = _
        rw [← Functor.map_comp, liftFace m i right p, toTop_const_apply]⟩
  refine ⟨q, GenLoop.ext _ _ fun t => ?_⟩
  have he : toTop.map e ≫ sSetTopAdj.counit.app X = g := by
    rw [← sSetTopAdj.homEquiv_counit (simplicialCube n) X e]
    exact Equiv.symm_apply_apply _ _
  change (toTop.map e ≫ sSetTopAdj.counit.app X) ((simplicialCubeHomeo n).symm t) = p t
  rw [he]
  exact congrArg p (Homeomorph.apply_symm_apply _ t)

/-- Evaluation is surjective on each positive homotopy group based at a
realized singular vertex, using the actual induced homomorphism. -/
theorem singularEvaluationCounit_homotopyGroupMap_surjective {X : TopCat.{u}}
    (v : (TopCat.toSSet.obj X) _⦋0⦌) (n : ℕ) :
    Function.Surjective (homotopyGroupMap (sSetTopAdj.counit.app X).hom (realizedVertex v) n) := by
  intro a
  obtain ⟨p⟩ := a
  obtain ⟨q, hq⟩ := singularEvaluationCounit_genLoop_surjective v (n + 1) p
  exact ⟨⟦q⟧, by rw [homotopyGroupMap_mk, hq]; rfl⟩

end
end HigherToposTheory

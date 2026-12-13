module

public import HigherToposTheory.Chapter1.SingularEvaluationCounit
public import HigherToposTheory.Chapter1.RealizedPrism

/-!
# Relative cube lifts for singular evaluation

For the geometric comparison in [HTT p. 19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=37)
and [Remark 1.2.10.2, p. 43](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61),
the actual evaluation map lifts based cubes at realized singular vertices.
Iterated products of `Δ[1]` realize to topological cubes with their endpoint
faces. Adjunction and the face equations keep the entire boundary at the
chosen vertex.

For a based class represented by the realization of a simplicial map on a
cube with represented boundary, the same interval comparison lifts a
nullhomotopy of its evaluation on the prism. The source class is then trivial.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite
open scoped unitInterval Topology Topology.Homotopy

universe u

namespace HigherToposTheory
open RealizedPrism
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

private def simplicialCubeHomeo (n : ℕ) : |simplicialCube.{u} n| ≃ₜ (Fin n → I) :=
  match n with
  | 0 => by
    change |(Δ[0] : SSet.{u})| ≃ₜ (Fin 0 → I)
    letI : Unique (Fin 0 → I) := ⟨⟨fun _ => 0⟩, fun f => funext fun i => i.elim0⟩
    exact { toEquiv := Equiv.ofUnique _ _
            continuous_toFun := continuous_of_const fun _ _ => Subsingleton.elim _ _
            continuous_invFun := continuous_of_const fun _ _ => Subsingleton.elim _ _ }
  | n + 1 =>
    (homeo (simplicialCube n)).trans
      (((Homeomorph.refl I).prodCongr (simplicialCubeHomeo n)).trans (cubeCons n).symm)

private theorem simplicialCubeHomeo_succ (n : ℕ) (t : |simplicialCube.{u} (n + 1)|) :
    simplicialCubeHomeo (n + 1) t =
      Fin.cons (homeo (simplicialCube n) t).1
        (simplicialCubeHomeo n (homeo (simplicialCube n) t).2) := by
  rfl

private def cubeFace (n : ℕ) (i : Fin (n + 1)) (right : Bool) :
    simplicialCube.{u} n ⟶ simplicialCube (n + 1) :=
  match n with
  | 0 => RealizedPrism.face _ right
  | n + 1 => Fin.cases (RealizedPrism.face _ right)
      (fun j => 𝟙 (Δ[1] : SSet.{u}) ⊗ₘ cubeFace n j right) i

private theorem cubeFace_zero (n : ℕ) (right : Bool) :
    cubeFace.{u} n 0 right = RealizedPrism.face _ right := by
  cases n <;> rfl

private theorem cubeFace_succ (n : ℕ) (i : Fin (n + 1)) (right : Bool) :
    cubeFace.{u} (n + 1) i.succ right = 𝟙 (Δ[1] : SSet.{u}) ⊗ₘ cubeFace n i right := rfl

private theorem simplicialCubeHomeo_face_zero (n : ℕ) (right : Bool) (t : |simplicialCube.{u} n|) :
    simplicialCubeHomeo (n + 1) (toTop.map (cubeFace n 0 right) t) =
      Fin.cons (endpoint right) (simplicialCubeHomeo n t) := by
  rw [simplicialCubeHomeo_succ, cubeFace_zero, homeo_face]

private theorem simplicialCubeHomeo_face_succ (n : ℕ) (i : Fin (n + 1)) (right : Bool)
    (t : |simplicialCube.{u} (n + 1)|) :
    simplicialCubeHomeo (n + 2) (toTop.map (cubeFace (n + 1) i.succ right) t) =
      Fin.cons (homeo (simplicialCube n) t).1
        (simplicialCubeHomeo (n + 1)
          (toTop.map (cubeFace n i right) (homeo (simplicialCube n) t).2)) := by
  rw [simplicialCubeHomeo_succ, cubeFace_succ, homeo_naturality]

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

private theorem homEquiv_constEvaluation {X : TopCat.{u}} (v : (TopCat.toSSet.obj X) _⦋0⦌)
    (A : SSet.{u}) :
    sSetTopAdj.homEquiv A X (TopCat.const ((sSetTopAdj.counit.app X) (realizedVertex v))) =
      SSet.const v := by
  rw [Adjunction.homEquiv_unit, TopCat.toSSet_map_const, SSet.comp_const,
    singularEvaluationCounit_realizedVertex, Equiv.symm_apply_apply]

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
    rw [hr, homEquiv_constEvaluation]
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

/-- A kernel class represented by a simplicial map on a realized cube is trivial.
The subcomplex `B` realizes to the entire boundary under the homeomorphism `e`.
The image nullhomotopy lifts to the prism with time faces given by the original
representative and the constant vertex. -/
theorem singularEvaluationCounit_represented_kernel {X : TopCat.{u}}
    (v : (TopCat.toSSet.obj X) _⦋0⦌) (n : ℕ) {T : SSet.{u}} (B : T.Subcomplex)
    (e : |T| ≃ₜ I^(Fin (n + 1))) (a : T ⟶ TopCat.toSSet.obj X)
    (q : GenLoop (Fin (n + 1)) |TopCat.toSSet.obj X| (realizedVertex v))
    (hB : Set.range (toTop.map B.ι) = e ⁻¹' Cube.boundary (Fin (n + 1)))
    (ha : ∀ z : |T|, toTop.map a z = q (e z))
    (h : homotopyGroupMap (sSetTopAdj.counit.app X).hom (realizedVertex v) n ⟦q⟧ = 1) :
    ⟦q⟧ = (1 : π_ (n + 1) |TopCat.toSSet.obj X| (realizedVertex v)) := by
  rw [homotopyGroupMap_mk, HomotopyGroup.one_def] at h
  obtain ⟨H⟩ := (Quotient.exact h : GenLoop.Homotopic
    (postcomposeGenLoop (sSetTopAdj.counit.app X).hom q) GenLoop.const)
  let g : |(Δ[1] : SSet.{u}) ⊗ T| ⟶ X := TopCat.ofHom
    (H.toContinuousMap.comp ((homeo T).trans ((Homeomorph.refl I).prodCongr e)))
  let k : Δ[1] ⊗ T ⟶ TopCat.toSSet.obj X := sSetTopAdj.homEquiv _ _ g
  have hg (t : |(Δ[1] : SSet.{u}) ⊗ T|) :
      g t = H ((homeo T t).1, e (homeo T t).2) := rfl
  have hleft : RealizedPrism.face T false ≫ k = a := by
    change RealizedPrism.face T false ≫ sSetTopAdj.homEquiv _ _ g = a
    rw [← Adjunction.homEquiv_naturality_left]
    apply (sSetTopAdj.homEquiv T X).symm.injective
    rw [Equiv.symm_apply_apply, sSetTopAdj.homEquiv_counit T X a]
    ext t
    change g (toTop.map (RealizedPrism.face T false) t) = (sSetTopAdj.counit.app X) (toTop.map a t)
    rw [hg, homeo_face]
    change H (0, e t) = _
    rw [H.apply_zero, ha]
    rfl
  have hright : RealizedPrism.face T true ≫ k = SSet.const v := by
    change RealizedPrism.face T true ≫ sSetTopAdj.homEquiv _ _ g = SSet.const v
    rw [← Adjunction.homEquiv_naturality_left]
    have hr : toTop.map (RealizedPrism.face T true) ≫ g =
        TopCat.const ((sSetTopAdj.counit.app X) (realizedVertex v)) := by
      ext t
      change g (toTop.map (RealizedPrism.face T true) t) = _
      rw [hg, homeo_face]
      change H (1, e t) = _
      exact H.apply_one _
    rw [hr, homEquiv_constEvaluation]
  let i : (Δ[1] : SSet.{u}) ⊗ (B : SSet.{u}) ⟶ Δ[1] ⊗ T := 𝟙 (Δ[1] : SSet.{u}) ⊗ₘ B.ι
  have hside : i ≫ k = SSet.const v := by
    change i ≫ sSetTopAdj.homEquiv _ _ g = SSet.const v
    rw [← Adjunction.homEquiv_naturality_left]
    have hs : toTop.map i ≫ g = TopCat.const ((sSetTopAdj.counit.app X) (realizedVertex v)) := by
      ext t
      change g (toTop.map i t) = _
      rw [hg, homeo_naturality B.ι]
      have ht : e (toTop.map B.ι (homeo B t).2) ∈ Cube.boundary (Fin (n + 1)) := by
        rw [← Set.mem_preimage, ← hB]
        exact Set.mem_range_self _
      exact (H.eq_fst _ ht).trans (GenLoop.boundary (postcomposeGenLoop (sSetTopAdj.counit.app X).hom q) _ ht)
    rw [hs, homEquiv_constEvaluation]
  let K : C(I × (I^(Fin (n + 1))), |TopCat.toSSet.obj X|) :=
    (toTop.map k).hom.comp ((Homeomorph.refl I).prodCongr e.symm |>.trans (homeo T).symm)
  have hK (s : I) (t : I^(Fin (n + 1))) :
      K (s, t) = toTop.map k ((homeo T).symm (s, e.symm t)) := rfl
  have hend (right : Bool) (t : I^(Fin (n + 1))) :
      K (endpoint right, t) = toTop.map (RealizedPrism.face T right ≫ k) (e.symm t) := by
    rw [hK, ← homeo_face right (e.symm t), Homeomorph.symm_apply_apply, Functor.map_comp]
    rfl
  rw [HomotopyGroup.one_def]
  apply Quotient.sound
  change GenLoop.Homotopic q GenLoop.const
  refine ⟨⟨⟨K, ?_, ?_⟩, ?_⟩⟩
  · intro t
    change K (endpoint false, t) = q t
    rw [hend, hleft, ha, Homeomorph.apply_symm_apply]
  · intro t
    change K (endpoint true, t) = realizedVertex v
    rw [hend, hright, toTop_const_apply]
  · intro s t ht
    change K (s, t) = q t
    rw [GenLoop.boundary q t ht, hK]
    have ht' : e.symm t ∈ Set.range (toTop.map B.ι) := by
      rw [hB, Set.mem_preimage, Homeomorph.apply_symm_apply]
      exact ht
    obtain ⟨w, hw⟩ := ht'
    have hw' : toTop.map i ((homeo B).symm (s, w)) = (homeo T).symm (s, e.symm t) := by
      apply (homeo T).injective
      rw [homeo_naturality B.ι, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, hw]
    rw [← hw']
    change (toTop.map i ≫ toTop.map k) ((homeo B).symm (s, w)) = _
    rw [← Functor.map_comp, hside, toTop_const_apply]

end
end HigherToposTheory

module

public import HigherToposTheory.Chapter1.WeakHomotopyEquivalences
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Order.Interval.Set.IsoIoo

/-!
# Sphere maps and weak homotopy equivalences

The cube with its boundary collapsed represents a pointed Euclidean sphere.
This permits using the Book's cubical weak homotopy equivalences on actual
sphere maps, as needed in the forward direction of HTT Proposition 5.3.1.15.
-/

@[expose] public section

open scoped Topology unitInterval
open Set Metric Function Submodule

universe u v

namespace HigherToposTheory

noncomputable section

/-- The unit (n)-sphere in real Euclidean ((n + 1))-space. -/
abbrev EuclideanSphere (n : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

private theorem isClosed_cubeBoundary (N : Type) [Finite N] :
    IsClosed (Cube.boundary N) := by
  have h : Cube.boundary N = ⋃ i : N, (fun t : N → I ↦ t i) ⁻¹' ({0, 1} : Set I) := by
    ext t
    simp [Cube.boundary]
  rw [h]
  exact isClosed_iUnion_of_finite fun i ↦
    (isClosed_singleton.union isClosed_singleton).preimage (continuous_apply i)

private abbrev CubeInterior (N : Type) := (Cube.boundary N)ᶜ

private def collapseBoundary {N : Type} (t : N → I) : OnePoint (CubeInterior N) := by
  classical
  exact if ht : t ∈ CubeInterior N then ↑(⟨t, ht⟩ : CubeInterior N) else OnePoint.infty

private theorem continuous_collapseBoundary (N : Type) [Finite N] :
    Continuous (collapseBoundary (N := N)) := by
  classical
  apply continuous_def.mpr
  intro s hs
  have himage {a : Set (OnePoint (CubeInterior N))} (ha : OnePoint.infty ∉ a) :
      collapseBoundary ⁻¹' a =
        Subtype.val '' (OnePoint.some ⁻¹' a : Set (CubeInterior N)) := by
    ext t
    by_cases ht : t ∈ CubeInterior N
    · constructor
      · intro h
        exact ⟨⟨t, ht⟩, by simpa [collapseBoundary, ht] using h, rfl⟩
      · rintro ⟨⟨t, ht⟩, h, rfl⟩
        simpa [collapseBoundary, ht] using h
    · have hi : t ∉ Subtype.val '' (OnePoint.some ⁻¹' a : Set (CubeInterior N)) := by
        rintro ⟨⟨t, ht'⟩, _, rfl⟩
        exact ht ht'
      simpa [collapseBoundary, ht, ha] using hi
  by_cases hinfty : OnePoint.infty ∈ s
  · rw [← isClosed_compl_iff, ← preimage_compl, himage (by simpa using hinfty)]
    have hcompact := (OnePoint.isOpen_iff_of_mem' hinfty).mp hs
    exact (hcompact.1.image continuous_subtype_val).isClosed
  · rw [himage hinfty]
    exact (isClosed_cubeBoundary N).isOpen_compl.isOpenMap_subtype_val _
      ((OnePoint.isOpen_iff_of_notMem hinfty).mp hs)

private theorem collapseBoundary_eq_infty_iff {N : Type} {t : N → I} :
    collapseBoundary t = OnePoint.infty ↔ t ∈ Cube.boundary N := by
  by_cases ht : t ∈ Cube.boundary N
  · simp [collapseBoundary, CubeInterior, ht]
  · simp [collapseBoundary, CubeInterior, ht, OnePoint.coe_ne_infty]

private theorem collapseBoundary_fiber {N : Type} {s t : N → I}
    (h : collapseBoundary s = collapseBoundary t) :
    s = t ∨ s ∈ Cube.boundary N ∧ t ∈ Cube.boundary N := by
  by_cases hs : s ∈ Cube.boundary N
  · exact Or.inr ⟨hs, collapseBoundary_eq_infty_iff.mp
      (h.symm.trans (collapseBoundary_eq_infty_iff.mpr hs))⟩
  · have ht : t ∉ Cube.boundary N := fun ht ↦ hs
      (collapseBoundary_eq_infty_iff.mp (h.trans (collapseBoundary_eq_infty_iff.mpr ht)))
    left
    have e : (⟨s, hs⟩ : CubeInterior N) = ⟨t, ht⟩ :=
      OnePoint.coe_injective (by simpa [collapseBoundary, CubeInterior, hs, ht] using h)
    exact congrArg Subtype.val e

private theorem collapseBoundary_surjective (N : Type) [Nonempty N] :
    Surjective (collapseBoundary (N := N)) := by
  intro p
  induction p using OnePoint.rec with
  | infty =>
    exact ⟨fun _ ↦ 0, collapseBoundary_eq_infty_iff.mpr
      ⟨Classical.arbitrary N, Or.inl rfl⟩⟩
  | coe p =>
    exact ⟨p.val, by simp [collapseBoundary, p.property]⟩

private def intervalInteriorHomeomorph : Ioo (0 : ℝ) 1 ≃ₜ ℝ := by
  let e := affineHomeomorph (2 : ℝ) (-1) (by norm_num)
  have he : e '' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
    dsimp [e]
    rw [affineHomeomorph_image_Ioo _ _ _ _ (by norm_num)]
    norm_num
  exact (e.image _).trans ((Homeomorph.setCongr he).trans
    (orderIsoIooNegOneOne ℝ).symm.toHomeomorph)

private def cubeInteriorHomeomorph (N : Type) : CubeInterior N ≃ₜ (N → ℝ) := by
  let e : CubeInterior N ≃ₜ (N → Ioo (0 : ℝ) 1) :=
    { toFun t i := ⟨t.val i, by
        have ht := t.property
        change ¬ ∃ j, t.val j = 0 ∨ t.val j = 1 at ht
        have h0 : t.val i ≠ 0 := fun h ↦ ht ⟨i, Or.inl h⟩
        have h1 : t.val i ≠ 1 := fun h ↦ ht ⟨i, Or.inr h⟩
        exact ⟨lt_of_le_of_ne (t.val i).property.1
          (fun h ↦ h0 (Subtype.ext h.symm)), lt_of_le_of_ne (t.val i).property.2
          (fun h ↦ h1 (Subtype.ext h))⟩⟩
      invFun x := ⟨fun i ↦ ⟨x i, ⟨(x i).property.1.le, (x i).property.2.le⟩⟩, by
        rintro ⟨i, h | h⟩
        · exact (x i).property.1.ne (congrArg Subtype.val h).symm
        · exact (x i).property.2.ne (congrArg Subtype.val h)⟩
      left_inv t := rfl
      right_inv x := rfl
      continuous_toFun := continuous_pi fun i ↦
        (continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := (continuous_pi fun i ↦
        (continuous_subtype_val.comp (continuous_apply i)).subtype_mk _).subtype_mk _ }
  exact e.trans (Homeomorph.piCongrRight fun _ ↦ intervalInteriorHomeomorph)

private def onePointCubeInteriorSphere {n : ℕ} (p : EuclideanSphere n) :
    OnePoint (CubeInterior (Fin n)) ≃ₜ EuclideanSphere n := by
  let v : EuclideanSpace ℝ (Fin (n + 1)) := p.val
  have hv : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
  have hv₀ : v ≠ 0 := fun h ↦ by simp [h] at hv
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hdim : Module.finrank ℝ (Fin n → ℝ) = Module.finrank ℝ (ℝ ∙ v)ᗮ := by
    rw [finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := n) hv₀, Module.finrank_pi, Fintype.card_fin]
  let e := (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq hdim).some
  exact ((cubeInteriorHomeomorph (Fin n)).trans e.toHomeomorph).onePointCongr.trans
    (onePointHyperplaneHomeoUnitSphere hv)

private theorem onePointCubeInteriorSphere_infty {n : ℕ} (p : EuclideanSphere n) :
    onePointCubeInteriorSphere p OnePoint.infty = p := by
  rfl

private def sphereCube {n : ℕ} (p : EuclideanSphere (n + 1)) :
    C(Fin (n + 1) → I, EuclideanSphere (n + 1)) :=
  ⟨fun t ↦ onePointCubeInteriorSphere p (collapseBoundary t),
    (onePointCubeInteriorSphere p).continuous.comp (continuous_collapseBoundary _)⟩

private theorem sphereCube_surjective {n : ℕ} (p : EuclideanSphere (n + 1)) :
    Surjective (sphereCube p) :=
  (onePointCubeInteriorSphere p).surjective.comp (collapseBoundary_surjective _)

private theorem sphereCube_boundary {n : ℕ} (p : EuclideanSphere (n + 1)) {t : Fin (n + 1) → I}
    (ht : t ∈ Cube.boundary _) : sphereCube p t = p := by
  change onePointCubeInteriorSphere p (collapseBoundary t) = p
  rw [collapseBoundary_eq_infty_iff.mpr ht, onePointCubeInteriorSphere_infty]

private theorem sphereCube_fiber {n : ℕ} (p : EuclideanSphere (n + 1))
    {s t : Fin (n + 1) → I} (h : sphereCube p s = sphereCube p t) :
    s = t ∨ s ∈ Cube.boundary _ ∧ t ∈ Cube.boundary _ :=
  collapseBoundary_fiber ((onePointCubeInteriorSphere p).injective h)

private def spherePole (n : ℕ) : EuclideanSphere n :=
  ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩

private theorem discreteTopology_sphereZero : DiscreteTopology (EuclideanSphere 0) := by
  let e : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
  have hi : Injective e := fun x y h ↦ by
    ext i
    rwa [Subsingleton.elim i 0]
  have hm (x : EuclideanSphere 0) : e x.val ∈ ({-1, 1} : Set ℝ) := by
    have hn := mem_sphere_zero_iff_norm.mp x.property
    rw [PiLp.norm_eq_of_L2] at hn
    simpa [e, Real.norm_eq_abs, or_comm] using hn
  have : Finite ({-1, 1} : Set ℝ) := (Set.finite_singleton (1 : ℝ)).insert (-1) |>.to_subtype
  have := Finite.of_injective (fun x : EuclideanSphere 0 ↦ (⟨e x.val, hm x⟩ : ({-1, 1} : Set ℝ)))
    (fun _ _ h ↦ Subtype.ext (hi (congrArg Subtype.val h)))
  infer_instance

variable {A B : Type*} {X : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]

-- A continuous surjection from a compact space to a Hausdorff space is a quotient map.
private def descendCompactSurjection [CompactSpace A] [T2Space B] (q : C(A, B))
    (hq : Surjective q) (g : C(A, X)) (hg : ∀ a b, q a = q b → g a = g b) : C(B, X) :=
  ⟨fun b ↦ g (hq b).choose, by
    apply (q.continuous.isClosedMap.isQuotientMap q.continuous hq).continuous_iff.mpr
    convert g.continuous using 1
    exact funext fun a ↦ hg _ _ (hq (q a)).choose_spec⟩

private theorem descendCompactSurjection_apply [CompactSpace A] [T2Space B] (q : C(A, B))
    (hq : Surjective q) (g : C(A, X)) (hg : ∀ a b, q a = q b → g a = g b) (a : A) :
    descendCompactSurjection q hq g hg (q a) = g a :=
  hg _ _ (hq (q a)).choose_spec

private def sphereMapOfGenLoop {n : ℕ} (p : EuclideanSphere (n + 1)) {x : X}
    (g : GenLoop (Fin (n + 1)) X x) : C(EuclideanSphere (n + 1), X) :=
  descendCompactSurjection (sphereCube p) (sphereCube_surjective p) g.val fun _ _ h ↦
    (sphereCube_fiber p h).elim (congrArg g) fun h ↦
      (GenLoop.boundary g _ h.1).trans (GenLoop.boundary g _ h.2).symm

private theorem sphereMapOfGenLoop_apply {n : ℕ} (p : EuclideanSphere (n + 1)) {x : X}
    (g : GenLoop (Fin (n + 1)) X x) (t : Fin (n + 1) → I) :
    sphereMapOfGenLoop p g (sphereCube p t) = g t :=
  descendCompactSurjection_apply _ _ _ _ t

private def genLoopOfSphereMap {n : ℕ} (p : EuclideanSphere (n + 1))
    (g : C(EuclideanSphere (n + 1), X)) : GenLoop (Fin (n + 1)) X (g p) :=
  ⟨g.comp (sphereCube p), fun _ ht ↦ congrArg g (sphereCube_boundary p ht)⟩

private theorem homotopic_of_sphereCube {n : ℕ} (p : EuclideanSphere (n + 1))
    (g k : C(EuclideanSphere (n + 1), X))
    (h : (g.comp (sphereCube p)).HomotopicRel (k.comp (sphereCube p)) (Cube.boundary _)) :
    g.Homotopic k := by
  obtain ⟨H⟩ := h
  let q := (ContinuousMap.id I).prodMap (sphereCube p)
  have hq : Surjective q := surjective_id.prodMap (sphereCube_surjective p)
  have hH (a b : I × (Fin (n + 1) → I)) (he : q a = q b) : H.toHomotopy a = H.toHomotopy b := by
    have ht : a.1 = b.1 := congrArg (Prod.fst : I × EuclideanSphere (n + 1) → I) he
    have hs : sphereCube p a.2 = sphereCube p b.2 := congrArg (Prod.snd : I × EuclideanSphere (n + 1) → _) he
    rcases sphereCube_fiber p hs with hp | ⟨ha, hb⟩
    · exact congrArg H.toHomotopy (Prod.ext ht hp)
    · exact (H.prop a.1 a.2 ha).trans ((congrArg g hs).trans (H.prop b.1 b.2 hb).symm)
  let F := descendCompactSurjection q hq H.toHomotopy.toContinuousMap hH
  refine ⟨{ toContinuousMap := F, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro y
    obtain ⟨t, rfl⟩ := sphereCube_surjective p y
    exact (descendCompactSurjection_apply q hq _ hH (0, t)).trans (H.toHomotopy.apply_zero t)
  · intro y
    obtain ⟨t, rfl⟩ := sphereCube_surjective p y
    exact (descendCompactSurjection_apply q hq _ hH (1, t)).trans (H.toHomotopy.apply_one t)

/-- A weak homotopy equivalence onto a Euclidean sphere admits a continuous
right inverse up to free homotopy. -/
theorem IsWeakHomotopyEquivalence.exists_homotopyRightInverse_sphere {n : ℕ}
    {f : C(X, EuclideanSphere n)} (hf : IsWeakHomotopyEquivalence f) :
    ∃ s : C(EuclideanSphere n, X), (f.comp s).Homotopic (ContinuousMap.id _) := by
  cases n with
  | zero =>
    have := discreteTopology_sphereZero
    have hs (y : EuclideanSphere 0) : ∃ x, f x = y := by
      obtain ⟨c, hc⟩ := hf.1.surjective (.mk y)
      obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
      have hxy : Joined (f x) y := Quotient.exact hc
      obtain ⟨p⟩ := hxy
      exact ⟨x, by simpa using p.continuous.isConst_of_preconnectedSpace (0 : I) (1 : I)⟩
    let s : C(EuclideanSphere 0, X) := ⟨fun y ↦ (hs y).choose, continuous_of_discreteTopology⟩
    have he : f.comp s = ContinuousMap.id _ := ContinuousMap.ext fun y ↦ (hs y).choose_spec
    exact ⟨s, he ▸ ContinuousMap.Homotopic.refl _⟩
  | succ n =>
    obtain ⟨c, _⟩ := hf.1.surjective (.mk (spherePole (n + 1)))
    obtain ⟨x, _⟩ := ZerothHomotopy.mk_surjective c
    let p := f x
    let g : GenLoop (Fin (n + 1)) (EuclideanSphere (n + 1)) p :=
      genLoopOfSphereMap p (ContinuousMap.id _)
    obtain ⟨a, ha⟩ := (hf.2 x n).surjective ⟦g⟧
    obtain ⟨l⟩ := a
    have hl : GenLoop.Homotopic (postcomposeGenLoop f l) g := Quotient.exact ha
    let s := sphereMapOfGenLoop p l
    have hcomp : (f.comp s).comp (sphereCube p) = (postcomposeGenLoop f l).val :=
      ContinuousMap.ext fun t ↦ congrArg f (sphereMapOfGenLoop_apply p l t)
    refine ⟨s, homotopic_of_sphereCube p _ _ ?_⟩
    rw [hcomp]
    exact hl

/-- Precomposition by a weak homotopy equivalence onto a Euclidean sphere
preserves and reflects free nullhomotopy. -/
theorem IsWeakHomotopyEquivalence.sphere_nullhomotopic_comp_iff {n : ℕ}
    {f : C(X, EuclideanSphere n)} (hf : IsWeakHomotopyEquivalence f)
    {Y : Type v} [TopologicalSpace Y] (g : C(EuclideanSphere n, Y)) :
    (g.comp f).Nullhomotopic ↔ g.Nullhomotopic := by
  refine ⟨?_, fun h ↦ h.comp_left f⟩
  rintro ⟨y, hy⟩
  obtain ⟨s, hs⟩ := hf.exists_homotopyRightInverse_sphere
  have h : (g.comp (f.comp s)).Homotopic g :=
    (ContinuousMap.Homotopic.refl g).comp hs
  exact ⟨y, h.symm.trans (hy.comp (ContinuousMap.Homotopic.refl s))⟩

/-- If the continuous map to a point is a weak homotopy equivalence, every
map from a Euclidean sphere into its source is freely nullhomotopic. -/
theorem IsWeakHomotopyEquivalence.sphere_nullhomotopic_of_map_to_point
    {P : Type v} [TopologicalSpace P] [Subsingleton P] {f : C(X, P)}
    (hX : IsWeakHomotopyEquivalence f) {n : ℕ}
    (g : C(EuclideanSphere n, X)) : g.Nullhomotopic := by
  let p := spherePole n
  refine ⟨g p, ?_⟩
  cases n with
  | zero =>
    have := discreteTopology_sphereZero
    have hpath (y : EuclideanSphere 0) : Joined (g y) (g p) := by
      exact Quotient.exact (show ZerothHomotopy.mk (g y) = ZerothHomotopy.mk (g p) from
        hX.1.injective (congrArg ZerothHomotopy.mk (Subsingleton.elim (f (g y)) (f (g p)))))
    exact ⟨{ toFun := fun a ↦ (hpath a.2).some a.1
             continuous_toFun := continuous_prod_of_discrete_right.mpr fun y ↦
               (hpath y).some.continuous
             map_zero_left := fun y ↦ (hpath y).some.source
             map_one_left := fun y ↦ (hpath y).some.target }⟩
  | succ n =>
    let l := genLoopOfSphereMap p g
    have he : (⟦l⟧ : π_ (n + 1) X (g p)) = ⟦GenLoop.const⟧ := by
      apply (hX.2 (g p) n).injective
      simp only [homotopyGroupMap_mk]
      exact congrArg (Quotient.mk _) (GenLoop.ext _ _ fun _ ↦ Subsingleton.elim _ _)
    have h : GenLoop.Homotopic l GenLoop.const := Quotient.exact he
    exact homotopic_of_sphereCube p _ _ h

end

end HigherToposTheory

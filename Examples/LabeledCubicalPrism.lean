import HigherToposTheory.Chapter1.LabeledCubicalPrism

open CategoryTheory SSet Opposite HigherToposTheory
open HigherToposTheory.LabeledSimplicialResolution HigherToposTheory.RealizedBooleanCube
open scoped unitInterval Topology Simplicial

universe u

-- The first edge is degenerate and the last edge is not.
private def repeated : (simplicialCube.{u} 1) _⦋2⦌ :=
  (show Fin 3 →o Set (ULift.{u} (Fin 1)) from
    ⟨fun j => if j = 2 then Set.univ else ∅, by
      intro i j h
      by_cases hi : i = 2
      · simp [hi, show j = 2 by omega]
      · simp [hi]⟩).toFunctor

example : let x := (cubeSection (𝟙 (simplicialCube.{u} 1))).app _ repeated
    x.1 0 = 0 ∧ x.1 1 = 0 ∧ x.1 2 = 1 ∧ (counit.app _).app _ x = repeated := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cubeSection_label]
    exact Set.ncard_empty _
  · rw [cubeSection_label]
    exact Set.ncard_empty _
  · rw [cubeSection_label]
    change (Set.univ : Set (ULift.{u} (Fin 1))).ncard = 1
    simp
  · change ((cubeSection (𝟙 (simplicialCube.{u} 1)) ≫ counit.app _).app (op ⦋2⦌)) repeated = repeated
    rw [cubeSection_counit]
    rfl

-- Compare the lower and upper coordinate faces through the actual boundary.
example (i : Fin 2) (b : Bool) :
    let j := Subcomplex.homOfLE (face_le_boundary.{u} i b)
    cubeSection (face i b).ι ≫ functor.map j =
      j ≫ cubeSection (simplicialCubeBoundary 2).ι :=
  cubeSection_naturality _ _ _ (Subcomplex.homOfLE_ι _)

-- Take q to be the label projection on the square and prescribe the identity
-- on top. Every side of the prism must project back to its own real point.
example : ∃ P : C(I × (Fin 2 → I), |functor.obj (simplicialCube.{u} 2)|),
    (∀ s (t : Cube.boundary (Fin 2)), homeo 2 (toTop.map (counit.app _) (P (s, t))) = t.val) ∧
    (∀ s t : I, P (s, ![t, 0]) ≠ P (s, ![t, 1])) := by
  let i := (simplicialCubeBoundary.{u} 2).ι
  let q := counit.app (simplicialCube.{u} 2)
  let a := cubeSection i ≫ functor.map i
  have eq : a ≫ q = i := (Category.assoc _ _ _).trans (cubeSection_map_counit i i)
  have sq : CommSq a i q (𝟙 _) := ⟨eq.trans (Category.comp_id _).symm⟩
  obtain ⟨_, P, _, _, _, H⟩ := exists_labeledCubicalPrism q a (𝟙 _) sq
    (counit_geometricWeakEquivalence _)
  have side (s : I) (t : Cube.boundary (Fin 2)) :
      homeo 2 (toTop.map (counit.app _) (P (s, t))) = t.val := by
    obtain ⟨z, rfl⟩ := (boundaryHomeo.{u} 2).surjective t
    rw [boundaryHomeo_apply, H, eq]
    exact congrArg (homeo 2) (realized_cubeSection_map_counit i i z)
  refine ⟨P, side, ?_⟩
  intro s t e
  have h := side s ⟨![t, 0], 1, Or.inl rfl⟩
  rw [show (⟨![t, 0], 1, Or.inl rfl⟩ : Cube.boundary (Fin 2)).val = ![t, 0] from rfl, e] at h
  exact zero_ne_one (α := I) (congrFun (h.symm.trans (side s ⟨![t, 1], 1, Or.inr rfl⟩)) 1)

-- The boundary is empty for d = 0, so the prism joins the labeled points.
example {K L : SSet.{u}} (q : K ⟶ L) (hq : simplicialGeometricWeakEquivalences q)
    (a : (simplicialCubeBoundary 0 : SSet) ⟶ K) (b : simplicialCube 0 ⟶ L)
    (sq : CommSq a (simplicialCubeBoundary 0).ι q b) (z : |simplicialCube.{u} 0|) :
    ∃ (x : |functor.obj K|) (p : C(I, |functor.obj L|)),
      p 0 = toTop.map (functor.map q) x ∧
      p 1 = toTop.map (cubeSection (𝟙 (simplicialCube 0)) ≫ functor.map b) z := by
  obtain ⟨c, P, _, h₀, h₁, _⟩ := exists_labeledCubicalPrism q a b sq hq
  exact ⟨c (homeo 0 z), ⟨fun s => P (s, homeo 0 z), by fun_prop⟩, h₀ _, h₁ z⟩

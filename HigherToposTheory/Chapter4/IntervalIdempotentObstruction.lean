module

public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.UnitInterval

/-!
# The interval group in HTT Counterexample 4.4.5.19

The endpoint-fixing homeomorphisms of the real unit interval form a discrete
group. The half-interval endomorphism is injective and nonsurjective, and is
conjugate to its square. No conjugator satisfies the equality between the two
iterated conjugacies in the discussion following [HTT Counterexample 4.4.5.19](
https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=327) (printed pp. 309–310).
-/

public section

open unitInterval

namespace HigherToposTheory.IntervalIdempotentObstruction

noncomputable section

/-- The subgroup of homeomorphisms of the real closed unit interval which fix
both endpoints. Its nerve uses the underlying abstract group. -/
def endpointFixingHomeomorphisms : Subgroup (I ≃ₜ I) where
  carrier := {g | g 0 = 0 ∧ g 1 = 1}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := by
    intro g h hg hh
    exact ⟨by rw [Homeomorph.mul_apply, hh.1, hg.1],
      by rw [Homeomorph.mul_apply, hh.2, hg.2]⟩
  inv_mem' := by
    intro g hg
    exact ⟨g.symm_apply_eq.mpr hg.1.symm, g.symm_apply_eq.mpr hg.2.symm⟩

abbrev GroupOfIntervalHomeomorphisms := ↥endpointFixingHomeomorphisms

instance : CoeFun GroupOfIntervalHomeomorphisms (fun _ ↦ I → I) :=
  ⟨fun g ↦ g.val⟩

@[simp] theorem apply_zero (g : GroupOfIntervalHomeomorphisms) : g 0 = 0 :=
  g.property.1

@[simp] theorem apply_one (g : GroupOfIntervalHomeomorphisms) : g 1 = 1 :=
  g.property.2

@[simp] theorem mul_apply (g h : GroupOfIntervalHomeomorphisms) (x : I) :
    (g * h) x = g (h x) := rfl

@[simp] theorem one_apply (x : I) : (1 : GroupOfIntervalHomeomorphisms) x = x := rfl

@[ext] theorem ext {g h : GroupOfIntervalHomeomorphisms}
    (w : ∀ x : I, g x = h x) : g = h :=
  Subtype.ext (Homeomorph.ext w)

theorem strictMono (g : GroupOfIntervalHomeomorphisms) : StrictMono fun x ↦ g x :=
  g.val.continuous.strictMono_of_inj_boundedOrder
    (by change g 0 ≤ g 1; rw [apply_zero, apply_one]; exact bot_le) g.val.injective

private def double (x : I) (hx : (x : ℝ) ≤ 1 / 2) : I :=
  ⟨2 * (x : ℝ), by constructor <;> linarith [x.property.1]⟩

private def half (x : I) : I :=
  ⟨(x : ℝ) / 2, by constructor <;> linarith [x.property.1, x.property.2]⟩

private theorem half_le (x : I) : (half x : ℝ) ≤ 1 / 2 := by
  change (x : ℝ) / 2 ≤ 1 / 2
  linarith [x.property.2]

private theorem double_half (x : I) : double (half x) (half_le x) = x := by
  apply Subtype.ext
  change 2 * ((x : ℝ) / 2) = x
  ring

private theorem half_double (x : I) (hx : (x : ℝ) ≤ 1 / 2) : half (double x hx) = x := by
  apply Subtype.ext
  change 2 * (x : ℝ) / 2 = x
  ring

private def shrinkFun (g : GroupOfIntervalHomeomorphisms) (x : I) : I :=
  if hx : (x : ℝ) ≤ 1 / 2 then half (g (double x hx)) else x

private theorem shrinkFun_lower (g : GroupOfIntervalHomeomorphisms) (x : I)
    (hx : (x : ℝ) ≤ 1 / 2) : shrinkFun g x = half (g (double x hx)) :=
  dite_eq_left hx

private theorem shrinkFun_upper (g : GroupOfIntervalHomeomorphisms) (x : I)
    (hx : 1 / 2 ≤ (x : ℝ)) : shrinkFun g x = x := by
  rcases eq_or_lt_of_le hx with he | he
  · rw [shrinkFun_lower g x he.ge]
    have hd : double x he.ge = 1 := by
      apply Subtype.ext
      change 2 * (x : ℝ) = 1
      linarith
    rw [hd, apply_one]
    apply Subtype.ext
    change (1 : ℝ) / 2 = x
    exact he
  · exact dite_eq_right (not_le_of_gt he)

private theorem shrinkFun_strictMono (g : GroupOfIntervalHomeomorphisms) :
    StrictMono (shrinkFun g) := by
  intro x y h
  change (x : ℝ) < (y : ℝ) at h
  by_cases hy : (y : ℝ) ≤ 1 / 2
  · have hx := h.le.trans hy
    rw [shrinkFun_lower g x hx, shrinkFun_lower g y hy]
    have hg : g (double x hx) < g (double y hy) := strictMono g (by
      change 2 * (x : ℝ) < 2 * (y : ℝ)
      linarith)
    change ((g (double x hx) : I) : ℝ) < ((g (double y hy) : I) : ℝ) at hg
    change ((g (double x hx) : I) : ℝ) / 2 < ((g (double y hy) : I) : ℝ) / 2
    linarith
  · have hy' := lt_of_not_ge hy
    rw [shrinkFun_upper g y hy'.le]
    by_cases hx : (x : ℝ) ≤ 1 / 2
    · rw [shrinkFun_lower g x hx]
      exact (half_le _).trans_lt hy'
    · rw [shrinkFun_upper g x (le_of_lt (lt_of_not_ge hx))]
      exact h

private theorem shrinkFun_surjective (g : GroupOfIntervalHomeomorphisms) :
    Function.Surjective (shrinkFun g) := by
  intro y
  by_cases hy : (y : ℝ) ≤ 1 / 2
  · obtain ⟨x, hx⟩ := g.val.surjective (double y hy)
    refine ⟨half x, ?_⟩
    rw [shrinkFun_lower g _ (half_le x), double_half, show g x = double y hy from hx, half_double]
  · exact ⟨y, shrinkFun_upper g y (le_of_lt (lt_of_not_ge hy))⟩

private noncomputable def shrinkElement (g : GroupOfIntervalHomeomorphisms) :
    GroupOfIntervalHomeomorphisms :=
  ⟨((shrinkFun_strictMono g).orderIsoOfSurjective _ (shrinkFun_surjective g)).toHomeomorph,
    by
      constructor
      · change shrinkFun g 0 = 0
        rw [shrinkFun_lower g 0 (by norm_num)]
        have hd : double 0 (by norm_num) = 0 := by
          apply Subtype.ext
          change 2 * 0 = (0 : ℝ)
          norm_num
        rw [hd, apply_zero]
        apply Subtype.ext
        change (0 : ℝ) / 2 = 0
        norm_num
      · exact shrinkFun_upper g 1 (by norm_num)⟩

/-- Extend the conjugate of a homeomorphism under scaling by a half by the
identity on the upper half. This is the endomorphism λ of the source. -/
noncomputable def shrink : GroupOfIntervalHomeomorphisms →* GroupOfIntervalHomeomorphisms where
  toFun := shrinkElement
  map_one' := by
    apply ext
    intro x
    change shrinkFun 1 x = x
    by_cases hx : (x : ℝ) ≤ 1 / 2
    · rw [shrinkFun_lower 1 x hx, one_apply, half_double]
    · exact shrinkFun_upper 1 x (le_of_lt (lt_of_not_ge hx))
  map_mul' g h := by
    apply ext
    intro x
    change shrinkFun (g * h) x = shrinkFun g (shrinkFun h x)
    by_cases hx : (x : ℝ) ≤ 1 / 2
    · rw [shrinkFun_lower (g * h) x hx, shrinkFun_lower h x hx,
        shrinkFun_lower g _ (half_le _), double_half, mul_apply]
    · have hx' := le_of_lt (lt_of_not_ge hx)
      rw [shrinkFun_upper (g * h) x hx', shrinkFun_upper h x hx', shrinkFun_upper g x hx']

theorem shrink_apply_of_le (g : GroupOfIntervalHomeomorphisms) (x : I)
    (hx : (x : ℝ) ≤ 1 / 2) :
    ((shrink g x : I) : ℝ) = ((g ⟨2 * (x : ℝ), by constructor <;> linarith [x.property.1]⟩ : I) : ℝ) / 2 :=
  congrArg Subtype.val (shrinkFun_lower g x hx)

theorem shrink_apply_of_ge (g : GroupOfIntervalHomeomorphisms) (x : I)
    (hx : 1 / 2 ≤ (x : ℝ)) : shrink g x = x :=
  shrinkFun_upper g x hx

private theorem shrink_apply_half (g : GroupOfIntervalHomeomorphisms) (x : I) :
    shrink g (half x) = half (g x) := by
  change shrinkFun g (half x) = _
  rw [shrinkFun_lower g _ (half_le x), double_half]

theorem shrink_injective : Function.Injective shrink := by
  intro g h he
  apply ext
  intro x
  have hx := congrArg (fun f : GroupOfIntervalHomeomorphisms ↦ f (half x)) he
  change shrink g (half x) = shrink h (half x) at hx
  rw [shrink_apply_half, shrink_apply_half] at hx
  have hx' := congrArg Subtype.val hx
  apply Subtype.ext
  change ((g x : I) : ℝ) / 2 = ((h x : I) : ℝ) / 2 at hx'
  linarith

private def stretchFun (x : I) : I :=
  ⟨if (x : ℝ) ≤ 1 / 4 then 2 * (x : ℝ) else (2 * (x : ℝ) + 1) / 3,
    by
      split <;> constructor <;> linarith [x.property.1, x.property.2]⟩

private theorem stretchFun_le (x : I) (hx : (x : ℝ) ≤ 1 / 4) :
    (stretchFun x : ℝ) = 2 * (x : ℝ) :=
  ite_eq_left hx

private theorem stretchFun_gt (x : I) (hx : 1 / 4 < (x : ℝ)) :
    (stretchFun x : ℝ) = (2 * (x : ℝ) + 1) / 3 :=
  ite_eq_right (not_le_of_gt hx)

private theorem stretchFun_strictMono : StrictMono stretchFun := by
  intro x y hxy
  change (x : ℝ) < (y : ℝ) at hxy
  change (stretchFun x : ℝ) < (stretchFun y : ℝ)
  by_cases hx : (x : ℝ) ≤ 1 / 4 <;> by_cases hy : (y : ℝ) ≤ 1 / 4
  · rw [stretchFun_le x hx, stretchFun_le y hy]
    linarith
  · rw [stretchFun_le x hx, stretchFun_gt y (lt_of_not_ge hy)]
    linarith [lt_of_not_ge hy]
  · linarith [lt_of_not_ge hx]
  · rw [stretchFun_gt x (lt_of_not_ge hx), stretchFun_gt y (lt_of_not_ge hy)]
    linarith

private theorem stretchFun_surjective : Function.Surjective stretchFun := by
  intro y
  by_cases hy : (y : ℝ) ≤ 1 / 2
  · refine ⟨half y, Subtype.ext ?_⟩
    rw [stretchFun_le _ (by change (y : ℝ) / 2 ≤ 1 / 4; linarith)]
    change 2 * ((y : ℝ) / 2) = y
    ring
  · have hy' := lt_of_not_ge hy
    let x : I := ⟨(3 * (y : ℝ) - 1) / 2, by constructor <;> linarith [y.property.2]⟩
    refine ⟨x, Subtype.ext ?_⟩
    rw [stretchFun_gt x (by change 1 / 4 < (3 * (y : ℝ) - 1) / 2; linarith)]
    change (2 * ((3 * (y : ℝ) - 1) / 2) + 1) / 3 = y
    ring

/-- The conjugating homeomorphism doubles the first quarter and maps the
remaining interval affinely onto the upper half. -/
noncomputable def stretch : GroupOfIntervalHomeomorphisms :=
  ⟨(stretchFun_strictMono.orderIsoOfSurjective _ stretchFun_surjective).toHomeomorph,
    by
      constructor
      · apply Subtype.ext
        change (stretchFun 0 : ℝ) = 0
        rw [stretchFun_le 0 (by norm_num)]
        norm_num
      · apply Subtype.ext
        change (stretchFun 1 : ℝ) = 1
        rw [stretchFun_gt 1 (by norm_num)]
        norm_num⟩

theorem stretch_apply_of_le (x : I) (hx : (x : ℝ) ≤ 1 / 4) :
    ((stretch x : I) : ℝ) = 2 * (x : ℝ) :=
  stretchFun_le x hx

theorem stretch_apply_of_gt (x : I) (hx : 1 / 4 < (x : ℝ)) :
    ((stretch x : I) : ℝ) = (2 * (x : ℝ) + 1) / 3 :=
  stretchFun_gt x hx

private theorem stretch_apply_half_half (x : I) : stretch (half (half x)) = half x := by
  have hx : (half (half x) : ℝ) ≤ 1 / 4 := by
    change (x : ℝ) / 2 / 2 ≤ 1 / 4
    linarith [x.property.2]
  apply Subtype.ext
  rw [stretch_apply_of_le _ hx]
  change 2 * ((x : ℝ) / 2 / 2) = (x : ℝ) / 2
  ring

private theorem shrink_shrink_apply_of_ge (g : GroupOfIntervalHomeomorphisms) (x : I)
    (hx : 1 / 4 ≤ (x : ℝ)) : shrink (shrink g) x = x := by
  by_cases hx' : (x : ℝ) ≤ 1 / 2
  · change shrinkFun (shrink g) x = x
    rw [shrinkFun_lower (shrink g) x hx', shrink_apply_of_ge g (double x hx'), half_double]
    change (1 : ℝ) / 2 ≤ 2 * (x : ℝ)
    linarith
  · exact shrink_apply_of_ge (shrink g) x (le_of_lt (lt_of_not_ge hx'))

/-- The same conjugator works for every homeomorphism: λ is conjugate to λ². -/
theorem shrink_mul_stretch (g : GroupOfIntervalHomeomorphisms) :
    shrink g * stretch = stretch * shrink (shrink g) := by
  apply ext
  intro x
  rw [mul_apply, mul_apply]
  by_cases hx : (x : ℝ) ≤ 1 / 4
  · let y : I := ⟨4 * (x : ℝ), by constructor <;> linarith [x.property.1]⟩
    have hx' : x = half (half y) := by
      apply Subtype.ext
      change (x : ℝ) = 4 * (x : ℝ) / 2 / 2
      ring
    rw [hx', stretch_apply_half_half, shrink_apply_half, shrink_apply_half,
      shrink_apply_half, stretch_apply_half_half]
  · have hx' := lt_of_not_ge hx
    rw [shrink_shrink_apply_of_ge g x hx'.le, shrink_apply_of_ge g (stretch x)]
    rw [stretch_apply_of_gt x hx']
    linarith

private def threeQuarters : I := ⟨3 / 4, by constructor <;> norm_num⟩

private theorem stretch_moves_threeQuarters : stretch threeQuarters ≠ threeQuarters := by
  intro h
  have hs := congrArg Subtype.val h
  change ((stretch threeQuarters : I) : ℝ) = 3 / 4 at hs
  rw [stretch_apply_of_gt _ (by change (1 : ℝ) / 4 < 3 / 4; norm_num)] at hs
  norm_num [threeQuarters] at hs

theorem shrink_not_surjective : ¬ Function.Surjective shrink := by
  intro h
  obtain ⟨g, hg⟩ := h stretch
  apply stretch_moves_threeQuarters
  rw [← hg, shrink_apply_of_ge _ _ (by change (1 : ℝ) / 2 ≤ 3 / 4; norm_num)]

/-- A homeomorphism that equals its own half-interval extension is the
identity, since each positive point lies outside some iterated support. -/
theorem eq_one_of_shrink_eq (g : GroupOfIntervalHomeomorphisms) (h : shrink g = g) :
    g = 1 := by
  have fixed : ∀ (n : ℕ) (x : I), (1 / 2 : ℝ) ^ n ≤ (x : ℝ) → g x = x := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [← h]
      exact shrink_apply_of_ge _ x (by norm_num at hx; linarith)
    | succ n ih =>
      intro x hx
      by_cases hx' : (x : ℝ) ≤ 1 / 2
      · have hdouble : (1 / 2 : ℝ) ^ n ≤ (double x hx' : ℝ) := by
          rw [pow_succ] at hx
          change (1 / 2 : ℝ) ^ n ≤ 2 * (x : ℝ)
          linarith
        calc
          g x = shrink g x := congrArg (fun f : GroupOfIntervalHomeomorphisms ↦ f x) h.symm
          _ = half (g (double x hx')) := shrinkFun_lower g x hx'
          _ = x := by rw [ih _ hdouble, half_double]
      · rw [← h]
        exact shrink_apply_of_ge _ x (le_of_lt (lt_of_not_ge hx'))
  apply ext
  intro x
  rw [one_apply]
  by_cases hx : x = 0
  · rw [hx, apply_zero]
  · have hx' : 0 < (x : ℝ) := unitInterval.pos_iff_ne_zero.mpr hx
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx' (by norm_num : (1 / 2 : ℝ) < 1)
    exact fixed n x hn.le

/-- Any conjugacy of λ with λ² gives distinct iterated conjugacies. The two
products are the components of the two composites from λ to λ³. -/
theorem conjugator_mul_ne_mul_shrink (h : GroupOfIntervalHomeomorphisms)
    (hh : ∀ g : GroupOfIntervalHomeomorphisms, shrink g * h = h * shrink (shrink g)) :
    h * h ≠ h * shrink h := by
  intro coherence
  have he : shrink h = h := (mul_left_cancel coherence).symm
  have h_one := eq_one_of_shrink_eq h he
  apply shrink_not_surjective
  intro g
  refine ⟨g, shrink_injective ?_⟩
  simpa [h_one] using (hh g).symm

section ClassifyingSpace

open CategoryTheory Simplicial Opposite SSet
open LeanFormalizations.Quasicategories (toKanHomotopyCategory)

/-- Regard the endpoint-fixing homeomorphism group as a one-object groupoid. -/
abbrev IntervalGroupoid := SingleObj GroupOfIntervalHomeomorphisms

/-- The simplicial classifying space of the discrete interval group. -/
abbrev intervalClassifyingSpace : SSet.{0} := nerve IntervalGroupoid

instance : intervalClassifyingSpace.KanComplex := by
  apply (LeanFormalizations.Quasicategories.kanComplex_iff_quasicategory_and_isGroupoid _).2
  let E : intervalClassifyingSpace.HomotopyCategory ≌ IntervalGroupoid :=
    Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of IntervalGroupoid))
  exact ⟨inferInstance, isGroupoid_of_reflects_iso E.functor⟩

/-- The map λ on the one-object groupoid. -/
abbrev shrinkFunctor : IntervalGroupoid ⥤ IntervalGroupoid := SingleObj.mapHom _ _ shrink

/-- The map induced by λ on the simplicial classifying space. -/
abbrev shrinkMap : intervalClassifyingSpace ⟶ intervalClassifyingSpace := nerveMap shrinkFunctor

/-- The source conjugacy gives an ordinary natural transformation on the
one-object groupoid, from the square of λ to λ. -/
def stretchNaturalTransformation : shrinkFunctor ⋙ shrinkFunctor ⟶ shrinkFunctor where
  app _ := stretch
  naturality _ _ g := (shrink_mul_stretch g).symm

@[simp] theorem stretchNaturalTransformation_app (x : IntervalGroupoid) :
    (stretchNaturalTransformation.app x : GroupOfIntervalHomeomorphisms) = stretch := by rfl

/-- The two maps of the genuine classifying space are simplicially homotopic. -/
def shrinkSquareHomotopy : SSet.Homotopy (shrinkMap ≫ shrinkMap) shrinkMap :=
  nerveNatTransHomotopy stretchNaturalTransformation

/-- In the Kan homotopy category the classifying-space endomorphism is
idempotent. The homotopy is induced by the explicit source conjugator. -/
theorem shrinkMap_idempotent_kanHomotopyCategory :
    toKanHomotopyCategory.map shrinkMap ≫ toKanHomotopyCategory.map shrinkMap =
      toKanHomotopyCategory.map shrinkMap := by
  rw [← Functor.map_comp]
  exact toKanHomotopyCategory_map_nerveMap_eq_of_zigzag (Zigzag.of_hom stretchNaturalTransformation)

/-- No natural transformation from the square of λ to λ has equal
components on the two iterated conjugacies. -/
theorem naturalConjugacy_components_ne
    (η : shrinkFunctor ⋙ shrinkFunctor ⟶ shrinkFunctor) :
    let h : GroupOfIntervalHomeomorphisms := η.app (SingleObj.star _)
    h * h ≠ h * shrink h := by
  dsimp only
  apply conjugator_mul_ne_mul_shrink
  intro g
  exact (η.naturality (X := SingleObj.star _) (Y := SingleObj.star _) g).symm

/-- The classifying space is an object of the Book's simplicial category of Kan complexes. -/
abbrev intervalKan : KanCat.{0} := KanCat.of intervalClassifyingSpace

/-- The actual vertex of the Book's infinity-category of spaces corresponding
to the classifying space of the interval group. -/
def intervalSpaceVertex : spaces.{0} _⦋0⦌ := spaces.ofKan intervalKan

/-- The classifying-space endomorphism induced by λ as an edge of the Book's
infinity-category of spaces. -/
def intervalSpaceEdge : spaces.{0} _⦋1⦌ :=
  SimplicialThickening.ofFunctor
    ((show Monotone (ULift.down : ULift.{0} (Fin 2) → Fin 2) from fun _ _ hab ↦ hab).functor ⋙
      ComposableArrows.mk₁ (show intervalKan ⟶ intervalKan from ⟨shrinkMap⟩))

@[simp] theorem intervalSpaceEdge_source :
    spaces.{0}.δ 1 intervalSpaceEdge = intervalSpaceVertex := by
  apply spaces.vertexEquiv.injective
  rfl

@[simp] theorem intervalSpaceEdge_target :
    spaces.{0}.δ 0 intervalSpaceEdge = intervalSpaceVertex := by
  apply spaces.vertexEquiv.injective
  rfl

end ClassifyingSpace

end

end HigherToposTheory.IntervalIdempotentObstruction

module

public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter4.Idempotents
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.UnitInterval

/-!
# The interval group in HTT Counterexample 4.4.5.19

The endpoint-fixing homeomorphisms of the real unit interval form a discrete
group. The half-interval endomorphism is injective and nonsurjective, and is
conjugate to its square. No conjugator satisfies the equality between the two
iterated conjugacies in the discussion following [HTT Counterexample 4.4.5.19](
https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=327) (printed pp. 309–310). The explicit conjugacy gives a 2-simplex in the simplicial nerve of Kan
complexes, witnessing idempotence in its homotopy category. The square in the
3-simplex of a hypothetical extension from `Δ[1]` to `Idem` gives the
forbidden equality.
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
@[expose] def intervalSpaceVertex : spaces.{0} _⦋0⦌ := spaces.ofKan intervalKan

/-- The classifying-space endomorphism induced by λ as an edge of the Book's
infinity-category of spaces. -/
@[expose] def intervalSpaceEdge : spaces.{0} _⦋1⦌ :=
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

section IdempotentEdge

open CategoryTheory Limits Opposite SSet CartesianMonoidalCategory MonoidalCategory
open CategoryTheory.EnrichedCategory
open scoped Simplicial

/-- The map on the classifying space induced by λ, as a loop edge in the
actual infinity-category of spaces. -/
@[expose] def intervalSpaceLoop : SSet.Edge intervalSpaceVertex intervalSpaceVertex :=
  .mk intervalSpaceEdge intervalSpaceEdge_source intervalSpaceEdge_target

/-- The loop underlying the homotopy-category class is the prescribed edge. -/
@[simp]
theorem intervalSpaceLoop_edge : intervalSpaceLoop.edge = intervalSpaceEdge := rfl

namespace Positive

/-! Keep the two adjacent maps of the ordinary triangle for λ followed by λ.
On its long mapping simplicial set the conjugacy interpolates between λ at the
endpoint path and λ² at the path through the middle vertex. -/

private abbrev J := ULift.{0} (Fin 3)
private abbrev Thick := SimplicialThickening J
private abbrev node (i : Fin 3) : Thick := ⟨ULift.up i⟩
local instance : DecidableEq (SimplicialThickening (ULift.{0} (Fin 3))) := fun ⟨a⟩ ⟨b⟩ ↦
  decidable_of_iff (a = b) (by constructor <;> intro h <;> cases h <;> rfl)

private abbrev shrinkKanMap : intervalKan ⟶ intervalKan := ⟨shrinkMap⟩
private abbrev orig : EnrichedFunctor SSet.{0} Thick KanCat.{0} :=
  SimplicialThickening.ofFunctor
    ((show Monotone (ULift.down : J → Fin 3) from fun _ _ h ↦ h).functor ⋙
      ComposableArrows.mk₂ shrinkKanMap shrinkKanMap)

private def mapWithLong (h : ((node 0) ⟶[SSet.{0}] (node 2)) ⟶
    (orig.obj (node 0) ⟶[SSet.{0}] orig.obj (node 2))) (i j : Thick) :
    (i ⟶[SSet.{0}] j) ⟶ (orig.obj i ⟶[SSet.{0}] orig.obj j) := by
  classical
  by_cases hi : i = node 0
  · by_cases hj : j = node 2
    · subst i j
      exact h
    · exact orig.map i j
  · exact orig.map i j

@[simp] private theorem mapWithLong_02 (h : ((node 0) ⟶[SSet.{0}] (node 2)) ⟶
    (orig.obj (node 0) ⟶[SSet.{0}] orig.obj (node 2))) :
    mapWithLong h (node 0) (node 2) = h := by simp [mapWithLong]

private theorem mapWithLong_other (h : ((node 0) ⟶[SSet.{0}] (node 2)) ⟶
    (orig.obj (node 0) ⟶[SSet.{0}] orig.obj (node 2))) (i j : Thick)
    (he : ¬ (i = node 0 ∧ j = node 2)) :
    mapWithLong h i j = orig.map i j := by
  by_cases hi : i = node 0
  · have hj : j ≠ node 2 := fun hj ↦ he ⟨hi, hj⟩
    simp [mapWithLong, hi, hj]
  · simp [mapWithLong, hi]

private lemma unit_left_comp {A B : SSet.{0}} {X Y : KanCat.{0}}
    (q : B ⟶ (X ⟶[SSet.{0}] Y)) :
    ((toUnit A ≫ eId SSet.{0} X) ⊗ₘ q) ≫ eComp SSet.{0} X X Y =
      snd A B ≫ q := by
  rw [show ((toUnit A ≫ eId SSet.{0} X) ⊗ₘ q) =
    (toUnit A ⊗ₘ q) ≫ (eId SSet.{0} X ⊗ₘ 𝟙 _) from by
      rw [tensorHom_comp_tensorHom, Category.comp_id], Category.assoc]
  change (toUnit A ⊗ₘ q) ≫ (eId SSet.{0} X ▷ _) ≫ eComp SSet.{0} X X Y = _
  have hu : (eId SSet.{0} X ▷ (X ⟶[SSet.{0}] Y)) ≫ eComp SSet.{0} X X Y =
      (λ_ (X ⟶[SSet.{0}] Y)).hom := by
    calc
      _ = (λ_ (X ⟶[SSet.{0}] Y)).hom ≫ (λ_ (X ⟶[SSet.{0}] Y)).inv ≫
          (eId SSet.{0} X ▷ (X ⟶[SSet.{0}] Y)) ≫ eComp SSet.{0} X X Y := by
        rw [Iso.hom_inv_id_assoc]
      _ = _ := by rw [e_id_comp, Category.comp_id]
  rw [← Category.assoc (toUnit A ⊗ₘ q), Category.assoc, hu]
  rw [show ((toUnit A) ⊗ₘ q) = (toUnit A ▷ B) ≫ (𝟙_ SSet.{0}) ◁ q from
    (tensorHom_def _ _), Category.assoc, leftUnitor_naturality]
  rfl

private lemma unit_right_comp {A B : SSet.{0}} {X Y : KanCat.{0}}
    (q : A ⟶ (X ⟶[SSet.{0}] Y)) :
    (q ⊗ₘ (toUnit B ≫ eId SSet.{0} Y)) ≫ eComp SSet.{0} X Y Y =
      fst A B ≫ q := by
  rw [show (q ⊗ₘ (toUnit B ≫ eId SSet.{0} Y)) =
    (q ⊗ₘ toUnit B) ≫ (𝟙 _ ⊗ₘ eId SSet.{0} Y) from by
      rw [tensorHom_comp_tensorHom, Category.comp_id], Category.assoc]
  change (q ⊗ₘ toUnit B) ≫ _ ◁ eId SSet.{0} Y ≫ eComp SSet.{0} X Y Y = _
  have hu : ((X ⟶[SSet.{0}] Y) ◁ eId SSet.{0} Y) ≫ eComp SSet.{0} X Y Y =
      (ρ_ (X ⟶[SSet.{0}] Y)).hom := by
    calc
      _ = (ρ_ (X ⟶[SSet.{0}] Y)).hom ≫ (ρ_ (X ⟶[SSet.{0}] Y)).inv ≫
          ((X ⟶[SSet.{0}] Y) ◁ eId SSet.{0} Y) ≫ eComp SSet.{0} X Y Y := by
        rw [Iso.hom_inv_id_assoc]
      _ = _ := by rw [e_comp_id, Category.comp_id]
  rw [hu]
  rw [show (q ⊗ₘ (toUnit B)) = (A ◁ toUnit B) ≫ q ▷ (𝟙_ SSet.{0}) from
    (tensorHom_def' _ _), Category.assoc, rightUnitor_naturality]
  rfl

private lemma thick_comp_same_left (i j : Thick) :
    eComp SSet.{0} i i j = snd _ _ := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  refine nerve.ext_of_isThin (C := SimplicialThickening.Path i.as j.as) ?_
  funext k
  change x.1.obj k ≫ x.2.obj k = x.2.obj k
  let : Subsingleton (i ⟶ i) := inferInstanceAs (Subsingleton (SimplicialThickening.Path i.as i.as))
  rw [Subsingleton.elim (x.1.obj k) (𝟙 i), Category.id_comp]

private lemma thick_comp_same_right (i j : Thick) :
    eComp SSet.{0} i j j = fst _ _ := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  refine nerve.ext_of_isThin (C := SimplicialThickening.Path i.as j.as) ?_
  funext k
  change x.1.obj k ≫ x.2.obj k = x.1.obj k
  let : Subsingleton (j ⟶ j) := inferInstanceAs (Subsingleton (SimplicialThickening.Path j.as j.as))
  rw [Subsingleton.elim (x.2.obj k) (𝟙 j), Category.comp_id]

private lemma orig_diagonal (i : Thick) :
    orig.map i i = toUnit _ ≫ eId SSet.{0} (orig.obj i) := by
  rw [SimplicialThickening.ofFunctor_map_eq _ (le_refl i.as)]
  rw [Subsingleton.elim (homOfLE (le_refl i.as)) (𝟙 i.as), CategoryTheory.Functor.map_id, eHomEquiv_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def enrichedWithLong (h : ((node 0) ⟶[SSet.{0}] (node 2)) ⟶
    (orig.obj (node 0) ⟶[SSet.{0}] orig.obj (node 2)))
    (ht : eComp SSet.{0} (node 0) (node 1) (node 2) ≫ h =
      eComp SSet.{0} (node 0) (node 1) (node 2) ≫ orig.map (node 0) (node 2)) :
    EnrichedFunctor SSet.{0} Thick KanCat.{0} where
  obj := orig.obj
  map := mapWithLong h
  map_id i := by
    rw [mapWithLong_other]
    · exact orig.map_id i
    · rintro ⟨h0, h2⟩
      have hh := congrArg (fun x : Thick ↦ x.as.down) (h0.symm.trans h2)
      exact (by decide : (0 : Fin 3) ≠ 2) hh
  map_comp i j k := by
    let P (a b c : Thick) : Prop :=
      eComp SSet.{0} a b c ≫ mapWithLong h a c =
        (mapWithLong h a b ⊗ₘ mapWithLong h b c) ≫ eComp SSet.{0} _ _ _
    change P i j k
    have h0 : P (node 0) (node 0) (node 2) := by
      dsimp only [P]
      rw [mapWithLong_02, mapWithLong_other h (node 0) (node 0) (by decide),
        orig_diagonal, unit_left_comp, thick_comp_same_left]
    have h1 : P (node 0) (node 1) (node 2) := by
      dsimp only [P]
      rw [mapWithLong_02, mapWithLong_other h (node 0) (node 1) (by decide),
        mapWithLong_other h (node 1) (node 2) (by decide), ht]
      exact orig.map_comp _ _ _
    have h2 : P (node 0) (node 2) (node 2) := by
      dsimp only [P]
      rw [mapWithLong_02, mapWithLong_other h (node 2) (node 2) (by decide),
        orig_diagonal, unit_right_comp, thick_comp_same_right]
    by_cases hij : i.as ≤ j.as
    · by_cases hjk : j.as ≤ k.as
      · obtain ⟨⟨a⟩⟩ := i
        obtain ⟨⟨b⟩⟩ := j
        obtain ⟨⟨c⟩⟩ := k
        fin_cases a <;> fin_cases b <;> fin_cases c
        all_goals first
          | exact h0
          | exact h1
          | exact h2
          | (exfalso; exact (by decide : ¬ _) hij)
          | (exfalso; exact (by decide : ¬ _) hjk)
          | (dsimp only [P]
             repeat' rw [mapWithLong_other h _ _ (by decide)]
             exact orig.map_comp _ _ _)
      · dsimp only [P]
        ext n ⟨p, q⟩
        exact absurd (SimplicialThickening.Path.le (q.obj 0)) hjk
    · dsimp only [P]
      ext n ⟨p, q⟩
      exact absurd (SimplicialThickening.Path.le (p.obj 0)) hij

open MonoidalClosed

private abbrev BG := intervalClassifyingSpace
private abbrev MS := BG.functorHom BG

private def invConjugacy : shrinkFunctor ⟶ shrinkFunctor ⋙ shrinkFunctor :=
  (NatIso.ofComponents (fun X ↦ asIso (stretchNaturalTransformation.app X))
    (fun {_ _} v ↦ stretchNaturalTransformation.naturality v)).inv

private def forwardHomotopy : SSet.Homotopy shrinkMap (shrinkMap ≫ shrinkMap) :=
  nerveNatTransHomotopy invConjugacy

private def mapPath : (Δ[1] : SSet.{0}) ⟶ MS := curry (SSet.RelativeMorphism.Homotopy.h forwardHomotopy)

private theorem eHom_curry' (g : BG ⟶ BG) :
    eHomEquiv SSet.{0} (show intervalKan ⟶ intervalKan from ⟨g⟩) = curry' g := by
  rfl

private def indicatorObj (p : SimplicialThickening.Path (node 0).as (node 2).as) : ULift.{0} (Fin 2) := by
  classical
  exact ⟨if (node 1).as ∈ p.I then 1 else 0⟩

private def pathToIntervalFunctor : SimplicialThickening.Path (node 0).as (node 2).as ⥤
    ULift.{0} (Fin 2) where
  obj := indicatorObj
  map {p q} g := homOfLE (show (indicatorObj p).down ≤ (indicatorObj q).down from by
    classical
    unfold indicatorObj
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact False.elim (h₂ (g.hom.le h₁))
    · decide
    · exact le_rfl)

private def pathToInterval : (node 0 ⟶[SSet.{0}] node 2) ⟶ Δ[1] :=
  nerveMap pathToIntervalFunctor ≫ (stdSimplex.isoNerve 1).inv

private def longMap : ((node 0) ⟶[SSet.{0}] (node 2)) ⟶
    (orig.obj (node 0) ⟶[SSet.{0}] orig.obj (node 2)) :=
  pathToInterval ≫ mapPath

private def constAt (A : SSet.{0}) (i : Fin 2) : A ⟶ Δ[1] :=
  SSet.const (stdSimplex.obj₀Equiv.symm i)

set_option backward.isDefEq.respectTransparency false in
private lemma topFiber {A : SSet.{0}} :
    constAt A 1 ≫ mapPath =
      toUnit A ≫ eHomEquiv SSet.{0} (show intervalKan ⟶ intervalKan from
        ⟨shrinkMap ≫ shrinkMap⟩) := by
  rw [eHom_curry', mapPath]
  apply ((ihom.adjunction BG).homEquiv A BG).symm.injective
  change uncurry _ = uncurry _
  rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, curry', uncurry_curry]
  have h₁ : (BG ◁ constAt A 1) = fst BG A ≫ ι₁ := rfl
  have h₂ : (BG ◁ toUnit A) ≫ (ρ_ BG).hom = fst BG A := rfl
  rw [h₁, Category.assoc, (SSet.Homotopy.h₁ forwardHomotopy)]
  simpa only [Category.assoc] using
    (congrArg (fun k : BG ⊗ A ⟶ BG ↦ k ≫ shrinkMap ≫ shrinkMap) h₂).symm

set_option backward.isDefEq.respectTransparency false in
private lemma bottomFiber {A : SSet.{0}} :
    constAt A 0 ≫ mapPath =
      toUnit A ≫ eHomEquiv SSet.{0} (show intervalKan ⟶ intervalKan from ⟨shrinkMap⟩) := by
  rw [eHom_curry', mapPath]
  apply ((ihom.adjunction BG).homEquiv A BG).symm.injective
  change uncurry _ = uncurry _
  rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, curry', uncurry_curry]
  have h₁ : (BG ◁ constAt A 0) = fst BG A ≫ ι₀ := rfl
  have h₂ : (BG ◁ toUnit A) ≫ (ρ_ BG).hom = fst BG A := rfl
  rw [h₁, Category.assoc, (SSet.Homotopy.h₀ forwardHomotopy), ← Category.assoc, h₂]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private lemma eComp_pathToInterval :
    eComp SSet.{0} (node 0) (node 1) (node 2) ≫ pathToInterval = constAt _ 1 := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply SSet.stdSimplex.ext
  intro t
  change ((stdSimplex.isoNerve 1).inv.app (op ⦋n⦌)
    ((x.1.prod' x.2 ⋙ SimplicialThickening.compFunctor (node 0) (node 1) (node 2)) ⋙
      pathToIntervalFunctor)) t = 1
  rw [stdSimplex.isoNerve_inv_app_apply]
  change (indicatorObj (x.1.obj t ≫ x.2.obj t)).down = 1
  unfold indicatorObj
  have h : (node 1).as ∈ (x.1.obj t ≫ x.2.obj t).I := Or.inl (x.1.obj t).right
  simp only [h, ↓reduceIte]

private lemma longMap_top : eComp SSet.{0} (node 0) (node 1) (node 2) ≫ longMap =
    eComp SSet.{0} (node 0) (node 1) (node 2) ≫ orig.map (node 0) (node 2) := by
  rw [longMap, eComp_pathToInterval_assoc, topFiber]
  rw [SimplicialThickening.ofFunctor_map_eq _ (by decide : (node 0).as ≤ (node 2).as)]
  change _ = _ ≫ toUnit _ ≫ eHomEquiv SSet.{0}
    (show intervalKan ⟶ intervalKan from ⟨shrinkMap ≫ shrinkMap⟩)
  rw [comp_toUnit_assoc]

private def intervalTriangle : spaces.{0} _⦋2⦌ := enrichedWithLong longMap longMap_top

private abbrev J₁ := ULift.{0} (Fin 2)
private abbrev Thick₁ := SimplicialThickening J₁
private abbrev node₁ (i : Fin 2) : Thick₁ := ⟨ULift.up i⟩

private def faceOrd (d : Fin 3) : J₁ →o J :=
  (SimplexCategory.δ d).toOrderHom.uliftMap

private def faceFunctor (s : EnrichedFunctor SSet.{0} Thick KanCat.{0}) (d : Fin 3) :
    EnrichedFunctor SSet.{0} Thick₁ KanCat.{0} :=
  (SimplicialThickening.functor (faceOrd d)).comp SSet.{0} s

private lemma eId_transport {A B : KanCat.{0}} (h : A = B) :
    eId SSet.{0} A ≫ eqToHom (by cases h; rfl) = eId SSet.{0} B := by
  subst B
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem thickOne_ext (F G : EnrichedFunctor SSet.{0} Thick₁ KanCat.{0})
    (hobj : ∀ x, F.obj x = G.obj x)
    (h01 : F.map (node₁ 0) (node₁ 1) ≫ eqToHom (by rw [hobj, hobj]) =
      G.map (node₁ 0) (node₁ 1)) : F = G := by
  have hdiag (i : Thick₁) : F.map i i ≫ eqToHom (by rw [hobj]) = G.map i i := by
    apply (cancel_epi (eId SSet.{0} i)).1
    rw [← Category.assoc, F.map_id, G.map_id]
    exact eId_transport (hobj i)
  have h10 : F.map (node₁ 1) (node₁ 0) ≫ eqToHom (by rw [hobj, hobj]) =
      G.map (node₁ 1) (node₁ 0) := by
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro a
    exact absurd (SimplicialThickening.Path.le (a.obj 0)) (by decide)
  refine EnrichedFunctor.ext SSet.{0} hobj ?_
  rintro ⟨⟨i⟩⟩ ⟨⟨j⟩⟩
  fin_cases i <;> fin_cases j
  · exact hdiag (node₁ 0)
  · exact h01
  · exact h10
  · exact hdiag (node₁ 1)

set_option backward.isDefEq.respectTransparency false in
private def longFaceInput : (node₁ 0 ⟶[SSet.{0}] node₁ 1) ⟶ (node 0 ⟶[SSet.{0}] node 2) := by
  exact (SimplicialThickening.functor (faceOrd 1)).map (node₁ 0) (node₁ 1)

set_option backward.isDefEq.respectTransparency false in
private def firstFaceInput : (node₁ 0 ⟶[SSet.{0}] node₁ 1) ⟶ (node 1 ⟶[SSet.{0}] node 2) := by
  exact (SimplicialThickening.functor (faceOrd 0)).map (node₁ 0) (node₁ 1)

set_option backward.isDefEq.respectTransparency false in
private def lastFaceInput : (node₁ 0 ⟶[SSet.{0}] node₁ 1) ⟶ (node 0 ⟶[SSet.{0}] node 1) := by
  exact (SimplicialThickening.functor (faceOrd 2)).map (node₁ 0) (node₁ 1)

set_option backward.isDefEq.respectTransparency false in
private theorem face_eq_intervalSpaceEdge
    (d : Fin 3)
    (h : ((node 0) ⟶[SSet.{0}] (node 2)) ⟶
      (orig.obj (node 0) ⟶[SSet.{0}] orig.obj (node 2)))
    (ht : eComp SSet.{0} (node 0) (node 1) (node 2) ≫ h =
      eComp SSet.{0} (node 0) (node 1) (node 2) ≫ orig.map (node 0) (node 2))
    (hLong : longFaceInput ≫ h =
      toUnit _ ≫ eHomEquiv SSet.{0} shrinkKanMap) :
    spaces.{0}.δ d (enrichedWithLong h ht) = intervalSpaceEdge := by
  change faceFunctor (enrichedWithLong h ht) d = intervalSpaceEdge
  have GEdge : intervalSpaceEdge.map (node₁ 0) (node₁ 1) = toUnit _ ≫ eHomEquiv SSet.{0} shrinkKanMap :=
    SimplicialThickening.ofFunctor_map_eq _ (by decide)
  have hobj : ∀ x, (faceFunctor (enrichedWithLong h ht) d).obj x = intervalSpaceEdge.obj x := by
    rintro ⟨⟨i⟩⟩
    fin_cases d <;> fin_cases i <;> rfl
  refine thickOne_ext _ _ hobj ?_
  have h01 :
    orig.map (node 0) (node 1) = toUnit _ ≫ eHomEquiv SSet.{0} shrinkKanMap :=
    SimplicialThickening.ofFunctor_map_eq _ (by decide)
  have h12 :
    orig.map (node 1) (node 2) = toUnit _ ≫ eHomEquiv SSet.{0} shrinkKanMap :=
    SimplicialThickening.ofFunctor_map_eq _ (by decide)
  fin_cases d
  · change (firstFaceInput ≫ mapWithLong h (node 1) (node 2)) ≫ 𝟙 _ = _
    rw [Category.comp_id, mapWithLong_other h _ _ (by decide), h12, comp_toUnit_assoc, GEdge]
  · change (longFaceInput ≫ mapWithLong h (node 0) (node 2)) ≫ 𝟙 _ = _
    rw [Category.comp_id, mapWithLong_02, hLong, GEdge]
  · change (lastFaceInput ≫ mapWithLong h (node 0) (node 1)) ≫ 𝟙 _ = _
    rw [Category.comp_id, mapWithLong_other h _ _ (by decide), h01, comp_toUnit_assoc, GEdge]

private theorem idempotent_of_faces {t : (spaces.{0}) _⦋2⦌}
    (h : ∀ d : Fin 3, (spaces.{0}).δ d t = intervalSpaceEdge) :
    SSet.HomotopyCategory.homMk intervalSpaceLoop ≫ SSet.HomotopyCategory.homMk intervalSpaceLoop =
      SSet.HomotopyCategory.homMk intervalSpaceLoop := by
  have hs : SSet.Edge.CompStruct intervalSpaceLoop intervalSpaceLoop intervalSpaceLoop := by
    exact ⟨t, h 2, h 0, h 1⟩
  exact SSet.HomotopyCategory.homMk_comp_homMk hs

set_option backward.isDefEq.respectTransparency false in
@[reassoc] private lemma longFaceInput_pathToInterval :
    longFaceInput ≫ pathToInterval = constAt _ 0 := by
  have hnone (i : J₁) : faceOrd 1 i ≠ (node 1).as := by
    obtain ⟨i⟩ := i
    fin_cases i <;> decide
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro s
  ext t
  change (((stdSimplex.isoNerve 1).inv.app (op ⦋n⦌)
    ((s ⋙ SimplicialThickening.functorMap (faceOrd 1) (node₁ 0) (node₁ 1)) ⋙
      pathToIntervalFunctor)) t : ℕ) = 0
  rw [stdSimplex.isoNerve_inv_app_apply]
  change ((indicatorObj ((SimplicialThickening.functorMap (faceOrd 1) (node₁ 0) (node₁ 1)).obj
    (s.obj t))).down : ℕ) = 0
  unfold indicatorObj
  have hmiss : (node 1).as ∉
      ((SimplicialThickening.functorMap (faceOrd 1) (node₁ 0) (node₁ 1)).obj (s.obj t)).I := by
    rintro ⟨i, _, hi⟩
    exact hnone i hi
  simp only [hmiss, ite_false, Fin.val_zero]

private lemma longMap_bottom : longFaceInput ≫ longMap = toUnit _ ≫ eHomEquiv SSet.{0} shrinkKanMap := by
  rw [longMap, longFaceInput_pathToInterval_assoc, bottomFiber]

private lemma intervalTriangle_faces (d : Fin 3) : (spaces.{0}).δ d intervalTriangle = intervalSpaceEdge :=
  face_eq_intervalSpaceEdge d longMap longMap_top longMap_bottom

end Positive

/-- The map on the classifying space represents an idempotent endomorphism in
the homotopy category of the actual infinity-category of spaces. -/
theorem intervalSpaceLoop_idempotent :
    SSet.HomotopyCategory.homMk intervalSpaceLoop ≫ SSet.HomotopyCategory.homMk intervalSpaceLoop =
      SSet.HomotopyCategory.homMk intervalSpaceLoop :=
  Positive.idempotent_of_faces Positive.intervalTriangle_faces

end IdempotentEdge

section Coherence

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CategoryTheory.EnrichedCategory Opposite SSet
open scoped Simplicial

namespace Tetrahedron

/-! The hom out of the first vertex into the last vertex of the coherent
3-simplex is the nerve of the four endpoint-containing paths. Evaluating
the square of paths on the classifying-space vertex gives the equality
between the two composite conjugacies. -/

private abbrev G := IntervalGroupoid
private abbrev BG := intervalClassifyingSpace
private abbrev M := BG.functorHom BG
private abbrev H := GroupOfIntervalHomeomorphisms

private abbrev star : G := SingleObj.star _

private def unpairNerve (P : Type) [Category P] : nerve (G × P) ⟶ BG ⊗ nerve P where
  app _ := ↾fun x ↦ (x ⋙ CategoryTheory.Prod.fst G P, x ⋙ CategoryTheory.Prod.snd G P)
  naturality _ _ _ := rfl

private def totalFamily {P : Type} [Category P] (h : nerve P ⟶ M) : G × P ⥤ G :=
  (nerveFunctor.preimage (X := Cat.of (G × P))
    (Y := Cat.of G) (unpairNerve P ≫ uncurry h)).toFunctor

private lemma nerveMap_totalFamily {P : Type} [Category P] (h : nerve P ⟶ M) :
    nerveMap (totalFamily h) = unpairNerve P ≫ uncurry h :=
  show nerveFunctor.map (nerveFunctor.preimage (X := Cat.of (G × P))
    (Y := Cat.of G) (unpairNerve P ≫ uncurry h)) = _ from nerveFunctor.map_preimage _

private def groupMap {P : Type} [Category P] (h : nerve P ⟶ M) (g : H)
    {p q : P} (w : p ⟶ q) : H :=
  (totalFamily h).map (show (star, p) ⟶ (star, q) from (g, w))

private lemma groupMap_eq {P : Type} [Category P] (h : nerve P ⟶ M) (g : H)
    {p q : P} (w : p ⟶ q) :
    groupMap h g w = ((uncurry h).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (show star ⟶ star from g), ComposableArrows.mk₁ w)).map' 0 1 := by
  have he := congrArg (fun k : nerve (G × P) ⟶ BG ↦
    (k.app (op ⦋1⦌) (ComposableArrows.mk₁
      (show (star, p) ⟶ (star, q) from (g, w)))).map' 0 1) (nerveMap_totalFamily h)
  dsimp only at he
  rw [nerveMap_app_mk₁] at he
  change groupMap h g w = ((uncurry h).app (op ⦋1⦌)
    (ComposableArrows.mk₁ ((show (star, p) ⟶ (star, q) from (g, w))) ⋙
      CategoryTheory.Prod.fst G P,
      ComposableArrows.mk₁ ((show (star, p) ⟶ (star, q) from (g, w))) ⋙
      CategoryTheory.Prod.snd G P)).map' 0 1 at he
  have hf : ComposableArrows.mk₁ (show (star, p) ⟶ (star, q) from (g, w)) ⋙
      CategoryTheory.Prod.fst G P = ComposableArrows.mk₁ (show star ⟶ star from g) :=
    nerveMap_app_mk₁ (CategoryTheory.Prod.fst G P) _
  have hs : ComposableArrows.mk₁ (show (star, p) ⟶ (star, q) from (g, w)) ⋙
      CategoryTheory.Prod.snd G P = ComposableArrows.mk₁ w :=
    nerveMap_app_mk₁ (CategoryTheory.Prod.snd G P) _
  rwa [hf, hs] at he

set_option backward.isDefEq.respectTransparency false in
private lemma groupMap_precomp {P Q : Type} [Category P] [Category Q] (f : P ⥤ Q)
    (h : nerve Q ⟶ M) (g : H) {p q : P} (w : p ⟶ q) :
    groupMap (nerveMap f ≫ h) g w = groupMap h g (f.map w) := by
  rw [groupMap_eq, groupMap_eq, uncurry_natural_left]
  change ((uncurry h).app (op ⦋1⦌) (ComposableArrows.mk₁ (show star ⟶ star from g),
      (nerveMap f).app (op ⦋1⦌) (ComposableArrows.mk₁ w))).map' 0 1 = _
  rw [nerveMap_app_mk₁]

private lemma groupMap_comp {P : Type} [Category P] (h : nerve P ⟶ M) (g k : H)
    {p q r : P} (f : p ⟶ q) (e : q ⟶ r) :
    groupMap h (k * g) (f ≫ e) = groupMap h k e * groupMap h g f := by
  exact (totalFamily h).map_comp (show (star, p) ⟶ (star, q) from (g, f))
    (show (star, q) ⟶ (star, r) from (k, e))

private def carryMap {K : SSet.{0}} {A A' B B' : KanCat.{0}}
    (h : K ⟶ (A ⟶[SSet.{0}] B)) (ha : A = A') (hb : B = B') :
    K ⟶ (A' ⟶[SSet.{0}] B') := ha ▸ hb ▸ h


private lemma carryMap_comp {K L : SSet.{0}} {A A' B B' : KanCat.{0}}
    (f : K ⟶ L) (h : L ⟶ (A ⟶[SSet.{0}] B)) (ha : A = A') (hb : B = B') :
    carryMap (f ≫ h) ha hb = f ≫ carryMap h ha hb := by
  subst A' B'
  rfl

private lemma carryMap_eComp {K : SSet.{0}} {A A' B B' C C' : KanCat.{0}}
    (f : K ⟶ (A ⟶[SSet.{0}] B)) (g : K ⟶ (B ⟶[SSet.{0}] C))
    (ha : A = A') (hb : B = B') (hc : C = C') :
    carryMap (lift f g ≫ eComp SSet.{0} A B C) ha hc =
      lift (carryMap f ha hb) (carryMap g hb hc) ≫ eComp SSet.{0} A' B' C' := by
  subst A' B' C'
  rfl

private abbrev J (n : ℕ) := ULift.{0} (Fin (n + 1))
private abbrev Thick (n : ℕ) := SimplicialThickening (J n)
private abbrev Pth {n : ℕ} (i j : Thick n) := i ⟶ j

private def normalized {n : ℕ} (F : EnrichedFunctor SSet.{0} (Thick n) KanCat.{0})
    (fix : ∀ a, F.obj a = intervalKan) (i j : Thick n) :
    nerve (Pth i j) ⟶ M :=
  carryMap (F.map i j) (fix i) (fix j)

set_option backward.isDefEq.respectTransparency false in
private lemma normalized_comp {n : ℕ} (F : EnrichedFunctor SSet.{0} (Thick n) KanCat.{0})
    (fix : ∀ a, F.obj a = intervalKan) (i j k : Thick n)
    {T : SSet.{0}} (p : T ⟶ nerve (Pth i j))
    (q : T ⟶ nerve (Pth j k)) :
    lift p q ≫ eComp SSet.{0} i j k ≫ normalized F fix i k =
      lift (p ≫ normalized F fix i j) (q ≫ normalized F fix j k) ≫
        eComp SSet.{0} BG BG BG := by
  have hKan : eComp SSet.{0} intervalKan intervalKan intervalKan =
      eComp SSet.{0} BG BG BG := by rfl
  have hcompose : lift p q ≫ eComp SSet.{0} i j k ≫ F.map i k =
      lift (p ≫ F.map i j) (q ≫ F.map j k) ≫ eComp SSet.{0} (F.obj i) (F.obj j) (F.obj k) := by
    rw [F.map_comp, CartesianMonoidalCategory.lift_map_assoc]
  calc
    _ = carryMap ((lift p q ≫ eComp SSet.{0} i j k) ≫ F.map i k) (fix i) (fix k) := by
      rw [carryMap_comp, Category.assoc]
      rfl
    _ = _ := by
      rw [Category.assoc, hcompose, carryMap_eComp, carryMap_comp, carryMap_comp, hKan]
      rfl

private def eval {P : Type} [Category P] (f : nerve P ⟶ M)
    (p : (nerve P) _⦋1⦌) (g : BG _⦋1⦌) : BG _⦋1⦌ :=
  (f.app (op ⦋1⦌) p).app (op ⦋1⦌) (𝟙 _) g

private lemma eval_uncurry {P : Type} [Category P] (f : nerve P ⟶ M)
    (p : (nerve P) _⦋1⦌) (g : BG _⦋1⦌) :
    (uncurry f).app (op ⦋1⦌) (g, p) = eval f p g := by
  rfl

set_option backward.isDefEq.respectTransparency false in
private lemma groupMap_eComp {P : Type} [Category P] (f g : nerve P ⟶ M) (h : H)
    {p q : P} (w : p ⟶ q) :
    groupMap (lift f g ≫ eComp SSet.{0} BG BG BG) h w =
      groupMap g (groupMap f h w) w := by
  rw [groupMap_eq, groupMap_eq g, groupMap_eq f, eval_uncurry, eval_uncurry, eval_uncurry]
  let x := eval f (ComposableArrows.mk₁ w)
    (ComposableArrows.mk₁ (show star ⟶ star from h))
  have hx : ComposableArrows.mk₁ (show star ⟶ star from x.map' 0 1) = x :=
    ComposableArrows.mk₁_hom x
  change (eval g (ComposableArrows.mk₁ w) x).map' 0 1 =
    (eval g (ComposableArrows.mk₁ w)
      (ComposableArrows.mk₁ (show star ⟶ star from x.map' 0 1))).map' 0 1
  rw [hx]

set_option backward.isDefEq.respectTransparency false in
private lemma groupMap_constant {P : Type} [Category P] (f : G ⥤ G) (h : H) {p q : P}
    (w : p ⟶ q) : groupMap (toUnit (nerve P) ≫ eHomEquiv SSet.{0} (nerveMap f)) h w =
      f.map (show star ⟶ star from h) := by
  rw [groupMap_eq, eval_uncurry]
  change ((nerveMap f).app (op ⦋1⦌) (ComposableArrows.mk₁ (show star ⟶ star from h))).map' 0 1 = _
  rw [nerveMap_app_mk₁]
  rfl


private abbrev node {n : ℕ} (i : Fin (n + 1)) : Thick n := ⟨ULift.up i⟩

private def compFun {n : ℕ} {i j k : Thick n} {P : Type} [Category P]
    (f : P ⥤ Pth i j) (g : P ⥤ Pth j k) : P ⥤ Pth i k :=
  f.prod' g ⋙ SimplicialThickening.compFunctor i j k

private lemma nerveMap_compFun {n : ℕ} {i j k : Thick n} {P : Type} [Category P]
    (f : P ⥤ Pth i j) (g : P ⥤ Pth j k) :
    nerveMap (compFun f g) = lift (nerveMap f) (nerveMap g) ≫ eComp SSet.{0} i j k := by
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  rfl

set_option backward.isDefEq.respectTransparency false in
private lemma normalized_union {n : ℕ} (F : EnrichedFunctor SSet.{0} (Thick n) KanCat.{0})
    (fix : ∀ a, F.obj a = intervalKan) {i j k : Thick n}
    {a a' : Pth i j} {b b' : Pth j k} (u : a ⟶ a') (v : b ⟶ b') (h : H) :
    groupMap (normalized F fix i k) h
        ((SimplicialThickening.compFunctor i j k).map
          (show (a, b) ⟶ (a', b') from (u, v))) =
      groupMap (normalized F fix j k) (groupMap (normalized F fix i j) h u) v := by
  rw [← groupMap_precomp _ _ _ (show (a, b) ⟶ (a', b') from (u, v))]
  change groupMap (nerveMap (compFun (CategoryTheory.Prod.fst (Pth i j) (Pth j k))
    (CategoryTheory.Prod.snd _ _)) ≫ normalized F fix i k) h _ = _
  rw [nerveMap_compFun, Category.assoc, normalized_comp, groupMap_eComp,
    groupMap_precomp, groupMap_precomp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private lemma normalized_face {n m : ℕ} (f : Fin (m + 1) →o Fin (n + 1))
    (F : EnrichedFunctor SSet.{0} (Thick n) KanCat.{0})
    (fix : ∀ a, F.obj a = intervalKan) (i j : Thick m) :
    normalized ((SimplicialThickening.functor f.uliftMap).comp SSet.{0} F)
        (fun a ↦ fix ⟨f.uliftMap a.as⟩) i j =
      nerveMap (SimplicialThickening.functorMap f.uliftMap i j) ≫
        normalized F fix ⟨f.uliftMap i.as⟩ ⟨f.uliftMap j.as⟩ := by
  unfold normalized
  exact carryMap_comp _ _ _ _

private abbrev action (p : (LeanFormalizations.Quasicategories.Idem : SSet.{1}) ⟶ spaces.{0}) (n : ℕ) :
    EnrichedFunctor SSet.{0} (Thick n) KanCat.{0} :=
  p.app (op ⦋n⦌) (idemChainE n)

private lemma idemChain_reindex {n m : ℕ} (f : Fin (m + 1) →o Fin (n + 1))
    (hf : StrictMono f) : idemRestrict (SimplexCategory.mkHom f) (idemChainE n) = idemChainE m := by
  refine ComposableArrows.ext (F := idemRestrict (SimplexCategory.mkHom f) (idemChainE n))
    (G := idemChainE m) (fun _ ↦ rfl) ?_
  intro j hj
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  let a : Fin (m + 1) := ⟨j, by omega⟩
  let b : Fin (m + 1) := ⟨j + 1, by omega⟩
  change (if f a = f b then _ else _) = (if a = b then _ else _)
  have hab : a ≠ b := by
    intro he
    have he' := congrArg Fin.val he
    change j = j + 1 at he'
    omega
  rw [ite_eq_right ((hf.injective.ne hab)), ite_eq_right hab]

private lemma action_face (p : (LeanFormalizations.Quasicategories.Idem : SSet.{1}) ⟶ spaces.{0})
    {n m : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (hf : StrictMono f) :
    (SimplicialThickening.functor f.uliftMap).comp SSet.{0} (action p n) = action p m := by
  have h := p.naturality_apply (SimplexCategory.mkHom f).op (idemChainE n)
  change p.app (op ⦋m⦌) (idemRestrict _ _) = _ at h
  rw [idemChain_reindex f hf] at h
  exact h.symm

private lemma action_obj (p : (LeanFormalizations.Quasicategories.Idem : SSet.{1}) ⟶ spaces.{0})
    (he : action p 1 = intervalSpaceEdge) {n : ℕ} (i : Thick n) :
    (action p n).obj i = intervalKan := by
  let select : Fin (0 + 1) →o Fin (n + 1) := ⟨fun _ ↦ i.as.down, fun _ _ _ ↦ le_rfl⟩
  let zero : Fin (0 + 1) →o Fin (1 + 1) := ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩
  have h0 := congrArg (fun F : EnrichedFunctor SSet.{0} (Thick 0) KanCat.{0} ↦
    F.obj (node 0)) (action_face p zero (fun a b hab ↦ False.elim (by omega)))
  have hn := congrArg (fun F : EnrichedFunctor SSet.{0} (Thick 0) KanCat.{0} ↦
    F.obj (node 0)) (action_face p select (fun a b hab ↦ False.elim (by omega)))
  change (action p 1).obj (node 0) = (action p 0).obj (node 0) at h0
  change (action p n).obj i = (action p 0).obj (node 0) at hn
  have hsrc := congrArg spaces.vertexEquiv intervalSpaceEdge_source
  change intervalSpaceEdge.obj (node 0) = spaces.vertexEquiv intervalSpaceVertex at hsrc
  change intervalSpaceEdge.obj (node 0) = spaces.vertexEquiv (spaces.ofKan intervalKan) at hsrc
  rw [spaces.vertexEquiv_ofKan] at hsrc
  rw [he, hsrc] at h0
  exact hn.trans h0.symm


private lemma normalized_congr {n : ℕ} {F G : EnrichedFunctor SSet.{0} (Thick n) KanCat.{0}}
    (h : F = G) (fixF : ∀ a, F.obj a = intervalKan) (fixG : ∀ a, G.obj a = intervalKan)
    (i j : Thick n) : normalized F fixF i j = normalized G fixG i j := by
  subst G
  rfl

private abbrev bookIdem := (LeanFormalizations.Quasicategories.Idem : SSet.{1})
private abbrev ActionObj (p : bookIdem ⟶ spaces.{0}) := action p 1 = intervalSpaceEdge

private def label (p : bookIdem ⟶ spaces.{0}) (he : ActionObj p)
    {n : ℕ} {i j : Thick n} {a b : Pth i j} (g : H) (w : a ⟶ b) : H :=
  groupMap (normalized (action p n) (action_obj p he) i j) g w

private lemma label_face (p : bookIdem ⟶ spaces.{0}) (he : ActionObj p)
    {n m : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (hf : StrictMono f)
    (i j : Thick m) {a b : Pth i j} (g : H) (w : a ⟶ b) :
    label p he g ((SimplicialThickening.functorMap f.uliftMap i j).map w) =
      label p he g w := by
  unfold label
  rw [← groupMap_precomp, ← normalized_face]
  exact congrArg (fun e : nerve (Pth i j) ⟶ M ↦ groupMap e g w)
    (normalized_congr (action_face p f hf) _ _ _ _)

private lemma label_union (p : bookIdem ⟶ spaces.{0}) (he : ActionObj p)
    {n : ℕ} {i j k : Thick n}
    {a a' : Pth i j} {b b' : Pth j k} (u : a ⟶ a') (v : b ⟶ b') (h : H) :
    label p he h ((SimplicialThickening.compFunctor i j k).map
      (show (a, b) ⟶ (a', b') from (u, v))) =
      label p he (label p he h u) v :=
  normalized_union (action p n) (action_obj p he) u v h

private def endpoint {n : ℕ} (i j : Fin (n + 1)) (h : i ≤ j) : Pth (node i) (node j) :=
  thickeningEndpointPath (ULift.up.{0} i) (ULift.up.{0} j) (show ULift.up.{0} i ≤ ULift.up.{0} j from h)

private lemma endpoint_map {n m : ℕ} (f : Fin (m + 1) →o Fin (n + 1))
    (i j : Fin (m + 1)) (h : i ≤ j) :
    (SimplicialThickening.functorMap f.uliftMap (node i) (node j)).obj (endpoint i j h) =
      endpoint (f i) (f j) (f.monotone h) := by
  apply SimplicialThickening.Path.ext
  change f.uliftMap '' {ULift.up i, ULift.up j} = {ULift.up (f i), ULift.up (f j)}
  rw [Set.image_insert_eq, Set.image_singleton]
  rfl

private lemma paths_map_comp {n m : ℕ} (f : Fin (m + 1) →o Fin (n + 1))
    (i j k : Thick m) (a : Pth i j) (b : Pth j k) :
    (SimplicialThickening.functorMap f.uliftMap i k).obj (a ≫ b) =
      (SimplicialThickening.functorMap f.uliftMap i j).obj a ≫
        (SimplicialThickening.functorMap f.uliftMap j k).obj b := by
  apply SimplicialThickening.Path.ext
  exact Set.image_union f.uliftMap a.I b.I

private lemma endpoints_le {n : ℕ} {i j : Fin (n + 1)} (p : Pth (node i) (node j)) : i ≤ j := by
  have h : (ULift.up i : J n) ≤ ULift.up j := SimplicialThickening.Path.le p
  exact h

private def fromEndpoint {n : ℕ} {i j : Fin (n + 1)} (p : Pth (node i) (node j)) :
    endpoint i j (endpoints_le p) ⟶ p :=
  InducedCategory.homMk (homOfLE (by
    change {ULift.up i, ULift.up j} ⊆ p.I
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨p.left, p.right⟩))

private lemma strictTwo {n : ℕ} (i j : Fin (n + 1)) (h : i < j) :
    StrictMono (![i, j] : Fin 2 → Fin (n + 1)) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

private def firstEmbedding {n : ℕ} (i j : Fin (n + 1)) (h : i < j) : Fin 2 →o Fin (n + 1) :=
  ⟨![i, j], (strictTwo i j h).monotone⟩

private lemma firstEmbedding_strict {n : ℕ} (i j : Fin (n + 1)) (h : i < j) :
    StrictMono (firstEmbedding i j h) := strictTwo i j h

private lemma strictThree {n : ℕ} (i j k : Fin (n + 1)) (h : i < j) (h' : j < k) :
    StrictMono (![i, j, k] : Fin 3 → Fin (n + 1)) := by
  have h'' := h.trans h'
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

private def middleEmbedding {n : ℕ} (i j k : Fin (n + 1)) (h : i < j) (h' : j < k) :
    Fin 3 →o Fin (n + 1) :=
  ⟨![i, j, k], (strictThree i j k h h').monotone⟩

private lemma middleEmbedding_strict {n : ℕ} (i j k : Fin (n + 1)) (h : i < j) (h' : j < k) :
    StrictMono (middleEmbedding i j k h h') := strictThree i j k h h'

set_option backward.isDefEq.respectTransparency false in
private lemma label_first (p : bookIdem ⟶ spaces.{0}) (he : ActionObj p) (g : H) :
    label p he g (𝟙 (endpoint (0 : Fin 2) 1 (by decide))) = shrink g := by
  let fixEdge : ∀ a, intervalSpaceEdge.obj a = intervalKan :=
    fun a ↦ (congrArg (fun F : EnrichedFunctor SSet.{0} (Thick 1) KanCat.{0} ↦ F.obj a) he).symm.trans
      (action_obj p he a)
  unfold label
  rw [normalized_congr he _ fixEdge]
  have hEdge : normalized intervalSpaceEdge fixEdge (node 0) (node 1) =
      toUnit _ ≫ eHomEquiv SSet.{0} shrinkMap := by
    unfold normalized intervalSpaceEdge
    rw [show (SimplicialThickening.ofFunctor (J := J 1)
        ((show Monotone (ULift.down : J 1 → Fin 2) from fun _ _ hab ↦ hab).functor ⋙
          ComposableArrows.mk₁ (show intervalKan ⟶ intervalKan from ⟨shrinkMap⟩))).map
          (node 0) (node 1) = _ from
        SimplicialThickening.ofFunctor_map_eq _ (i := node 0) (j := node 1) (by decide)]
    rfl
  rw [hEdge, groupMap_constant]
  rfl

private lemma label_eq_of_endpoints (p : bookIdem ⟶ spaces.{0}) (he : ActionObj p)
    {n : ℕ} {i j : Thick n} {a b a' b' : Pth i j}
    (g : H) (w : a ⟶ b) (w' : a' ⟶ b') (ha : a = a') (hb : b = b') :
    label p he g w = label p he g w' := by
  subst a' b'
  rw [show w = w' from InducedCategory.hom_ext (Subsingleton.elim _ _)]

private lemma label_endpoint (p : bookIdem ⟶ spaces.{0}) (he : ActionObj p) (g : H)
    {n : ℕ} {i j : Fin (n + 1)} (h : i < j) :
    label p he g (𝟙 (endpoint i j h.le)) = shrink g := by
  let f := firstEmbedding i j h
  have hpart := label_face p he f (firstEmbedding_strict i j h) (node 0) (node 1)
    g (𝟙 (endpoint (0 : Fin 2) 1 (by decide)))
  rw [(SimplicialThickening.functorMap f.uliftMap (node 0) (node 1)).map_id] at hpart
  refine (label_eq_of_endpoints p he g _ _ ?_ ?_).trans (hpart.trans (label_first p he g))
  · exact (endpoint_map f 0 1 (by decide)).symm
  · exact (endpoint_map f 0 1 (by decide)).symm

private abbrev spine {n : ℕ} (i j k : Fin (n + 1)) (h : i ≤ j) (h' : j ≤ k) :
    Pth (node i) (node k) :=
  endpoint i j h ≫ endpoint j k h'

private lemma label_spine (p : bookIdem ⟶ spaces.{0}) (he : ActionObj p) (g : H)
    {n : ℕ} {i j k : Fin (n + 1)} (h : i < j) (h' : j < k) :
    label p he g (𝟙 (spine i j k h.le h'.le)) = shrink (shrink g) := by
  have hcomp := label_union p he (𝟙 (endpoint i j h.le)) (𝟙 (endpoint j k h'.le)) g
  change label p he g ((SimplicialThickening.compFunctor (node i) (node j) (node k)).map
    (𝟙 (endpoint i j h.le, endpoint j k h'.le))) = _ at hcomp
  rw [(SimplicialThickening.compFunctor (node i) (node j) (node k)).map_id] at hcomp
  rw [label_endpoint _ _ _ h, label_endpoint _ _ _ h'] at hcomp
  exact hcomp

private def triangleElement (p : bookIdem ⟶ spaces.{0}) (he : ActionObj p) : H :=
  label p he 1 (fromEndpoint (spine (0 : Fin 3) 1 2 (by decide) (by decide)))

private lemma label_triangle (p : bookIdem ⟶ spaces.{0}) (he : ActionObj p)
    {n : ℕ} {i j k : Fin (n + 1)} (h : i < j) (h' : j < k) :
    label p he 1 (fromEndpoint (spine i j k h.le h'.le)) = triangleElement p he := by
  let f := middleEmbedding i j k h h'
  let us := fromEndpoint (spine (0 : Fin 3) 1 2 (by decide) (by decide))
  have ht := label_face p he f (middleEmbedding_strict i j k h h')
    (node 0) (node 2) 1 us
  refine (label_eq_of_endpoints p he _ _ _ ?_ ?_).trans ht
  · exact (endpoint_map f 0 2 (by decide)).symm
  · symm
    change (SimplicialThickening.functorMap f.uliftMap (node 0) (node 2)).obj
      (endpoint (0 : Fin 3) 1 (by decide) ≫ endpoint (1 : Fin 3) 2 (by decide)) = _
    rw [paths_map_comp, endpoint_map, endpoint_map]
    rfl

private lemma label_comp (p : bookIdem ⟶ spaces.{0}) (he : ActionObj p)
    {n : ℕ} {i j : Thick n} {a b c : Pth i j}
    (g h : H) (u : a ⟶ b) (v : b ⟶ c) :
    label p he (h * g) (u ≫ v) = label p he h v * label p he g u :=
  groupMap_comp _ g h u v

private lemma triangleElement_naturality (p : bookIdem ⟶ spaces.{0}) (he : ActionObj p) (g : H) :
    triangleElement p he * shrink g = shrink (shrink g) * triangleElement p he := by
  let q := spine (0 : Fin 3) 1 2 (by decide) (by decide)
  let w := fromEndpoint q
  have hl := label_comp p he g 1 (𝟙 (endpoint (0 : Fin 3) 2 (by decide))) w
  have hr := label_comp p he 1 g w (𝟙 q)
  rw [one_mul, Category.id_comp, label_endpoint p he g (by decide : (0 : Fin 3) < 2)] at hl
  rw [mul_one, Category.comp_id,
    label_spine p he g (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < 2)] at hr
  exact hl.symm.trans hr

set_option backward.isDefEq.respectTransparency false in
private lemma triangleElement_coherence (p : bookIdem ⟶ spaces.{0}) (he : ActionObj p) :
    triangleElement p he * triangleElement p he =
      shrink (triangleElement p he) * triangleElement p he := by
  let e01 := endpoint (0 : Fin 4) 1 (by decide)
  let e13 := endpoint (1 : Fin 4) 3 (by decide)
  let e02 := endpoint (0 : Fin 4) 2 (by decide)
  let e23 := endpoint (2 : Fin 4) 3 (by decide)
  let s123 := spine (1 : Fin 4) 2 3 (by decide) (by decide)
  let s012 := spine (0 : Fin 4) 1 2 (by decide) (by decide)
  let s013 := spine (0 : Fin 4) 1 3 (by decide) (by decide)
  let s023 := spine (0 : Fin 4) 2 3 (by decide) (by decide)
  let u := fromEndpoint s013
  let v := fromEndpoint s023
  let right := (SimplicialThickening.compFunctor (node 0) (node 1) (node 3)).map
    (show (e01, e13) ⟶ (e01, s123) from (𝟙 e01, fromEndpoint s123))
  let left := (SimplicialThickening.compFunctor (node 0) (node 2) (node 3)).map
    (show (e02, e23) ⟶ (s012, e23) from (fromEndpoint s012, 𝟙 e23))
  have hlast : e01 ≫ s123 = s012 ≫ e23 := (Category.assoc _ _ _).symm
  let left' := left ≫ eqToHom hlast.symm
  have hu : label p he 1 u = triangleElement p he :=
    label_triangle p he (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 3)
  have hv : label p he 1 v = triangleElement p he :=
    label_triangle p he (by decide : (0 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3)
  have hright : label p he 1 right = triangleElement p he := by
    rw [show label p he 1 right = label p he (label p he 1 (𝟙 e01)) (fromEndpoint s123)
      from label_union p he (𝟙 e01) (fromEndpoint s123) 1]
    have hl := label_endpoint p he 1 (by decide : (0 : Fin 4) < 1)
    change label p he 1 (𝟙 e01) = shrink 1 at hl
    rw [hl, map_one]
    exact label_triangle p he (by decide : (1 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3)
  have hleft : label p he 1 left = shrink (triangleElement p he) := by
    rw [show label p he 1 left = label p he (label p he 1 (fromEndpoint s012)) (𝟙 e23)
      from label_union p he (fromEndpoint s012) (𝟙 e23) 1]
    have hl := label_triangle p he (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2)
    change label p he 1 (fromEndpoint s012) = _ at hl
    rw [hl]
    exact label_endpoint p he _ (by decide : (2 : Fin 4) < 3)
  have hleft' : label p he 1 left' = shrink (triangleElement p he) :=
    (label_eq_of_endpoints p he 1 left' left rfl hlast).trans hleft
  have comm : u ≫ right = v ≫ left' := InducedCategory.hom_ext (Subsingleton.elim _ _)
  have hr := label_comp p he 1 1 u right
  have hl := label_comp p he 1 1 v left'
  rw [one_mul, hright, hu] at hr
  rw [one_mul, hleft', hv] at hl
  exact hr.symm.trans ((congrArg (label p he 1) comm).trans hl)

private theorem intervalSpaceEdge_no_action (p : bookIdem ⟶ spaces.{0}) (he : ActionObj p) :
    False := by
  have hc := triangleElement_coherence p he
  have h1 := eq_one_of_shrink_eq _ (mul_right_cancel hc).symm
  apply shrink_not_surjective
  intro g
  refine ⟨g, shrink_injective ?_⟩
  simpa [h1] using (triangleElement_naturality p he g).symm

end Tetrahedron

set_option backward.isDefEq.respectTransparency false in
/-- The edge induced by the half-interval map admits no extension along the
nondegenerate edge of the actual simplicial set `Idem`. -/
theorem intervalSpaceEdge_no_extension :
    ¬ ∃ p : (LeanFormalizations.Quasicategories.Idem : SSet.{1}) ⟶ spaces.{0},
      SSet.yonedaEquiv.symm (idemChainE 1) ≫ p = SSet.yonedaEquiv.symm intervalSpaceEdge := by
  rintro ⟨p, hp⟩
  apply Tetrahedron.intervalSpaceEdge_no_action p
  have hs := congrArg SSet.yonedaEquiv hp
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hs
  exact hs

end Coherence

end

end HigherToposTheory.IntervalIdempotentObstruction

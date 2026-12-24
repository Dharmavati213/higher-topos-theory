import HigherToposTheory.Chapter7.KSpaceDependentProduct
import HigherToposTheory.Chapter7.CompactlyGeneratedBaseChange

/-!
# A concrete dependent product of k-spaces with a doubled point

Let `f : * → I = [0, 1]` be the inclusion of `0` and let `W = Bool` be the discrete two-point
space over `*`. The dependent product `Π_f W` of
`HigherToposTheory.KSpaceDependentProduct.piFunctor` is computed through its adjunction with
pullback:

* `sec false` and `sec true` are two sections `I → Π_f W` over `I`, transposed from the two
  points of `W` over the one-point fibre `f^* I`;
* they differ at `0` (`sec_ne`, `sec_zero_ne`) but agree at every `t ≠ 0` (`sec_eq_of_ne_zero`);
* the fibre over `t ≠ 0` is a single point: the empty partial map (`fibre_subsingleton`);
* so `Π_f W` is not weakly Hausdorff (`not_isWeakHausdorff_pi`), by the compact-domain
  equality test `CompactlyGeneratedBaseChange.eq_of_comp_puncturedIntervalIncl`;
* the counit over `0` evaluates the stored partial section (`counit_sec`).

This is why `piFunctor` cannot live in `CompactlyGeneratedWeakHausdorff`. It is the dependent
product counterpart of the punctured-interval obstruction in
`HigherToposTheory.CompactlyGeneratedBaseChange`.
-/

open CategoryTheory unitInterval
open HigherToposTheory HigherToposTheory.KSpaceDependentProduct

namespace HigherToposTheory.Examples.KSpaceDependentProduct

noncomputable section

/-- The unit interval as a k-space. -/
abbrev KI : CompactlyGenerated.{0, 0} := CompactlyGenerated.of I

/-- The point as a k-space. -/
abbrev KPt : CompactlyGenerated.{0, 0} := CompactlyGenerated.of PUnit.{1}

/-- The discrete two-point space as a k-space. -/
abbrev KBool : CompactlyGenerated.{0, 0} := CompactlyGenerated.of Bool

/-- The endpoint `0 : * → I`. -/
def zero : KPt ⟶ KI := kHom ⟨fun _ => 0, continuous_const⟩

theorem hI : IsWeakHausdorff KI := isWeakHausdorff_of_t2 I

/-- The two-point space over the point. -/
def W : Over KPt := Over.mk (kHom ⟨fun _ => PUnit.unit, continuous_const⟩ : KBool ⟶ KPt)

/-- `I` over itself. -/
def baseI : Over KI := Over.mk (𝟙 KI)

/-- The point `0` of `I`, as a point of the total space of `baseI`. -/
def zeroI : baseI.left := (0 : I)

/-- The constant map `f^* I → W` with value `b`. -/
def leg (b : Bool) : (closedBaseChange hI zero).obj baseI ⟶ W :=
  Over.homMk (kHom (ContinuousMap.const _ b)) (kHom_ext fun _ => rfl)

/-- The section `I → Π_f W` transposed from `leg b`. -/
def sec (b : Bool) : baseI ⟶ (piFunctor hI zero).obj W :=
  piHomEquiv hI zero baseI W (leg b)

/-- The unique point of `f^* I`, over `0 ∈ I`. -/
def origin : closedPB hI zero (𝟙 KI) :=
  Subtype.mk ((PUnit.unit, (0 : I)) : PUnit × I) rfl

theorem leg_ne : leg false ≠ leg true := by
  intro h
  have := congrArg (fun g : (closedBaseChange hI zero).obj baseI ⟶ W => kMap g.left origin) h
  exact Bool.false_ne_true this

theorem sec_ne : sec false ≠ sec true := by
  intro h
  exact leg_ne ((piHomEquiv hI zero baseI W).injective h)

/-- The two sections differ at `0`. -/
theorem sec_zero_ne : kMap (sec false).left zeroI ≠ kMap (sec true).left zeroI := by
  intro h
  have h' := congrArg (fun p : piTotal hI zero W => toCM (kMap (piFn hI zero W) p) PUnit.unit) h
  have e0 := extendSection_in (leg false) PUnit.unit zeroI rfl
  have e1 := extendSection_in (leg true) PUnit.unit zeroI rfl
  exact Bool.false_ne_true (ClosedPartial.incl_injective (e0.symm.trans (h'.trans e1)))

/-- Every point of `Π_f W` over `t ≠ 0` stores the empty partial map. -/
theorem fn_eq_outside (p : piTotal hI zero W) (hp : kMap (piPr hI zero W) p ≠ 0) (a : PUnit) :
    toCM (kMap (piFn hI zero W) p) a = ClosedPartial.outside := by
  have h := piFn_spec hI zero W p a
  rw [lambda_out hI zero a _ (Ne.symm hp)] at h
  rcases ClosedPartial.cases_point (W := Bool) (toCM (kMap (piFn hI zero W) p) a) with
    ho | ⟨w, hw⟩
  · exact ho
  · rw [← hw] at h
    exact False.elim (ClosedPartial.incl_ne_outside _ h)

/-- The fibre of `Π_f W` over `t ≠ 0` has at most one point. -/
theorem fibre_subsingleton (p q : piTotal hI zero W)
    (hpq : kMap (piPr hI zero W) p = kMap (piPr hI zero W) q)
    (hp : kMap (piPr hI zero W) p ≠ 0) : p = q := by
  apply Subtype.ext
  apply Prod.ext hpq
  apply toCM_ext
  intro a
  exact (fn_eq_outside p hp a).trans (fn_eq_outside q (hpq ▸ hp) a).symm

/-- The two sections agree off `0`. -/
theorem sec_eq_of_ne_zero (t : I) (ht : t ≠ 0) :
    kMap (sec false).left t = kMap (sec true).left t :=
  fibre_subsingleton _ _ rfl ht

/-- The dependent product `Π_f W` is not weakly Hausdorff, although `I`, `*` and `W` are
compact Hausdorff. -/
theorem not_isWeakHausdorff_pi : ¬ IsWeakHausdorff ((piFunctor hI zero).obj W).left := by
  intro hX
  apply sec_ne
  apply Over.OverMorphism.ext
  apply kHom_ext
  have := CompactlyGeneratedBaseChange.eq_of_comp_puncturedIntervalIncl hX
    (f := kMap (sec false).left) (g := kMap (sec true).left)
    (ContinuousMap.ext fun t => sec_eq_of_ne_zero t.val t.property)
  exact fun t => congrArg (fun g => g t) this

/-- Over `0`, the counit evaluates the partial section stored in `sec b` at the point of `*`,
returning `b`. -/
theorem counit_sec (b : Bool) :
    ClosedPartial.incl
        (kMap ((explicitPiAdj hI zero).counit.app W).left
          (Subtype.mk ((PUnit.unit, kMap (sec b).left zeroI) : PUnit × piTotal hI zero W) rfl)) =
      ClosedPartial.incl b := by
  exact (explicitPiAdj_counit_apply _ _).trans (extendSection_in (leg b) PUnit.unit zeroI rfl)

end

end HigherToposTheory.Examples.KSpaceDependentProduct

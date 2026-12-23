module

public import HigherToposTheory.Chapter5.SimpsonPresentability
public import HigherToposTheory.Chapter6.LiteralAccessibility

/-!
# Presentability in the Ind-presentation form

[HTT Definition 5.5.0.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=474) (April 9,
2017): an ∞-category is presentable if it is accessible and admits small colimits. The Book states
this as `IsPresentableQuasicategory`, with accessibility in the compact-generation form of HTT
Proposition 5.4.2.2 (3). The proofs of Simpson's theorem 5.5.1.1 and of the Giraud presentation
6.1.5.3 use `IsIndPresentableQuasicategory`, where accessibility is an equivalence with a literal
`Ind_κ` of a small quasicategory (HTT Definition 5.4.2.1), and where the ambient simplicial universe
of `C` may be larger than `u + 1`.

## Main statements

* `IsPresentableQuasicategory.hasCompactColimitGenerators`: a presentable quasicategory satisfies
  condition (6) of HTT Theorem 5.5.1.1, in any ambient universe.
* `IsPresentableQuasicategory.isIndPresentableQuasicategory`: presentability gives the
  Ind-presentation form, for `C : SSet.{max (u + 1) w}` with `w` arbitrary. The proof goes through
  condition (6) of Theorem 5.5.1.1.
* `isIndPresentableQuasicategory_iff_isPresentableQuasicategory`: for `C : SSet.{u + 1}` the two
  forms agree. The converse direction is the comparison of Definition 5.4.2.1 with
  Proposition 5.4.2.2 (3) in `Chapter6/LiteralAccessibility`.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u w

namespace HigherToposTheory

/-- **HTT Theorem 5.5.1.1, (1) ⇒ (6).** A presentable quasicategory `C` is locally small, admits
small colimits, and is generated under small colimits by a small set of `κ`-compact objects for some
small regular cardinal `κ`. The set consists of the objects of a small compact generator. -/
theorem IsPresentableQuasicategory.hasCompactColimitGenerators {C : SSet.{max (u + 1) w}}
    (h : IsPresentableQuasicategory.{u, max (u + 1) w} C) :
    HasCompactColimitGenerators.{u, max (u + 1) w} C := by
  obtain ⟨⟨hLocal, κ, hFilt, B, _, hBsmall, f, -, hCompact, hGen⟩, hColim⟩ := h
  let S : Set (C _⦋0⦌) := Set.range (f.app (op ⦋0⦌))
  have : Small.{u} (B _⦋0⦌) := hBsmall (op ⦋0⦌)
  refine ⟨hLocal, hColim, κ, hFilt.isRegular, S, small_range _, ?_, fun x ↦ ?_⟩
  · rintro x ⟨b, rfl⟩
    refine (isSmallKappaCompact_iff_isKappaCompactObject hFilt (SSet.const _)).2 ?_
    rw [SSet.yonedaEquiv_const]
    exact hCompact b
  · obtain ⟨K, hK, -, d, c, hd, hc, ⟨e⟩⟩ := hGen x
    refine ⟨K, hK, SSet.Subcomplex.lift (d ≫ f)
        (range_le_fullSubcategory_of_vertices _ _ fun k ↦ ⟨d.app (op ⦋0⦌) k, rfl⟩), c,
      hd.trans (SSet.Subcomplex.lift_ι _ _).symm, hc, ⟨?_⟩⟩
    have hApex : colimitConeApex c = c.app (op ⦋0⦌) (simplicialRightConeVertex K) :=
      SSet.yonedaEquiv_comp _ _
    rw [hApex]
    exact e

/-- A presentable quasicategory in the sense of HTT Definition 5.5.0.1 is presentable in the
Ind-presentation form: it is equivalent to `Ind_κ(A)` for a small quasicategory `A` and a small
regular cardinal `κ`, and admits small colimits. The ambient universe `max (u + 1) w` of `C` is
arbitrary. -/
theorem IsPresentableQuasicategory.isIndPresentableQuasicategory {C : SSet.{max (u + 1) w}}
    [C.Quasicategory] (h : IsPresentableQuasicategory.{u, max (u + 1) w} C) :
    IsIndPresentableQuasicategory.{u, w} C :=
  h.hasCompactColimitGenerators.isPresentableQuasicategory

/-- For a quasicategory `C : SSet.{u + 1}`, the Ind-presentation form of presentability agrees with
`IsPresentableQuasicategory` (HTT Definition 5.5.0.1). -/
theorem isIndPresentableQuasicategory_iff_isPresentableQuasicategory {C : SSet.{u + 1}}
    [C.Quasicategory] :
    IsIndPresentableQuasicategory.{u, 0} C ↔ IsPresentableQuasicategory.{u, u + 1} C := by
  rw [isPresentableQuasicategory_iff_isIndAccessible]
  refine and_congr_left' ⟨fun ⟨κ, hκ, hAcc⟩ ↦ ⟨κ, hκ, ?_⟩, fun ⟨κ, hκ, hAcc⟩ ↦ ⟨κ, hκ, ?_⟩⟩
  · exact isKappaAccessibleQuasicategoryInAmbient_iff.1 hAcc
  · exact isKappaAccessibleQuasicategoryInAmbient_iff.2 hAcc

end HigherToposTheory

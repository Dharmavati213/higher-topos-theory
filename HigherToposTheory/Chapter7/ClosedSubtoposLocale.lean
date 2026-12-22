module

public import HigherToposTheory.Chapter7.ClosedSubtoposSubterminals
public import HigherToposTheory.Chapter6.ToposFibrations
import all HigherToposTheory.Chapter7.ClosedSubtoposSubterminals

/-!
# The locale of a closed subtopos

[HTT Corollary 7.3.2.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=779). Let `X` be a
0-localic ∞-topos associated to the locale `𝒰` and let `U ∈ 𝒰`. Then `X/U` is a 0-localic
∞-topos associated to the locale `{V ∈ 𝒰 : U ⊆ V}`.

The locale associated to `X` is `Sub(1_X)`, presented here as `SubterminalClasses X`. An
identification of `X` with the locale `𝒰` is an order isomorphism `e : Sub(1_X) ≃o 𝒰`.
The printed proof has two parts.

* The identification of the locale of `X/U` follows from Proposition 7.3.2.7. This is
  `closedComplementLocaleOrderIso`: for every representative `Ũ` of `e⁻¹ U`, the order
  isomorphism of 7.3.2.7 followed by `e` identifies `Sub(1_{X/Ũ})` with `{V ∈ 𝒰 : U ≤ V}`.
  It is proved for every ∞-topos, and more generally for every quasicategory with finite
  limits.
* `X/U` is 0-localic because it is a topological localization of a 0-localic ∞-topos
  (Propositions 7.3.2.3 and 6.4.5.9). Neither notion is on `main` yet (Definitions 6.2.1.4
  and 6.4.5.8 are planned). `closedComplement_zeroLocalic_locale` therefore takes both
  notions as parameters, and the two printed inputs as named hypotheses.
-/

public section

open CategoryTheory

universe u v w

namespace HigherToposTheory

noncomputable section

/-- An order isomorphism restricts to the upper intervals above corresponding points. -/
@[expose] def orderIsoIci {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) (a : P) :
    Set.Ici a ≃o Set.Ici (e a) where
  toFun x := ⟨e x.val, e.le_iff_le.2 x.property⟩
  invFun y := ⟨e.symm y.val, by
    have h := e.symm.le_iff_le.2 y.property
    rwa [e.symm_apply_apply] at h⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' {x y} := e.le_iff_le

@[simp]
theorem orderIsoIci_apply_val {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) (a : P)
    (x : Set.Ici a) : (orderIsoIci e a x).val = e x.val :=
  rfl

/-- Every subterminal class has a `(-1)`-truncated representative. -/
theorem subterminalClass_surjective (X : SSet.{u}) :
    Function.Surjective (subterminalClass (C := X)) := by
  intro V
  induction V using Antisymmetrization.ind with
  | _ V => exact ⟨V, rfl⟩

/-- **The locale of a closed subtopos (HTT Corollary 7.3.2.9, second part).** Let `X` have
finite limits and let `e : Sub(1_X) ≃o 𝒰` identify its locale of subterminal classes with `𝒰`.
For a `(-1)`-truncated `Ũ` representing `U = e [Ũ]`, the actual full inclusion of the closed
complement `X/Ũ`, followed by `e`, identifies `Sub(1_{X/Ũ})` with `{V ∈ 𝒰 : U ≤ V}`. -/
@[expose] def closedComplementLocaleOrderIso {X : SSet.{u}} [X.Quasicategory]
    (hX : AdmitsFiniteColimits X.op) {𝒰 : Type v} [PartialOrder 𝒰]
    (e : SubterminalClasses X ≃o 𝒰) (U : SubterminalVertices X) :
    SubterminalClasses (closedComplement U.val : SSet.{u}) ≃o Set.Ici (e (subterminalClass U)) :=
  (closedComplementSubterminalOrderIso U hX).trans (orderIsoIci e _)

/-- On representatives, `closedComplementLocaleOrderIso` applies `e` to the class of the
underlying object of `X`. -/
theorem closedComplementLocaleOrderIso_apply {X : SSet.{u}} [X.Quasicategory]
    (hX : AdmitsFiniteColimits X.op) {𝒰 : Type v} [PartialOrder 𝒰]
    (e : SubterminalClasses X ≃o 𝒰) (U : SubterminalVertices X)
    (V : SubterminalVertices (closedComplement U.val : SSet.{u})) :
    (closedComplementLocaleOrderIso hX e U (subterminalClass V)).val =
      e (subterminalClass ⟨(closedComplement U.val).ι.app _ V.val,
        (isSubterminal_closedComplement_iff U.val hX V.val).1 V.property⟩) := by
  change e (closedComplementSubterminalOrderIso U hX (subterminalClass V)).val = _
  rw [closedComplementSubterminalOrderIso_apply]

/-- **HTT Corollary 7.3.2.9, locale identification, for an ∞-topos.** Let `X` be an ∞-topos
whose locale `Sub(1_X)` is identified with `𝒰` by `e`, and let `U ∈ 𝒰`. Then `U` has a
`(-1)`-truncated representative, and for *every* such representative `Ũ` the locale of the
closed subtopos `X/Ũ` is identified with `{V ∈ 𝒰 : U ≤ V}`. -/
theorem IsInfinityTopos.closedComplement_locale {X : SSet.{max (u + 1) w}}
    (hX : IsInfinityTopos.{u, w} X) {𝒰 : Type v} [PartialOrder 𝒰]
    (e : SubterminalClasses X ≃o 𝒰) (U : 𝒰) :
    (∃ Ũ : SubterminalVertices X, e (subterminalClass Ũ) = U) ∧
      ∀ Ũ : SubterminalVertices X, e (subterminalClass Ũ) = U →
        Nonempty (SubterminalClasses (closedComplement Ũ.val : SSet) ≃o Set.Ici U) := by
  let : X.Quasicategory := hX.quasicategory
  refine ⟨?_, fun Ũ hŨ ↦ ?_⟩
  · obtain ⟨Ũ, hŨ⟩ := subterminalClass_surjective X (e.symm U)
    exact ⟨Ũ, by rw [hŨ, e.apply_symm_apply]⟩
  · subst hŨ
    exact ⟨closedComplementLocaleOrderIso hX.admitsFiniteColimits_op e Ũ⟩

/-- **HTT Corollary 7.3.2.9.** Let `X` be a 0-localic ∞-topos associated to the locale `𝒰`
(through `e : Sub(1_X) ≃o 𝒰`) and let `U ∈ 𝒰`. Then for every `(-1)`-truncated representative
`Ũ` of `U`, the closed subtopos `X/Ũ` is 0-localic and its locale is `{V ∈ 𝒰 : U ≤ V}`.

The notions *0-localic* (HTT Definition 6.4.5.8) and *topological localization* (HTT
Definition 6.2.1.4) are not formalized yet, so they enter as the parameters `IsZeroLocalic` and
`IsTopologicalLocalization` (the latter for a full inclusion `L ⟶ Y`). The two printed inputs
are explicit hypotheses:

* `prop_6_4_5_9`: **HTT Proposition 6.4.5.9** for `n = 0`, any topological localization of a
  0-localic ∞-topos is 0-localic;
* `prop_7_3_2_3`: **HTT Proposition 7.3.2.3**, the closed subtopos `X/Ũ` is a topological
  localization of `X` for every `(-1)`-truncated `Ũ`.

The locale identification is proved, by `closedComplementLocaleOrderIso`. -/
theorem IsInfinityTopos.closedComplement_zeroLocalic_locale {X : SSet.{max (u + 1) w}}
    (hX : IsInfinityTopos.{u, w} X)
    (IsZeroLocalic : SSet.{max (u + 1) w} → Prop)
    (IsTopologicalLocalization : ∀ {Y L : SSet.{max (u + 1) w}}, (L ⟶ Y) → Prop)
    (prop_6_4_5_9 : ∀ {Y L : SSet.{max (u + 1) w}} (i : L ⟶ Y),
      IsZeroLocalic Y → IsTopologicalLocalization i → IsZeroLocalic L)
    (prop_7_3_2_3 : ∀ Ũ : SubterminalVertices X,
      IsTopologicalLocalization (closedComplement Ũ.val).ι)
    (hXloc : IsZeroLocalic X) {𝒰 : Type v} [PartialOrder 𝒰]
    (e : SubterminalClasses X ≃o 𝒰) (U : 𝒰) (Ũ : SubterminalVertices X)
    (hŨ : e (subterminalClass Ũ) = U) :
    IsZeroLocalic (closedComplement Ũ.val : SSet) ∧
      Nonempty (SubterminalClasses (closedComplement Ũ.val : SSet) ≃o Set.Ici U) :=
  ⟨prop_6_4_5_9 _ hXloc (prop_7_3_2_3 Ũ), (hX.closedComplement_locale e U).2 Ũ hŨ⟩

end

end HigherToposTheory

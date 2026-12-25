module

public import HigherToposTheory.Chapter6.LocalicTopoi
public import HigherToposTheory.Chapter6.TopologicalStronglySaturated

/-!
# Topological localizations of localic ∞-topoi

[HTT Proposition 6.4.5.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=675). Let `X` be an
`n`-localic ∞-topos. Then any topological localization of `X` is also `n`-localic.

`LocalicStableUnderTopologicalLocalization n` is this statement, for finite `n`, with
`n`-localic ∞-topoi as in `IsLocalic` (Definition 6.4.5.8) and topological localizations as in
`IsTopologicalLocalization` (Definition 6.2.1.4).

The printed proof is not formalized. It uses the characterization obtained in the proof of
Proposition 6.4.5.7: `X` is `n`-localic if and only if it is equivalent to a topological
localization of `𝒫(C)` for a small `n`-category `C` which admits finite limits. That
characterization needs Lemma 6.4.5.5, Lemma 6.4.5.6 and the remaining implications of
Theorem 6.4.1.5, none of which is on `main`. The proof also uses that a topological localization of
a topological localization of `𝒫(C)` is again one. The conclusion includes that a topological
localization of an ∞-topos is an ∞-topos (via Corollary 6.2.1.6 and Proposition 6.1.0.6).
-/

public section

universe u v

namespace HigherToposTheory

set_option linter.checkUnivs false in
/-- **The statement of HTT Proposition 6.4.5.9** for finite `n`. If `X` is an `n`-localic
∞-topos and `L : X ⟶ X'` is a topological localization, then `X'` is an `n`-localic ∞-topos. -/
@[expose] def LocalicStableUnderTopologicalLocalization (n : ℕ) : Prop :=
  ∀ (X X' : SSet.{max (u + 1) v}) (hX : IsLocalic.{u, v} n X) (L : X ⟶ X'),
    let : X.Quasicategory := hX.isInfinityTopos.quasicategory
    IsTopologicalLocalization.{max (u + 1) v, u} L → IsLocalic.{u, v} n X'

end HigherToposTheory

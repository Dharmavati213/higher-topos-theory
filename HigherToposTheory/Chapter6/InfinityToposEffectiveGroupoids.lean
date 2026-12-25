module

public import HigherToposTheory.Chapter6.EfficientGroupoidRelations
public import HigherToposTheory.Chapter6.GiraudAxiomsFromDescent
public import HigherToposTheory.Chapter6.SliceTopoi
public import HigherToposTheory.Chapter6.SmallColimitDescent

/-!
# Effective groupoids in an ∞-topos (HTT Remark 6.4.3.8)

[HTT Remark 6.4.3.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=667)
(April 9, 2017, printed p. 649) observes that in an ∞-topos every groupoid object is effective,
with no additional `n`-efficiency condition (in contrast to Proposition 6.4.3.6 for `n`-topoi with
`0 < n < ∞`, where effective groupoids are characterized as the `n`-efficient ones).

Combining colimit descent in an ∞-topos
(`IsInfinityTopos.isColimitDiagram_iff_isCartesianTransformation`, HTT Theorem 6.1.3.9(4)) with
HTT Proposition 6.1.3.19(iv) (`HasColimitDescent.isEffectiveGroupoid`), we obtain:

* `IsInfinityTopos.hasColimitDescent`: every ∞-topos satisfies `HasColimitDescent`.
* `IsInfinityTopos.isCechNerve_of_isGeometricRealization`: every geometric realization of a
  groupoid object in an ∞-topos is a Čech nerve.
* `IsInfinityTopos.isEffectiveGroupoid`: every groupoid object in an ∞-topos is effective.
* `IsInfinityTopos.isEffectiveGroupoid_iff_isGroupoidObject` and
  `IsInfinityTopos.isEffectiveGroupoid_iff_isEfficientGroupoid_top`: in an ∞-topos, a simplicial
  object is an effective groupoid if and only if it is a groupoid object, equivalently if and only
  if it is `∞`-efficient in the sense of HTT Remark 6.4.3.2 (`IsEfficientGroupoid ⊤`).
-/

public section

open CategoryTheory SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory

namespace IsInfinityTopos

variable {X : SSet.{max (u + 1) v}}

/-- Every ∞-topos satisfies colimit descent (`HasColimitDescent`, condition (4) of HTT
Theorem 6.1.3.9). -/
theorem hasColimitDescent (hX : IsInfinityTopos.{u, v} X) :
    HasColimitDescent.{u, max (u + 1) v} X :=
  fun _ _ _ hq hK ↦ hX.isColimitDiagram_iff_isCartesianTransformation hq hK

/-- Every geometric realization of a groupoid object in an ∞-topos is a Čech nerve. -/
theorem isCechNerve_of_isGeometricRealization (hX : IsInfinityTopos.{u, v} X)
    {U : SimplicialObjectIn X} {V : AugmentedSimplicialObjectIn X}
    (hV : IsGeometricRealization U V) (hU : IsGroupoidObject U) :
    IsCechNerve V :=
  letI : X.Quasicategory := hX.quasicategory_ambient
  hV.isCechNerve_of_hasColimitDescent hX.hasColimitDescent hU

/-- **HTT Remark 6.4.3.8.** In an ∞-topos, every groupoid object is effective, without imposing
any `n`-efficiency condition. -/
theorem isEffectiveGroupoid (hX : IsInfinityTopos.{u, v} X)
    (U : SimplicialObjectIn X) (hU : IsGroupoidObject U) :
    IsEffectiveGroupoid U :=
  letI : X.Quasicategory := hX.quasicategory_ambient
  hX.hasColimitDescent.isEffectiveGroupoid hX.admitsSmallColimits U hU

/-- In an ∞-topos, a simplicial object is an effective groupoid if and only if it is a groupoid
object. -/
theorem isEffectiveGroupoid_iff_isGroupoidObject (hX : IsInfinityTopos.{u, v} X)
    (U : SimplicialObjectIn X) :
    IsEffectiveGroupoid U ↔ IsGroupoidObject U :=
  letI : X.Quasicategory := hX.quasicategory_ambient
  ⟨fun ⟨V, hV, hCech⟩ ↦ hV.1 ▸ ((isCechNerve_iff V).1 hCech).1,
    hX.isEffectiveGroupoid U⟩

/-- Under the convention of HTT Remark 6.4.3.2 (`IsEfficientGroupoid ⊤`), the effective groupoid
objects of an ∞-topos are precisely the `∞`-efficient groupoid objects. -/
theorem isEffectiveGroupoid_iff_isEfficientGroupoid_top (hX : IsInfinityTopos.{u, v} X)
    (U : SimplicialObjectIn X) :
    letI : X.Quasicategory := hX.quasicategory_ambient
    IsEffectiveGroupoid U ↔ IsEfficientGroupoid ⊤ U :=
  letI : X.Quasicategory := hX.quasicategory_ambient
  (hX.isEffectiveGroupoid_iff_isGroupoidObject U).trans (isEfficientGroupoid_top U).symm

end IsInfinityTopos

end HigherToposTheory

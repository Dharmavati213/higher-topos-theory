module

import HigherToposTheory

/-! The subobject posets and the injectivity criterion of HTT Proposition 6.2.3.10 are available
through the Book root: the order on representatives unfolds for a public caller, and the
statements elaborate from the root import alone. -/

open CategoryTheory HigherToposTheory
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u

variable {C : SSet.{u}} [C.Quasicategory] {x : C _⦋0⦌}

example (m m' : InfinityMonoOver x) :
    m ≤ m' ↔ ∃ h : SSet.HomotopyCategory.mk m.source ⟶ SSet.HomotopyCategory.mk m'.source,
      h ≫ SSet.HomotopyCategory.homMk m'.hom = SSet.HomotopyCategory.homMk m.hom :=
  InfinityMonoOver.le_def

example (hp : IsCartesianFibration (arrowEndpoint C 1)) {c : C _⦋0⦌} (f : SSet.Edge c x)
    (m : InfinityMonoOver x) :
    InfinitySubobject.pullback hp f (InfinitySubobject.mk m) =
      InfinitySubobject.mk (InfinityMonoOver.pullback hp f m) :=
  InfinitySubobject.pullback_mk hp f m

example : List Lean.Name :=
  [``InfinityMonoOver, ``InfinityMonoOver.id, ``InfinityMonoOver.le_id,
    ``InfinityMonoOver.isMonomorphism_of_isIso, ``InfinityMonoOver.pullback,
    ``InfinityMonoOver.exists_pullback_comp, ``InfinityMonoOver.exists_comp_pullback_iff,
    ``InfinityMonoOver.le_pullback_iff, ``InfinityMonoOver.pullback_mono,
    ``InfinityMonoOver.pullback_comp_le, ``InfinityMonoOver.id_le_pullback,
    ``InfinityMonoOver.isIso_of_id_le, ``InfinityMonoOver.le_of_pullback_le,
    ``InfinitySubobject, ``InfinitySubobject.mk, ``InfinitySubobject.mk_le_mk,
    ``InfinitySubobject.mk_eq_mk, ``InfinitySubobject.mk_surjective, ``InfinitySubobject.top_eq,
    ``InfinitySubobject.pullback, ``InfinitySubobject.pullback_mk,
    ``InfinitySubobject.pullback_comp, ``InfinitySubobject.pullback_top,
    ``InfinitySubobject.pullback_le_pullback_iff, ``InfinitySubobject.injective_pullback,
    ``exists_comp_eq_of_edge_overcategoryVertex, ``isEffectiveEpimorphism_of_injective_pullback,
    ``isEffectiveEpimorphism_iff_injective_pullback, ``isEffectiveEpimorphism_of_comp,
    ``isEffectiveEpimorphism_of_comp_right]

import HigherToposTheory.Chapter4.WeaklyContractibleColimits

open CategoryTheory Opposite
open scoped Simplicial

universe u

section NarrowImportChecks

#check @HigherToposTheory.coherentEndpoint
#check @HigherToposTheory.exists_lift_equivalenceCore_of_forall_isIso_edge
#check @HigherToposTheory.exists_coherentIsoHomotopy_const_of_isWeaklyContractible
#check @HigherToposTheory.exists_isInfinityColimit_of_isWeaklyContractible
#check @HigherToposTheory.exists_isColimitDiagram_of_isWeaklyContractible
#check @HigherToposTheory.isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible
#check @HigherToposTheory.isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible_of_inl
#check @HigherToposTheory.isInfinityColimit_iff_forall_isIso_edge_of_isWeaklyContractible
#check @HigherToposTheory.exists_isLimitCone_of_isWeaklyContractible
#check @HigherToposTheory.exists_isInfinityLimit_of_isWeaklyContractible
#check @HigherToposTheory.exists_isLimitDiagram_of_isWeaklyContractible
#check @HigherToposTheory.isLimitCone_iff_forall_isIso_edge_of_isWeaklyContractible

example {K C : SSet.{u}} [C.Quasicategory]
    (hK : HigherToposTheory.IsWeaklyContractible K) (p : K ⟶ C)
    (hp : ∀ e : K _⦋1⦌,
      IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (p.app (op ⦋1⦌) e)))) :
    ∃ pBar : HigherToposTheory.simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C,
      HigherToposTheory.simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ pBar = p ∧
        HigherToposTheory.IsColimitDiagram pBar :=
  HigherToposTheory.exists_isColimitDiagram_of_isWeaklyContractible hK p hp

example {K C : SSet.{u}} [C.Quasicategory]
    (hK : HigherToposTheory.IsWeaklyContractible K) (p : K ⟶ C)
    (hp : ∀ e : K _⦋1⦌,
      IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (p.app (op ⦋1⦌) e))))
    (pBar : HigherToposTheory.simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (hExt : HigherToposTheory.simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ pBar = p) :
    HigherToposTheory.IsColimitDiagram pBar ↔
      ∀ e : (HigherToposTheory.simplicialJoin K (Δ[0] : SSet.{u})) _⦋1⦌,
        IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (pBar.app (op ⦋1⦌) e))) :=
  HigherToposTheory.isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible hK p hp pBar hExt

example {K C : SSet.{u}} [C.Quasicategory]
    (hK : HigherToposTheory.IsWeaklyContractible K) (p : K ⟶ C)
    (hp : ∀ e : K _⦋1⦌,
      IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (p.app (op ⦋1⦌) e)))) :
    ∃ pBar : HigherToposTheory.simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C,
      HigherToposTheory.simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ pBar = p ∧
        HigherToposTheory.IsLimitDiagram pBar :=
  HigherToposTheory.exists_isLimitDiagram_of_isWeaklyContractible hK p hp

example {K C : SSet.{u}} [C.Quasicategory]
    (hK : HigherToposTheory.IsWeaklyContractible K) (p : K ⟶ C)
    (hp : ∀ e : K _⦋1⦌,
      IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (p.app (op ⦋1⦌) e))))
    (pBar : HigherToposTheory.simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (hExt : HigherToposTheory.simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ pBar = p) :
    LeanFormalizations.Quasicategories.IsLimitCone p
        ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p ⦋0⦌).symm
          ⟨pBar, hExt⟩) ↔
      ∀ e : (HigherToposTheory.simplicialJoin (Δ[0] : SSet.{u}) K) _⦋1⦌,
        IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (pBar.app (op ⦋1⦌) e))) :=
  HigherToposTheory.isLimitCone_iff_forall_isIso_edge_of_isWeaklyContractible hK p hp pBar hExt

end NarrowImportChecks

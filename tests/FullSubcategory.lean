import HigherToposTheory
import LeanFormalizations.Quasicategories.FinalVertices

/-! Root-import regressions for the full subcategory construction in HTT §1.2.11. -/

open CategoryTheory Limits Opposite HigherToposTheory SSet
open scoped Simplicial

universe u

namespace FullSubcategoryTests

private abbrev triangle : SSet.{u} := Δ[2]

private def endpoints (x : triangle.{u}.HomotopyCategory) : Prop :=
  let i := stdSimplex.obj₀Equiv (HomotopyCategory.objEquiv x)
  i = 0 ∨ i = 2

private lemma mem_edge_iff (a b : Fin 3) (hab : a ≤ b) :
    stdSimplex.edge 2 a b hab ∈ (fullSubcategory triangle.{u} endpoints).obj (op ⦋1⦌) ↔
      (a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2) := by
  rw [mem_fullSubcategory_obj]
  change (∀ v : ⦋0⦌ ⟶ ⦋1⦌,
    ![a, b] (v.toOrderHom 0) = 0 ∨ ![a, b] (v.toOrderHom 0) = 2) ↔ _
  constructor
  · intro h
    exact ⟨h (SimplexCategory.const _ _ 0), h (SimplexCategory.const _ _ 1)⟩
  · rintro ⟨ha, hb⟩ v
    generalize v.toOrderHom 0 = i
    fin_cases i
    · exact ha
    · exact hb

-- The vertex set {0, 2} retains the long edge and excludes both short edges.
private lemma long_edge_mem : stdSimplex.edge 2 0 2 (by decide) ∈
    (fullSubcategory triangle.{u} endpoints).obj (op ⦋1⦌) := by
  rw [mem_edge_iff]
  decide

example : stdSimplex.edge 2 0 1 (by decide) ∉
    (fullSubcategory triangle.{u} endpoints).obj (op ⦋1⦌) := by
  rw [mem_edge_iff]
  decide

example : stdSimplex.edge 2 1 2 (by decide) ∉
    (fullSubcategory triangle.{u} endpoints).obj (op ⦋1⦌) := by
  rw [mem_edge_iff]
  decide

example (X : SSet.{u}) : fullSubcategory X (fun _ ↦ False) = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro d x hx
  exact (mem_fullSubcategory_obj _ x).mp hx (SimplexCategory.const _ _ 0)

-- Use the actual adjunction unit and the nerve of the ordinary full inclusion.
example (X : SSet.{u}) (P : ObjectProperty X.HomotopyCategory) :
    (fullSubcategoryPullbackIso X P).hom ≫
      pullback.fst (nerveAdjunction.unit.app X) (nerveMap P.ι) = (fullSubcategory X P).ι :=
  fullSubcategoryPullbackIso_hom_fst X P

example : ∃ y : (fullSubcategoryPullback triangle.{u} endpoints) _⦋1⦌,
    (pullback.fst (nerveAdjunction.unit.app triangle.{u})
      (nerveMap (ObjectProperty.ι endpoints))).app (op ⦋1⦌) y =
      stdSimplex.edge 2 0 2 (by decide) := by
  let x : (fullSubcategory triangle.{u} endpoints).obj (op ⦋1⦌) := ⟨_, long_edge_mem⟩
  refine ⟨(fullSubcategoryPullbackIso triangle.{u} endpoints).hom.app _ x, ?_⟩
  exact ConcreteCategory.congr_hom
    (congr_app (fullSubcategoryPullbackIso_hom_fst triangle.{u} endpoints) _) x

private abbrev finalPredicate (X : SSet.{u}) (x : X.HomotopyCategory) : Prop :=
  LeanFormalizations.Quasicategories.IsFinal X (HomotopyCategory.objEquiv x)

private lemma fullSubcategory_finalPredicate (X : SSet.{u}) :
    fullSubcategory X (finalPredicate X) = LeanFormalizations.Quasicategories.finalVertices X := by
  ext d x
  exact mem_fullSubcategory_obj (finalPredicate X) x

example (X : SSet.{u}) [X.Quasicategory] :
    ∃ e : (LeanFormalizations.Quasicategories.finalVertices X : SSet.{u}) ≅
      fullSubcategoryPullback X (finalPredicate X),
      e.hom ≫ pullback.fst (nerveAdjunction.unit.app X)
        (nerveMap (ObjectProperty.ι (finalPredicate X))) =
          (LeanFormalizations.Quasicategories.finalVertices X).ι := by
  rw [← fullSubcategory_finalPredicate X]
  exact ⟨quasicategoryFullSubcategoryPullbackIso X _, fullSubcategoryPullbackIso_hom_fst X _⟩

example (X : SSet.{u}) (x : X _⦋0⦌) :
    x ∈ (fullSubcategory X (finalPredicate X)).obj (op ⦋0⦌) ↔
      x ∈ (LeanFormalizations.Quasicategories.finalVertices X).obj (op ⦋0⦌) :=
  (mem_fullSubcategory_obj_zero (finalPredicate X) x).trans
    (LeanFormalizations.Quasicategories.mem_finalVertices_obj_zero x).symm

end FullSubcategoryTests

/-! The tests above do not name these declarations directly. Resolving their names
checks that they stay available through this file's imports. -/
example : List Lean.Name := [
  ``HigherToposTheory.mem_fullSubcategory_obj_zero,
  ``HigherToposTheory.fullSubcategoryPullbackIso,
  ``HigherToposTheory.fullSubcategoryPullbackIso_hom_fst,
  ``HigherToposTheory.quasicategoryFullSubcategoryPullbackIso]

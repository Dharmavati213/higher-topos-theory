module

import HigherToposTheory.Chapter3.SimplicialCylinderPrismComparison
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst)
open scoped Simplicial

namespace HigherToposTheory.SimplicialCylinderPrismComparison

noncomputable section

private abbrev B := (Δ[1] : SSet.{0})
private abbrev J := coherentIso.{0}
private abbrev X := B ⊗ J
private abbrev D : B.Subcomplex := terminalEndpoint
private abbrev A : X.Subcomplex := D.prod (⊤ : J.Subcomplex)

private def boundaryProduct : (A : SSet.{0}) ≅ (D : SSet.{0}) ⊗ J :=
  D.prodIso (⊤ : J.Subcomplex) ≪≫ whiskerLeftIso (D : SSet.{0}) (Subcomplex.topIso J)

private abbrev f : X ⟶ B := fst B J
private abbrev f₀ : (A : SSet.{0}) ⟶ (D : SSet.{0}) :=
  boundaryProduct.hom ≫ fst _ _

private theorem commute : f₀ ≫ D.ι = A.ι ≫ f := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  rfl

private abbrev Z := pushout (SSet.ι₀ (X := X)) f
private abbrev Z₀' := pushout (SSet.ι₀ (X := (A : SSet.{0}))) f₀
private abbrev prism : X ⊗ B ⟶ Z := pushout.inl _ _
private abbrev sidePrism : (A : SSet.{0}) ⊗ B ⟶ Z₀' := pushout.inl _ _
private abbrev T := pushout A.ι (SSet.ι₁ ≫ sidePrism)
private abbrev intoEnd : X ⟶ T := pushout.inl _ _
private abbrev intoSide : Z₀' ⟶ T := pushout.inr _ _

private def boundaryMap : Z₀' ⟶ Z :=
  pushout.map SSet.ι₀ f₀ SSet.ι₀ f (A.ι ▷ B) D.ι A.ι (SSet.ι₀_comp _) commute

-- The mapping cylinders of the coherent-interval projections yield the
-- comparison over a proper face, with a nontrivial coherent interval factor.
example :
    A < ⊤ ∧
      ∃ (left : (A.unionProd terminalEndpoint : SSet.{0}) ⟶ T) (lower : T ⟶ Z),
        terminalIn A ≫ left = intoEnd ∧
        Subcomplex.unionProd.ι₂ A terminalEndpoint ≫ left = sidePrism ≫ intoSide ∧
        intoEnd ≫ lower = SSet.ι₁ ≫ prism ∧ intoSide ≫ lower = boundaryMap ∧
        CommSq (A.unionProd terminalEndpoint).ι left prism lower ∧
        categoricalEquivalences left ∧ categoricalEquivalences prism := by
  have hProper : A < ⊤ := by
    refine lt_of_le_of_ne le_top fun hTop ↦ ?_
    let v : B _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    have hz : (v, coherentIso.x₀) ∈ A.obj (op ⦋0⦌) := by
      rw [hTop]
      exact Set.mem_univ _
    have hv := (mem_terminalEndpoint v).1 hz.1 (0 : Fin 1)
    exact Fin.zero_ne_one hv
  have hf : categoricalEquivalences f :=
    categoricalEquivalence_of_rlp_monomorphisms (coherentIso.rlp_cylinder_fst B)
  have hf₀ : categoricalEquivalences f₀ :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalence_of_rlp_monomorphisms (coherentIso.rlp_cylinder_fst (D : SSet.{0})))
  have hcomp : (A.ι ▷ B) ≫ prism = sidePrism ≫ boundaryMap := by
    simp [boundaryMap]
  obtain ⟨left, lower, hEnd, hSide, hlowerEnd, hlowerSide, square, hl, hr⟩ :=
    exists_categoricalEquivalence_terminalPrismComparison A
      (IsPushout.of_hasPushout _ _) (IsPushout.of_hasPushout _ _) boundaryMap hcomp
      (IsPushout.of_hasPushout _ _) hf hf₀
  exact ⟨hProper, left, lower, hEnd, hSide, hlowerEnd, hlowerSide, square, hl, hr⟩

end

end HigherToposTheory.SimplicialCylinderPrismComparison

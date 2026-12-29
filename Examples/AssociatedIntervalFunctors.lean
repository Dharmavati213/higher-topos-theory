module

import HigherToposTheory.Chapter5.AssociatedIntervalFunctors
import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence

open HigherToposTheory CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

noncomputable section

private abbrev K := (Δ[1] : SSet.{0})

private abbrev base := CartesianIntervalCorrespondence.correspondence (𝟙 K)

private abbrev J := (coherentIso : SSet.{0})

private def presented : IntervalCorrespondence (K ⊗ J) K where
  total := base.total
  projection := base.projection
  source := fst K J ≫ base.source
  target := base.target
  sourceEquivalence := by
    let : J.KanComplex := coherentIso_kanComplex
    have h := trivialKanFibrations_fst_of_kanComplex_of_isWeaklyContractible K J
      coherentIso_isWeaklyContractible
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
    exact categoricalEquivalences.comp_mem _ _
      (categoricalEquivalence_of_rlp_monomorphisms h) base.sourceEquivalence
  targetEquivalence := base.targetEquivalence

private theorem presented_cartesian : IsCartesianFibration presented.projection :=
  CartesianIntervalCorrespondence.isCartesianFibration_correspondence (𝟙 K)

private abbrev first : K ⟶ K ⊗ J := lift (𝟙 K) (SSet.const coherentIso.x₀)
private abbrev second : K ⟶ K ⊗ J := lift (𝟙 K) (SSet.const coherentIso.x₁)

private theorem first_ne_second : first ≠ second := by
  intro h
  apply coherentIso_x₀_ne_x₁
  have e := congrArg (· ≫ snd K J) h
  rw [lift_snd, lift_snd] at e
  exact congrArg (fun f : K ⟶ J ↦ f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) e

-- The specified comparison of the source with the actual zero fiber need not be an isomorphism.
example : ¬ IsIso presented.source := by
  intro h
  apply first_ne_second
  apply (cancel_mono presented.source).1
  change first ≫ (fst K J ≫ base.source) = second ≫ (fst K J ≫ base.source)
  rw [lift_fst_assoc, lift_fst_assoc]

private theorem first_associated : presented.IsAssociatedRight first := by
  obtain ⟨G, hG⟩ := CartesianIntervalCorrespondence.isAssociatedRight (𝟙 K)
  refine ⟨⟨G.hom, G.over, ?_, G.atTarget⟩, hG⟩
  change IntervalCorrespondence.intervalFace K 0 ≫ G.hom =
    first ≫ (fst K J ≫ base.source) ≫ pullback.fst _ _
  refine G.atSource.trans ?_
  change (𝟙 K) ≫ base.source ≫ pullback.fst _ _ =
    first ≫ (fst K J ≫ base.source) ≫ pullback.fst _ _
  simp only [Category.assoc, lift_fst_assoc, Category.id_comp]

private instance : J.KanComplex := coherentIso_kanComplex

private instance : (K ⊗ J).Quasicategory :=
  SSet.quasicategory_of_innerFibration (snd K J)

-- Two distinct equivalent functors are associated to this same Cartesian correspondence.
example : first ≠ second ∧ presented.IsAssociatedRight second := by
  have h : AreHomotopic first second :=
    (areHomotopic_iff_areLeftHomotopic _ _).2
      ⟨coherentIsoCylinder K, 𝟙 _, Category.comp_id _, Category.comp_id _⟩
  exact ⟨first_ne_second, (presented.isAssociatedRight_iff_areHomotopic
    presented_cartesian first_associated).2 h.symm⟩

example : ∃ g : K ⟶ K ⊗ J, presented.IsAssociatedRight g :=
  presented.exists_isAssociatedRight presented_cartesian

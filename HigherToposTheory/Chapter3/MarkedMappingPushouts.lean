module

public import HigherToposTheory.Chapter3.MarkedMappingCoreCriterion
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Mapping spaces out of marked pushouts

The proof of
[HTT Proposition 3.1.3.7(2), printed p. 159](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=177)
uses the mapping-space pullback associated to a pushout over a base. We construct
the pullback on the marked mapping objects and on both their underlying
simplicial sets and marked cores.
-/

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory SSet

universe u

namespace HigherToposTheory.MarkedSSet

/-- Mapping out of a pushout in the marked slice gives a pullback on the actual
marked mapping objects and their precomposition maps. -/
theorem isPullback_markedMapOverPrecomp_of_isPushout {S : SSet.{u}}
    {A B C D : MarkedSSetOver S} {i : A ⟶ B} {j : A ⟶ C} {k : B ⟶ D} {l : C ⟶ D}
    (h : IsPushout i j k l) (Z : MarkedSSetOver S) :
    IsPullback (markedMapOverPrecomp k Z) (markedMapOverPrecomp l Z)
      (markedMapOverPrecomp i Z) (markedMapOverPrecomp j Z) := by
  have hpo (T : MarkedSSet.{u}) :
      IsPushout (i.left ▷ T) (j.left ▷ T) (k.left ▷ T) (l.left ▷ T) :=
    (h.map (Over.forget (sharp.obj S))).map (tensorRight T)
  have hcomm : markedMapOverPrecomp k Z ≫ markedMapOverPrecomp i Z =
      markedMapOverPrecomp l Z ≫ markedMapOverPrecomp j Z := by
    apply (markedMapOverEquiv A Z _).injective
    apply Subtype.ext
    rw [markedMapOverEquiv_comp_precomp, markedMapOverEquiv_comp_precomp,
      ← Category.id_comp (markedMapOverPrecomp k Z), markedMapOverEquiv_comp_precomp,
      ← Category.id_comp (markedMapOverPrecomp l Z), markedMapOverEquiv_comp_precomp,
      ← Category.assoc, ← Category.assoc, (hpo _).w]
  refine ⟨⟨hcomm⟩, ⟨PullbackCone.isLimitAux' (PullbackCone.mk _ _ hcomm) (fun s ↦ ?_)⟩⟩
  let T := s.pt
  let b := markedMapOverEquiv B Z T s.fst
  let c := markedMapOverEquiv C Z T s.snd
  have he : i.left ▷ T ≫ b.1 = j.left ▷ T ≫ c.1 := by
    rw [← markedMapOverEquiv_comp_precomp, ← markedMapOverEquiv_comp_precomp, s.condition]
  let d := (hpo T).desc b.1 c.1 he
  have hd : d ≫ Z.hom = fst D.left T ≫ D.hom := by
    apply (hpo T).hom_ext
    · rw [IsPushout.inl_desc_assoc, whiskerRight_fst_assoc, Over.w k, b.2]
    · rw [IsPushout.inr_desc_assoc, whiskerRight_fst_assoc, Over.w l, c.2]
  let φ := (markedMapOverEquiv D Z T).symm ⟨d, hd⟩
  have hφ : (markedMapOverEquiv D Z T φ).1 = d :=
    congrArg Subtype.val ((markedMapOverEquiv D Z T).apply_symm_apply ⟨d, hd⟩)
  refine ⟨φ, ?_, ?_, ?_⟩
  · apply (markedMapOverEquiv B Z T).injective
    apply Subtype.ext
    rw [PullbackCone.mk_fst, markedMapOverEquiv_comp_precomp, hφ]
    exact (hpo T).inl_desc b.1 c.1 he
  · apply (markedMapOverEquiv C Z T).injective
    apply Subtype.ext
    rw [PullbackCone.mk_snd, markedMapOverEquiv_comp_precomp, hφ]
    exact (hpo T).inr_desc b.1 c.1 he
  · intro m h₁ h₂
    apply (markedMapOverEquiv D Z T).injective
    apply Subtype.ext
    rw [hφ]
    apply (hpo T).hom_ext
    · rw [← markedMapOverEquiv_comp_precomp, ← PullbackCone.mk_fst _ _ hcomm, h₁]
      exact ((hpo T).inl_desc b.1 c.1 he).symm
    · rw [← markedMapOverEquiv_comp_precomp, ← PullbackCone.mk_snd _ _ hcomm, h₂]
      exact ((hpo T).inr_desc b.1 c.1 he).symm

/-- The underlying flat mapping spaces of a marked pushout form a pullback. -/
theorem isPullback_flatMapOverPrecomp_of_isPushout {S : SSet.{u}}
    {A B C D : MarkedSSetOver S} {i : A ⟶ B} {j : A ⟶ C} {k : B ⟶ D} {l : C ⟶ D}
    (h : IsPushout i j k l) (Z : MarkedSSetOver S) :
    IsPullback (flatMapOverPrecomp k Z) (flatMapOverPrecomp l Z)
      (flatMapOverPrecomp i Z) (flatMapOverPrecomp j Z) :=
  (isPullback_markedMapOverPrecomp_of_isPushout h Z).map forget

/-- The sharp mapping spaces out of a marked pushout form a pullback on their
actual precomposition maps. -/
theorem isPullback_sharpMapOverPrecomp_of_isPushout {S : SSet.{u}}
    {A B C D : MarkedSSetOver S} {i : A ⟶ B} {j : A ⟶ C} {k : B ⟶ D} {l : C ⟶ D}
    (h : IsPushout i j k l) (Z : MarkedSSetOver S) :
    IsPullback (sharpMapOverPrecomp k Z) (sharpMapOverPrecomp l Z)
      (sharpMapOverPrecomp i Z) (sharpMapOverPrecomp j Z) := by
  simp only [sharpMapOverPrecomp_eq_markedCoreMap]
  exact isPullback_markedCoreMap (isPullback_markedMapOverPrecomp_of_isPushout h Z)

end HigherToposTheory.MarkedSSet

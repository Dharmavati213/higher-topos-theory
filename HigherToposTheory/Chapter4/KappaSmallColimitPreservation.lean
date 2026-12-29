module

public import HigherToposTheory.Chapter4.CoproductColimits
public import HigherToposTheory.Chapter4.FiniteColimits
public import LeanFormalizations.Quasicategories.RightExactColimits

/-!
# Preservation of pushouts and small coproducts

The forward implication of
[HTT Proposition 4.4.2.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=315)
(April 2017, printed p. 297). Preservation of existing colimits applies to
each actual colimit cone on a pushout shape or a small discrete nerve.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite SSet
open LeanFormalizations.Quasicategories
  (PreservesKappaSmallColimits isKappaSmall_aleph0_iff joinExtensionsPostcomp
    simplicialJoin simplicialJoinInl)
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-- Preservation of Shared colimit cocones implies preservation of actual Book
colimit diagrams on the same small shape. -/
theorem isColimitDiagram_postcomp_of_preservesKappaSmallColimits
    {K C D : SSet.{u}} {κ : Cardinal.{v}} {f : C ⟶ D}
    (hf : PreservesKappaSmallColimits f κ) (hK : HasCardinalLT K.N κ)
    {c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C} (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ f) := by
  let p := simplicialJoinInl K Δ[0] ≫ c
  let z := (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩
  have hz : IsInfinityColimit p z := hc
  have hImage := hf hK ((isInfinityColimit_iff_isColimitCocone p z).1 hz)
  have hMap := ConcreteCategory.congr_hom
    (congr_app (simplicialUndercategoryIsoShared_postcomp p f) (op ⦋0⦌)) z
  change (simplicialUndercategoryIsoShared (p ≫ f)).hom.app (op ⦋0⦌)
      ((simplicialUndercategoryPostcomp p f).app (op ⦋0⦌) z) =
    (joinExtensionsPostcomp p f).app (op ⦋0⦌)
      ((simplicialUndercategoryIsoShared p).hom.app (op ⦋0⦌) z) at hMap
  rw [← hMap] at hImage
  have hDiagram := (isInfinityColimit_iff_isColimitDiagram _ _).1
    ((isInfinityColimit_iff_isColimitCocone _ _).2 hImage)
  rw [simplicialUndercategoryVertexEquiv_postcomp] at hDiagram
  simpa only [z, Equiv.apply_symm_apply] using hDiagram

/-- A discrete nerve is small whenever its type of vertices is small. Its only
nondegenerate simplices are vertices, so the bound applies also at `ℵ₀`. -/
theorem hasCardinalLT_discreteNerve_nonDegenerate {A : Type u} {κ : Cardinal.{v}}
    (hA : HasCardinalLT A κ) : HasCardinalLT (nerve (Discrete A)).N κ := by
  refine hA.of_surjective
    (fun a ↦ SSet.N.mk (n := 0) ((Functor.const _).obj (Discrete.mk a))
      (by rw [SSet.nonDegenerate_zero]; exact Set.mem_univ _)) ?_
  intro x
  obtain ⟨n, ⟨s, hs⟩, rfl⟩ := x.mk_surjective
  let a : A := (s.obj 0).as
  let t : (Δ[0] : SSet.{u}) _⦋n⦌ := stdSimplex.objEquiv.symm
    (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)
  have hFactor : (discreteNerveVertex A a).app (op ⦋n⦌) t = s := by
    have h := ConcreteCategory.congr_hom (congr_app (discreteNerveIsoCoproduct A).hom_inv_id
      (op ⦋n⦌)) s
    change ((Sigma.ι (fun _ : A ↦ (Δ[0] : SSet.{u})) a ≫
      (discreteNerveIsoCoproduct A).inv).app (op ⦋n⦌)) t = s at h
    rwa [discreteNerveIsoCoproduct_inv_comp_ι] at h
  have ht : t ∈ (Δ[0] : SSet.{u}).nonDegenerate n :=
    SSet.nonDegenerate_of_app_apply (discreteNerveVertex A a) (hFactor ▸ hs)
  have hn : n = 0 := Nat.lt_one_iff.mp
    ((Δ[0] : SSet.{u}).dim_lt_of_nonDegenerate ⟨t, ht⟩ 1)
  subst n
  refine ⟨a, ?_⟩
  apply congrArg (fun y : (nerve (Discrete A)) _⦋0⦌ ↦
    SSet.N.mk y (by rw [SSet.nonDegenerate_zero]; exact Set.mem_univ _))
  exact nerveEquiv.injective rfl

/-- A functor preserving `κ`-small colimits preserves pushouts for every
infinite cardinal `κ`, since the pushout horn is finite. -/
theorem preservesPushouts_of_preservesKappaSmallColimits
    {C D : SSet.{u}} {κ : Cardinal.{v}} {f : C ⟶ D}
    (hf : PreservesKappaSmallColimits f κ) (hκ : Cardinal.aleph0 ≤ κ) :
    PreservesPushouts f := by
  intro c hc
  have hHorn := (isKappaSmall_aleph0_iff (Λ[2, 0] : SSet.{u})).2 inferInstance
  exact isColimitDiagram_postcomp_of_preservesKappaSmallColimits hf (hHorn.of_le hκ) hc

/-- A functor preserving `κ`-small colimits preserves each actual coproduct
diagram indexed by a discrete category with fewer than `κ` objects. -/
theorem isCoproductDiagram_postcomp_of_preservesKappaSmallColimits
    {A : Type u} {C D : SSet.{u}} {κ : Cardinal.{v}} {f : C ⟶ D}
    (hf : PreservesKappaSmallColimits f κ) (hA : HasCardinalLT A κ)
    {c : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ C}
    (hc : IsCoproductDiagram c) : IsCoproductDiagram (c ≫ f) :=
  isColimitDiagram_postcomp_of_preservesKappaSmallColimits hf
    (hasCardinalLT_discreteNerve_nonDegenerate hA) hc

end HigherToposTheory

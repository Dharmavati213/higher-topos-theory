module

public import HigherToposTheory.Chapter3.UniversalCartesianRepresentability
public import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne
public import HigherToposTheory.Chapter3.CartesianEquivalenceCharacterization
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import all HigherToposTheory.Chapter3.MarkedStraighteningFormalProperties
import all HigherToposTheory.Chapter3.MarkedModelTransport
import HigherToposTheory.Chapter3.MarkedStrongHomotopy
import HigherToposTheory.Chapter3.CartesianStrongInverse
import HigherToposTheory.Chapter3.SharpRightAnodyne
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
# Homotopy invariance of sharp mapping spaces

Preparatory material for
[HTT Corollary 3.3.3.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=234)
(April 2017, printed p. 216).

For every marked simplicial set `A`, postcomposition with an absolute Cartesian
equivalence `f : M ⟶ N` between fibrant marked simplicial sets induces a simplicial
homotopy equivalence `Map♯(A, M) ⟶ Map♯(A, N)` of Kan complexes. The homotopy is
transported from a strong homotopy (HTT §3.1.3) through the evaluation map.
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory HomotopicalAlgebra
  Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory

noncomputable section

namespace MarkedSSet

theorem sharpMapEquiv_precomp (A M : MarkedSSet.{v}) {T U : SSet.{v}} (g : T ⟶ U)
    (h : U ⟶ (MarkedSSet.sharpMap A M : SSet.{v})) :
    sharpMapEquiv T A M (g ≫ h) = (sharp.map g ▷ A) ≫ sharpMapEquiv U A M h := by
  simp only [sharpMapEquiv, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
  have hs : (sharpHomEquivMarkedCore T _).symm (g ≫ h) =
      sharp.map g ≫ (sharpHomEquivMarkedCore U _).symm h :=
    hom_ext (Category.assoc _ _ _)
  rw [hs]
  change (β_ A (sharp.obj T)).inv ≫ uncurryHom (sharp.map g ≫ _) =
    (sharp.map g ▷ A) ≫ (β_ A (sharp.obj U)).inv ≫ uncurryHom _
  rw [uncurryHom_comp, BraidedCategory.braiding_inv_naturality_left_assoc]


end MarkedSSet

private theorem sharpMapPostcomp_homotopy_of_stronglyHomotopic (A : MarkedSSet.{v})
    {X : MarkedSSetOver (Δ[0] : SSet.{v})} (hX : MarkedSSet.markedAnodyne.rlp X.hom)
    (g : X ⟶ X) (hX' : MarkedSSet.StronglyHomotopic g (𝟙 X)) :
    Nonempty (SSet.Homotopy (MarkedSSet.sharpMapPostcomp A g.left)
      (𝟙 (MarkedSSet.sharpMap A X.left : SSet.{v}))) := by
  obtain ⟨k, h₀, h₁⟩ := (MarkedSSet.stronglyHomotopic_iff_coherentIso g (𝟙 X)).1 hX'
  let e : (Δ[1] : SSet.{v}) ⟶ coherentIso.{v} := SSet.yonedaEquiv.symm coherentIso.hom.edge
  let k₁ := e ≫ k
  let i := MarkedSSet.sharpMapOver X X
  let : coherentIso.{v}.KanComplex :=
    (SSet.modelCategoryQuillen.fibration_iff _).2
      (fun _ _ j hj ↦ coherentIso.rlp_terminal_from j (SSet.modelCategoryQuillen.J_le_monomorphisms _ hj))
  let : (MarkedSSet.flatMapOver X X : SSet.{v}).Quasicategory :=
    MarkedSSet.quasicategory_flatMapOver X hX
  have hcore : Subcomplex.range k ≤ i := by
    change Subcomplex.range k ≤ MarkedSSet.sharpMapOver X X
    rw [MarkedSSet.sharpMapOver_eq_equivalenceCore X hX]
    exact SSet.range_le_equivalenceCore_of_kanComplex k
  let k' : coherentIso.{v} ⟶ (i : SSet.{v}) := Subcomplex.lift k hcore
  let H_sharp : MarkedSSet.sharp.obj (Δ[1] : SSet.{v}) ⊗ X.left ⟶ X.left :=
    (MarkedSSet.sharpMapOverEquiv (Δ[1] : SSet.{v}) X X (e ≫ k')).1
  have hH_hom : H_sharp.hom = (MarkedSSet.flatMapOverEquiv (Δ[1] : SSet.{v}) X X k₁).1.hom := by
    have hk' : (e ≫ k') ≫ i.ι = k₁ := by
      rw [Category.assoc, Subcomplex.lift_ι]
    have hflat := MarkedSSet.flatMapOverEquiv_comp_sharpMapOver_ι (Δ[1] : SSet.{v}) X X (e ≫ k')
    rw [hk'] at hflat
    exact (congrArg MarkedSSet.Hom.hom hflat).symm
  let S := (MarkedSSet.sharpMap A X.left : SSet.{v})
  let ev : MarkedSSet.sharp.obj S ⊗ A ⟶ X.left := MarkedSSet.sharpMapEquiv S A X.left (𝟙 S)
  let cyl : S ⊗ Δ[1] ⟶ S :=
    (MarkedSSet.sharpMapEquiv (S ⊗ Δ[1]) A X.left).symm
      (lift
        (fst (MarkedSSet.sharp.obj (S ⊗ Δ[1])) A ≫ MarkedSSet.sharp.map (snd S Δ[1]))
        (lift (fst (MarkedSSet.sharp.obj (S ⊗ Δ[1])) A ≫ MarkedSSet.sharp.map (fst S Δ[1]))
          (snd (MarkedSSet.sharp.obj (S ⊗ Δ[1])) A) ≫ ev) ≫ H_sharp)
  have hcyl_end (u : S ⟶ S ⊗ Δ[1]) (δ : (Δ[0] : SSet.{v}) ⟶ Δ[1])
      (hu₁ : u ≫ fst S Δ[1] = 𝟙 S) (hu₂ : u ≫ snd S Δ[1] = SSet.stdSimplex.isTerminalObj₀.from S ≫ δ)
      (φ : X ⟶ X)
      (hδ : δ ≫ k₁ = MarkedSSet.flatMapOverVertexEquiv X X φ) :
      u ≫ cyl = MarkedSSet.sharpMapPostcomp A φ.left := by
    apply (MarkedSSet.sharpMapEquiv S A X.left).injective
    rw [← Category.id_comp (MarkedSSet.sharpMapPostcomp A φ.left),
      MarkedSSet.sharpMapEquiv_comp_postcomp]
    have hcomp : MarkedSSet.sharpMapEquiv S A X.left (u ≫ cyl) =
        (MarkedSSet.sharp.map u ▷ A) ≫ MarkedSSet.sharpMapEquiv (S ⊗ Δ[1]) A X.left cyl :=
      MarkedSSet.sharpMapEquiv_precomp A X.left u cyl
    rw [hcomp]
    dsimp only [cyl]
    rw [Equiv.apply_symm_apply]
    apply MarkedSSet.hom_ext
    have hH_end : (δ ▷ X.left.obj) ≫ H_sharp.hom = snd (Δ[0] : SSet.{v}) X.left.obj ≫ φ.left.hom := by
      rw [hH_hom]
      have hf := MarkedSSet.flatMapOverEquiv_comp_parameter X X δ k₁
      rw [hδ, MarkedSSet.flatMapOverEquiv_vertex] at hf
      exact (congrArg MarkedSSet.Hom.hom hf).symm
    let evh : S ⊗ A.obj ⟶ X.left.obj := ev.hom
    let Hh : Δ[1] ⊗ X.left.obj ⟶ X.left.obj := H_sharp.hom
    have hH_end' : (δ ▷ X.left.obj) ≫ Hh = snd (Δ[0] : SSet.{v}) X.left.obj ≫ φ.left.hom :=
      hH_end
    change ((u ▷ A.obj) ≫
      lift (fst (S ⊗ Δ[1]) A.obj ≫ snd S Δ[1])
        (lift (fst (S ⊗ Δ[1]) A.obj ≫ fst S Δ[1]) (snd (S ⊗ Δ[1]) A.obj) ≫ evh)) ≫ Hh =
      evh ≫ φ.left.hom
    have h1 : (u ▷ A.obj) ≫ lift (fst (S ⊗ Δ[1]) A.obj ≫ fst S Δ[1]) (snd (S ⊗ Δ[1]) A.obj) =
        𝟙 (S ⊗ A.obj) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [hu₁]
      · simp
    have hL : (u ▷ A.obj) ≫
        lift (fst (S ⊗ Δ[1]) A.obj ≫ snd S Δ[1])
          (lift (fst (S ⊗ Δ[1]) A.obj ≫ fst S Δ[1]) (snd (S ⊗ Δ[1]) A.obj) ≫ evh) =
        lift (SSet.stdSimplex.isTerminalObj₀.from (S ⊗ A.obj)) evh ≫ (δ ▷ X.left.obj) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, whiskerRight_fst, whiskerRight_fst_assoc, hu₂]
        simp only [← Category.assoc]
        exact congrArg (· ≫ δ) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      · rw [Category.assoc, lift_snd, ← Category.assoc, h1, Category.id_comp, Category.assoc,
          whiskerRight_snd, lift_snd]
    rw [hL, Category.assoc, hH_end', lift_snd_assoc]
  refine ⟨simplicialHomotopyOfCylinder cyl ?_ ?_⟩
  · exact hcyl_end SSet.ι₀ (stdSimplex.δ (1 : Fin 2)) (by simp [SSet.ι₀])
      (by simp [SSet.ι₀, SSet.const]; rfl) g (by
        dsimp only [k₁, e]
        rw [← Category.assoc, coherentIso.hom.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, h₀])
  · exact (hcyl_end SSet.ι₁ (stdSimplex.δ (0 : Fin 2)) (by simp [SSet.ι₁])
      (by simp [SSet.ι₁, SSet.const]; rfl) (𝟙 X) (by
        dsimp only [k₁, e]
        rw [← Category.assoc, coherentIso.hom.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
          h₁])).trans (MarkedSSet.sharpMapPostcomp_id A X.left)

/-- Postcomposition with a Cartesian equivalence between fibrant marked simplicial sets over a
point (necessarily naturally marked quasicategories) induces a simplicial homotopy equivalence
on `Map♯(A, -)` for every marked simplicial set `A`. -/
theorem hasSimplicialHomotopyInverse_sharpMapPostcomp_of_isCartesianEquivalence
    (A : MarkedSSet.{v}) {C D : SSet.{v}}
    (hp : IsCartesianFibration (SSet.stdSimplex.isTerminalObj₀.from C))
    (hq : IsCartesianFibration (SSet.stdSimplex.isTerminalObj₀.from D))
    (f : MarkedSSetOver.mk (MarkedSSet.natural _ hp) (SSet.stdSimplex.isTerminalObj₀.from C) ⟶
      MarkedSSetOver.mk (MarkedSSet.natural _ hq) (SSet.stdSimplex.isTerminalObj₀.from D))
    (hf : MarkedSSet.IsCartesianEquivalence f) :
    HasSimplicialHomotopyInverse (MarkedSSet.sharpMapPostcomp A f.left) := by
  obtain ⟨r, hL, hR⟩ := (MarkedSSet.isCartesianEquivalence_iff_exists_strongInverse hp hq f).1 hf
  refine ⟨MarkedSSet.sharpMapPostcomp A r.left, ?_, ?_⟩
  · rw [← MarkedSSet.sharpMapPostcomp_comp]
    exact sharpMapPostcomp_homotopy_of_stronglyHomotopic A
      (MarkedSSet.rlp_markedAnodyne_naturalHom hp) (f ≫ r) hL
  · rw [← MarkedSSet.sharpMapPostcomp_comp]
    exact sharpMapPostcomp_homotopy_of_stronglyHomotopic A
      (MarkedSSet.rlp_markedAnodyne_naturalHom hq) (r ≫ f) hR

end

end HigherToposTheory

module

public import HigherToposTheory.Chapter4.FiniteDominationCancellation
public import HigherToposTheory.Chapter4.FiniteFreeDiskReplacement
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Tactic.Abel

/-!
# Splitting homotopy idempotents of bounded finite projective complexes

The algebraic input to
[HTT Example 4.4.5.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=321)
(April 2017, printed p. 303): over an arbitrary ring `R`, let `D` be a chain complex of finite
projective `R`-modules supported in `[l, M]`, `e : D ⟶ D` a chain map and `h : e ≫ e ≃ e` a
chain homotopy. Then `e` splits up to homotopy through a chain complex `P` of finite projective
modules supported in `[l, M + 1]`: there are chain maps `r : D ⟶ P`, `i : P ⟶ D` with
`r ≫ i ≃ e` and `i ≫ r ≃ 𝟙 P` (`finiteSplitOfHomotopyIdempotent`). The strict idempotent,
split differentials, a finite model of the image and finiteness of kernels are not assumed.
If every finite projective module is stably free, the splitting can be taken through a
bounded complex of finite free modules (`exists_finiteFreeSplit_of_homotopyIdempotent`).

## The telescope (Part A)

For a cochain complex `D` in a preadditive category with countable coproducts and binary
biproducts, let `B = ∐ₙ D` with inclusions `jₙ`, let `S jₙ = e jₙ₊₁` and `F = 1 - S`. The mapping
cone `T` of `F` receives `p = inr F`. With `β jₙ = e` and the homotopies `e - e² ≃ 0` assembled
into `F ≫ β ≃ 0`, the cone gives `i : T ⟶ D` with `inr ≫ i = β`; `r = j₀ ≫ p` satisfies
`r ≫ i = e` on the nose (`telescope_r_i`). In the homotopy category `F` has a left inverse
(`leftInverse`), so the cone triangle shows that `p` is an epimorphism, and `i ≫ r = 𝟙` follows
from `p ≫ i ≫ r = p`, checked on each summand (`telescope_i_r`). This avoids homology of the
coproduct and K-projectivity.

## Finite domination (Part B)

The telescope `T` is bounded and termwise projective, but its terms are infinitely generated.
It is homotopy dominated by `D`, so the degree cancellation of
`HigherToposTheory.FiniteDominationCancellation` replaces it by a bounded complex of finite
projective modules.

Following the sketch on
[Hub #4096](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4096)
(the telescope receiver and its homotopy-category argument), with corrections made during
elaboration. Chain complexes are converted to cochain complexes by negating degrees.

## Scope

This module proves the chain-level splitting statement only. The simplicial enrichment of
chain complexes, the comparison with idempotents in the coherent nerve and the remaining
clauses of HTT Example 4.4.5.1 are separate.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HigherToposTheory.HomotopyIdempotentTelescope

noncomputable section

universe u v w

/-! ### Negating degrees -/

section Reindex

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- A chain complex as a cochain complex, `n ↦ X_{-n}`. -/
@[simps]
def chainToCochain (X : ChainComplex A ℤ) : CochainComplex A ℤ where
  X n := X.X (-n)
  d i j := X.d (-i) (-j)
  shape i j h := X.shape _ _ (by simp at h ⊢; omega)
  d_comp_d' _ _ _ _ _ := X.d_comp_d _ _ _

/-- A cochain complex as a chain complex, `n ↦ Y^{-n}`. -/
@[simps]
def cochainToChain (Y : CochainComplex A ℤ) : ChainComplex A ℤ where
  X n := Y.X (-n)
  d i j := Y.d (-i) (-j)
  shape i j h := Y.shape _ _ (by simp at h ⊢; omega)
  d_comp_d' _ _ _ _ _ := Y.d_comp_d _ _ _

/-- Negating degrees of a chain map. -/
@[simps]
def chainToCochainMap {X Y : ChainComplex A ℤ} (f : X ⟶ Y) :
    chainToCochain X ⟶ chainToCochain Y where
  f n := f.f (-n)
  comm' i j _ := f.comm (-i) (-j)

/-- Negating degrees of a cochain map. -/
@[simps]
def cochainToChainMap {X Y : CochainComplex A ℤ} (f : X ⟶ Y) :
    cochainToChain X ⟶ cochainToChain Y where
  f n := f.f (-n)
  comm' i j _ := f.comm (-i) (-j)

theorem chainToCochainMap_comp {X Y Z : ChainComplex A ℤ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    chainToCochainMap (f ≫ g) = chainToCochainMap f ≫ chainToCochainMap g := by
  ext; rfl

theorem cochainToChainMap_comp {X Y Z : CochainComplex A ℤ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    cochainToChainMap (f ≫ g) = cochainToChainMap f ≫ cochainToChainMap g := by
  ext; rfl

theorem cochainToChainMap_id (X : CochainComplex A ℤ) :
    cochainToChainMap (𝟙 X) = 𝟙 (cochainToChain X) := by
  ext; rfl

/-- Negating degrees of a chain homotopy. -/
def chainToCochainHomotopy {X Y : ChainComplex A ℤ} {f g : X ⟶ Y} (H : Homotopy f g) :
    Homotopy (chainToCochainMap f) (chainToCochainMap g) where
  hom i j := H.hom (-i) (-j)
  zero i j h := H.zero _ _ (by simp at h ⊢; omega)
  comm i := by
    have hc := H.comm (-i)
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel (-i) (-(i + 1)) by
        simp only [ComplexShape.down_Rel]; omega),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (-(i - 1)) (-i) by
        simp only [ComplexShape.down_Rel]; omega)] at hc
    let k : ∀ i j, (chainToCochain X).X i ⟶ (chainToCochain Y).X j := fun i j => H.hom (-i) (-j)
    rw [dNext_eq k (show (ComplexShape.up ℤ).Rel i (i + 1) by simp),
      prevD_eq k (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)]
    exact hc

/-- Negating degrees of a cochain homotopy. -/
def cochainToChainHomotopy {X Y : CochainComplex A ℤ} {f g : X ⟶ Y} (H : Homotopy f g) :
    Homotopy (cochainToChainMap f) (cochainToChainMap g) where
  hom i j := H.hom (-i) (-j)
  zero i j h := H.zero _ _ (by simp at h ⊢; omega)
  comm i := by
    have hc := H.comm (-i)
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (-i) (-(i - 1)) by
        simp only [ComplexShape.up_Rel]; omega),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (-(i + 1)) (-i) by
        simp only [ComplexShape.up_Rel]; omega)] at hc
    let k : ∀ i j, (cochainToChain X).X i ⟶ (cochainToChain Y).X j := fun i j => H.hom (-i) (-j)
    rw [dNext_eq k (show (ComplexShape.down ℤ).Rel i (i - 1) by simp),
      prevD_eq k (show (ComplexShape.down ℤ).Rel (i + 1) i by simp)]
    exact hc

theorem XIsoOfEq_hom_naturality {X Y : ChainComplex A ℤ} (f : X ⟶ Y) {m n : ℤ} (h : m = n) :
    (X.XIsoOfEq h).hom ≫ f.f n = f.f m ≫ (Y.XIsoOfEq h).hom := by
  subst h; simp

/-- Negating degrees twice is isomorphic to the identity. -/
def negNegIso (X : ChainComplex A ℤ) : cochainToChain (chainToCochain X) ≅ X :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (X.XIsoOfEq (neg_neg n) : (cochainToChain (chainToCochain X)).X n ≅ X.X n)) (by
      intro i j _
      exact (XIsoOfEq_hom_comp_d X (neg_neg i) j).trans
        (d_comp_XIsoOfEq_hom X (neg_neg j) (-(-i))).symm)

theorem negNegIso_naturality {X Y : ChainComplex A ℤ} (f : X ⟶ Y) :
    (negNegIso X).inv ≫ cochainToChainMap (chainToCochainMap f) ≫ (negNegIso Y).hom = f := by
  rw [Iso.inv_comp_eq]
  ext n
  exact (XIsoOfEq_hom_naturality f (neg_neg n)).symm

end Reindex

/-! ### The telescope of a homotopy idempotent -/

section Telescope

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasCoproductsOfShape ℕ A]

/-- The countable direct sum `B = ∐ₙ D`. -/
abbrev B (D : CochainComplex A ℤ) : CochainComplex A ℤ := ∐ (fun _ : ℕ => D)

/-- The inclusion of the `n`-th summand. -/
abbrev j (D : CochainComplex A ℤ) (n : ℕ) : D ⟶ B D := Sigma.ι (fun _ : ℕ => D) n

/-- In each degree, `B` is the coproduct of the terms of `D`. -/
def evCofan (D : CochainComplex A ℤ) (p : ℤ) :
    IsColimit (Cofan.mk ((B D).X p) (fun n => (j D n).f p)) :=
  isColimitOfHasCoproductOfPreservesColimit (HomologicalComplex.eval A (ComplexShape.up ℤ) p)
    (fun _ : ℕ => D)

theorem j_desc (D : CochainComplex A ℤ) (p : ℤ) {Y : A} (k : ℕ → (D.X p ⟶ Y)) (n : ℕ) :
    (j D n).f p ≫ Cofan.IsColimit.desc (evCofan D p) k = k n :=
  Cofan.IsColimit.fac (evCofan D p) k n

/-- Homotopies on all summands of `B` assemble to a homotopy on `B`. -/
def assembleHomotopy (D : CochainComplex A ℤ) {Y : CochainComplex A ℤ}
    {a b : B D ⟶ Y} (k : ∀ n, Homotopy (j D n ≫ a) (j D n ≫ b)) : Homotopy a b where
  hom p q := Cofan.IsColimit.desc (evCofan D p) (fun n => (k n).hom p q)
  zero p q hpq := by
    apply Cofan.IsColimit.hom_ext (evCofan D p)
    intro n
    simp only [cofan_mk_inj, comp_zero]
    rw [j_desc]
    exact (k n).zero p q hpq
  comm p := by
    apply Cofan.IsColimit.hom_ext (evCofan D p)
    intro n
    have h₁ : (ComplexShape.up ℤ).Rel p (p + 1) := by simp
    have h₂ : (ComplexShape.up ℤ).Rel (p - 1) p := by simp
    have hn := (k n).comm p
    rw [dNext_eq _ h₁, prevD_eq _ h₂] at hn
    rw [dNext_eq _ h₁, prevD_eq _ h₂]
    simp only [cofan_mk_inj, Preadditive.comp_add]
    rw [Hom.comm_assoc, j_desc, ← Category.assoc ((j D n).f p), j_desc]
    simpa only [comp_f] using hn

/-- The quotient functor to the homotopy category. -/
abbrev Q : CochainComplex A ℤ ⥤ HomotopyCategory A (ComplexShape.up ℤ) :=
  HomotopyCategory.quotient A (ComplexShape.up ℤ)

/-- The inclusions of the summands of `B` are jointly epimorphic in the homotopy category. -/
theorem jointly_epi (D : CochainComplex A ℤ) {Y : CochainComplex A ℤ} {a b : B D ⟶ Y}
    (h : ∀ n, Q.map (j D n ≫ a) = Q.map (j D n ≫ b)) : Q.map a = Q.map b :=
  HomotopyCategory.eq_of_homotopy _ _
    (assembleHomotopy D (fun n => HomotopyCategory.homotopyOfEq _ _ (h n)))

variable {D : CochainComplex A ℤ} (e : D ⟶ D)

/-- The shift `S jₙ = e jₙ₊₁`. -/
def shift : B D ⟶ B D := Sigma.desc (fun n => e ≫ j D (n + 1))

/-- The telescope difference `F = 1 - S`. -/
def F : B D ⟶ B D := 𝟙 _ - shift e

/-- The map `β jₙ = e`. -/
def beta : B D ⟶ D := Sigma.desc (fun _ : ℕ => e)

/-- `L jₙ = (1 - e) jₙ - ∑_{k < n} e jₖ`, a left inverse of `F` up to homotopy. -/
def leftInverse : B D ⟶ B D :=
  Sigma.desc (fun n => (𝟙 D - e) ≫ j D n - ∑ k ∈ Finset.range n, e ≫ j D k)

theorem j_F (n : ℕ) : j D n ≫ F e = j D n - e ≫ j D (n + 1) := by
  simp [F, shift, Preadditive.comp_sub]

theorem j_beta (n : ℕ) : j D n ≫ beta e = e := by
  simp [beta]

theorem j_leftInverse (n : ℕ) :
    j D n ≫ leftInverse e = (𝟙 D - e) ≫ j D n - ∑ k ∈ Finset.range n, e ≫ j D k := by
  simp [leftInverse]

variable [HasBinaryBiproducts A] {e}

omit [HasBinaryBiproducts A] in
/-- In the homotopy category, `L` is a left inverse of `F`. -/
theorem F_leftInverse (h : Homotopy (e ≫ e) e) :
    Q.map (F e) ≫ Q.map (leftInverse e) = 𝟙 _ := by
  have he : Q.map e ≫ Q.map e = Q.map e := by
    rw [← Q.map_comp]; exact HomotopyCategory.eq_of_homotopy _ _ h
  rw [← Q.map_comp, ← Q.map_id]
  apply jointly_epi
  intro n
  rw [← Category.assoc, j_F, Preadditive.sub_comp, Category.assoc, j_leftInverse,
    j_leftInverse, Category.comp_id]
  simp only [Finset.sum_range_succ, Functor.map_sub, Functor.map_add, Functor.map_comp,
    Functor.map_sum, Preadditive.comp_sub, Preadditive.sub_comp,
    Preadditive.comp_add, Preadditive.comp_sum, Category.id_comp, ← Category.assoc, he]
  abel

/-- The supplied homotopies `e - e² ≃ 0`, assembled into `F ≫ β ≃ 0`. -/
def betaHomotopy (h : Homotopy (e ≫ e) e) : Homotopy (F e ≫ beta e) 0 :=
  assembleHomotopy D (fun n =>
    (Homotopy.ofEq (by rw [← Category.assoc, j_F, Preadditive.sub_comp, Category.assoc,
      j_beta, j_beta])).trans
      ((Homotopy.equivSubZero h.symm).trans (Homotopy.ofEq (comp_zero).symm)))

/-- The telescope: the mapping cone of `F`. -/
abbrev telescope (_ : Homotopy (e ≫ e) e) : CochainComplex A ℤ := CochainComplex.mappingCone (F e)

/-- The map `i : T ⟶ D` with `inr ≫ i = β`. -/
def telescopeInclusion (h : Homotopy (e ≫ e) e) : telescope h ⟶ D :=
  CochainComplex.mappingCone.desc (F e) (CochainComplex.HomComplex.Cochain.ofHomotopy
    (betaHomotopy h)) (beta e) (by simp)

/-- The map `r = j₀ ≫ inr : D ⟶ T`. -/
def telescopeRetraction (h : Homotopy (e ≫ e) e) : D ⟶ telescope h :=
  j D 0 ≫ CochainComplex.mappingCone.inr (F e)

/-- The composite `D ⟶ T ⟶ D` is the original `e`, on the nose. -/
theorem telescope_r_i (h : Homotopy (e ≫ e) e) :
    telescopeRetraction h ≫ telescopeInclusion h = e := by
  simp [telescopeRetraction, telescopeInclusion, j_beta]

variable [HasZeroObject A]

/-- The composite `T ⟶ D ⟶ T` is the identity in the homotopy category. -/
theorem telescope_i_r (h : Homotopy (e ≫ e) e) :
    Q.map (telescopeInclusion h ≫ telescopeRetraction h) = 𝟙 _ := by
  have he : Q.map e ≫ Q.map e = Q.map e := by
    rw [← Q.map_comp]; exact HomotopyCategory.eq_of_homotopy _ _ h
  let p := CochainComplex.mappingCone.inr (F e)
  have hT := HomotopyCategory.mappingCone_triangleh_distinguished (F e)
  have : Mono (Q.map (F e)) := by
    have : IsSplitMono (Q.map (F e)) := IsSplitMono.mk' ⟨_, F_leftInverse h⟩
    infer_instance
  have : Epi (Q.map p) :=
    Pretriangulated.Triangle.epi₂ _ hT
      (Pretriangulated.Triangle.mor₃_eq_zero_of_mono₁ _ hT (by exact this))
  have hFp : Q.map (F e) ≫ Q.map p = 0 :=
    Pretriangulated.comp_distTriang_mor_zero₁₂ _ hT
  -- `aₙ = jₙ ≫ p` in the homotopy category.
  have hstep (n : ℕ) : Q.map (j D n ≫ p) = Q.map e ≫ Q.map (j D (n + 1) ≫ p) := by
    have hjF : Q.map (j D n) ≫ Q.map (F e) = Q.map (j D n) - Q.map e ≫ Q.map (j D (n + 1)) := by
      rw [← Q.map_comp, j_F, Q.map_sub, Q.map_comp]
    have h0 : (Q.map (j D n) - Q.map e ≫ Q.map (j D (n + 1))) ≫ Q.map p = 0 := by
      rw [← hjF, Category.assoc, hFp, comp_zero]
    rw [Preadditive.sub_comp, sub_eq_zero, Category.assoc] at h0
    rw [Q.map_comp, Q.map_comp, h0]
  have hfix (n : ℕ) : Q.map e ≫ Q.map (j D n ≫ p) = Q.map (j D n ≫ p) := by
    rw [hstep n, ← Category.assoc, he]
  have hconst (n : ℕ) : Q.map (j D n ≫ p) = Q.map (j D 0 ≫ p) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← ih, hstep n, hfix]
  rw [← cancel_epi (Q.map p), Category.comp_id, ← Q.map_comp]
  apply jointly_epi
  intro n
  have hn : j D n ≫ p ≫ telescopeInclusion h ≫ telescopeRetraction h = e ≫ j D 0 ≫ p := by
    simp only [telescopeInclusion, telescopeRetraction, p,
      CochainComplex.mappingCone.inr_desc_assoc]
    rw [← Category.assoc, j_beta]
  rw [hn, Q.map_comp, hfix, hconst n]

/-- The actual homotopy `i ≫ r ≃ 𝟙`. -/
def telescopeHomotopy (h : Homotopy (e ≫ e) e) :
    Homotopy (telescopeInclusion h ≫ telescopeRetraction h) (𝟙 _) :=
  HomotopyCategory.homotopyOfEq _ _ (by rw [telescope_i_r, Q.map_id])

end Telescope

/-! ### Terms of the telescope of modules -/

section ModuleTerms

variable {R : Type u} [Ring R]

theorem projective_coproduct {ι : Type} (Z : ι → ModuleCat.{v} R)
    [∀ i, Module.Projective R (Z i)] : Module.Projective R (∐ Z : ModuleCat.{v} R) := by
  classical
  exact FiniteDominationCancellation.projective_of_iso (ModuleCat.coprodIsoDirectSum Z).symm

theorem isZero_coproduct {ι : Type} (Z : ι → ModuleCat.{v} R) (h : ∀ i, IsZero (Z i)) :
    IsZero (∐ Z : ModuleCat.{v} R) := by
  rw [IsZero.iff_id_eq_zero]
  apply Sigma.hom_ext
  intro i
  exact (h i).eq_of_src _ _

variable {D : CochainComplex (ModuleCat.{v} R) ℤ}

/-- The terms of `B` are coproducts of the terms of `D`. -/
def bXIso (D : CochainComplex (ModuleCat.{v} R) ℤ) (p : ℤ) :
    (B D).X p ≅ ∐ (fun _ : ℕ => D.X p) :=
  PreservesCoproduct.iso (HomologicalComplex.eval _ (ComplexShape.up ℤ) p) (fun _ : ℕ => D)

theorem projective_B (hD : ∀ p, Module.Projective R (D.X p)) (p : ℤ) :
    Module.Projective R ((B D).X p) := by
  have := hD p
  have := projective_coproduct (fun _ : ℕ => D.X p)
  exact FiniteDominationCancellation.projective_of_iso (bXIso D p).symm

theorem isZero_B {p : ℤ} (hD : IsZero (D.X p)) : IsZero ((B D).X p) :=
  (isZero_coproduct _ (fun _ => hD)).of_iso (bXIso D p)

variable {e : D ⟶ D}

theorem projective_telescope (h : Homotopy (e ≫ e) e) (hD : ∀ p, Module.Projective R (D.X p))
    (p : ℤ) : Module.Projective R ((telescope h).X p) := by
  have := projective_B hD (p + 1)
  have := projective_B hD p
  have := FiniteDominationCancellation.projective_biprod ((B D).X (p + 1)) ((B D).X p)
  exact FiniteDominationCancellation.projective_of_iso
    (homotopyCofiber.XIsoBiprod (F e) p (p + 1) rfl).symm

theorem isZero_telescope (h : Homotopy (e ≫ e) e) {p : ℤ} (h₁ : IsZero (D.X (p + 1)))
    (h₂ : IsZero (D.X p)) : IsZero ((telescope h).X p) :=
  (CochainComplex.mappingCone.isZero_X_iff (F e) p).2 ⟨isZero_B h₁, isZero_B h₂⟩

end ModuleTerms

/-! ### The splitting theorem -/

section Main

open FiniteDominationCancellation

variable {R : Type u} [Ring R]

/-- **Splitting homotopy idempotents.** Let `D` be a chain complex of finite projective modules
over an arbitrary ring, supported in `[l, M]`, and let `e : D ⟶ D` be a chain map with a chain
homotopy `e ≫ e ≃ e`. Then `e` splits up to homotopy through a chain complex of finite
projective modules supported in `[l, M + 1]`: `r ≫ i ≃ e` and `i ≫ r ≃ 𝟙`. -/
def finiteSplitOfHomotopyIdempotent {D : ChainComplex (ModuleCat.{v} R) ℤ} {l M : ℤ}
    (hlM : l ≤ M) (hSupport : Supported D l M)
    (hDFinite : ∀ j, Module.Finite R (D.X j))
    (hDProjective : ∀ j, Module.Projective R (D.X j))
    (e : D ⟶ D) (h : Homotopy (e ≫ e) e) : FiniteIdempotentSplit e l (M + 1) :=
  let h' : Homotopy (chainToCochainMap e ≫ chainToCochainMap e) (chainToCochainMap e) :=
    (Homotopy.ofEq (chainToCochainMap_comp e e).symm).trans (chainToCochainHomotopy h)
  let T := cochainToChain (telescope h')
  let r : D ⟶ T := (negNegIso D).inv ≫ cochainToChainMap (telescopeRetraction h')
  let i : T ⟶ D := cochainToChainMap (telescopeInclusion h') ≫ (negNegIso D).hom
  have hri : r ≫ i = e := by
    simp only [r, i, Category.assoc]
    rw [← Category.assoc (cochainToChainMap _), ← cochainToChainMap_comp, telescope_r_i,
      negNegIso_naturality]
  let hir : Homotopy (i ≫ r) (𝟙 T) :=
    (Homotopy.ofEq (by
      simp only [r, i, Category.assoc, Iso.hom_inv_id_assoc]
      rw [← cochainToChainMap_comp])).trans
      ((cochainToChainHomotopy (telescopeHomotopy h')).trans
        (Homotopy.ofEq (cochainToChainMap_id _)))
  finiteSplitOfSplitting (by omega) e r i (Homotopy.ofEq hri) hir
    (fun n hn => isZero_telescope h' (hSupport _ (by omega)) (hSupport _ (by omega)))
    (fun n => projective_telescope h' (fun p => hDProjective (-p)) (-n))
    hDFinite hDProjective

/-- **Splitting through finite free complexes.** If every finite projective `R`-module is stably
free, a homotopy idempotent on a chain complex of finite projective modules supported in
`[l, M]` splits up to homotopy through a chain complex of finite free modules supported in
`[l - 1, M + 1]`. The finite free replacement is
`FreeDiskReplacement.exists_bounded_free_replacement` applied to the splitting of
`finiteSplitOfHomotopyIdempotent`. -/
theorem exists_finiteFreeSplit_of_homotopyIdempotent {R : Type u} [CommRing R]
    (hStablyFree : ∀ (N : ModuleCat.{u} R), Module.Finite R N → Module.Projective R N →
      Module.IsStablyFree R N)
    {D : ChainComplex (ModuleCat.{u} R) ℤ} {l M : ℤ}
    (hlM : l ≤ M) (hSupport : Supported D l M)
    (hDFinite : ∀ j, Module.Finite R (D.X j))
    (hDProjective : ∀ j, Module.Projective R (D.X j))
    (e : D ⟶ D) (h : Homotopy (e ≫ e) e) :
    ∃ (L : ChainComplex (ModuleCat.{u} R) ℤ) (r : D ⟶ L) (i : L ⟶ D),
      (∀ j, Module.Finite R (L.X j) ∧ Module.Free R (L.X j)) ∧
      (∀ j, j < l - 1 ∨ M + 1 < j → IsZero (L.X j)) ∧
      Nonempty (Homotopy (r ≫ i) e) ∧ Nonempty (Homotopy (i ≫ r) (𝟙 L)) := by
  let S := finiteSplitOfHomotopyIdempotent hlM hSupport hDFinite hDProjective e h
  have := S.termFinite
  have : ∀ j, Module.IsStablyFree R (S.obj.X j) :=
    fun j => hStablyFree _ (S.termFinite j) (S.termProjective j)
  obtain ⟨L, F, hL, hBdd, -⟩ := FreeDiskReplacement.exists_bounded_free_replacement S.obj l (M + 1)
    (fun j hj => ModuleCat.subsingleton_of_isZero (S.support j hj))
  refine ⟨L, S.retractMap ≫ F.hom, F.inv ≫ S.includeMap, hL,
    fun j hj => @ModuleCat.isZero_of_subsingleton _ _ _ (hBdd j hj), ⟨?_⟩, ⟨?_⟩⟩
  · have h' : Homotopy ((S.retractMap ≫ F.hom) ≫ (F.inv ≫ S.includeMap))
        (S.retractMap ≫ S.includeMap) := by
      simpa [Category.assoc] using (F.homotopyHomInvId.compLeft S.retractMap).compRight
        S.includeMap
    exact h'.trans S.originalHomotopy
  · have h' : Homotopy ((F.inv ≫ S.includeMap) ≫ (S.retractMap ≫ F.hom)) (F.inv ≫ F.hom) := by
      simpa [Category.assoc] using (S.splitHomotopy.compLeft F.inv).compRight F.hom
    exact h'.trans F.homotopyInvHomId

end Main

end

end HigherToposTheory.HomotopyIdempotentTelescope

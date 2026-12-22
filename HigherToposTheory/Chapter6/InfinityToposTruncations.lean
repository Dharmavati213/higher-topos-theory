module

public import HigherToposTheory.Chapter6.MoorePostnikovTruncation
public import HigherToposTheory.Chapter6.DiagonalConnectivity
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter7.InfinityToposConnectivity

import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.StrictKanPullbacks
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.DerivedQuillenAdjunctionUniverse
import HigherToposTheory.Chapter5.DiagramsIntoTruncated
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import HigherToposTheory.Chapter7.SpacesPointClasses
import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Chapter4.StrictKanPullbacks
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter6.LimitsInSlices
import all HigherToposTheory.Chapter6.SubterminalPresheaves

/-!
# Truncation edges in `spaces`, presheaf ∞-categories, and ∞-topoi

Using the functorial Moore–Postnikov truncation `moorePostnikovObj n` / `spacesTruncUnit n` from
`HigherToposTheory.Chapter6.MoorePostnikovTruncation`, we prove that every ∞-topos
`IsInfinityTopos.{u, u + 1} X` admits `m`-truncation morphisms with `(m + 1)`-connective units for
every `m : ℕ`.

## Main results

- `hasLiftingProperty_of_mono_of_hasDimensionLE`: a map with the right lifting property against
  `(∂Δ[k]).ι` for all `k ≤ m` has the right lifting property against every monomorphism whose target
  has dimension `≤ m`.
- `isNConnective_spacesEdge_of_forall_boundary_lift`: if a Kan fibration `p : X ⟶ Y` between Kan
  complexes has the right lifting property against `(∂Δ[k]).ι` for all `k ≤ m`, then `spacesEdge p`
  is `m`-connective in `spaces.{u}`.
- `isNConnective_spacesEdge_moorePostnikovProj`: `spacesEdge (moorePostnikovProj n K)` is
  `(n + 1)`-connective in `spaces.{u}`.
- `isNConnective_functorSpaces_of_forall`: finite connectivity in `Fun(K, spaces.{u})` is detected
  pointwise.
- `IsQuasicategoryLeftAdjoint.isNConnective_map`: left exact left adjoints preserve finite
  connectivity.
- `IsInfinityTopos.exists_truncation_edge`: for every `IsInfinityTopos.{u, u + 1} X`, `m : ℕ`, and
  `x : X _⦋0⦌`, there exists an `m`-truncated object `u` and an `(m + 1)`-connective morphism
  `η : Edge x u`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  HomotopicalAlgebra Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen CategoryTheory.Prod

universe u

namespace HigherToposTheory

open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsFinal
  exists_edge_of_homotopyCategory_hom
  isIso_toKanHomotopyCategory_map_iff_of_kan quasicategory_op
  simplicialJoin simplicialJoinBifunctor simplicialJoinInl simplicialJoinInr
  simplicialJoinInl_naturality simplicialJoinInr_naturality
  simplicialJoinUnderLeftAdjunction simplicialJoinStdIso simplicialJoinAssociator)

/-- A 5-element preorder `v0 ≤ v1 ≤ {vL, vR} ≤ vT` encoding the diagonal morphism
`X → pullback p p` as a morphism of cones in `KanCat`. -/
private inductive Diag5 : Type (u + 1) where
  | v0
  | v1
  | vL
  | vR
  | vT
  deriving DecidableEq

private def diag5Le (a b : Diag5.{u}) : Prop :=
  match a, b with
  | .v0, _ => True
  | .v1, .v0 => False
  | .v1, _ => True
  | .vL, .vL => True
  | .vL, .vT => True
  | .vL, _ => False
  | .vR, .vR => True
  | .vR, .vT => True
  | .vR, _ => False
  | .vT, .vT => True
  | .vT, _ => False

private instance : Preorder Diag5.{u} where
  le := diag5Le
  le_refl x := by cases x <;> trivial
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> simp_all [diag5Le]

noncomputable section

/-! ### Section 1: Lifting against monomorphisms of bounded dimension -/

section BoundedDimensionLifting

/-- Inductive lifting helper along a countable chain of maps with the left lifting property. -/
private def liftNatChainDim {F : ℕ ⥤ SSet.{u}} {X Y B : SSet.{u}} {p : X ⟶ Y}
    (incl : F ⟶ (Functor.const ℕ).obj B) (g : B ⟶ Y)
    (l0 : F.obj 0 ⟶ X) (hl0 : l0 ≫ p = incl.app 0 ≫ g)
    (hstep : ∀ n : ℕ, HasLiftingProperty (F.map (homOfLE (Nat.le_succ n))) p)
    (n : ℕ) : { l : F.obj n ⟶ X // l ≫ p = incl.app n ≫ g } :=
  match n with
  | 0 => ⟨l0, hl0⟩
  | n + 1 =>
    let prev := liftNatChainDim incl g l0 hl0 hstep n
    have hsq : CommSq prev.1 (F.map (homOfLE (Nat.le_succ n))) p (incl.app (n + 1) ≫ g) :=
      ⟨by
        rw [prev.2, ← Category.assoc]
        have hnat : F.map (homOfLE (Nat.le_succ n)) ≫ incl.app (n + 1) = incl.app n := by
          have h1 := incl.naturality (homOfLE (Nat.le_succ n))
          change F.map (homOfLE (Nat.le_succ n)) ≫ incl.app (n + 1) = incl.app n ≫ 𝟙 B at h1
          exact h1.trans (Category.comp_id _)
        rw [hnat]⟩
    let fill := ((hstep n).sq_hasLift hsq).exists_lift.some
    ⟨fill.l, fill.fac_right⟩

private theorem liftNatChainDim_succ {F : ℕ ⥤ SSet.{u}} {X Y B : SSet.{u}} {p : X ⟶ Y}
    (incl : F ⟶ (Functor.const ℕ).obj B) (g : B ⟶ Y)
    (l0 : F.obj 0 ⟶ X) (hl0 : l0 ≫ p = incl.app 0 ≫ g)
    (hstep : ∀ n : ℕ, HasLiftingProperty (F.map (homOfLE (Nat.le_succ n))) p) (n : ℕ) :
    F.map (homOfLE (Nat.le_succ n)) ≫ (liftNatChainDim incl g l0 hl0 hstep (n + 1)).1 =
      (liftNatChainDim incl g l0 hl0 hstep n).1 :=
  (((hstep n).sq_hasLift _).exists_lift.some).fac_left

private theorem liftNatChainDim_le {F : ℕ ⥤ SSet.{u}} {X Y B : SSet.{u}} {p : X ⟶ Y}
    (incl : F ⟶ (Functor.const ℕ).obj B) (g : B ⟶ Y)
    (l0 : F.obj 0 ⟶ X) (hl0 : l0 ≫ p = incl.app 0 ≫ g)
    (hstep : ∀ n : ℕ, HasLiftingProperty (F.map (homOfLE (Nat.le_succ n))) p)
    {a b : ℕ} (hab : a ≤ b) :
    F.map (homOfLE hab) ≫ (liftNatChainDim incl g l0 hl0 hstep b).1 =
      (liftNatChainDim incl g l0 hl0 hstep a).1 := by
  induction hab with
  | refl =>
    have h1 : homOfLE (le_refl a) = 𝟙 a := Subsingleton.elim _ _
    rw [h1, F.map_id, Category.id_comp]
  | @step k hle ih =>
    rw [← homOfLE_comp hle (Nat.le_succ k), F.map_comp, Category.assoc, liftNatChainDim_succ, ih]

/-- A map `p : X ⟶ Y` that has the right lifting property against `(∂Δ[k]).ι` for all `k ≤ m`
has the right lifting property against any monomorphism `i : A ⟶ B` whose target `B` has
dimension `≤ m`. -/
theorem hasLiftingProperty_of_mono_of_hasDimensionLE
    {X Y A B : SSet.{u}} (p : X ⟶ Y) (m : ℕ)
    (hp : ∀ k : ℕ, k ≤ m → HasLiftingProperty (boundary.{u} k).ι p)
    (i : A ⟶ B) [Mono i] [B.HasDimensionLE m] :
    HasLiftingProperty i p := by
  let R := SSet.relativeCellComplexOfMono i
  have hstep (n : ℕ) : HasLiftingProperty (R.F.map (homOfLE (Nat.le_succ n))) p := by
    have hpo := SSet.relativeCellComplexOfMono.isPushout i n
    have hl : HasLiftingProperty (SSet.relativeCellComplexOfMono.l i n) p := by
      refine ⟨fun {f g} sq ↦ ?_⟩
      by_cases hnm : n ≤ m
      · have hbn : HasLiftingProperty (boundary.{u} n).ι p := hp n hnm
        have hlift (c : SSet.relativeCellComplexOfMono.Cell i n) :
            CommSq.HasLift ⟨show (Sigma.ι (fun _ : SSet.relativeCellComplexOfMono.Cell i n ↦
                (boundary.{u} n : SSet.{u})) c ≫ f) ≫ p =
              (boundary n).ι ≫
                (Sigma.ι (fun _ : SSet.relativeCellComplexOfMono.Cell i n ↦
                  (Δ[n] : SSet.{u})) c ≫ g) by
              rw [Category.assoc, sq.w, ← Category.assoc]
              exact congrArg (· ≫ g) (Sigma.ι_map _ c) |>.trans (Category.assoc _ _ _)⟩ :=
          hbn.sq_hasLift _
        refine CommSq.HasLift.mk'
          ⟨Sigma.desc (fun c ↦ (hlift c).exists_lift.some.l), ?_, ?_⟩
        · apply Sigma.hom_ext; intro c
          change Sigma.ι _ c ≫ Limits.Sigma.map _ ≫ _ = _
          rw [Sigma.ι_map_assoc, Sigma.ι_comp_desc]
          exact (hlift c).exists_lift.some.fac_left
        · apply Sigma.hom_ext; intro c
          rw [Sigma.ι_comp_desc_assoc]
          exact (hlift c).exists_lift.some.fac_right
      · have hEmpty : IsEmpty (SSet.relativeCellComplexOfMono.Cell i n) :=
          ⟨fun c ↦ absurd (B.dim_le_of_nonDegenerate ⟨c.simplex, c.nonDegenerate⟩ m) hnm⟩
        have hInit : IsInitial (∐ fun _ : SSet.relativeCellComplexOfMono.Cell i n ↦
            (Δ[n] : SSet.{u})) :=
          IsInitial.ofUniqueHom (fun Z ↦ Sigma.desc fun c ↦ hEmpty.elim c)
            (fun Z k ↦ Sigma.hom_ext _ _ fun c ↦ hEmpty.elim c)
        refine CommSq.HasLift.mk' ⟨hInit.to X, ?_, hInit.hom_ext _ _⟩
        apply Sigma.hom_ext; intro c; exact hEmpty.elim c
    change HasLiftingProperty (SSet.relativeCellComplexOfMono.r i n) p
    refine ⟨fun {f g} sq ↦ ?_⟩
    have hsq1 : CommSq (SSet.relativeCellComplexOfMono.t i n ≫ f)
        (SSet.relativeCellComplexOfMono.l i n) p
        (SSet.relativeCellComplexOfMono.b i n ≫ g) :=
      ⟨by rw [Category.assoc, sq.w, ← Category.assoc, hpo.w, Category.assoc]⟩
    obtain ⟨fill⟩ := (hl.sq_hasLift hsq1).exists_lift
    let L := hpo.desc f fill.l fill.fac_left.symm
    refine CommSq.HasLift.mk' ⟨L, hpo.inl_desc _ _ _, hpo.hom_ext ?_ ?_⟩
    · rw [← Category.assoc, hpo.inl_desc, sq.w]
    · rw [← Category.assoc, hpo.inr_desc, fill.fac_right]
  refine ⟨fun {f g} sq ↦ ?_⟩
  let e0 : A ≅ R.F.obj 0 := R.isoBot.symm
  have he0 : e0.hom ≫ R.incl.app 0 = i := R.fac
  have hl0 : (e0.inv ≫ f) ≫ p = R.incl.app 0 ≫ g := by
    rw [Category.assoc, sq.w]
    have h1 : e0.inv ≫ i = R.incl.app 0 := (Iso.inv_comp_eq e0).2 he0.symm
    rw [← Category.assoc, h1]
  let cX : Cocone R.F :=
    { pt := X
      ι :=
        { app := fun n ↦ (liftNatChainDim R.incl g (e0.inv ≫ f) hl0 hstep n).1
          naturality := fun a b h ↦ by
            change R.F.map h ≫ (liftNatChainDim R.incl g (e0.inv ≫ f) hl0 hstep b).1 =
              (liftNatChainDim R.incl g (e0.inv ≫ f) hl0 hstep a).1 ≫ 𝟙 X
            rw [Category.comp_id]
            exact liftNatChainDim_le R.incl g (e0.inv ≫ f) hl0 hstep (leOfHom h) } }
  let L : B ⟶ X := R.isColimit.desc cX
  refine CommSq.HasLift.mk' ⟨L, ?_, ?_⟩
  · rw [← he0, Category.assoc, R.isColimit.fac cX 0]
    change e0.hom ≫ e0.inv ≫ f = f
    rw [Iso.hom_inv_id_assoc]
  · refine R.isColimit.hom_ext fun n ↦ ?_
    rw [R.isColimit.fac_assoc cX n]
    exact (liftNatChainDim R.incl g (e0.inv ≫ f) hl0 hstep n).2

end BoundedDimensionLifting

/-! ### Section 2: Relative path space and inductive connectivity in `spaces` -/

section SpacesConnectivity

/-- Endpoint evaluation `(ihom Δ[1]).obj Z ⟶ Z` at `j : Fin 2`. -/
private def pathEvAt (j : Fin 2) (Z : SSet.{u}) : (ihom (Δ[1] : SSet.{u})).obj Z ⟶ Z :=
  lift (SSet.const (stdSimplex.obj₀Equiv.{u}.symm j)) (𝟙 _) ≫ (ihom.ev (Δ[1] : SSet.{u})).app Z

private theorem pathEvAt_naturality (j : Fin 2) {X Y : SSet.{u}} (p : X ⟶ Y) :
    (ihom (Δ[1] : SSet.{u})).map p ≫ pathEvAt j Y = pathEvAt j X ≫ p := by
  dsimp only [pathEvAt]
  rw [← Category.assoc]
  have h1 : (ihom (Δ[1] : SSet.{u})).map p ≫
      lift (SSet.const (stdSimplex.obj₀Equiv.{u}.symm j)) (𝟙 _) =
      lift (SSet.const (stdSimplex.obj₀Equiv.{u}.symm j)) (𝟙 _) ≫
        ((Δ[1] : SSet.{u}) ◁ (ihom (Δ[1] : SSet.{u})).map p) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.comp_const]
    · simp
  rw [h1, Category.assoc]
  have h2 : ((Δ[1] : SSet.{u}) ◁ (ihom (Δ[1] : SSet.{u})).map p) ≫
      (ihom.ev (Δ[1] : SSet.{u})).app Y = (ihom.ev (Δ[1] : SSet.{u})).app X ≫ p := by
    rw [← uncurry_eq, ← Category.id_comp ((ihom (Δ[1] : SSet.{u})).map p), uncurry_natural_right,
      uncurry_id_eq_ev]
  rw [h2, Category.assoc]

private theorem curry_snd_pathEvAt (j : Fin 2) (Z : SSet.{u}) :
    curry (snd (Δ[1] : SSet.{u}) Z) ≫ pathEvAt j Z = 𝟙 Z := by
  dsimp only [pathEvAt]
  rw [← Category.assoc]
  have h1 : curry (snd (Δ[1] : SSet.{u}) Z) ≫
      lift (SSet.const (stdSimplex.obj₀Equiv.{u}.symm j)) (𝟙 _) =
      lift (SSet.const (stdSimplex.obj₀Equiv.{u}.symm j)) (𝟙 Z) ≫
        ((Δ[1] : SSet.{u}) ◁ curry (snd (Δ[1] : SSet.{u}) Z)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.comp_const]
    · simp
  rw [h1, Category.assoc, ← uncurry_eq, uncurry_curry]
  exact lift_snd _ _

private theorem comp_pathEvAt_eq_uncurry {A Z : SSet.{u}} (f : A ⟶ (ihom (Δ[1] : SSet.{u})).obj Z)
    (j : Fin 2) :
    f ≫ pathEvAt j Z =
      lift (SSet.const (stdSimplex.obj₀Equiv.{u}.symm j)) (𝟙 A) ≫ uncurry f := by
  dsimp only [pathEvAt]
  rw [uncurry_eq, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ (ihom.ev (Δ[1] : SSet.{u})).app Z)
    (CartesianMonoidalCategory.hom_ext _ _ (by simp [SSet.comp_const]) (by simp))

/-- The relative path space `P_Y X` of paths in `X` lying over constant paths in `Y`. -/
private abbrev relativePathSpace {X Y : SSet.{u}} (p : X ⟶ Y) : SSet.{u} :=
  pullback ((ihom (Δ[1] : SSet.{u})).map p) (curry (snd (Δ[1] : SSet.{u}) Y))

/-- Endpoint evaluation `P_Y X ⟶ pullback p p`. -/
private def relativePathEv {X Y : SSet.{u}} (p : X ⟶ Y) :
    relativePathSpace p ⟶ pullback p p :=
  pullback.lift
    (pullback.fst _ _ ≫ pathEvAt 0 X)
    (pullback.fst _ _ ≫ pathEvAt 1 X)
    (by
      rw [Category.assoc, Category.assoc, ← pathEvAt_naturality, ← pathEvAt_naturality,
        ← Category.assoc, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc,
        curry_snd_pathEvAt, curry_snd_pathEvAt])

/-- Constant paths `X ⟶ P_Y X`. -/
private def relativePathConst {X Y : SSet.{u}} (p : X ⟶ Y) :
    X ⟶ relativePathSpace p :=
  pullback.lift (curry (snd (Δ[1] : SSet.{u}) X)) p (by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry, uncurry_curry]
    simp)

private theorem relativePathConst_comp_ev {X Y : SSet.{u}} (p : X ⟶ Y) :
    relativePathConst p ≫ relativePathEv p = pullback.lift (𝟙 X) (𝟙 X) rfl := by
  apply pullback.hom_ext
  · simp [relativePathConst, relativePathEv, curry_snd_pathEvAt]
  · simp [relativePathConst, relativePathEv, curry_snd_pathEvAt]

/-- The contraction `min : Δ[1] ⊗ Δ[1] ⟶ Δ[1]`. -/
private def pathIntervalMin : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app r := TypeCat.ofHom fun p ↦
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i ↦ min ((stdSimplex.objEquiv p.1).toOrderHom i)
          ((stdSimplex.objEquiv p.2).toOrderHom i),
       fun _ _ h ↦ min_le_min ((stdSimplex.objEquiv p.1).toOrderHom.monotone h)
          ((stdSimplex.objEquiv p.2).toOrderHom.monotone h)⟩)
  naturality _ _ θ := by
    ext ⟨a, b⟩
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    rfl

private theorem pathIntervalMin_zero {A : SSet.{u}} (f : A ⟶ (Δ[1] : SSet.{u})) :
    lift f (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0)) ≫ pathIntervalMin =
      SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0) := by
  apply SSet.hom_ext; intro r; apply ConcreteCategory.hom_ext; intro x
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  exact min_eq_right (Fin.zero_le _)

private theorem pathIntervalMin_one {A : SSet.{u}} (f : A ⟶ (Δ[1] : SSet.{u})) :
    lift f (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 1)) ≫ pathIntervalMin = f := by
  apply SSet.hom_ext; intro r; apply ConcreteCategory.hom_ext; intro x
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  exact min_eq_left (Fin.le_last _)

/-- `relativePathConst p : X ⟶ P_Y X` is a simplicial homotopy equivalence. -/
private theorem hasSimplicialHomotopyInverse_relativePathConst {X Y : SSet.{u}} (p : X ⟶ Y) :
    HasSimplicialHomotopyInverse (relativePathConst p) := by
  let p1 : (ihom (Δ[1] : SSet.{u})).obj X ⟶ (ihom (Δ[1] : SSet.{u})).obj Y :=
    (ihom (Δ[1] : SSet.{u})).map p
  let p2 : Y ⟶ (ihom (Δ[1] : SSet.{u})).obj Y := curry (snd (Δ[1] : SSet.{u}) Y)
  let r : relativePathSpace p ⟶ X := pullback.fst p1 p2 ≫ pathEvAt 0 X
  have hcr : relativePathConst p ≫ r = 𝟙 X := by
    dsimp only [r, relativePathConst]
    rw [pullback.lift_fst_assoc, curry_snd_pathEvAt]
  let hMap : (Δ[1] : SSet.{u}) ⊗ (relativePathSpace p ⊗ Δ[1]) ⟶ X :=
    lift
      (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ pathIntervalMin)
      (snd _ _ ≫ fst _ _ ≫ pullback.fst p1 p2) ≫
      (ihom.ev (Δ[1] : SSet.{u})).app X
  let H : relativePathSpace p ⊗ (Δ[1] : SSet.{u}) ⟶ relativePathSpace p :=
    pullback.lift (curry hMap) (fst _ _ ≫ pullback.snd p1 p2) (by
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry, uncurry_curry]
      dsimp only [hMap]
      rw [Category.assoc]
      have hEv : (ihom.ev (Δ[1] : SSet.{u})).app X ≫ p =
          ((Δ[1] : SSet.{u}) ◁ p1) ≫
            (ihom.ev (Δ[1] : SSet.{u})).app Y := by
        rw [← uncurry_eq, ← Category.id_comp p1, uncurry_natural_right, uncurry_id_eq_ev]
      rw [hEv, ← Category.assoc]
      have hLift : lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ pathIntervalMin)
            (snd _ _ ≫ fst _ _ ≫ pullback.fst p1 p2) ≫
          ((Δ[1] : SSet.{u}) ◁ p1) =
          lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ pathIntervalMin)
            (snd _ _ ≫ fst _ _ ≫ pullback.snd p1 p2) ≫
          ((Δ[1] : SSet.{u}) ◁ p2) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp [pullback.condition]
      rw [hLift, Category.assoc, ← uncurry_eq, uncurry_curry]
      simp [p1, p2])
  have hH0 : SSet.ι₀ ≫ H = r ≫ relativePathConst p := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc]
      dsimp only [H, relativePathConst]
      rw [pullback.lift_fst, pullback.lift_fst]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry]
      dsimp only [hMap]
      rw [← Category.assoc]
      have hArg : ((Δ[1] : SSet.{u}) ◁ SSet.ι₀) ≫
          lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ pathIntervalMin)
            (snd _ _ ≫ fst _ _ ≫ pullback.fst p1 p2) =
          snd (Δ[1] : SSet.{u}) (relativePathSpace p) ≫ pullback.fst p1 p2 ≫
            lift (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0)) (𝟙 _) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, lift_fst]
          have hStep : lift (fst (Δ[1] : SSet.{u}) (relativePathSpace p))
              (snd _ _ ≫ SSet.ι₀ ≫ snd _ _) =
              ((Δ[1] : SSet.{u}) ◁ SSet.ι₀) ≫ lift (fst _ _) (snd _ _ ≫ snd _ _) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp
          rw [← Category.assoc, ← hStep, SSet.ι₀_snd, SSet.comp_const, pathIntervalMin_zero]
          simp [SSet.comp_const]
        · simp [p1, p2]
      rw [hArg, Category.assoc, Category.assoc]
      rfl
    · dsimp only [H, r, relativePathConst]
      rw [Category.assoc, pullback.lift_snd, Category.assoc, Category.assoc, pullback.lift_snd,
        ← pathEvAt_naturality, ← Category.assoc (pullback.fst p1 p2),
        pullback.condition, Category.assoc, curry_snd_pathEvAt, Category.comp_id,
        SSet.ι₀_fst_assoc]
  have hH1 : SSet.ι₁ ≫ H = 𝟙 (relativePathSpace p) := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.id_comp, pullback.lift_fst]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      dsimp only [hMap]
      rw [← Category.assoc]
      have hArg : ((Δ[1] : SSet.{u}) ◁ SSet.ι₁) ≫
          lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ pathIntervalMin)
            (snd _ _ ≫ fst _ _ ≫ pullback.fst p1 p2) =
          (Δ[1] : SSet.{u}) ◁ pullback.fst p1 p2 := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, lift_fst, whiskerLeft_fst]
          have hStep : lift (fst (Δ[1] : SSet.{u}) (relativePathSpace p))
              (snd _ _ ≫ SSet.ι₁ ≫ snd _ _) =
              ((Δ[1] : SSet.{u}) ◁ SSet.ι₁) ≫ lift (fst _ _) (snd _ _ ≫ snd _ _) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp
          rw [← Category.assoc, ← hStep, SSet.ι₁_snd, SSet.comp_const, pathIntervalMin_one]
        · simp
      rw [hArg, ← uncurry_eq]
    · simp [H, p1, p2]
  have hRefl : SSet.Homotopy (𝟙 X) (𝟙 X) :=
    { h := fst X (Δ[1] : SSet.{u})
      h₀ := SSet.ι₀_fst X
      h₁ := SSet.ι₁_fst X
      rel := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext
        rintro ⟨⟨_, hBot⟩, _⟩; exact False.elim hBot }
  exact ⟨r, ⟨hcr.symm ▸ hRefl⟩,
    ⟨{ h := H, h₀ := hH0, h₁ := hH1,
       rel := by
         apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext
         rintro ⟨⟨_, hBot⟩, _⟩; exact False.elim hBot }⟩⟩

/-- Right lifting against `S.ι : S ⟶ B` for `relativePathEv p` reduces to right lifting against
`((∂Δ[1]).unionProd S).ι : (∂Δ[1] ∪× S) ⟶ Δ[1] ⊗ B` for `p`. -/
private theorem hasLiftingProperty_relativePathEv_of_unionProd
    {X Y B : SSet.{u}} (p : X ⟶ Y) (S : B.Subcomplex)
    (hLift : HasLiftingProperty ((boundary.{u} 1).unionProd S).ι p) :
    HasLiftingProperty S.ι (relativePathEv p) := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  let aPath : (Δ[1] : SSet.{u}) ⊗ (S : SSet.{u}) ⟶ X := uncurry (a ≫ pullback.fst _ _)
  let b0 : B ⟶ X := b ≫ pullback.fst p p
  let b1 : B ⟶ X := b ≫ pullback.snd p p
  let bY : B ⟶ Y := b0 ≫ p
  have hbY : b1 ≫ p = bY := by
    dsimp only [bY, b0, b1]; rw [Category.assoc, ← pullback.condition, ← Category.assoc]
  let fBdry : (∂Δ[1] : SSet.{u}) ⊗ B ⟶ X :=
    { app := fun r ↦ TypeCat.ofHom fun q ↦
        if (stdSimplex.objEquiv q.1.val).toOrderHom 0 = 0 then b0.app r q.2 else b1.app r q.2
      naturality := fun {r₁ r₂} θ ↦ by
        ext ⟨⟨u, hu⟩, x⟩
        have hconst : ∀ (t : Fin (r₁.unop.len + 1)),
            (stdSimplex.objEquiv u).toOrderHom t = (stdSimplex.objEquiv u).toOrderHom 0 := by
          intro t
          obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range u).1 hu
          have hne (k : Fin (r₁.unop.len + 1)) : (stdSimplex.objEquiv u).toOrderHom k ≠ j :=
            fun h ↦ hj ⟨k, h⟩
          fin_cases j
          · have h1 := hne t; have h2 := hne 0
            have ht : ((stdSimplex.objEquiv u).toOrderHom t).val < 2 :=
              ((stdSimplex.objEquiv u).toOrderHom t).isLt
            have h0 : ((stdSimplex.objEquiv u).toOrderHom 0).val < 2 :=
              ((stdSimplex.objEquiv u).toOrderHom 0).isLt
            have h1' : ((stdSimplex.objEquiv u).toOrderHom t).val ≠ 0 := fun h ↦ h1 (Fin.ext h)
            have h2' : ((stdSimplex.objEquiv u).toOrderHom 0).val ≠ 0 := fun h ↦ h2 (Fin.ext h)
            exact Fin.ext (by omega)
          · have h1 := hne t; have h2 := hne 0
            have ht : ((stdSimplex.objEquiv u).toOrderHom t).val < 2 :=
              ((stdSimplex.objEquiv u).toOrderHom t).isLt
            have h0 : ((stdSimplex.objEquiv u).toOrderHom 0).val < 2 :=
              ((stdSimplex.objEquiv u).toOrderHom 0).isLt
            have h1' : ((stdSimplex.objEquiv u).toOrderHom t).val ≠ 1 := fun h ↦ h1 (Fin.ext h)
            have h2' : ((stdSimplex.objEquiv u).toOrderHom 0).val ≠ 1 := fun h ↦ h2 (Fin.ext h)
            exact Fin.ext (by omega)
        have hθ : (stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map θ u)).toOrderHom 0 =
            (stdSimplex.objEquiv u).toOrderHom 0 := by
          change (stdSimplex.objEquiv u).toOrderHom (θ.unop.toOrderHom 0) = _
          exact hconst _
        change (if (stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map θ u)).toOrderHom 0 = 0 then
            b0.app r₂ (B.map θ x) else b1.app r₂ (B.map θ x)) =
          X.map θ (if (stdSimplex.objEquiv u).toOrderHom 0 = 0 then b0.app r₁ x else b1.app r₁ x)
        rw [hθ]
        split_ifs
        · exact ConcreteCategory.congr_hom (b0.naturality θ) x
        · exact ConcreteCategory.congr_hom (b1.naturality θ) x }
  have hBdryEq : ((boundary.{u} 1).ι ▷ (S : SSet.{u})) ≫ aPath =
      ((∂Δ[1] : SSet.{u}) ◁ S.ι) ≫ fBdry := by
    apply SSet.hom_ext; intro r; apply ConcreteCategory.hom_ext; rintro ⟨⟨u, hu⟩, s⟩
    obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range u).1 hu
    have hne (k : Fin (r.unop.len + 1)) : (stdSimplex.objEquiv u).toOrderHom k ≠ j :=
      fun h ↦ hj ⟨k, h⟩
    have hConst (c : Fin 2) (hc : ∀ k, (stdSimplex.objEquiv u).toOrderHom k = c) :
        u = (SSet.const (stdSimplex.obj₀Equiv.{u}.symm c) : (S : SSet.{u}) ⟶ Δ[1]).app r s := by
      apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
      exact hc k
    fin_cases j
    · have hc : ∀ k, (stdSimplex.objEquiv u).toOrderHom k = 1 := fun k ↦ by
        have hk := hne k
        have hlt : ((stdSimplex.objEquiv u).toOrderHom k).val < 2 :=
          ((stdSimplex.objEquiv u).toOrderHom k).isLt
        have hk' : ((stdSimplex.objEquiv u).toOrderHom k).val ≠ 0 := fun h ↦ hk (Fin.ext h)
        exact Fin.ext (by change ((stdSimplex.objEquiv u).toOrderHom k).val = 1; omega)
      have hu1 : u = (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 1) : (S : SSet.{u}) ⟶ Δ[1]).app r s :=
        hConst 1 hc
      have hSq1 : a ≫ pullback.fst _ _ ≫ pathEvAt 1 X = S.ι ≫ b1 := by
        have := congrArg (· ≫ pullback.snd p p) sq.w
        simpa only [Category.assoc, relativePathEv, pullback.lift_snd] using this
      have hEval := ConcreteCategory.congr_hom (NatTrans.congr_app hSq1 r) s
      rw [comp_pathEvAt_eq_uncurry] at hEval
      change aPath.app r (u, s) =
        if (stdSimplex.objEquiv u).toOrderHom 0 = 0 then b0.app r (S.ι.app r s)
        else b1.app r (S.ι.app r s)
      rw [hc 0]
      simp only [Fin.one_eq_zero_iff]
      rw [hu1]
      exact hEval
    · have hc : ∀ k, (stdSimplex.objEquiv u).toOrderHom k = 0 := fun k ↦ by
        have hk := hne k
        have hlt : ((stdSimplex.objEquiv u).toOrderHom k).val < 2 :=
          ((stdSimplex.objEquiv u).toOrderHom k).isLt
        have hk' : ((stdSimplex.objEquiv u).toOrderHom k).val ≠ 1 := fun h ↦ hk (Fin.ext h)
        exact Fin.ext (by change ((stdSimplex.objEquiv u).toOrderHom k).val = 0; omega)
      have hu0 : u = (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0) : (S : SSet.{u}) ⟶ Δ[1]).app r s :=
        hConst 0 hc
      have hSq0 : a ≫ pullback.fst _ _ ≫ pathEvAt 0 X = S.ι ≫ b0 := by
        have := congrArg (· ≫ pullback.fst p p) sq.w
        simpa only [Category.assoc, relativePathEv, pullback.lift_fst] using this
      have hEval := ConcreteCategory.congr_hom (NatTrans.congr_app hSq0 r) s
      rw [comp_pathEvAt_eq_uncurry] at hEval
      change aPath.app r (u, s) =
        if (stdSimplex.objEquiv u).toOrderHom 0 = 0 then b0.app r (S.ι.app r s)
        else b1.app r (S.ι.app r s)
      rw [hc 0]
      simp only [↓reduceIte]
      rw [hu0]
      exact hEval
  let hpo := Subcomplex.unionProd.isPushout (boundary.{u} 1) S
  let fTop : ((boundary.{u} 1).unionProd S : SSet.{u}) ⟶ X := hpo.desc aPath fBdry hBdryEq
  have hSqTop : CommSq fTop ((boundary.{u} 1).unionProd S).ι p (snd (Δ[1] : SSet.{u}) B ≫ bY) := by
    refine ⟨hpo.hom_ext ?_ ?_⟩
    · rw [← Category.assoc, hpo.inl_desc, ← Category.assoc, Subcomplex.unionProd.ι₁_ι]
      have h1 : aPath ≫ p = snd (Δ[1] : SSet.{u}) (S : SSet.{u}) ≫ a ≫ pullback.snd _ _ := by
        dsimp only [aPath]
        rw [← uncurry_natural_right, Category.assoc, pullback.condition,
          ← Category.assoc, uncurry_natural_left, uncurry_curry]
        simp
      have h2 : a ≫ pullback.snd _ _ = S.ι ≫ bY := by
        have h0 : a ≫ pullback.fst _ _ ≫ pathEvAt 0 X = S.ι ≫ b0 := by
          have := congrArg (· ≫ pullback.fst p p) sq.w
          simpa only [Category.assoc, relativePathEv, pullback.lift_fst] using this
        have h0p := congrArg (· ≫ p) h0
        simp only [Category.assoc] at h0p
        rw [← pathEvAt_naturality, ← Category.assoc (pullback.fst _ _), pullback.condition,
          Category.assoc, curry_snd_pathEvAt, Category.comp_id] at h0p
        exact h0p
      rw [h1, h2]
      simp
    · rw [← Category.assoc, hpo.inr_desc, ← Category.assoc, Subcomplex.unionProd.ι₂_ι]
      apply SSet.hom_ext; intro r; apply ConcreteCategory.hom_ext; rintro ⟨⟨u, hu⟩, x⟩
      change p.app r (if (stdSimplex.objEquiv u).toOrderHom 0 = 0 then b0.app r x else b1.app r x) =
        bY.app r x
      split_ifs
      · rfl
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app hbY r) x
  obtain ⟨fill⟩ := (hLift.sq_hasLift hSqTop).exists_lift
  let w : B ⟶ relativePathSpace p := pullback.lift (curry fill.l) bY (by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry, uncurry_curry]
    exact fill.fac_right.trans (by simp))
  refine CommSq.HasLift.mk' ⟨w, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      have h1 := congrArg (Subcomplex.unionProd.ι₁ (boundary.{u} 1) S ≫ ·) fill.fac_left
      rw [Subcomplex.unionProd.ι₁_ι_assoc, hpo.inl_desc] at h1
      exact h1
    · rw [Category.assoc, pullback.lift_snd]
      have h0 : a ≫ pullback.fst _ _ ≫ pathEvAt 0 X = S.ι ≫ b0 := by
        have := congrArg (· ≫ pullback.fst p p) sq.w
        simpa only [Category.assoc, relativePathEv, pullback.lift_fst] using this
      have h0p := congrArg (· ≫ p) h0
      simp only [Category.assoc] at h0p
      rw [← pathEvAt_naturality, ← Category.assoc (pullback.fst _ _), pullback.condition,
        Category.assoc, curry_snd_pathEvAt, Category.comp_id] at h0p
      exact h0p.symm
  · apply pullback.hom_ext
    · rw [Category.assoc, relativePathEv, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
        comp_pathEvAt_eq_uncurry, uncurry_curry]
      have h2 := congrArg (Subcomplex.unionProd.ι₂ (boundary.{u} 1) S ≫ ·) fill.fac_left
      rw [Subcomplex.unionProd.ι₂_ι_assoc, hpo.inr_desc] at h2
      apply SSet.hom_ext; intro r; apply ConcreteCategory.hom_ext; intro x
      have hu0 : (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0) : B ⟶ Δ[1]).app r x ∈
          (boundary.{u} 1).obj r := by
        rw [SSet.mem_boundary_iff_notMem_range]
        refine ⟨1, ?_⟩
        rintro ⟨k, hk⟩
        have hk' : (0 : ℕ) = 1 := congrArg Fin.val hk
        omega
      have hPair : (lift (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0) : B ⟶ Δ[1]) (𝟙 B)).app r x =
          ((SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0) : B ⟶ Δ[1]).app r x, x) := by
        apply Prod.ext
        · exact ConcreteCategory.congr_hom (NatTrans.congr_app
            (lift_fst (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0) : B ⟶ Δ[1]) (𝟙 B)) r) x
        · exact ConcreteCategory.congr_hom (NatTrans.congr_app
            (lift_snd (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0) : B ⟶ Δ[1]) (𝟙 B)) r) x
      have hW : ((boundary.{u} 1).ι ▷ B).app r
          (⟨(SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0) : B ⟶ Δ[1]).app r x, hu0⟩, x) =
          ((SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0) : B ⟶ Δ[1]).app r x, x) := by
        apply Prod.ext
        · exact ConcreteCategory.congr_hom (NatTrans.congr_app
            (whiskerRight_fst (boundary.{u} 1).ι B) r) _
        · exact ConcreteCategory.congr_hom (NatTrans.congr_app
            (whiskerRight_snd (boundary.{u} 1).ι B) r) _
      have hEv : fill.l.app r (((boundary.{u} 1).ι ▷ B).app r
          (⟨(SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0) : B ⟶ Δ[1]).app r x, hu0⟩, x)) =
          b0.app r x := by
        have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h2 r)
          (show ((∂Δ[1] : SSet.{u}) ⊗ B).obj r from
            (⟨(SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0) : B ⟶ Δ[1]).app r x, hu0⟩, x))
        exact h'
      change fill.l.app r ((lift (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0) : B ⟶ Δ[1]) (𝟙 B)).app r x) =
        b0.app r x
      rw [hPair, ← hW]
      exact hEv
    · rw [Category.assoc, relativePathEv, pullback.lift_snd, ← Category.assoc, pullback.lift_fst,
        comp_pathEvAt_eq_uncurry, uncurry_curry]
      have h2 := congrArg (Subcomplex.unionProd.ι₂ (boundary.{u} 1) S ≫ ·) fill.fac_left
      rw [Subcomplex.unionProd.ι₂_ι_assoc, hpo.inr_desc] at h2
      apply SSet.hom_ext; intro r; apply ConcreteCategory.hom_ext; intro x
      have hu1 : (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 1) : B ⟶ Δ[1]).app r x ∈
          (boundary.{u} 1).obj r := by
        rw [SSet.mem_boundary_iff_notMem_range]
        refine ⟨0, ?_⟩
        rintro ⟨k, hk⟩
        have hk' : (1 : ℕ) = 0 := congrArg Fin.val hk
        omega
      have hPair : (lift (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 1) : B ⟶ Δ[1]) (𝟙 B)).app r x =
          ((SSet.const (stdSimplex.obj₀Equiv.{u}.symm 1) : B ⟶ Δ[1]).app r x, x) := by
        apply Prod.ext
        · exact ConcreteCategory.congr_hom (NatTrans.congr_app
            (lift_fst (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 1) : B ⟶ Δ[1]) (𝟙 B)) r) x
        · exact ConcreteCategory.congr_hom (NatTrans.congr_app
            (lift_snd (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 1) : B ⟶ Δ[1]) (𝟙 B)) r) x
      have hW : ((boundary.{u} 1).ι ▷ B).app r
          (⟨(SSet.const (stdSimplex.obj₀Equiv.{u}.symm 1) : B ⟶ Δ[1]).app r x, hu1⟩, x) =
          ((SSet.const (stdSimplex.obj₀Equiv.{u}.symm 1) : B ⟶ Δ[1]).app r x, x) := by
        apply Prod.ext
        · exact ConcreteCategory.congr_hom (NatTrans.congr_app
            (whiskerRight_fst (boundary.{u} 1).ι B) r) _
        · exact ConcreteCategory.congr_hom (NatTrans.congr_app
            (whiskerRight_snd (boundary.{u} 1).ι B) r) _
      have hEv : fill.l.app r (((boundary.{u} 1).ι ▷ B).app r
          (⟨(SSet.const (stdSimplex.obj₀Equiv.{u}.symm 1) : B ⟶ Δ[1]).app r x, hu1⟩, x)) =
          b1.app r x := by
        have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h2 r)
          (show ((∂Δ[1] : SSet.{u}) ⊗ B).obj r from
            (⟨(SSet.const (stdSimplex.obj₀Equiv.{u}.symm 1) : B ⟶ Δ[1]).app r x, hu1⟩, x))
        exact h'
      change fill.l.app r ((lift (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 1) : B ⟶ Δ[1]) (𝟙 B)).app r x) =
        b1.app r x
      rw [hPair, ← hW]
      exact hEv

/-- If `p : X ⟶ Y` is a Kan fibration, then `relativePathEv p : P_Y X ⟶ pullback p p` is a Kan
fibration. -/
private instance fibration_relativePathEv {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p] :
    Fibration (relativePathEv p) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨r, ⟨j⟩⟩ := hi
  apply hasLiftingProperty_relativePathEv_of_unionProd
  have hAn : anodyneExtensions ((boundary.{u} 1).unionProd Λ[r + 1, j]).ι :=
    SSet.anodyneExtensions_unionProd_ι (boundary.{u} 1) Λ[r + 1, j]
      (SSet.anodyneExtensions.horn_ι j)
  exact hAn p ((HomotopicalAlgebra.fibration_iff p).1 inferInstance)

/-- If `p : X ⟶ Y` has RLP against `(∂Δ[k]).ι` for all `k ≤ m + 1`, then `relativePathEv p` has
RLP against `(∂Δ[k]).ι` for all `k ≤ m`. -/
private theorem hasLiftingProperty_boundary_relativePathEv {X Y : SSet.{u}} (p : X ⟶ Y) (m : ℕ)
    (hp : ∀ k : ℕ, k ≤ m + 1 → HasLiftingProperty (boundary.{u} k).ι p)
    {k : ℕ} (hk : k ≤ m) :
    HasLiftingProperty (boundary.{u} k).ι (relativePathEv p) := by
  apply hasLiftingProperty_relativePathEv_of_unionProd
  have : ((Δ[1] : SSet.{u}) ⊗ Δ[k]).HasDimensionLE (1 + k) := inferInstance
  exact hasLiftingProperty_of_mono_of_hasDimensionLE p (1 + k)
    (fun j hj ↦ hp j (by omega)) ((boundary.{u} 1).unionProd (boundary.{u} k)).ι

/-! #### Strict diagonal cone in `spaces.{u}` via a 5-element preorder -/

/-- Any map `K ⟶ nerve P` for a preorder `P` is determined by a vertex map preserving edges. -/
private def nerveMapOfMonotone {K : SSet.{u + 1}} {P : Type (u + 1)} [Preorder P]
    (v : K _⦋0⦌ → P)
    (hv : ∀ e : K _⦋1⦌, v (K.δ 1 e) ≤ v (K.δ 0 e)) : K ⟶ nerve P where
  app r := TypeCat.ofHom fun x ↦
    ComposableArrows.mkOfObjOfMapSucc
      (fun i : Fin (r.unop.len + 1) ↦ v (K.map (SimplexCategory.const ⦋0⦌ r.unop i).op x))
      fun i ↦ by
        let α : ⦋1⦌ ⟶ r.unop := SimplexCategory.Hom.mk
          ⟨fun t ↦ if t = 0 then i.castSucc else i.succ,
           fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all [Fin.le_def]⟩
        have h1 : K.δ 1 (K.map α.op x) =
            K.map (SimplexCategory.const ⦋0⦌ r.unop i.castSucc).op x := by
          change (K.map α.op ≫ K.map (SimplexCategory.δ (1 : Fin 2)).op) x = _
          rw [← K.map_comp, ← op_comp]
          have hEq : SimplexCategory.δ (1 : Fin 2) ≫ α =
              SimplexCategory.const ⦋0⦌ r.unop i.castSucc := by
            apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; fin_cases t; rfl
          rw [hEq]
        have h0 : K.δ 0 (K.map α.op x) =
            K.map (SimplexCategory.const ⦋0⦌ r.unop i.succ).op x := by
          change (K.map α.op ≫ K.map (SimplexCategory.δ (0 : Fin 2)).op) x = _
          rw [← K.map_comp, ← op_comp]
          have hEq : SimplexCategory.δ (0 : Fin 2) ≫ α =
              SimplexCategory.const ⦋0⦌ r.unop i.succ := by
            apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; fin_cases t; rfl
          rw [hEq]
        exact homOfLE (by rw [← h1, ← h0]; exact hv (K.map α.op x))
  naturality _ _ θ := by
    ext x
    change v (K.map _ (K.map θ x)) = v (K.map _ x)
    rw [← ConcreteCategory.comp_apply, ← K.map_comp]
    apply congrArg (fun φ ↦ v (K.map φ x))
    apply Quiver.Hom.unop_inj
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; fin_cases t; rfl

/-- Universe-flexible nerve map for functors from a `(u + 1)`-hom category to a `u`-hom category
with objects in `Type (u + 1)`. -/
private def nerveMapOfFunctor {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u} D]
    (F : C ⥤ D) : nerve.{u + 1, u + 1} C ⟶ nerve.{u, u + 1} D where
  app _ := TypeCat.ofHom fun x ↦ x ⋙ F
  naturality _ _ _ := by ext x; rfl

private theorem nerveMapOfMonotone_vertex {K : SSet.{u + 1}} {P : Type (u + 1)} [Preorder P]
    (v : K _⦋0⦌ → P) (hv : ∀ e : K _⦋1⦌, v (K.δ 1 e) ≤ v (K.δ 0 e)) (x : K _⦋0⦌) :
    ((nerveMapOfMonotone v hv).app (op ⦋0⦌) x).obj 0 = v x := by
  change v (K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x) = v x
  have : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
  rw [this, op_id, K.map_id]; rfl

/-- Two maps `K ⟶ nerve P` into the nerve of a preorder are equal if they agree on vertices. -/
private theorem nerve_hom_ext_of_preorder {K : SSet.{u + 1}} {P : Type (u + 1)} [Preorder P]
    {f g : K ⟶ nerve P}
    (h : ∀ x : K _⦋0⦌, (f.app (op ⦋0⦌) x).obj 0 = (g.app (op ⦋0⦌) x).obj 0) : f = g := by
  apply SSet.hom_ext; intro r; apply ConcreteCategory.hom_ext; intro x
  apply nerve.ext_of_isThin
  funext i
  let α : ⦋0⦌ ⟶ r.unop := SimplexCategory.const ⦋0⦌ r.unop i
  have hf := ConcreteCategory.congr_hom (f.naturality α.op) x
  have hg := ConcreteCategory.congr_hom (g.naturality α.op) x
  have h1 : (f.app r x).obj i = (f.app (op ⦋0⦌) (K.map α.op x)).obj 0 :=
    congrArg (fun c : ComposableArrows P 0 ↦ c.obj 0) hf.symm
  have h2 : (g.app r x).obj i = (g.app (op ⦋0⦌) (K.map α.op x)).obj 0 :=
    congrArg (fun c : ComposableArrows P 0 ↦ c.obj 0) hg.symm
  rw [h1, h2, h]

/-- The strict diagram `Diag5 ⥤ KanCat.{u}` associated to a Kan fibration `p : X ⟶ Y`. -/
private def diag5Functor {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (p : X ⟶ Y) [Fibration p] :
    Diag5.{u} ⥤ KanCat.{u} :=
  have : (pullback p p).KanComplex := kanComplex_of_isPullback (IsPullback.of_hasPullback p p)
  let obj : Diag5.{u} → KanCat.{u} := fun a ↦
    match a with
    | .v0 => KanCat.of X
    | .v1 => KanCat.of (pullback p p)
    | .vL => KanCat.of X
    | .vR => KanCat.of X
    | .vT => KanCat.of Y
  let map {a b : Diag5.{u}} (h : a ⟶ b) : obj a ⟶ obj b :=
    match a, b, h with
    | .v0, .v0, _ => 𝟙 _
    | .v0, .v1, _ => ObjectProperty.homMk (pullback.lift (𝟙 X) (𝟙 X) rfl)
    | .v0, .vL, _ => 𝟙 _
    | .v0, .vR, _ => 𝟙 _
    | .v0, .vT, _ => ObjectProperty.homMk p
    | .v1, .v1, _ => 𝟙 _
    | .v1, .vL, _ => ObjectProperty.homMk (pullback.fst p p)
    | .v1, .vR, _ => ObjectProperty.homMk (pullback.snd p p)
    | .v1, .vT, _ => ObjectProperty.homMk (pullback.fst p p ≫ p)
    | .vL, .vL, _ => 𝟙 _
    | .vL, .vT, _ => ObjectProperty.homMk p
    | .vR, .vR, _ => 𝟙 _
    | .vR, .vT, _ => ObjectProperty.homMk p
    | .vT, .vT, _ => 𝟙 _
    | .v1, .v0, h => False.elim (leOfHom h)
    | .vL, .v0, h => False.elim (leOfHom h)
    | .vL, .v1, h => False.elim (leOfHom h)
    | .vL, .vR, h => False.elim (leOfHom h)
    | .vR, .v0, h => False.elim (leOfHom h)
    | .vR, .v1, h => False.elim (leOfHom h)
    | .vR, .vL, h => False.elim (leOfHom h)
    | .vT, .v0, h => False.elim (leOfHom h)
    | .vT, .v1, h => False.elim (leOfHom h)
    | .vT, .vL, h => False.elim (leOfHom h)
    | .vT, .vR, h => False.elim (leOfHom h)
  { obj := obj
    map := map
    map_id := fun a ↦ by cases a <;> rfl
    map_comp := fun {a b c} f g ↦ by
      cases a <;> cases b <;> cases c <;>
        first
        | exact False.elim (leOfHom f)
        | exact False.elim (leOfHom g)
        | exact ObjectProperty.hom_ext _ (by simp [map, obj, pullback.condition]) }

/-- Vertex map `Δ[n] ⟶ nerve Diag5` from a monotone function `Fin (n + 1) →o Diag5`. -/
private def stdSimplexToNerveDiag5 {n : ℕ} (f : Fin (n + 1) →o Diag5.{u}) :
    (Δ[n] : SSet.{u + 1}) ⟶ nerve Diag5.{u} :=
  nerveMapOfMonotone (fun x ↦ f ((stdSimplex.objEquiv x).toOrderHom 0)) fun e ↦
    f.monotone ((stdSimplex.objEquiv e).toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1))

/-- Helper: in `SSet`, `simplicialJoin X (-)` preserves the pushout `Λ[2, 2] = Δ[1] ⨿_{Δ[0]} Δ[1]`. -/
private theorem isPushout_simplicialJoin_horn22 (X : SSet.{u + 1}) :
    IsPushout
      (simplicialJoinBifunctor.map (𝟙 X ×ₘ stdSimplex.{u + 1}.δ (0 : Fin 2)))
      (simplicialJoinBifunctor.map (𝟙 X ×ₘ stdSimplex.{u + 1}.δ (0 : Fin 2)))
      (simplicialJoinBifunctor.map (𝟙 X ×ₘ SSet.horn₂₂.ι₀₂))
      (simplicialJoinBifunctor.map (𝟙 X ×ₘ SSet.horn₂₂.ι₁₂)) := by
  let : PreservesColimitsOfSize.{u + 1, u + 1}
      (LeanFormalizations.Quasicategories.simplicialJoinUnderLeft X) :=
    (simplicialJoinUnderLeftAdjunction X).leftAdjoint_preservesColimits
  have hPo : IsPushout
      ((LeanFormalizations.Quasicategories.simplicialJoinUnderLeft X).map
        (stdSimplex.{u + 1}.δ (0 : Fin 2)))
      ((LeanFormalizations.Quasicategories.simplicialJoinUnderLeft X).map
        (stdSimplex.{u + 1}.δ (0 : Fin 2)))
      ((LeanFormalizations.Quasicategories.simplicialJoinUnderLeft X).map SSet.horn₂₂.ι₀₂)
      ((LeanFormalizations.Quasicategories.simplicialJoinUnderLeft X).map SSet.horn₂₂.ι₁₂) :=
    SSet.horn₂₂.isPushout.map (LeanFormalizations.Quasicategories.simplicialJoinUnderLeft X)
  exact hPo.map (Under.forget X)

private def diag5LeftOrderHom : Fin 4 →o Diag5.{u} :=
  ⟨fun i ↦ if i = 0 then .v0 else if i = 1 then .v1 else if i = 2 then .vL else .vT,
   fun a b h ↦ by fin_cases a <;> fin_cases b <;> trivial⟩

private def diag5RightOrderHom : Fin 4 →o Diag5.{u} :=
  ⟨fun i ↦ if i = 0 then .v0 else if i = 1 then .v1 else if i = 2 then .vR else .vT,
   fun a b h ↦ by fin_cases a <;> fin_cases b <;> trivial⟩

/-- The canonical map `Δ[1] ⋆ Λ[2, 2] ⟶ nerve Diag5` built from `isPushout_simplicialJoin_horn22`. -/
private def joinIntervalHorn22ToDiag5 :
    simplicialJoin (Δ[1] : SSet.{u + 1}) (Λ[2, 2] : SSet.{u + 1}) ⟶ nerve Diag5.{u} :=
  let leftMap : simplicialJoin (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) ⟶ nerve Diag5.{u} :=
    (simplicialJoinStdIso.{u + 1} 1 1).hom ≫ stdSimplexToNerveDiag5 diag5LeftOrderHom.{u}
  let rightMap : simplicialJoin (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) ⟶ nerve Diag5.{u} :=
    (simplicialJoinStdIso.{u + 1} 1 1).hom ≫ stdSimplexToNerveDiag5 diag5RightOrderHom.{u}
  (isPushout_simplicialJoin_horn22 (Δ[1] : SSet.{u + 1})).desc leftMap rightMap (by
    apply (cancel_epi (simplicialJoinStdIso.{u + 1} 1 0).inv).1
    apply nerve_hom_ext_of_preorder; intro x
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    have hMap : (simplicialJoinStdIso.{u + 1} 1 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
        (simplicialJoinStdIso.{u + 1} 1 1).hom = stdSimplex.δ (2 : Fin 4) := by
      rw [Iso.inv_comp_eq]
      have h := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u + 1}
        (𝟙 ⦋1⦌) (SimplexCategory.δ (0 : Fin 2))
      change simplicialJoinBifunctor.map (𝟙 Δ[1] ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
          (simplicialJoinStdIso.{u + 1} 1 1).hom =
        (simplicialJoinStdIso.{u + 1} 1 0).hom ≫ stdSimplex.δ (2 : Fin 4)
      rw [show (𝟙 (Δ[1] : SSet.{u + 1})) = stdSimplex.map (𝟙 ⦋1⦌) from (stdSimplex.map_id ⦋1⦌).symm]
      refine h.trans ?_
      congr 1; apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t <;> rfl
    have hEq := congrArg (fun g : (Δ[2] : SSet.{u + 1}) ⟶ Δ[3] ↦
      g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) hMap
    dsimp only [leftMap, rightMap]
    change ((stdSimplexToNerveDiag5 diag5LeftOrderHom.{u}).app (op ⦋0⦌)
      (((simplicialJoinStdIso.{u + 1} 1 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
        (simplicialJoinStdIso.{u + 1} 1 1).hom).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm i))).obj 0 =
      ((stdSimplexToNerveDiag5 diag5RightOrderHom.{u}).app (op ⦋0⦌)
        (((simplicialJoinStdIso.{u + 1} 1 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
          (simplicialJoinStdIso.{u + 1} 1 1).hom).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm i))).obj 0
    rw [hEq]
    dsimp only [stdSimplexToNerveDiag5]
    rw [nerveMapOfMonotone_vertex, nerveMapOfMonotone_vertex]
    fin_cases i <;> rfl)

private theorem ι₀₂_joinIntervalHorn22ToDiag5 :
    simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ SSet.horn₂₂.ι₀₂) ≫
      joinIntervalHorn22ToDiag5.{u} =
    (simplicialJoinStdIso.{u + 1} 1 1).hom ≫ stdSimplexToNerveDiag5 diag5LeftOrderHom.{u} :=
  (isPushout_simplicialJoin_horn22 (Δ[1] : SSet.{u + 1})).inl_desc _ _ _

private theorem ι₁₂_joinIntervalHorn22ToDiag5 :
    simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ SSet.horn₂₂.ι₁₂) ≫
      joinIntervalHorn22ToDiag5.{u} =
    (simplicialJoinStdIso.{u + 1} 1 1).hom ≫ stdSimplexToNerveDiag5 diag5RightOrderHom.{u} :=
  (isPushout_simplicialJoin_horn22 (Δ[1] : SSet.{u + 1})).inr_desc _ _ _

private theorem inl_joinIntervalHorn22ToDiag5 :
    simplicialJoinInl (Δ[1] : SSet.{u + 1}) (Λ[2, 2] : SSet.{u + 1}) ≫
      joinIntervalHorn22ToDiag5.{u} =
    stdSimplexToNerveDiag5 ⟨fun i ↦ if i = 0 then .v0 else .v1, fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> trivial⟩ := by
  have h1 : simplicialJoinInl (Δ[1] : SSet.{u + 1}) (Λ[2, 2] : SSet.{u + 1}) =
      simplicialJoinInl (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ SSet.horn₂₂.ι₀₂) := by
    rw [simplicialJoinInl_naturality, Category.id_comp]
  rw [h1, Category.assoc, ι₀₂_joinIntervalHorn22ToDiag5]
  apply nerve_hom_ext_of_preorder; intro x
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  have hInl : simplicialJoinInl (Δ[1] : SSet.{u + 1}) Δ[1] ≫
      (simplicialJoinStdIso.{u + 1} 1 1).hom = _ :=
    LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 1 1
  change ((stdSimplexToNerveDiag5 diag5LeftOrderHom.{u}).app (op ⦋0⦌)
    ((simplicialJoinInl (Δ[1] : SSet.{u + 1}) Δ[1] ≫
      (simplicialJoinStdIso.{u + 1} 1 1).hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))).obj 0 = _
  rw [hInl]
  dsimp only [stdSimplexToNerveDiag5]
  rw [nerveMapOfMonotone_vertex, nerveMapOfMonotone_vertex]
  fin_cases i <;> rfl

section Diag5Helpers

set_option backward.isDefEq.respectTransparency false

private abbrev diag5E1 :
    simplicialJoin twoPoints.{u + 1} (Δ[0] : SSet.{u + 1}) ≅ (Λ[2, 2] : SSet.{u + 1}) :=
  simplicialJoinBifunctor.mapIso (twoPointsBoundaryIso.prod (Iso.refl _)) ≪≫
    LeanFormalizations.Quasicategories.suffixPointJoinBoundaryIso 0

private abbrev diag5Iso0 :
    simplicialJoin (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1}) (Δ[0] : SSet.{u + 1}) ≅
      simplicialJoin (Δ[0] : SSet.{u + 1}) (Λ[2, 2] : SSet.{u + 1}) :=
  simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1} (Δ[0] : SSet.{u + 1}) ≪≫
    simplicialJoinBifunctor.mapIso ((Iso.refl _).prod diag5E1.{u})

private def diag5ΦDiag :
    simplicialJoin (simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints.{u + 1})
      (Δ[0] : SSet.{u + 1}) ⟶ nerve Diag5.{u} :=
  (simplicialJoinAssociator (Δ[1] : SSet.{u + 1}) twoPoints.{u + 1} (Δ[0] : SSet.{u + 1})).hom ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ diag5E1.{u}.hom) ≫
    joinIntervalHorn22ToDiag5.{u}

private def diag5E0T : (Δ[1] : SSet.{u + 1}) ⟶ nerve Diag5.{u} :=
  stdSimplexToNerveDiag5 ⟨fun i ↦ if i = 0 then .v0 else .vT, fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> trivial⟩

private def diag5SqToDiag : SquarePoset.{u + 1} ⥤ Diag5.{u} where
  obj a :=
    if a.down.1 = 0 then (if a.down.2 = 0 then .v1 else .vR)
    else (if a.down.2 = 0 then .vL else .vT)
  map {a b} h := homOfLE (by
    rcases a with ⟨⟨a1, a2⟩⟩; rcases b with ⟨⟨b1, b2⟩⟩
    have hle : (a1, a2) ≤ (b1, b2) := ULift.up_le.1 (leOfHom h)
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> trivial)

private theorem diag5_hSuf :
    (LeanFormalizations.Quasicategories.suffixPointJoinBoundaryIso.{u + 1} 0).hom ≫ (Λ[2, 2]).ι =
      simplicialJoinBifunctor.map ((SSet.boundary 1).ι ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
        (simplicialJoinStdIso.{u + 1} 1 0).hom :=
  LeanFormalizations.Quasicategories.suffixPointJoinBoundaryIso_hom_ι 0

private theorem diag5_inr_e1 :
    simplicialJoinInr twoPoints.{u + 1} (Δ[0] : SSet.{u + 1}) ≫ diag5E1.{u}.hom =
      stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₂.ι₀₂ := by
  have hInr10 : simplicialJoinInr (Δ[1] : SSet.{u + 1}) Δ[0] ≫
      (simplicialJoinStdIso.{u + 1} 1 0).hom = _ :=
    LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 1 0
  apply (cancel_mono (Λ[2, 2]).ι).1
  change simplicialJoinInr twoPoints.{u + 1} (Δ[0] : SSet.{u + 1}) ≫
      (simplicialJoinBifunctor.map (twoPointsBoundaryIso.hom ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
        (LeanFormalizations.Quasicategories.suffixPointJoinBoundaryIso 0).hom) ≫
      (Λ[2, 2]).ι = _
  simp only [Category.assoc]
  rw [diag5_hSuf,
    ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality, Category.id_comp,
    ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality, Category.id_comp,
    horn.ι_ι, hInr10]
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t; rfl

private theorem diag5_ΦDiag_inr :
    simplicialJoinInr (simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints.{u + 1})
      (Δ[0] : SSet.{u + 1}) ≫ diag5ΦDiag.{u} =
    SSet.const (ComposableArrows.mk₀ Diag5.vT) := by
  apply nerve_hom_ext_of_preorder; intro x
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases i
  have hFactor : simplicialJoinInr (simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints.{u + 1})
      (Δ[0] : SSet.{u + 1}) ≫ diag5ΦDiag.{u} =
      simplicialJoinInr (Δ[1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ SSet.horn₂₂.ι₀₂) ≫
        joinIntervalHorn22ToDiag5.{u} := by
    dsimp only [diag5ΦDiag]
    have hMapInr : simplicialJoinBifunctor.map
        (simplicialJoinInr (Δ[1] : SSet.{u + 1}) twoPoints.{u + 1} ×ₘ
          𝟙 (Δ[0] : SSet.{u + 1})) ≫
        (simplicialJoinAssociator (Δ[1] : SSet.{u + 1}) twoPoints.{u + 1}
          (Δ[0] : SSet.{u + 1})).hom =
        simplicialJoinInr (Δ[1] : SSet.{u + 1})
          (simplicialJoin twoPoints.{u + 1} (Δ[0] : SSet.{u + 1})) :=
      LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator _ _ _
    have hAssocInr : simplicialJoinInr (simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints.{u + 1})
        (Δ[0] : SSet.{u + 1}) ≫
        (simplicialJoinAssociator (Δ[1] : SSet.{u + 1}) twoPoints.{u + 1}
          (Δ[0] : SSet.{u + 1})).hom =
        simplicialJoinInr twoPoints.{u + 1} (Δ[0] : SSet.{u + 1}) ≫
          simplicialJoinInr (Δ[1] : SSet.{u + 1})
            (simplicialJoin twoPoints.{u + 1} (Δ[0] : SSet.{u + 1})) := by
      rw [← hMapInr, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
    rw [← Category.assoc (simplicialJoinInr _ _), hAssocInr,
      Category.assoc, ← Category.assoc (simplicialJoinInr (Δ[1] : SSet.{u + 1}) _),
      simplicialJoinInr_naturality, ← Category.assoc (simplicialJoinInr twoPoints _),
      ← Category.assoc (simplicialJoinInr twoPoints _) diag5E1.hom, diag5_inr_e1]
    have hL : simplicialJoinInr (Δ[1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ SSet.horn₂₂.ι₀₂) =
        (stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₂.ι₀₂) ≫
          simplicialJoinInr (Δ[1] : SSet.{u + 1}) (Λ[2, 2] : SSet.{u + 1}) := by
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
        simplicialJoinInr_naturality, ← Category.assoc]
    rw [← Category.assoc, ← hL, Category.assoc, Category.assoc, Category.assoc]
  have hVal := congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ nerve Diag5.{u} ↦
    (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0) hFactor
  change ((simplicialJoinInr (simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints.{u + 1})
      (Δ[0] : SSet.{u + 1}) ≫ diag5ΦDiag.{u}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0 =
    Diag5.vT
  rw [hVal, ι₀₂_joinIntervalHorn22ToDiag5]
  have hPt : ((simplicialJoinInr (Δ[1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
      (simplicialJoinStdIso.{u + 1} 1 1).hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
      stdSimplex.obj₀Equiv.symm (3 : Fin 4) := by
    have hInr11 : simplicialJoinInr (Δ[1] : SSet.{u + 1}) Δ[1] ≫
        (simplicialJoinStdIso.{u + 1} 1 1).hom = _ :=
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 1 1
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hInr11]
    rfl
  change ((stdSimplexToNerveDiag5 diag5LeftOrderHom.{u}).app (op ⦋0⦌)
    ((simplicialJoinInr (Δ[1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
      (simplicialJoinStdIso.{u + 1} 1 1).hom).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0))).obj 0 = Diag5.vT
  rw [hPt]
  dsimp only [stdSimplexToNerveDiag5]
  rw [nerveMapOfMonotone_vertex]
  rfl

private theorem diag5_pullbackAssoc (f : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) :
    diag5Iso0.{u}.inv ≫
      simplicialJoinBifunctor.map
        (simplicialJoinBifunctor.map (f ×ₘ 𝟙 twoPoints.{u + 1}) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
      diag5ΦDiag.{u} =
    simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Λ[2, 2] : SSet.{u + 1})) ≫
      joinIntervalHorn22ToDiag5.{u} := by
  have hNat : simplicialJoinBifunctor.map
      (simplicialJoinBifunctor.map (f ×ₘ 𝟙 twoPoints.{u + 1}) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
      (simplicialJoinAssociator (Δ[1] : SSet.{u + 1}) twoPoints.{u + 1}
        (Δ[0] : SSet.{u + 1})).hom =
      (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1}
        (Δ[0] : SSet.{u + 1})).hom ≫
      simplicialJoinBifunctor.map (f ×ₘ 𝟙 (simplicialJoin twoPoints.{u + 1} (Δ[0] : SSet.{u + 1}))) := by
    have h := LeanFormalizations.Quasicategories.simplicialJoinAssociator_naturality f
      (𝟙 twoPoints.{u + 1}) (𝟙 (Δ[0] : SSet.{u + 1}))
    rw [← prod_id, CategoryTheory.Functor.map_id] at h
    exact h
  have hAssocInv : (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1}
      (Δ[0] : SSet.{u + 1})).inv ≫
      (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1}
        (Δ[0] : SSet.{u + 1})).hom = 𝟙 _ := Iso.inv_hom_id _
  have hM : (simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[0] : SSet.{u + 1})).prod diag5E1.{u})).inv ≫
      simplicialJoinBifunctor.map (f ×ₘ 𝟙 (simplicialJoin twoPoints.{u + 1} (Δ[0] : SSet.{u + 1}))) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ diag5E1.{u}.hom) =
      simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Λ[2, 2] : SSet.{u + 1})) := by
    simp only [Functor.mapIso_inv, Iso.prod_inv, Iso.refl_inv, ← Functor.map_comp, prod_comp,
      Category.id_comp, Category.comp_id, Iso.inv_hom_id]
  calc
    diag5Iso0.{u}.inv ≫
        simplicialJoinBifunctor.map
          (simplicialJoinBifunctor.map (f ×ₘ 𝟙 twoPoints.{u + 1}) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
        diag5ΦDiag.{u}
      = (simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[0] : SSet.{u + 1})).prod diag5E1.{u})).inv ≫
          ((simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1}
              (Δ[0] : SSet.{u + 1})).inv ≫
            (simplicialJoinBifunctor.map
              (simplicialJoinBifunctor.map (f ×ₘ 𝟙 twoPoints.{u + 1}) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
            (simplicialJoinAssociator (Δ[1] : SSet.{u + 1}) twoPoints.{u + 1}
              (Δ[0] : SSet.{u + 1})).hom)) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ diag5E1.{u}.hom) ≫
          joinIntervalHorn22ToDiag5.{u} := by
        dsimp only [diag5Iso0, diag5ΦDiag]; simp only [Iso.trans_inv, Category.assoc]
    _ = ((simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[0] : SSet.{u + 1})).prod diag5E1.{u})).inv ≫
          simplicialJoinBifunctor.map (f ×ₘ 𝟙 (simplicialJoin twoPoints.{u + 1} (Δ[0] : SSet.{u + 1}))) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ diag5E1.{u}.hom)) ≫
          joinIntervalHorn22ToDiag5.{u} := by
        rw [hNat, ← Category.assoc (simplicialJoinAssociator _ _ _).inv, hAssocInv,
          Category.id_comp]
        simp only [Category.assoc]
    _ = simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Λ[2, 2] : SSet.{u + 1})) ≫
          joinIntervalHorn22ToDiag5.{u} := by rw [hM]

private theorem diag5_stdJoinFace (j : Fin 2) :
    (simplicialJoinStdIso.{u + 1} 0 1).inv ≫
      simplicialJoinBifunctor.map (stdSimplex.δ j ×ₘ 𝟙 (Δ[1] : SSet.{u + 1})) ≫
      (simplicialJoinStdIso.{u + 1} 1 1).hom =
    stdSimplex.δ (if j = 0 then (0 : Fin 4) else (1 : Fin 4)) := by
  rw [Iso.inv_comp_eq]
  have h := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u + 1}
    (SimplexCategory.δ j) (𝟙 ⦋1⦌)
  change simplicialJoinBifunctor.map (stdSimplex.δ j ×ₘ 𝟙 Δ[1]) ≫
      (simplicialJoinStdIso.{u + 1} 1 1).hom =
    (simplicialJoinStdIso.{u + 1} 0 1).hom ≫
      stdSimplex.δ (if j = 0 then (0 : Fin 4) else (1 : Fin 4))
  rw [show (𝟙 (Δ[1] : SSet.{u + 1})) = stdSimplex.map (𝟙 ⦋1⦌) from (stdSimplex.map_id ⦋1⦌).symm]
  refine h.trans ?_
  congr 1; apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t
  fin_cases j <;> fin_cases t <;> rfl

set_option maxHeartbeats 600000 in
private theorem diag5_source_nerve_eq {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (p : X ⟶ Y) [Fibration p] :
    diag5Iso0.{u}.inv ≫
      simplicialJoinBifunctor.map
        (simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 twoPoints.{u + 1}) ×ₘ
          𝟙 (Δ[0] : SSet.{u + 1})) ≫ diag5ΦDiag.{u} ≫ nerveMapOfFunctor (diag5Functor p) =
    diag5Iso0.{u}.inv ≫
      simplicialJoinBifunctor.map
        (stdSimplex.isTerminalObj₀.from (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1}) ×ₘ
          𝟙 (Δ[0] : SSet.{u + 1})) ≫
        (simplicialJoinStdIso.{u + 1} 0 0).hom ≫ diag5E0T.{u} ≫
        nerveMapOfFunctor (diag5Functor p) := by
  let bdVertex (j : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ (∂Δ[1] : SSet.{u + 1}) :=
    Subcomplex.lift (stdSimplex.δ j) (by
      rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff,
        SSet.boundary_obj_eq_univ 0 1]
      trivial)
  have hBase1 : simplicialJoinInl (Δ[1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
      (simplicialJoinStdIso.{u + 1} 1 0).hom = stdSimplex.δ (2 : Fin 3) :=
    LeanFormalizations.Quasicategories.suffixPointJoinStdIso_base 1
  have hInl01 : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) ≫
      (simplicialJoinStdIso.{u + 1} 0 1).hom = _ :=
    LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 1
  have hInr01 : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) ≫
      (simplicialJoinStdIso.{u + 1} 0 1).hom = _ :=
    LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 1
  have hInl00 : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
      (simplicialJoinStdIso.{u + 1} 0 0).hom = _ :=
    LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0
  have hInr00 : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
      (simplicialJoinStdIso.{u + 1} 0 0).hom = _ :=
    LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0
  have hInlE1 (j : Fin 2) :
      (bdVertex j ≫ twoPointsBoundaryIso.inv) ≫
        simplicialJoinInl twoPoints.{u + 1} (Δ[0] : SSet.{u + 1}) ≫ diag5E1.{u}.hom ≫ (Λ[2, 2]).ι =
      stdSimplex.δ j ≫ stdSimplex.δ (2 : Fin 3) := by
    change (bdVertex j ≫ twoPointsBoundaryIso.inv) ≫
        simplicialJoinInl twoPoints.{u + 1} (Δ[0] : SSet.{u + 1}) ≫
        (simplicialJoinBifunctor.map (twoPointsBoundaryIso.hom ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
          (LeanFormalizations.Quasicategories.suffixPointJoinBoundaryIso 0).hom) ≫
        (Λ[2, 2]).ι = _
    simp only [Category.assoc]
    rw [diag5_hSuf,
      ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
      ← Category.assoc twoPointsBoundaryIso.inv, Iso.inv_hom_id_assoc,
      ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
      Category.assoc, hBase1, ← Category.assoc, Subcomplex.lift_ι]
  have hInlA0 : simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1})
      (Δ[0] : SSet.{u + 1}) ≫
      (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1}
        (Δ[0] : SSet.{u + 1})).hom =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
        simplicialJoinInl twoPoints.{u + 1} (Δ[0] : SSet.{u + 1})) :=
    LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator _ _ _
  have hMapInr0 : simplicialJoinBifunctor.map
      (simplicialJoinInr (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1} ×ₘ
        𝟙 (Δ[0] : SSet.{u + 1})) ≫
      (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1}
        (Δ[0] : SSet.{u + 1})).hom =
      simplicialJoinInr (Δ[0] : SSet.{u + 1})
        (simplicialJoin twoPoints.{u + 1} (Δ[0] : SSet.{u + 1})) :=
    LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator _ _ _
  have hLeg (ι : (Δ[1] : SSet.{u + 1}) ⟶ (Λ[2, 2] : SSet.{u + 1}))
      (j0 : Fin 2)
      (hι0 : stdSimplex.δ (1 : Fin 2) ≫ ι ≫ (Λ[2, 2]).ι =
        stdSimplex.δ j0 ≫ stdSimplex.δ (2 : Fin 3))
      (hι1 : stdSimplex.δ (0 : Fin 2) ≫ ι ≫ (Λ[2, 2]).ι =
        stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₂.ι₀₂ ≫ (Λ[2, 2]).ι)
      (cMid : Diag5.{u}) (hcMid : cMid = .vL ∨ cMid = .vR)
      (fMid : Fin 4 →o Diag5.{u})
      (hfMid : ∀ k : Fin 4, fMid k =
        if k = 0 then .v0 else if k = 1 then .v1 else if k = 2 then cMid else .vT)
      (hι : simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ ι) ≫
          joinIntervalHorn22ToDiag5.{u} =
        (simplicialJoinStdIso.{u + 1} 1 1).hom ≫ stdSimplexToNerveDiag5 fMid) :
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
        diag5Iso0.{u}.inv ≫
        simplicialJoinBifunctor.map
          (simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 twoPoints.{u + 1}) ×ₘ
            𝟙 (Δ[0] : SSet.{u + 1})) ≫ diag5ΦDiag.{u} ≫ nerveMapOfFunctor (diag5Functor p) =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
        diag5Iso0.{u}.inv ≫
        simplicialJoinBifunctor.map
          (stdSimplex.isTerminalObj₀.from (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1}) ×ₘ
            𝟙 (Δ[0] : SSet.{u + 1})) ≫
          (simplicialJoinStdIso.{u + 1} 0 0).hom ≫ diag5E0T.{u} ≫
          nerveMapOfFunctor (diag5Functor p) := by
    have hLHS1 := congrArg (· ≫ nerveMapOfFunctor (diag5Functor p))
      (diag5_pullbackAssoc.{u} (stdSimplex.δ (1 : Fin 2)))
    simp only [Category.assoc] at hLHS1
    rw [hLHS1]
    apply (cancel_epi (simplicialJoinStdIso.{u + 1} 0 1).inv).1
    apply SSet.yonedaEquiv.injective
    have hL2 : (simplicialJoinStdIso.{u + 1} 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u + 1})) ≫
        joinIntervalHorn22ToDiag5.{u} =
        stdSimplexToNerveDiag5 ⟨fun i ↦
          if i = 0 then .v0 else if i = 1 then cMid else .vT,
          fun a b h ↦ by
            rcases hcMid with rfl | rfl <;> fin_cases a <;> fin_cases b <;> trivial⟩ := by
      have hComm : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u + 1})) =
          simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[1] : SSet.{u + 1})) ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ ι) := by
        simp only [← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
      have hStep : (simplicialJoinStdIso.{u + 1} 0 1).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u + 1})) ≫
          joinIntervalHorn22ToDiag5.{u} =
          stdSimplex.δ (1 : Fin 4) ≫ stdSimplexToNerveDiag5 fMid := by
        calc
          (simplicialJoinStdIso.{u + 1} 0 1).inv ≫
              simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
              simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u + 1})) ≫
              joinIntervalHorn22ToDiag5.{u}
            = (simplicialJoinStdIso.{u + 1} 0 1).inv ≫
                (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
                  simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u + 1}))) ≫
                joinIntervalHorn22ToDiag5.{u} := by simp only [Category.assoc]
          _ = (simplicialJoinStdIso.{u + 1} 0 1).inv ≫
                simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[1] : SSet.{u + 1})) ≫
                simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ ι) ≫
                joinIntervalHorn22ToDiag5.{u} := by rw [hComm, Category.assoc]
          _ = ((simplicialJoinStdIso.{u + 1} 0 1).inv ≫
                simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[1] : SSet.{u + 1})) ≫
                (simplicialJoinStdIso.{u + 1} 1 1).hom) ≫
                stdSimplexToNerveDiag5 fMid := by
              rw [hι]; simp only [Category.assoc]
          _ = _ := by rw [diag5_stdJoinFace (1 : Fin 2)]; rfl
      rw [hStep]
      apply nerve_hom_ext_of_preorder; intro x
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
      change ((stdSimplexToNerveDiag5 fMid).app (op ⦋0⦌) _).obj 0 = _
      dsimp only [stdSimplexToNerveDiag5]
      rw [nerveMapOfMonotone_vertex, nerveMapOfMonotone_vertex]
      fin_cases i <;> exact hfMid _
    have hR2 : (simplicialJoinStdIso.{u + 1} 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
        diag5Iso0.{u}.inv ≫
        simplicialJoinBifunctor.map
          (stdSimplex.isTerminalObj₀.from (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1}) ×ₘ
            𝟙 (Δ[0] : SSet.{u + 1})) ≫
          (simplicialJoinStdIso.{u + 1} 0 0).hom ≫ diag5E0T.{u} =
        stdSimplexToNerveDiag5 ⟨fun i ↦ if i = 2 then .vT else .v0,
          fun a b h ↦ by fin_cases a <;> fin_cases b <;> trivial⟩ := by
      apply nerve_hom_ext_of_preorder; intro x
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
      have hV (k : Fin 3) :
          ((simplicialJoinStdIso.{u + 1} 0 1).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
            diag5Iso0.{u}.inv ≫
            simplicialJoinBifunctor.map
              (stdSimplex.isTerminalObj₀.from
                  (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1}) ×ₘ
                𝟙 (Δ[0] : SSet.{u + 1})) ≫
              (simplicialJoinStdIso.{u + 1} 0 0).hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k) =
          stdSimplex.obj₀Equiv.symm (if k = 2 then (1 : Fin 2) else 0) := by
        fin_cases k
        · have h0 : stdSimplex.obj₀Equiv.symm (0 : Fin 3) =
              (simplicialJoinStdIso.{u + 1} 0 1).hom.app (op ⦋0⦌)
                ((simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[1]).app (op ⦋0⦌)
                  (stdSimplex.obj₀Equiv.symm 0)) := by
            rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hInl01]; rfl
          have hTr : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) ≫
              simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
              diag5Iso0.{u}.inv ≫
              simplicialJoinBifunctor.map
                (stdSimplex.isTerminalObj₀.from _ ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
              (simplicialJoinStdIso.{u + 1} 0 0).hom = stdSimplex.δ (1 : Fin 2) := by
            rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
            dsimp only [diag5Iso0]
            have hAssocInl : simplicialJoinInl (Δ[0] : SSet.{u + 1})
                (simplicialJoin twoPoints.{u + 1} (Δ[0] : SSet.{u + 1})) ≫
                (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1}
                  (Δ[0] : SSet.{u + 1})).inv =
                simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1} ≫
                  simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1})
                    (Δ[0] : SSet.{u + 1}) := by
              rw [Iso.comp_inv_eq, Category.assoc, hInlA0, simplicialJoinInl_naturality,
                Category.id_comp]
            rw [Iso.trans_inv, Functor.mapIso_inv, Iso.prod_inv, Iso.refl_inv,
              ← Category.assoc (simplicialJoinInl _ _),
              ← Category.assoc (simplicialJoinInl _ _),
              simplicialJoinInl_naturality, Category.id_comp]
            erw [hAssocInl]
            rw [Category.assoc (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1}),
              ← Category.assoc (simplicialJoinInl _ (Δ[0] : SSet.{u + 1})),
              simplicialJoinInl_naturality, Category.assoc, hInl00]
            have hTerm : simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1} ≫
                stdSimplex.isTerminalObj₀.from _ = 𝟙 (Δ[0] : SSet.{u + 1}) :=
              stdSimplex.isTerminalObj₀.hom_ext _ _
            rw [← Category.assoc, hTerm, Category.id_comp]
            apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t; rfl
          change ((simplicialJoinStdIso.{u + 1} 0 1).inv ≫ _).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) = _
          rw [h0]
          have hCancel := ConcreteCategory.congr_hom (NatTrans.congr_app
            (simplicialJoinStdIso.{u + 1} 0 1).hom_inv_id (op ⦋0⦌))
            ((simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[1]).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0))
          simp only [NatTrans.comp_app, NatTrans.id_app, ConcreteCategory.comp_apply,
            ConcreteCategory.id_apply] at hCancel ⊢
          rw [hCancel]
          have hTrApp := ConcreteCategory.congr_hom (NatTrans.congr_app hTr (op ⦋0⦌))
            (stdSimplex.obj₀Equiv.symm 0)
          simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hTrApp
          rw [hTrApp]; rfl
        · have h1 : stdSimplex.obj₀Equiv.symm (1 : Fin 3) =
              (simplicialJoinStdIso.{u + 1} 0 1).hom.app (op ⦋0⦌)
                ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[1]).app (op ⦋0⦌)
                  ((stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) := by
            rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hInr01]; rfl
          have hw : stdSimplex.δ (1 : Fin 2) ≫ ι ≫ diag5E1.{u}.inv =
              (bdVertex j0 ≫ twoPointsBoundaryIso.inv) ≫
                simplicialJoinInl twoPoints.{u + 1} (Δ[0] : SSet.{u + 1}) := by
            rw [← Category.assoc, Iso.comp_inv_eq]
            apply (cancel_mono (Λ[2, 2]).ι).1
            simpa only [Category.assoc] using hι0.trans (hInlE1 j0).symm
          have hTr : stdSimplex.δ (1 : Fin 2) ≫
              simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) ≫
              simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
              diag5Iso0.{u}.inv ≫
              simplicialJoinBifunctor.map
                (stdSimplex.isTerminalObj₀.from _ ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
              (simplicialJoinStdIso.{u + 1} 0 0).hom = stdSimplex.δ (1 : Fin 2) := by
            dsimp only [diag5Iso0]
            rw [Iso.trans_inv, Functor.mapIso_inv, Iso.prod_inv, Iso.refl_inv]
            have hInrInl : simplicialJoinInl twoPoints.{u + 1} (Δ[0] : SSet.{u + 1}) ≫
                simplicialJoinInr (Δ[0] : SSet.{u + 1})
                  (simplicialJoin twoPoints.{u + 1} (Δ[0] : SSet.{u + 1})) ≫
                (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1}
                  (Δ[0] : SSet.{u + 1})).inv =
                simplicialJoinInr (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1} ≫
                  simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1})
                    (Δ[0] : SSet.{u + 1}) := by
              rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc, hInlA0,
                simplicialJoinInr_naturality]
            have hStep1 : stdSimplex.δ (1 : Fin 2) ≫
                simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) ≫
                simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
                simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ diag5E1.{u}.inv) =
                (stdSimplex.δ (1 : Fin 2) ≫ ι ≫ diag5E1.{u}.inv) ≫
                  simplicialJoinInr (Δ[0] : SSet.{u + 1})
                    (simplicialJoin twoPoints.{u + 1} (Δ[0] : SSet.{u + 1})) := by
              rw [← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality,
                Category.assoc ι, simplicialJoinInr_naturality,
                ← Category.assoc (stdSimplex.δ 1), ← Category.assoc (stdSimplex.δ 1 ≫ ι),
                Category.assoc (stdSimplex.δ 1) ι]
            have hTerm : ((bdVertex j0 ≫ twoPointsBoundaryIso.inv) ≫
                simplicialJoinInr (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1}) ≫
                stdSimplex.isTerminalObj₀.from _ = 𝟙 (Δ[0] : SSet.{u + 1}) :=
              stdSimplex.isTerminalObj₀.hom_ext _ _
            calc
              stdSimplex.δ (1 : Fin 2) ≫
                simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) ≫
                simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
                (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ diag5E1.{u}.inv) ≫
                  (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1}
                    (Δ[0] : SSet.{u + 1})).inv) ≫
                simplicialJoinBifunctor.map
                  (stdSimplex.isTerminalObj₀.from _ ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
                (simplicialJoinStdIso.{u + 1} 0 0).hom
                = (stdSimplex.δ (1 : Fin 2) ≫
                    simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) ≫
                    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
                    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ diag5E1.{u}.inv)) ≫
                  (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1}
                    (Δ[0] : SSet.{u + 1})).inv ≫
                  simplicialJoinBifunctor.map
                    (stdSimplex.isTerminalObj₀.from _ ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
                  (simplicialJoinStdIso.{u + 1} 0 0).hom := by
                    simp only [Category.assoc]
              _ = ((bdVertex j0 ≫ twoPointsBoundaryIso.inv) ≫
                    simplicialJoinInl twoPoints.{u + 1} (Δ[0] : SSet.{u + 1}) ≫
                    simplicialJoinInr (Δ[0] : SSet.{u + 1})
                      (simplicialJoin twoPoints.{u + 1} (Δ[0] : SSet.{u + 1})) ≫
                    (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1}
                      (Δ[0] : SSet.{u + 1})).inv) ≫
                  simplicialJoinBifunctor.map
                    (stdSimplex.isTerminalObj₀.from _ ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
                  (simplicialJoinStdIso.{u + 1} 0 0).hom := by
                    erw [hStep1, hw]; simp only [Category.assoc]
              _ = ((bdVertex j0 ≫ twoPointsBoundaryIso.inv) ≫
                    simplicialJoinInr (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1}) ≫
                  simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1})
                    (Δ[0] : SSet.{u + 1}) ≫
                  simplicialJoinBifunctor.map
                    (stdSimplex.isTerminalObj₀.from _ ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
                  (simplicialJoinStdIso.{u + 1} 0 0).hom := by
                    erw [hInrInl]; simp only [Category.assoc]; rfl
              _ = stdSimplex.δ (1 : Fin 2) := by
                    rw [← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
                      ← Category.assoc, ← Category.assoc, hTerm, Category.id_comp, hInl00]
                    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t; rfl
          change ((simplicialJoinStdIso.{u + 1} 0 1).inv ≫ _).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) = _
          rw [h1]
          have hCancel := ConcreteCategory.congr_hom (NatTrans.congr_app
            (simplicialJoinStdIso.{u + 1} 0 1).hom_inv_id (op ⦋0⦌))
            ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[1]).app (op ⦋0⦌)
              ((stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
          simp only [NatTrans.comp_app, NatTrans.id_app, ConcreteCategory.comp_apply,
            ConcreteCategory.id_apply] at hCancel ⊢
          rw [hCancel]
          have hTrApp := ConcreteCategory.congr_hom (NatTrans.congr_app hTr (op ⦋0⦌))
            (stdSimplex.obj₀Equiv.symm 0)
          simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hTrApp
          rw [hTrApp]; rfl
        · have h2 : stdSimplex.obj₀Equiv.symm (2 : Fin 3) =
              (simplicialJoinStdIso.{u + 1} 0 1).hom.app (op ⦋0⦌)
                ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[1]).app (op ⦋0⦌)
                  ((stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) := by
            rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hInr01]; rfl
          have hInr1 : stdSimplex.δ (0 : Fin 2) ≫ ι ≫ diag5E1.{u}.inv =
              simplicialJoinInr twoPoints.{u + 1} (Δ[0] : SSet.{u + 1}) := by
            rw [← Category.assoc, Iso.comp_inv_eq]
            apply (cancel_mono (Λ[2, 2]).ι).1
            simpa only [Category.assoc] using hι1.trans (congrArg (· ≫ (Λ[2, 2]).ι) diag5_inr_e1.symm)
          have hTr : stdSimplex.δ (0 : Fin 2) ≫
              simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) ≫
              simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
              diag5Iso0.{u}.inv ≫
              simplicialJoinBifunctor.map
                (stdSimplex.isTerminalObj₀.from _ ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
              (simplicialJoinStdIso.{u + 1} 0 0).hom = stdSimplex.δ (0 : Fin 2) := by
            dsimp only [diag5Iso0]
            rw [Iso.trans_inv, Functor.mapIso_inv, Iso.prod_inv, Iso.refl_inv]
            have hInrInr : simplicialJoinInr twoPoints.{u + 1} (Δ[0] : SSet.{u + 1}) ≫
                simplicialJoinInr (Δ[0] : SSet.{u + 1})
                  (simplicialJoin twoPoints.{u + 1} (Δ[0] : SSet.{u + 1})) ≫
                (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1}
                  (Δ[0] : SSet.{u + 1})).inv =
                simplicialJoinInr (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1})
                  (Δ[0] : SSet.{u + 1}) := by
              rw [← Category.assoc, Iso.comp_inv_eq, ← hMapInr0, ← Category.assoc,
                simplicialJoinInr_naturality, Category.id_comp]
            have hStep1 : stdSimplex.δ (0 : Fin 2) ≫
                simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) ≫
                simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
                simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ diag5E1.{u}.inv) =
                (stdSimplex.δ (0 : Fin 2) ≫ ι ≫ diag5E1.{u}.inv) ≫
                  simplicialJoinInr (Δ[0] : SSet.{u + 1})
                    (simplicialJoin twoPoints.{u + 1} (Δ[0] : SSet.{u + 1})) := by
              rw [← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality,
                Category.assoc ι, simplicialJoinInr_naturality,
                ← Category.assoc (stdSimplex.δ 0), ← Category.assoc (stdSimplex.δ 0 ≫ ι),
                Category.assoc (stdSimplex.δ 0) ι]
            calc
              stdSimplex.δ (0 : Fin 2) ≫
                simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) ≫
                simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
                (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ diag5E1.{u}.inv) ≫
                  (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1}
                    (Δ[0] : SSet.{u + 1})).inv) ≫
                simplicialJoinBifunctor.map
                  (stdSimplex.isTerminalObj₀.from _ ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
                (simplicialJoinStdIso.{u + 1} 0 0).hom
                = (stdSimplex.δ (0 : Fin 2) ≫
                    simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) ≫
                    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
                    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ diag5E1.{u}.inv)) ≫
                  (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1}
                    (Δ[0] : SSet.{u + 1})).inv ≫
                  simplicialJoinBifunctor.map
                    (stdSimplex.isTerminalObj₀.from _ ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
                  (simplicialJoinStdIso.{u + 1} 0 0).hom := by
                    simp only [Category.assoc]
              _ = ((stdSimplex.δ (0 : Fin 2) ≫ ι ≫ diag5E1.{u}.inv) ≫
                    simplicialJoinInr (Δ[0] : SSet.{u + 1})
                      (simplicialJoin twoPoints.{u + 1} (Δ[0] : SSet.{u + 1})) ≫
                    (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1}
                      (Δ[0] : SSet.{u + 1})).inv) ≫
                  simplicialJoinBifunctor.map
                    (stdSimplex.isTerminalObj₀.from _ ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
                  (simplicialJoinStdIso.{u + 1} 0 0).hom := by
                    erw [hStep1]; simp only [Category.assoc]
              _ = simplicialJoinInr (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1})
                    (Δ[0] : SSet.{u + 1}) ≫
                  simplicialJoinBifunctor.map
                    (stdSimplex.isTerminalObj₀.from _ ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
                  (simplicialJoinStdIso.{u + 1} 0 0).hom := by
                    erw [hInr1, hInrInr]; rfl
              _ = stdSimplex.δ (0 : Fin 2) := by
                    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, hInr00]
                    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t; rfl
          change ((simplicialJoinStdIso.{u + 1} 0 1).inv ≫ _).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) = _
          rw [h2]
          have hCancel := ConcreteCategory.congr_hom (NatTrans.congr_app
            (simplicialJoinStdIso.{u + 1} 0 1).hom_inv_id (op ⦋0⦌))
            ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[1]).app (op ⦋0⦌)
              ((stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
          simp only [NatTrans.comp_app, NatTrans.id_app, ConcreteCategory.comp_apply,
            ConcreteCategory.id_apply] at hCancel ⊢
          rw [hCancel]
          have hTrApp := ConcreteCategory.congr_hom (NatTrans.congr_app hTr (op ⦋0⦌))
            (stdSimplex.obj₀Equiv.symm 0)
          simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hTrApp
          rw [hTrApp]; rfl
      change (diag5E0T.{u}.app (op ⦋0⦌)
        (((simplicialJoinStdIso.{u + 1} 0 1).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
          diag5Iso0.{u}.inv ≫
          simplicialJoinBifunctor.map
            (stdSimplex.isTerminalObj₀.from
                (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1}) ×ₘ
              𝟙 (Δ[0] : SSet.{u + 1})) ≫
          (simplicialJoinStdIso.{u + 1} 0 0).hom).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm i))).obj 0 = _
      rw [hV i]
      dsimp only [diag5E0T, stdSimplexToNerveDiag5]
      rw [nerveMapOfMonotone_vertex, nerveMapOfMonotone_vertex]
      fin_cases i <;> rfl
    have hL2' := congrArg (· ≫ nerveMapOfFunctor (diag5Functor p)) hL2
    have hR2' := congrArg (· ≫ nerveMapOfFunctor (diag5Functor p)) hR2
    simp only [Category.assoc] at hL2' hR2'
    rw [hL2', hR2', SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    refine ComposableArrows.ext (fun k ↦ by
      rcases hcMid with rfl | rfl <;> fin_cases k <;>
        exact ObjectProperty.FullSubcategory.ext rfl)
      fun a ha ↦ ?_
    change a < 2 at ha
    have ha' : a = 0 ∨ a = 1 := by omega
    rcases hcMid with rfl | rfl <;> rcases ha' with rfl | rfl <;>
      exact ObjectProperty.hom_ext _ rfl
  refine (isPushout_simplicialJoin_horn22 (Δ[0] : SSet.{u + 1})).hom_ext ?_ ?_
  · exact hLeg SSet.horn₂₂.ι₀₂ 1
      (by rw [horn.ι_ι]; apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t; rfl)
      rfl .vL (Or.inl rfl) diag5LeftOrderHom.{u} (fun _ ↦ rfl) ι₀₂_joinIntervalHorn22ToDiag5
  · exact hLeg SSet.horn₂₂.ι₁₂ 0
      (by rw [horn.ι_ι]; apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t; rfl)
      (by rw [horn.ι_ι, horn.ι_ι]; apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t; rfl)
      .vR (Or.inr rfl) diag5RightOrderHom.{u} (fun _ ↦ rfl) ι₁₂_joinIntervalHorn22ToDiag5

private theorem diag5_strictKanDiagramNerve {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (p : X ⟶ Y) [Fibration p] :
    haveI : (pullback p p).KanComplex := kanComplex_of_isPullback (IsPullback.of_hasPullback p p)
    strictKanDiagramNerve
        (strictSquareDiagram (pullback.fst p p) (pullback.snd p p) p p pullback.condition)
        (strictSquareDiagram_kanComplex _ _ _ _ _) =
      squareNerveLower.{u} ≫ nerveMap diag5SqToDiag.{u} ≫
        nerveMapOfFunctor (diag5Functor p) ≫ ordinaryToSimplicialNerve KanCat.{u} := by
  have : (pullback p p).KanComplex := kanComplex_of_isPullback (IsPullback.of_hasPullback p p)
  let H := strictSquareDiagram (pullback.fst p p) (pullback.snd p p) p p pullback.condition
  let hH := strictSquareDiagram_kanComplex (pullback.fst p p) (pullback.snd p p) p p
    pullback.condition
  rw [strictKanDiagramNerve, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ ordinaryToSimplicialNerve KanCat.{u}) ?_
  have hObj (a : SquarePoset.{u}) :
      (strictKanDiagram H hH).obj a =
        (diag5Functor p).obj (diag5SqToDiag.obj (squarePosetUp.obj a)) := by
    rcases a with ⟨⟨a1, a2⟩⟩
    fin_cases a1 <;> fin_cases a2 <;>
      exact ObjectProperty.FullSubcategory.ext (by
        dsimp only [strictKanDiagram, H, strictSquareDiagram, squarePosetDiagram,
          diag5Functor, diag5SqToDiag, squarePosetUp]; rfl)
  have hEqHom : ∀ {A B : KanCat.{u}} (h : A = B),
      (eqToHom h).hom = eqToHom (congrArg ObjectProperty.FullSubcategory.obj h) := by
    intro A B h; subst h; rfl
  have hMap {a b : SquarePoset.{u}} (f : a ⟶ b) :
      (strictKanDiagram H hH).map f =
        eqToHom (hObj a) ≫ (diag5Functor p).map (diag5SqToDiag.map (squarePosetUp.map f)) ≫
          eqToHom (hObj b).symm := by
    rcases a with ⟨⟨a1, a2⟩⟩; rcases b with ⟨⟨b1, b2⟩⟩
    have hxy : (a1, a2) ≤ (b1, b2) := ULift.up_le.1 (leOfHom f)
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
      first
      | exact absurd hxy (by decide)
      | exact ObjectProperty.hom_ext _ (by simp [strictKanDiagram, H, strictSquareDiagram,
          squarePosetDiagram, diag5Functor, diag5SqToDiag, squarePosetUp, pullback.condition])
  apply SSet.hom_ext; intro r; apply ConcreteCategory.hom_ext; rintro ⟨σ⟩
  exact ComposableArrows.ext (fun i ↦ hObj (σ.obj i)) (fun i hi ↦ hMap (σ.map' i (i + 1)))

private theorem diag5_target_eq :
    simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u + 1})) ≫
      joinIntervalHorn22ToDiag5.{u} =
    liftedSquareConeChart.{u} ≫ squareNerveLower.{u} ≫ nerveMap diag5SqToDiag.{u} := by
  have hInl01 : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) ≫
      (simplicialJoinStdIso.{u + 1} 0 1).hom = _ :=
    LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 1
  have hInr01 : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) ≫
      (simplicialJoinStdIso.{u + 1} 0 1).hom = _ :=
    LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 1
  have hSq : liftedSquareConeChart.{u} ≫ squareNerveLower.{u} = squareConeChart.{u + 1} := by
    have h1 := squareChart_eq.{u}
    have h2 := congrArg (horn22LeftConeIsoSquare.hom ≫ · ≫ squareNerveLower.{u}) h1
    rw [← Category.assoc horn22LeftConeIsoSquare.hom, ← Category.assoc horn22LeftConeIsoSquare.hom,
      Iso.hom_inv_id, Category.id_comp, Category.assoc, squareNerveLift_lower, Category.comp_id] at h2
    exact h2
  rw [← Category.assoc (liftedSquareConeChart.{u}), hSq]
  have hLeg (ι : (Δ[1] : SSet.{u + 1}) ⟶ (Λ[2, 2] : SSet.{u + 1}))
      (cMid : Diag5.{u}) (hcMid : cMid = .vL ∨ cMid = .vR)
      (fMid : Fin 4 →o Diag5.{u})
      (hfMid : ∀ k : Fin 4, fMid k =
        if k = 0 then .v0 else if k = 1 then .v1 else if k = 2 then cMid else .vT)
      (hι : simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ ι) ≫
          joinIntervalHorn22ToDiag5.{u} =
        (simplicialJoinStdIso.{u + 1} 1 1).hom ≫ stdSimplexToNerveDiag5 fMid)
      (hMid : (nerveMap diag5SqToDiag.{u}).app (op ⦋0⦌)
          ((ι ≫ horn22IsoNerveCospan.hom ≫ nerveMap cospanPosetInclusion).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0)) = ComposableArrows.mk₀ cMid)
      (hTop : (nerveMap diag5SqToDiag.{u}).app (op ⦋0⦌)
          ((ι ≫ horn22IsoNerveCospan.hom ≫ nerveMap cospanPosetInclusion).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 1)) = ComposableArrows.mk₀ Diag5.vT) :
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u + 1})) ≫
        joinIntervalHorn22ToDiag5.{u} =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
        squareConeChart.{u + 1} ≫ nerveMap diag5SqToDiag.{u} := by
    apply (cancel_epi (simplicialJoinStdIso.{u + 1} 0 1).inv).1
    apply nerve_hom_ext_of_preorder; intro x
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    have hLHS : (simplicialJoinStdIso.{u + 1} 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u + 1})) ≫
        joinIntervalHorn22ToDiag5.{u} =
        stdSimplexToNerveDiag5 ⟨fun k ↦ if k = 0 then .v1 else if k = 1 then cMid else .vT,
          fun a b h ↦ by
            rcases hcMid with rfl | rfl <;> fin_cases a <;> fin_cases b <;> trivial⟩ := by
      have hComm : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u + 1})) =
          simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[1] : SSet.{u + 1})) ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ ι) := by
        simp only [← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
      have hStep : (simplicialJoinStdIso.{u + 1} 0 1).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u + 1})) ≫
          joinIntervalHorn22ToDiag5.{u} =
          stdSimplex.δ (0 : Fin 4) ≫ stdSimplexToNerveDiag5 fMid := by
        calc
          (simplicialJoinStdIso.{u + 1} 0 1).inv ≫
              simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
              simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u + 1})) ≫
              joinIntervalHorn22ToDiag5.{u}
            = (simplicialJoinStdIso.{u + 1} 0 1).inv ≫
                (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
                  simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u + 1}))) ≫
                joinIntervalHorn22ToDiag5.{u} := by simp only [Category.assoc]
          _ = (simplicialJoinStdIso.{u + 1} 0 1).inv ≫
                simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[1] : SSet.{u + 1})) ≫
                simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ ι) ≫
                joinIntervalHorn22ToDiag5.{u} := by rw [hComm, Category.assoc]
          _ = ((simplicialJoinStdIso.{u + 1} 0 1).inv ≫
                simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[1] : SSet.{u + 1})) ≫
                (simplicialJoinStdIso.{u + 1} 1 1).hom) ≫
                stdSimplexToNerveDiag5 fMid := by
              rw [hι]; simp only [Category.assoc]
          _ = _ := by rw [diag5_stdJoinFace (0 : Fin 2)]; rfl
      rw [hStep]
      apply nerve_hom_ext_of_preorder; intro z
      obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
      change ((stdSimplexToNerveDiag5 fMid).app (op ⦋0⦌) _).obj 0 = _
      dsimp only [stdSimplexToNerveDiag5]
      rw [nerveMapOfMonotone_vertex, nerveMapOfMonotone_vertex]
      fin_cases k <;> exact hfMid _
    rw [hLHS]
    dsimp only [stdSimplexToNerveDiag5]
    rw [nerveMapOfMonotone_vertex]
    fin_cases i
    · change _ = ((nerveMap diag5SqToDiag.{u}).app (op ⦋0⦌) _).obj 0
      have h0 : stdSimplex.obj₀Equiv.symm (0 : Fin 3) =
          (simplicialJoinStdIso.{u + 1} 0 1).hom.app (op ⦋0⦌)
            ((simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[1]).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0)) := by
        rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hInl01]; rfl
      have hAp : simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[1] ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
          squareConeChart.{u + 1} = SSet.const (nerveEquiv.symm (⟨(0, 0)⟩ : SquarePoset.{u + 1})) := by
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
        exact squareConeChart_apex.{u + 1}
      change _ = ((nerveMap diag5SqToDiag.{u}).app (op ⦋0⦌)
        (((simplicialJoinStdIso.{u + 1} 0 1).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
          squareConeChart.{u + 1}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 3)))).obj 0
      rw [h0]
      have hC := ConcreteCategory.congr_hom (NatTrans.congr_app
        (simplicialJoinStdIso.{u + 1} 0 1).hom_inv_id (op ⦋0⦌))
        ((simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[1]).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0))
      have hA := ConcreteCategory.congr_hom (NatTrans.congr_app hAp (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 0)
      simp only [NatTrans.comp_app, NatTrans.id_app, ConcreteCategory.comp_apply,
        ConcreteCategory.id_apply] at hC hA ⊢
      rw [hC, hA]; rfl
    · have h1 : stdSimplex.obj₀Equiv.symm (1 : Fin 3) =
          (simplicialJoinStdIso.{u + 1} 0 1).hom.app (op ⦋0⦌)
            ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[1]).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0)) := by
        rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hInr01]; rfl
      have hBs : simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[1] ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
          squareConeChart.{u + 1} =
          ι ≫ horn22IsoNerveCospan.hom ≫ nerveMap cospanPosetInclusion := by
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
        exact congrArg (ι ≫ ·) squareConeChart_base.{u + 1}
      change _ = ((nerveMap diag5SqToDiag.{u}).app (op ⦋0⦌)
        (((simplicialJoinStdIso.{u + 1} 0 1).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
          squareConeChart.{u + 1}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (1 : Fin 3)))).obj 0
      rw [h1]
      have hC := ConcreteCategory.congr_hom (NatTrans.congr_app
        (simplicialJoinStdIso.{u + 1} 0 1).hom_inv_id (op ⦋0⦌))
        ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[1]).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0))
      have hB := ConcreteCategory.congr_hom (NatTrans.congr_app hBs (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 0)
      simp only [NatTrans.comp_app, NatTrans.id_app, ConcreteCategory.comp_apply,
        ConcreteCategory.id_apply] at hC hB ⊢
      rw [hC, hB]
      exact (congrArg (fun c : ComposableArrows Diag5.{u} 0 ↦ c.obj 0) hMid).symm
    · have h2 : stdSimplex.obj₀Equiv.symm (2 : Fin 3) =
          (simplicialJoinStdIso.{u + 1} 0 1).hom.app (op ⦋0⦌)
            ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[1]).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 1)) := by
        rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hInr01]; rfl
      have hBs : simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[1] ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
          squareConeChart.{u + 1} =
          ι ≫ horn22IsoNerveCospan.hom ≫ nerveMap cospanPosetInclusion := by
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
        exact congrArg (ι ≫ ·) squareConeChart_base.{u + 1}
      change _ = ((nerveMap diag5SqToDiag.{u}).app (op ⦋0⦌)
        (((simplicialJoinStdIso.{u + 1} 0 1).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
          squareConeChart.{u + 1}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (2 : Fin 3)))).obj 0
      rw [h2]
      have hC := ConcreteCategory.congr_hom (NatTrans.congr_app
        (simplicialJoinStdIso.{u + 1} 0 1).hom_inv_id (op ⦋0⦌))
        ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[1]).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 1))
      have hB := ConcreteCategory.congr_hom (NatTrans.congr_app hBs (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 1)
      simp only [NatTrans.comp_app, NatTrans.id_app, ConcreteCategory.comp_apply,
        ConcreteCategory.id_apply] at hC hB ⊢
      rw [hC, hB]
      exact (congrArg (fun c : ComposableArrows Diag5.{u} 0 ↦ c.obj 0) hTop).symm
  refine (isPushout_simplicialJoin_horn22 (Δ[0] : SSet.{u + 1})).hom_ext ?_ ?_
  · exact hLeg SSet.horn₂₂.ι₀₂ .vL (Or.inl rfl) diag5LeftOrderHom.{u} (fun _ ↦ rfl)
      ι₀₂_joinIntervalHorn22ToDiag5 rfl rfl
  · exact hLeg SSet.horn₂₂.ι₁₂ .vR (Or.inr rfl) diag5RightOrderHom.{u} (fun _ ↦ rfl)
      ι₁₂_joinIntervalHorn22ToDiag5 rfl rfl

set_option backward.isDefEq.respectTransparency false in
/-- Connectivity of `spacesEdge p` from connectivity of its strict diagonal
`pullback.lift (𝟙 X) (𝟙 X) rfl`. -/
private theorem isNConnective_spacesEdge_succ_of_diagonal
    (hS : ConnectivityAmbient spaces.{u})
    {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (p : X ⟶ Y) [Fibration p] (m : ℕ)
    (hEpi : IsEffectiveEpimorphism (spacesEdge p))
    (hDiag : haveI : (pullback p p).KanComplex := kanComplex_of_isPullback (IsPullback.of_hasPullback p p)
      IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ))
        (spacesEdge (pullback.lift (𝟙 X) (𝟙 X) rfl : X ⟶ pullback p p))) :
    IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) (spacesEdge p) := by
  have : (pullback p p).KanComplex := kanComplex_of_isPullback (IsPullback.of_hasPullback p p)
  let Φ : simplicialJoin (simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints.{u + 1})
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} :=
    diag5ΦDiag.{u} ≫ nerveMapOfFunctor (diag5Functor p) ≫ ordinaryToSimplicialNerve KanCat.{u}
  have hΦ_inr : simplicialJoinInr (simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints.{u + 1})
      (Δ[0] : SSet.{u + 1}) ≫ Φ = SSet.const (spaces.ofKan (KanCat.of Y)) := by
    dsimp only [Φ]
    rw [← Category.assoc, ← Category.assoc, diag5_ΦDiag_inr, SSet.const_comp, SSet.const_comp]
    congr 1
    apply spaces.vertexEquiv.injective
    rfl
  let y : spaces.{u} _⦋0⦌ := spaces.ofKan (KanCat.of Y)
  let κ : simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints.{u + 1} ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) :=
    (simplicialOvercategoryHomEquiv (SSet.const y) _).symm ⟨Φ, hΦ_inr⟩
  have hκ_join : overcategoryJoinDiagram (SSet.const y) κ = Φ :=
    congrArg Subtype.val ((simplicialOvercategoryHomEquiv (SSet.const y) _).apply_symm_apply ⟨Φ, hΦ_inr⟩)
  let q : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1} ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) :=
    simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 twoPoints.{u + 1}) ≫ κ
  let v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌ :=
    overcategoryVertex (spacesEdge p)
  have hκ_source : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 twoPoints.{u + 1}) ≫ κ =
      SSet.const v := by
    apply (simplicialOvercategoryHomEquiv (SSet.const y) _).injective
    apply Subtype.ext
    change overcategoryJoinDiagram (SSet.const y)
        (simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 twoPoints.{u + 1}) ≫ κ) =
      overcategoryJoinDiagram (SSet.const y) (SSet.const v)
    rw [overcategoryJoinDiagram_comp, hκ_join]
    have hvJoin : overcategoryJoinDiagram (SSet.const y) (SSet.const v) =
        simplicialJoinBifunctor.map
          (stdSimplex.isTerminalObj₀.from (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1}) ×ₘ
            𝟙 (Δ[0] : SSet.{u + 1})) ≫
          (simplicialJoinStdIso.{u + 1} 0 0).hom ≫ diag5E0T.{u} ≫
          nerveMapOfFunctor (diag5Functor p) ≫ ordinaryToSimplicialNerve KanCat.{u} := by
      have hConstV : SSet.const v =
          stdSimplex.isTerminalObj₀.from (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1}) ≫
            SSet.yonedaEquiv.symm v := by
        apply SSet.hom_ext; intro r; apply ConcreteCategory.hom_ext; intro _; rfl
      rw [hConstV, overcategoryJoinDiagram_comp]
      congr 1
      have hEdgeP : diag5E0T.{u} ≫ nerveMapOfFunctor (diag5Functor p) ≫
            ordinaryToSimplicialNerve KanCat.{u} =
          SSet.yonedaEquiv.symm (spacesEdge p).edge := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, spacesEdge_eq_spacesEdgeOfHom,
          ← Category.assoc, SSet.yonedaEquiv_comp]
        refine congrArg ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌)) ?_
        refine ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) fun i hi ↦ ?_
        change i < 1 at hi
        have hi0 : i = 0 := by omega
        subst hi0
        exact ObjectProperty.hom_ext _ rfl
      rw [hEdgeP]
      have hVtx : overcategoryJoinDiagram (SSet.const y) (SSet.yonedaEquiv.symm v) =
          (simplicialOvercategoryVertexEquiv (SSet.const y) v).val := rfl
      rw [hVtx]
      exact simplicialOvercategoryVertexEquiv_overcategoryVertex (spacesEdge p)
    rw [hvJoin]
    apply (cancel_epi diag5Iso0.{u}.inv).1
    simpa only [Φ, Category.assoc] using
      congrArg (· ≫ ordinaryToSimplicialNerve KanCat.{u}) (diag5_source_nerve_eq p)
  have hκ : IsConstantConeMorphism v q κ := ⟨hκ_source, rfl⟩
  have hlim : IsLimitDiagram q := by
    rw [isLimitDiagram_overcategory_iff (SSet.const y) q]
    let qAmb : simplicialJoin (Δ[0] : SSet.{u + 1}) (Λ[2, 2] : SSet.{u + 1}) ⟶ spaces.{u} :=
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ diag5E1.{u}.inv) ≫
        overcategoryAmbientCone (SSet.const y) q
    suffices hAmb : IsLimitDiagram qAmb from
      (isLimitDiagram_iff_of_iso diag5E1.{u}.symm _).2 hAmb
    have hPB : IsLimitDiagram (liftedSquareConeChart ≫
        strictKanDiagramNerve (strictSquareDiagram (pullback.fst p p) (pullback.snd p p) p p
          pullback.condition) (strictSquareDiagram_kanComplex _ _ _ _ _)) :=
      isLimitDiagram_strictKanSquare (strictSquareDiagram (pullback.fst p p) (pullback.snd p p) p p
        pullback.condition) (strictSquareDiagram_kanComplex _ _ _ _ _)
        (homOfLE (ULift.up_le.2 (by decide))) (homOfLE (ULift.up_le.2 (by decide)))
        (homOfLE (ULift.up_le.2 (by decide))) (homOfLE (ULift.up_le.2 (by decide)))
        (IsPullback.of_hasPullback p p) (Or.inl (show Fibration p from inferInstance))
    suffices hEq : qAmb = liftedSquareConeChart ≫
        strictKanDiagramNerve (strictSquareDiagram (pullback.fst p p) (pullback.snd p p) p p
          pullback.condition) (strictSquareDiagram_kanComplex _ _ _ _ _) by
      rwa [hEq]
    have hQAmb : qAmb =
        simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u + 1})) ≫
          joinIntervalHorn22ToDiag5.{u} ≫ nerveMapOfFunctor (diag5Functor p) ≫
          ordinaryToSimplicialNerve KanCat.{u} := by
      dsimp only [qAmb, q]
      rw [overcategoryAmbientCone_eq, overcategoryJoinDiagram_comp, hκ_join]
      have h1 := diag5_pullbackAssoc.{u} (stdSimplex.δ (0 : Fin 2))
      dsimp only [diag5Iso0] at h1
      rw [Iso.trans_inv] at h1
      simpa only [Φ, Functor.mapIso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc] using
        congrArg (· ≫ nerveMapOfFunctor (diag5Functor p) ≫ ordinaryToSimplicialNerve KanCat.{u}) h1
    rw [hQAmb, diag5_strictKanDiagramNerve p]
    simpa only [Category.assoc] using
      congrArg (· ≫ nerveMapOfFunctor (diag5Functor p) ≫ ordinaryToSimplicialNerve KanCat.{u})
        diag5_target_eq.{u}
  -- Apply `ConnectivityAmbient.isNConnective_succ_iff`!
  refine (hS.isNConnective_succ_iff hκ hlim m).2 ⟨hEpi, ?_⟩
  -- Identify `hκ.apexEdge.map (simplicialOvercategoryProjection _)` with `spacesEdge (pullback.lift (𝟙 X) (𝟙 X) rfl)`.
  have hApex : (hκ.apexEdge.map (simplicialOvercategoryProjection _)).edge =
      (spacesEdge (pullback.lift (𝟙 X) (𝟙 X) rfl : X ⟶ pullback p p)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hκ.yonedaEquiv_symm_apexEdge_edge,
      Category.assoc, ← simplicialJoinInl_overcategoryJoinDiagram, hκ_join]
    dsimp only [Φ, diag5ΦDiag]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    have hInlA1 : simplicialJoinInl (simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints.{u + 1})
        (Δ[0] : SSet.{u + 1}) ≫
        (simplicialJoinAssociator (Δ[1] : SSet.{u + 1}) twoPoints.{u + 1}
          (Δ[0] : SSet.{u + 1})).hom =
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ
          simplicialJoinInl twoPoints.{u + 1} (Δ[0] : SSet.{u + 1})) :=
      LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator _ _ _
    have hInlAssoc : simplicialJoinInl (Δ[1] : SSet.{u + 1}) twoPoints.{u + 1} ≫
        simplicialJoinInl (simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints.{u + 1})
          (Δ[0] : SSet.{u + 1}) ≫
        (simplicialJoinAssociator (Δ[1] : SSet.{u + 1}) twoPoints.{u + 1}
          (Δ[0] : SSet.{u + 1})).hom =
        simplicialJoinInl (Δ[1] : SSet.{u + 1})
          (simplicialJoin twoPoints.{u + 1} (Δ[0] : SSet.{u + 1})) := by
      rw [hInlA1, simplicialJoinInl_naturality, Category.id_comp]
    rw [Category.assoc (simplicialJoinInl _ twoPoints.{u + 1}), hInlAssoc,
      ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality, Category.id_comp,
      inl_joinIntervalHorn22ToDiag5]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, spacesEdge_eq_spacesEdgeOfHom,
      SSet.yonedaEquiv_comp]
    refine congrArg ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌)) ?_
    rw [SSet.yonedaEquiv_comp]
    refine ComposableArrows.ext (fun i ↦ ObjectProperty.FullSubcategory.ext (by fin_cases i <;> rfl))
      fun i hi ↦ ?_
    change i < 1 at hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact ObjectProperty.hom_ext _ rfl
  exact (isNConnective_iff_of_edge_eq hApex _).2 hDiag

end Diag5Helpers

/-- **Inductive connectivity criterion for Kan fibrations in `spaces.{u}`.** If `p : X ⟶ Y` is a
Kan fibration between Kan complexes with the right lifting property against `(∂Δ[k]).ι` for all
`k ≤ m`, then `spacesEdge p` is `m`-connective in `spaces.{u}`. -/
theorem isNConnective_spacesEdge_of_forall_boundary_lift
    (hS : ConnectivityAmbient spaces.{u})
    (m : ℕ) {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (p : X ⟶ Y) [Fibration p]
    (hp : ∀ k : ℕ, k ≤ m → HasLiftingProperty (boundary.{u} k).ι p) :
    IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) (spacesEdge p) := by
  induction m generalizing X Y with
  | zero =>
    change IsNConnective (0 : WithBot (WithTop ℕ)) (spacesEdge p)
    rw [isNConnective_zero_iff, isEffectiveEpimorphism_spacesEdge_iff_surjective_mapπ₀]
    intro c
    obtain ⟨y, rfl⟩ := π₀.mk_surjective c
    have h0 : HasLiftingProperty (boundary.{u} 0).ι p := hp 0 le_rfl
    have hInit : IsInitial ((∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) :=
      SSet.boundary_zero.{u} ▸ SSet.Subcomplex.isInitialBot
    have hSq : CommSq (hInit.to X) (boundary.{u} 0).ι p (SSet.yonedaEquiv.symm y) :=
      ⟨hInit.hom_ext _ _⟩
    obtain ⟨fill⟩ := (h0.sq_hasLift hSq).exists_lift
    refine ⟨π₀.mk (SSet.yonedaEquiv fill.l), ?_⟩
    rw [mapπ₀_mk]
    congr 1
    rw [← SSet.yonedaEquiv_comp, fill.fac_right, Equiv.apply_symm_apply]
  | succ m ih =>
    have hEpi : IsEffectiveEpimorphism (spacesEdge p) := by
      exact (isEffectiveEpimorphism_spacesEdge_iff_surjective_mapπ₀ p).2 fun c ↦ by
        obtain ⟨y, rfl⟩ := π₀.mk_surjective c
        have h0 : HasLiftingProperty (boundary.{u} 0).ι p := hp 0 (Nat.zero_le _)
        have hInit : IsInitial ((∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) :=
          SSet.boundary_zero.{u} ▸ SSet.Subcomplex.isInitialBot
        have hSq : CommSq (hInit.to X) (boundary.{u} 0).ι p (SSet.yonedaEquiv.symm y) :=
          ⟨hInit.hom_ext _ _⟩
        obtain ⟨fill⟩ := (h0.sq_hasLift hSq).exists_lift
        refine ⟨π₀.mk (SSet.yonedaEquiv fill.l), ?_⟩
        rw [mapπ₀_mk]
        congr 1
        rw [← SSet.yonedaEquiv_comp, fill.fac_right, Equiv.apply_symm_apply]
    have : (pullback p p).KanComplex := kanComplex_of_isPullback (IsPullback.of_hasPullback p p)
    have : (relativePathSpace p).KanComplex := isFibrant_of_fibration (relativePathEv p)
    have hEvConn : IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ))
        (spacesEdge (relativePathEv p)) :=
      ih (relativePathEv p) fun k hk ↦ hasLiftingProperty_boundary_relativePathEv p m hp hk
    have hIso : IsIso (homMk (spacesEdge (relativePathConst p))) := by
      rw [spacesEdge_eq_spacesEdgeOfHom]
      exact isIso_homMk_spacesEdgeOfHom
        (ObjectProperty.homMk (relativePathConst p) :
          KanCat.of X ⟶ KanCat.of (relativePathSpace p))
        (hasSimplicialHomotopyInverse_relativePathConst p)
    let isoC := asIso (homMk (spacesEdge (relativePathConst p)))
    let diagMap : X ⟶ pullback p p := pullback.lift (𝟙 X) (𝟙 X) rfl
    let tgtIso : HomotopyCategory.mk (spaces.ofKan (KanCat.of (pullback p p))) ≅
        HomotopyCategory.mk (spaces.ofKan (KanCat.of (pullback p p))) := Iso.refl _
    have hComp : homMk (spacesEdge diagMap) ≫ tgtIso.hom =
        isoC.hom ≫ homMk (spacesEdge (relativePathEv p)) := by
      rw [show tgtIso.hom = 𝟙 _ from rfl, Category.comp_id]
      change homMk (spacesEdge diagMap) =
        homMk (spacesEdge (relativePathConst p)) ≫ homMk (spacesEdge (relativePathEv p))
      rw [spacesEdge_eq_spacesEdgeOfHom, spacesEdge_eq_spacesEdgeOfHom,
        spacesEdge_eq_spacesEdgeOfHom, ← homMk_spacesEdgeOfHom_comp]
      congr 1; congr 1
      exact ObjectProperty.hom_ext _ (relativePathConst_comp_ev p).symm
    have hDiagConn : IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ))
        (spacesEdge diagMap) :=
      (isNConnective_iff_of_commSq isoC tgtIso hComp _).2 hEvConn
    exact isNConnective_spacesEdge_succ_of_diagonal hS p m hEpi hDiagConn

/-- **The Moore–Postnikov projection is `(n + 1)`-connective in `spaces.{u}`.** -/
theorem isNConnective_spacesEdge_moorePostnikovProj
    (hS : ConnectivityAmbient spaces.{u}) (n : ℕ) (K : SSet.{u}) [K.KanComplex] :
    IsNConnective (((n + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
      (spacesEdge (moorePostnikovProj n K)) :=
  isNConnective_spacesEdge_of_forall_boundary_lift hS (n + 1) (moorePostnikovProj n K) fun _ hk ↦
    hasLiftingProperty_boundary_moorePostnikovProj n K hk

end SpacesConnectivity

/-! ### Section 3: Pointwise connectivity in `Fun(K, spaces)` and preservation by left exact
left adjoints -/

section ConnectivityDescent

/-- `spaces.{u}` is an ∞-topos (via `PresheafAmbient.presheaves.{u, u + 1} Δ[0]`). -/
theorem isInfinityTopos_spaces : IsInfinityTopos.{u, u + 1} spaces.{u} := by
  let pt : SSet.{u} := Δ[0]
  let : pt.Quasicategory := inferInstance
  let P := PresheafAmbient.presheaves.{u, u + 1} pt
  let e1 : P ≅ printedPresheaves pt := uliftFunctorSelfIso.{u + 1} _
  let K : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj pt.op
  let k0 : K _⦋0⦌ := ULift.up (stdSimplex.obj₀Equiv.symm 0)
  have hKSub : ∀ r : SimplexCategoryᵒᵖ, Subsingleton (K.obj r) := fun r ↦
    ⟨fun a b ↦ ULift.ext (stdSimplex.objEquiv.injective (Subsingleton.elim _ _))⟩
  let e2 : (ihom K).obj spaces.{u} ≅ spaces.{u} :=
    { hom := evalAtVertex k0 spaces.{u}
      inv := curry (snd K spaces.{u})
      hom_inv_id := by
        apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev]
        apply SSet.hom_ext; intro r; apply ConcreteCategory.hom_ext; rintro ⟨k, f⟩
        have hk : k = (SSet.const k0 : ((ihom K).obj spaces.{u}) ⟶ K).app r f :=
          (hKSub r).elim _ _
        change ((ihom.ev K).app spaces.{u}).app r
            ((SSet.const k0 : ((ihom K).obj spaces.{u}) ⟶ K).app r f, f) =
          ((ihom.ev K).app spaces.{u}).app r (k, f)
        rw [← hk]
      inv_hom_id := by
        rw [comp_evalAtVertex, uncurry_curry]
        simp }
  let e : P ≅ spaces.{u} := e1 ≪≫ e2
  let : (printedPresheaves pt).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : P.Quasicategory := quasicategory_of_iso e1
  have hL : IsLeftExact e.hom := by
    let : P.op.Quasicategory := quasicategory_op
    let : spaces.{u}.op.Quasicategory := quasicategory_op
    exact (isKappaLeftExact_iff_op _ _).2
      (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map e.hom))
  refine ⟨pt, inferInstance, e.hom, e.inv,
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      (e.hom_inv_id ▸ AreHomotopic.refl _) (e.inv_hom_id ▸ AreHomotopic.refl _),
    ((SimplicialFunctor.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv)).1,
    hL, Cardinal.aleph0, ?_⟩
  refine ⟨inferInstance, inferInstance, Cardinal.isRegular_aleph0, fun {J} _ _ d ↦ ?_,
    fun {J} _ _ c hc ↦ ?_⟩
  · obtain ⟨c', hc'Fac, hc'⟩ := exists_colimitDiagram_functorSpaces (d ≫ e1.hom)
    let c'' : simplicialRightCone J ⟶ printedPresheaves pt := c'
    refine ⟨c'' ≫ e1.inv, ?_, ?_⟩
    · rw [← Category.assoc]
      change (simplicialRightConeDiagram.app J ≫ c') ≫ e1.inv = d
      rw [hc'Fac]
      exact (Category.assoc d e1.hom e1.inv).trans (by rw [Iso.hom_inv_id, Category.comp_id])
    · exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
        (categoricalEquivalences.of_isIso e1.inv) _).2 hc'
  · rw [Iso.hom_inv_id]
    exact (Category.comp_id c).symm ▸ hc

/-- For any `C : SSet.{u}` (`C.Quasicategory`), `printedPresheaves C` is an ∞-topos. -/
theorem isInfinityTopos_printedPresheaves (C : SSet.{u}) [C.Quasicategory] :
    IsInfinityTopos.{u, u + 1} (printedPresheaves C) := by
  let P := PresheafAmbient.presheaves.{u, u + 1} C
  let e : P ≅ printedPresheaves C := uliftFunctorSelfIso.{u + 1} _
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : P.Quasicategory := quasicategory_of_iso e
  have hL : IsLeftExact e.hom := by
    let : P.op.Quasicategory := quasicategory_op
    let : (printedPresheaves C).op.Quasicategory := quasicategory_op
    exact (isKappaLeftExact_iff_op _ _).2
      (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map e.hom))
  refine ⟨C, inferInstance, e.hom, e.inv,
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      (e.hom_inv_id ▸ AreHomotopic.refl _) (e.inv_hom_id ▸ AreHomotopic.refl _),
    ((SimplicialFunctor.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv)).1,
    hL, Cardinal.aleph0, ?_⟩
  refine ⟨inferInstance, inferInstance, Cardinal.isRegular_aleph0, fun {J} _ _ d ↦ ?_,
    fun {J} _ _ c hc ↦ ?_⟩
  · obtain ⟨c', hc'Fac, hc'⟩ := exists_colimitDiagram_functorSpaces (d ≫ e.hom)
    let c'' : simplicialRightCone J ⟶ printedPresheaves C := c'
    refine ⟨c'' ≫ e.inv, ?_, ?_⟩
    · rw [← Category.assoc]
      change (simplicialRightConeDiagram.app J ≫ c') ≫ e.inv = d
      rw [hc'Fac]
      exact (Category.assoc d e.hom e.inv).trans (by rw [Iso.hom_inv_id, Category.comp_id])
    · exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
        (categoricalEquivalences.of_isIso e.inv) _).2 hc'
  · rw [Iso.hom_inv_id]
    exact (Category.comp_id c).symm ▸ hc

/-- Helper: right cone on a finite simplicial set is finite. -/
private theorem finite_rightCone_trunc (K : SSet.{u}) [K.Finite] :
    (simplicialJoin K (Δ[0] : SSet.{u})).Finite where
  finite := Finite.of_injective _
    (LeanFormalizations.Quasicategories.simplicialJoinNondegenerateEmbedding K
      (Δ[0] : SSet.{u})).injective

/-- **Finite connectivity in `Fun(K, spaces.{u})` is detected pointwise.** -/
theorem isNConnective_functorSpaces_of_forall {K : SSet.{u + 1}}
    (hD : ConnectivityAmbient ((ihom K).obj spaces.{u}))
    (hS : ConnectivityAmbient spaces.{u})
    (m : ℕ) {F G : ((ihom K).obj spaces.{u}) _⦋0⦌} (f : Edge F G)
    (h : ∀ x : K _⦋0⦌,
      IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) (f.map (evalAtVertex x spaces.{u}))) :
    IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) f := by
  let D := (ihom K).obj spaces.{u}
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ _
  induction m generalizing F G with
  | zero =>
    change IsNConnective (0 : WithBot (WithTop ℕ)) f
    rw [isNConnective_zero_iff]
    exact isEffectiveEpimorphism_functorSpaces_of_forall f fun x ↦
      (isNConnective_zero_iff _).1 (h x)
  | succ m ih =>
    have hEpi : IsEffectiveEpimorphism f :=
      isEffectiveEpimorphism_functorSpaces_of_forall f fun x ↦
        ((isNConnective_coe_iff _ _).1 (h x)).1
    let : twoPoints.{u + 1}.Finite := SSet.finite_of_iso twoPointsBoundaryIso.symm
    let : (simplicialOvercategory (SSet.const G : (Δ[0] : SSet.{u + 1}) ⟶ D)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    obtain ⟨q, hq, hlim⟩ := hD.exists_isLimitDiagram_overcategory G twoPoints
      (SSet.const (overcategoryVertex f))
    obtain ⟨κ, hκ⟩ := hlim.exists_isConstantConeMorphism hq
    refine (hD.isNConnective_succ_iff hκ hlim m).2 ⟨hEpi, ih _ fun x ↦ ?_⟩
    let ev := evalAtVertex x spaces.{u}
    have hLE : IsLeftExact ev := presheaves.isLeftExact_value K x
    let qx := q ≫ pointSliceMap ev G
    let κx := κ ≫ pointSliceMap ev G
    have hκx : IsConstantConeMorphism (overcategoryVertex (f.map ev)) qx κx := by
      have h1 := hκ.comp (pointSliceMap ev G)
      rwa [pointSliceMap_overcategoryVertex ev f] at h1
    have hlimx : IsLimitDiagram qx :=
      isLimitDiagram_comp_pointSliceMap ev G hlim fun r hr ↦
        hLE.isLimitDiagram_postcomp (finite_rightCone_trunc twoPoints.{u + 1}) hr
    have hDiagX := ((hS.isNConnective_succ_iff hκx hlimx m).1 (h x)).2
    have hEdge : (hκx.apexEdge.map (simplicialOvercategoryProjection _)).edge =
        ((hκ.apexEdge.map (simplicialOvercategoryProjection _)).map ev).edge := by
      have h2 : hκx.apexEdge.edge = (hκ.apexEdge.map (pointSliceMap ev G)).edge := by
        apply SSet.yonedaEquiv.symm.injective
        rw [hκx.yonedaEquiv_symm_apexEdge_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
          hκ.yonedaEquiv_symm_apexEdge_edge, Category.assoc]
      rw [Edge.map_edge, Edge.map_edge, Edge.map_edge, h2, Edge.map_edge,
        ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        ← NatTrans.comp_app, ← NatTrans.comp_app, pointSliceMap_projection]
    exact (isNConnective_iff_of_edge_eq hEdge _).1 hDiagX

/-- **Left exact left adjoints preserve finite connectivity.** -/
theorem IsQuasicategoryLeftAdjoint.isNConnective_map {C D : SSet.{u}}
    (hC : ConnectivityAmbient C) (hD : ConnectivityAmbient D)
    {L : C ⟶ D} {R : D ⟶ C} (hAdj : IsQuasicategoryLeftAdjoint L R) (hL : IsLeftExact L)
    (m : ℕ) {x y : C _⦋0⦌} (f : Edge x y)
    (hf : IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) f) :
    IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) (f.map L) := by
  let := hC.quasicategory
  let := hD.quasicategory
  induction m generalizing x y with
  | zero =>
    change IsNConnective (0 : WithBot (WithTop ℕ)) f at hf
    change IsNConnective (0 : WithBot (WithTop ℕ)) (f.map L)
    rw [isNConnective_zero_iff] at hf ⊢
    exact hAdj.isEffectiveEpimorphism_map hL hf
  | succ m ih =>
    have hEpi : IsEffectiveEpimorphism (f.map L) :=
      hAdj.isEffectiveEpimorphism_map hL ((isNConnective_coe_iff _ _).1 hf).1
    let : twoPoints.{u}.Finite := SSet.finite_of_iso twoPointsBoundaryIso.symm
    let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    obtain ⟨q, hq, hlim⟩ := hC.exists_isLimitDiagram_overcategory y twoPoints
      (SSet.const (overcategoryVertex f))
    obtain ⟨κ, hκ⟩ := hlim.exists_isConstantConeMorphism hq
    have hDiagC := ((hC.isNConnective_succ_iff hκ hlim m).1 hf).2
    have hDiagD := ih _ hDiagC
    let qL := q ≫ pointSliceMap L y
    let κL := κ ≫ pointSliceMap L y
    have hκL : IsConstantConeMorphism (overcategoryVertex (f.map L)) qL κL := by
      have h1 := hκ.comp (pointSliceMap L y)
      rwa [pointSliceMap_overcategoryVertex L f] at h1
    have hlimL : IsLimitDiagram qL :=
      isLimitDiagram_comp_pointSliceMap L y hlim fun r hr ↦
        hL.isLimitDiagram_postcomp (finite_rightCone_trunc twoPoints.{u}) hr
    have hEdge : (hκL.apexEdge.map (simplicialOvercategoryProjection _)).edge =
        ((hκ.apexEdge.map (simplicialOvercategoryProjection _)).map L).edge := by
      have h2 : hκL.apexEdge.edge = (hκ.apexEdge.map (pointSliceMap L y)).edge := by
        apply SSet.yonedaEquiv.symm.injective
        rw [hκL.yonedaEquiv_symm_apexEdge_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
          hκ.yonedaEquiv_symm_apexEdge_edge, Category.assoc]
      rw [Edge.map_edge, Edge.map_edge, Edge.map_edge, h2, Edge.map_edge,
        ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        ← NatTrans.comp_app, ← NatTrans.comp_app, pointSliceMap_projection]
    refine (hD.isNConnective_succ_iff hκL hlimL m).2 ⟨hEpi, ?_⟩
    exact (isNConnective_iff_of_edge_eq hEdge _).2 hDiagD

end ConnectivityDescent

/-! ### Section 4: Truncation edges in presheaf ∞-categories and ∞-topoi -/

section ToposTruncations

/-- **Truncation edges in `Fun(K, spaces.{u})`.** For any `K : SSet.{u + 1}`, `m : ℕ`, and
diagram `F : Fun(K, spaces.{u})`, there is an `(m + 1)`-connective edge `F ⟶ G` to an
`m`-truncated object `G`. -/
theorem exists_truncation_edge_functorSpaces {K : SSet.{u + 1}}
    (hD : ConnectivityAmbient ((ihom K).obj spaces.{u}))
    (hS : ConnectivityAmbient spaces.{u})
    (m : ℕ) (F : ((ihom K).obj spaces.{u}) _⦋0⦌) :
    ∃ (G : ((ihom K).obj spaces.{u}) _⦋0⦌) (η : Edge F G),
      IsTruncatedObject (m : ℤ) G ∧
      IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) η := by
  let D := (ihom K).obj spaces.{u}
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ _
  let a : K ⟶ spaces.{u} := (SSet.functionSpaceVertexEquiv K spaces.{u}).symm F
  let G : D _⦋0⦌ := SSet.functionSpaceVertexEquiv K spaces.{u} (a ≫ spacesTrunc.{u} m)
  let hCyl : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    (a ▷ (Δ[1] : SSet.{u + 1})) ≫ spacesTruncUnit.{u} m
  let ηMap : (Δ[1] : SSet.{u + 1}) ⟶ D := curry hCyl
  have hSrc : D.δ 1 (SSet.yonedaEquiv ηMap) = F := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply (SSet.functionSpaceVertexEquiv K spaces.{u}).symm.injective
    have hEq : stdSimplex.δ (1 : Fin 2) ≫ ηMap =
        (isTerminalTensorUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀).inv ≫ curry' a := by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left]
      change (K ◁ stdSimplex.δ (1 : Fin 2)) ≫ (a ▷ Δ[1]) ≫ spacesTruncUnit.{u} m =
        (K ◁ (isTerminalTensorUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀).inv) ≫
          (ρ_ K).hom ≫ a
      have h0 : (K ◁ stdSimplex.δ (1 : Fin 2)) ≫ (a ▷ Δ[1]) = fst K Δ[0] ≫ a ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
      rw [← Category.assoc, h0, Category.assoc, Category.assoc, ι₀_spacesTruncUnit, Category.comp_id]
      have hUnit : (K ◁ (isTerminalTensorUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀).inv) ≫
          (ρ_ K).hom = fst K Δ[0] := by
        apply SSet.hom_ext; intro r; apply ConcreteCategory.hom_ext; rintro ⟨x, _⟩; rfl
      rw [← Category.assoc, hUnit]
    change (SSet.functionSpaceVertexEquiv K spaces.{u}).symm
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ ηMap)) = a
    rw [hEq]
    exact (SSet.functionSpaceVertexEquiv K spaces.{u}).symm_apply_apply a
  have hTgt : D.δ 0 (SSet.yonedaEquiv ηMap) = G := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have hEq : stdSimplex.δ (0 : Fin 2) ≫ ηMap =
        (isTerminalTensorUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀).inv ≫
          curry' (a ≫ spacesTrunc.{u} m) := by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left]
      change (K ◁ stdSimplex.δ (0 : Fin 2)) ≫ (a ▷ Δ[1]) ≫ spacesTruncUnit.{u} m =
        (K ◁ (isTerminalTensorUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀).inv) ≫
          (ρ_ K).hom ≫ a ≫ spacesTrunc.{u} m
      have h1 : (K ◁ stdSimplex.δ (0 : Fin 2)) ≫ (a ▷ Δ[1]) = fst K Δ[0] ≫ a ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
      rw [← Category.assoc, h1, Category.assoc, Category.assoc, ι₁_spacesTruncUnit]
      have hUnit : (K ◁ (isTerminalTensorUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀).inv) ≫
          (ρ_ K).hom = fst K Δ[0] := by
        apply SSet.hom_ext; intro r; apply ConcreteCategory.hom_ext; rintro ⟨x, _⟩; rfl
      rw [← Category.assoc _ (ρ_ K).hom, hUnit]
    rw [hEq]
    rfl
  let η : Edge F G := Edge.mk (SSet.yonedaEquiv ηMap) hSrc hTgt
  refine ⟨G, η, ?_, ?_⟩
  · refine isTruncatedObject_functionSpaceVertexEquiv (a ≫ spacesTrunc.{u} m) fun x ↦ ?_
    let Kx : KanCat.{u} := spaces.vertexEquiv (a.app (op ⦋0⦌) x)
    have : Kx.obj.KanComplex := Kx.property
    have hVal : (a ≫ spacesTrunc.{u} m).app (op ⦋0⦌) x =
        spaces.ofKan (KanCat.of (moorePostnikovObj m Kx.obj)) := by
      have hAx : a.app (op ⦋0⦌) x = spaces.ofKan Kx := (spaces.vertexEquiv.symm_apply_apply _).symm
      change (spacesTrunc.{u} m).app (op ⦋0⦌) (a.app (op ⦋0⦌) x) = _
      rw [hAx, spacesTrunc_ofKan]
    rw [hVal]
    exact (isTruncatedObject_spaces_iff (m : ℤ) (moorePostnikovObj m Kx.obj)).2
      (isHomotopyTruncated_moorePostnikovObj m Kx.obj)
  · refine isNConnective_functorSpaces_of_forall hD hS (m + 1) η fun x ↦ ?_
    let Kx : KanCat.{u} := spaces.vertexEquiv (a.app (op ⦋0⦌) x)
    have : Kx.obj.KanComplex := Kx.property
    have hEdge : (η.map (evalAtVertex x spaces.{u})).edge =
        (spacesEdge (moorePostnikovProj m Kx.obj)).edge := by
      rw [← spacesTruncUnit_component_edge m Kx]
      change (evalAtVertex x spaces.{u}).app (op ⦋1⦌) (SSet.yonedaEquiv ηMap) = _
      rw [← SSet.yonedaEquiv_comp]
      congr 1
      rw [comp_evalAtVertex, uncurry_curry]
      dsimp only [hCyl]
      rw [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerRight_fst, ← Category.assoc, lift_fst, SSet.const_comp,
          lift_fst]
        exact congrArg SSet.const (spaces.vertexEquiv.symm_apply_apply _).symm
      · simp
    exact (isNConnective_iff_of_edge_eq hEdge _).2
      (isNConnective_spacesEdge_moorePostnikovProj hS m Kx.obj)

/-- **Existence of truncation edges in any ∞-topos.** For every `IsInfinityTopos.{u, u + 1} X`,
every `m : ℕ`, and every object `x : X _⦋0⦌`, there exists an `m`-truncated object `u : X _⦋0⦌`
and an `(m + 1)`-connective morphism `η : Edge x u`. -/
theorem IsInfinityTopos.exists_truncation_edge {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ) (x : X _⦋0⦌) :
    ∃ (u : X _⦋0⦌) (η : Edge x u),
      IsTruncatedObject (m : ℤ) u ∧
      IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) η := by
  have hConnX : ConnectivityAmbient X := hX.connectivityAmbient
  have hS : ConnectivityAmbient spaces.{u} := isInfinityTopos_spaces.connectivityAmbient
  obtain ⟨C, hC, L0, R0, hAdj0, hR0, hL0, -⟩ := hX
  let e : PresheafAmbient.presheaves.{u, u + 1} C ≅ printedPresheaves C :=
    uliftFunctorSelfIso.{u + 1} _
  let K : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let : C.op.Quasicategory := quasicategory_op
  let : K.Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C.op).2 inferInstance
  let D := (ihom K).obj spaces.{u}
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : X.Quasicategory := hConnX.quasicategory
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory := by
    obtain ⟨M, -, -⟩ := hAdj0; exact M.sourceQuasicategory
  change PresheafAmbient.presheaves.{u, u + 1} C ≅ D at e
  have hConnD : ConnectivityAmbient D := (isInfinityTopos_printedPresheaves C).connectivityAmbient
  let L : D ⟶ X := e.inv ≫ L0
  let R : X ⟶ D := R0 ≫ e.hom
  have hAdj : IsQuasicategoryLeftAdjoint L R :=
    hAdj0.of_endpointIso e.symm (Iso.refl X) (by simp [L]) (by simp [R])
  have hR : SimplicialMap.IsFullyFaithful R :=
    hR0.comp ((SimplicialFunctor.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom)).1
  have hL : IsLeftExact L := by
    have he : IsLeftExact e.inv := by
      let : D.op.Quasicategory := quasicategory_op
      let : (PresheafAmbient.presheaves.{u, u + 1} C).op.Quasicategory := quasicategory_op
      exact (isKappaLeftExact_iff_op _ _).2
        (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map e.inv))
    exact he.comp hL0
  obtain ⟨G, ηD, hGTrunc, hηDConn⟩ := exists_truncation_edge_functorSpaces hConnD hS m
    (R.app (op ⦋0⦌) x)
  have hLGTrunc : IsTruncatedObject (m : ℤ) (L.app (op ⦋0⦌) G) :=
    hL.isTruncatedObject_map (fun J hJ d ↦ by
      obtain ⟨q, hq, hlim⟩ := hConnD.exists_isLimitDiagram J d
      exact ⟨(simplicialOvercategoryVertexEquiv d).symm ⟨q, hq⟩,
        (isInfinityLimit_iff_isLimitDiagram d _).2 (by simpa using hlim)⟩) (m : ℤ) hGTrunc
  have hLηConn : IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) (ηD.map L) :=
    hAdj.isNConnective_map hConnD hConnX hL (m + 1) ηD hηDConn
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L R).1 hAdj
  obtain ⟨ff⟩ := hR.ordinary
  let := ff.full
  let := ff.faithful
  let adj := ordinaryAdjunction η hη
  let i : HomotopyCategory.mk (L.app (op ⦋0⦌) (R.app (op ⦋0⦌) x)) ≅ HomotopyCategory.mk x :=
    @asIso _ _ _ _ (adj.counit.app (HomotopyCategory.mk x))
      (show IsIso (adj.counit.app (HomotopyCategory.mk x)) from inferInstance)
  let εIso : HomotopyCategory.mk x ≅ HomotopyCategory.mk (L.app (op ⦋0⦌) (R.app (op ⦋0⦌) x)) :=
    i.symm
  obtain ⟨η', hη'⟩ : ∃ η' : Edge x (L.app (op ⦋0⦌) G),
      homMk η' = εIso.hom ≫ homMk (ηD.map L) :=
    exists_edge_of_homotopyCategory_hom (εIso.hom ≫ homMk (ηD.map L))
  refine ⟨L.app (op ⦋0⦌) G, η', hLGTrunc, ?_⟩
  exact (isNConnective_iff_of_commSq εIso (Iso.refl _)
    (by rw [Iso.refl_hom, Category.comp_id, hη']) _).2 hLηConn

end ToposTruncations

end

end HigherToposTheory


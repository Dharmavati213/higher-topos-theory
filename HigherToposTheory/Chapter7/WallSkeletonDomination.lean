module
public import HigherToposTheory.Chapter5.WallTerminalActualClosure
import Mathlib.LinearAlgebra.Finsupp.Pi
public import HigherToposTheory.Chapter5.WallRelativeCoverCokernel
public import HigherToposTheory.Chapter5.WallNormalizedChainDomination
public import HigherToposTheory.Chapter7.SpaceHomotopyDimensionComplete
import HigherToposTheory.Chapter5.FiniteWeakEquivalenceModels
import all HigherToposTheory.Chapter5.SimplicialCoveringHomology

/-!
# Covering chains of the skeleton domination

For [HTT Example 7.2.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=736),
use the actual skeleton retraction in the first two steps of
[Yonoha's Wall argument](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3586#issuecomment-8027980770).
The coefficient ring may be noncommutative. No cell set is assumed finite.
-/

public section

open CategoryTheory Limits SSet HomologicalComplex

universe u

namespace HigherToposTheory.WallSkeleton

private theorem dimension (K : SSet.{u}) (m : ℕ) :
    (K.skeleton m : SSet.{u}).HasDimensionLT m := by
  refine ⟨fun n hn ↦ ?_⟩
  rw [Subcomplex.degenerate_eq_top_iff, Set.inter_eq_right]
  intro x hx
  by_contra hnd
  exact hn.not_gt ((K.mem_skeleton_obj_iff_of_nonDegenerate ⟨x, hnd⟩ m).1 hx)

/-- The section of the realized skeleton induces a chain homotopy domination
of the original normalized cover. The dominating complex is the cover of
the strict skeleton, classified by the indicated simplicial representative. -/
theorem coverDomination (X : KanCat.{u}) (n : ℕ)
    (h : IsHomotopyRetractOfCWComplex (toTop.obj X.obj) n)
    {G : Type u} [Group G] (α : X.obj ⟶ BG G) :
    ∃ (r : (X.obj.skeleton (n + 1) : SSet.{u}) ⟶ X.obj)
      (a : coverNormalizedChainComplex α ⟶ coverNormalizedChainComplex (r ≫ α)),
      Nonempty (_root_.Homotopy (a ≫ coverNormalizedChainComplexMap r α) (𝟙 _)) ∧
      ∀ k > n, IsZero ((coverNormalizedChainComplex (r ≫ α)).X k) := by
  obtain ⟨s, hs⟩ := exists_skeleton_retraction_of_isHomotopyRetractOfCWComplex X n h
  let : X.obj.KanComplex := X.property
  let K : SSet.{u} := X.obj.skeleton (n + 1)
  let Y := TopCat.toSSet.obj (toTop.obj K)
  let : Y.KanComplex := singularSet_kanComplex _
  let i : K ⟶ Y := sSetTopAdj.unit.app K
  let t : X.obj ⟶ Y := sSetTopAdj.homEquiv _ _ s
  let ε := sSetTopAdj.counit.app (toTop.obj K)
  let j := (X.obj.skeleton (n + 1)).ι
  obtain ⟨r, hr, -⟩ := exists_originalKan_map_realizationClass (ε ≫ toTop.map j)
  have ht : toTop.map t ≫ ε = s := by
    rw [show toTop.map t ≫ ε = _ from (sSetTopAdj.homEquiv_counit _ _ t).symm]
    exact Equiv.symm_apply_apply _ _
  have htr : Nonempty (SSet.Homotopy (t ≫ r) (𝟙 X.obj)) := by
    apply (originalKan_realization_homotopic_iff _ _).1
    rw [Functor.map_comp, toTop.map_id]
    refine (hr.comp (ContinuousMap.Homotopic.refl (toTop.map t).hom)).trans ?_
    rw [← TopCat.hom_comp, ← Category.assoc, ht]
    exact hs
  obtain ⟨H⟩ := htr
  obtain ⟨a, ha⟩ := exists_coverNormalizedChainComplex_homotopyDomination
    (Y := Y) (i := i) (simplicialGeometricWeakEquivalences_unit K) H α
  refine ⟨i ≫ r, a, ha, fun k hk ↦ ModuleCat.isZero_iff_subsingleton.mpr ?_⟩
  let : K.HasDimensionLT (n + 1) := dimension X.obj _
  exact coverNormalizedChainComplex_subsingleton_of_hasDimensionLT ((i ≫ r) ≫ α) _ k hk

section

variable {R : Type u} [Ring R] {C D : ChainComplex (ModuleCat.{u} R) ℕ}

/-- A contracting homotopy above the skeleton bound makes every twisted
cocycle in degree `n + 1` a coboundary, including the corestriction of the
boundary to its image. -/
theorem coboundary {a : C ⟶ D} {b : D ⟶ C} (H : _root_.Homotopy (a ≫ b) (𝟙 C))
    {n : ℕ} (hD : IsZero (D.X (n + 1))) {M : ModuleCat.{u} R}
    (c : C.X (n + 1) ⟶ M) (hc : C.d (n + 2) (n + 1) ≫ c = 0) :
    ∃ t : C.X n ⟶ M, C.d (n + 1) n ≫ t = c := by
  refine ⟨H.symm.hom n (n + 1) ≫ c, ?_⟩
  have e := congrArg (fun f ↦ f ≫ c) (H.symm.comm (n + 1))
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 2) (n + 1) from rfl),
    id_f, Category.id_comp, comp_f, hD.eq_of_tgt (a.f (n + 1)) 0, zero_comp, add_zero,
    Preadditive.add_comp, Category.assoc, Category.assoc, hc, comp_zero, add_zero] at e
  exact e.symm

/-- The quotient by the actual boundaries is a retract of the chain group.
Here `pOpcycles` is the quotient and the section descends `1 - jt`, where
`t` is the primitive of the boundary with coefficients in its image. -/
theorem splitOpcycles {a : C ⟶ D} {b : D ⟶ C} (H : _root_.Homotopy (a ≫ b) (𝟙 C))
    {n : ℕ} (hD : IsZero (D.X (n + 1))) :
    ∃ v : C.opcycles n ⟶ C.X n, v ≫ C.pOpcycles n = 𝟙 _ := by
  let d := C.d (n + 1) n
  let c := factorThruImage d
  let j := image.ι d
  have hc : c ≫ j = d := image.fac d
  have hz : C.d (n + 2) (n + 1) ≫ c = 0 := by
    apply (cancel_mono j).1
    rw [Category.assoc, hc, zero_comp]
    exact C.d_comp_d _ _ _
  obtain ⟨t, ht⟩ := coboundary H hD c hz
  have hj : j ≫ C.pOpcycles n = 0 := by
    apply (cancel_epi c).1
    rw [← Category.assoc, hc, comp_zero]
    exact C.d_pOpcycles _ _
  let u := 𝟙 (C.X n) - t ≫ j
  have hu : C.d (n + 1) n ≫ u = 0 := by
    dsimp only [u]
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, ht, hc, sub_self]
  refine ⟨C.descOpcycles u (n + 1) (ChainComplex.prev _ _) hu, ?_⟩
  apply (cancel_epi (C.pOpcycles n)).1
  rw [← Category.assoc, p_descOpcycles, Category.comp_id]
  dsimp only [u]
  rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hj, comp_zero, sub_zero]

end

/-- Wall's projective quotient on the actual normalized chains of the cover
selected by `α`, without a finite domination hypothesis. -/
theorem projectiveOpcycles (X : KanCat.{u}) (n : ℕ)
    (h : IsHomotopyRetractOfCWComplex (toTop.obj X.obj) n)
    {G : Type u} [Group G] (α : X.obj ⟶ BG G) :
    Module.Projective (MonoidAlgebra ℤ G) ((coverNormalizedChainComplex α).opcycles n) := by
  obtain ⟨r, a, ⟨H⟩, hD⟩ := coverDomination X n h α
  obtain ⟨v, hv⟩ := splitOpcycles H (hD (n + 1) (by omega))
  exact Module.Projective.of_split v.hom ((coverNormalizedChainComplex α).pOpcycles n).hom
    (ModuleCat.hom_ext_iff.mp hv)

/-- The homology of the covering space vanishes strictly above the bound. -/
theorem isZeroCoverHomology (X : KanCat.{u}) (n : ℕ)
    (h : IsHomotopyRetractOfCWComplex (toTop.obj X.obj) n)
    {G : Type u} [Group G] (α : X.obj ⟶ BG G) (k : ℕ) (hk : n < k) :
    IsZero ((coverNormalizedChainComplex α).homology k) := by
  obtain ⟨r, a, ⟨H⟩, hD⟩ := coverDomination X n h α
  have hz := (ExactAt.of_isZero (hD k hk)).isZero_homology
  have e := H.homologyMap_eq k
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id, hz.eq_of_tgt (HomologicalComplex.homologyMap a k) 0, zero_comp] at e
  exact (IsZero.iff_id_eq_zero _).mpr e.symm

section Relative

variable {G : Type u} [Group G] {X : SSet.{u}} (α : X ⟶ BG G) (n : ℕ)

/-- Normalized chains of the cover relative to the strict skeleton at `n`. -/
noncomputable abbrev relativeChains :=
  cokernel (coverNormalizedChainComplexMap (X.skeleton n).ι α)

private theorem relativeChainsZero (k : ℕ) (hk : k < n) :
    IsZero ((relativeChains α n).X k) := by
  let i := (X.skeleton n).ι
  let f := (coverNormalizedChainComplexMap i α).f k
  have : Mono f := coverNormalizedChainComplexMap_mono_f i α k
  have : Epi f := by
    constructor
    intro M b c h
    let e := coverNormalizedChainComplex_degreeEquiv α k
    have he : b.hom.comp e.symm.toLinearMap = c.hom.comp e.symm.toLinearMap := by
      apply Finsupp.lhom_ext'
      intro x
      apply LinearMap.ext_ring
      have hx : e.symm (Finsupp.single x 1) = coverNormalizedSimplex α (x.val, (1 : G)) 1 := by
        apply e.injective
        rw [LinearEquiv.apply_symm_apply, coverNormalizedChainComplex_degreeEquiv_ι,
          ← MonoidAlgebra.one_def]
      change b (e.symm (Finsupp.single x 1)) = c (e.symm (Finsupp.single x 1))
      rw [hx]
      let y : (X.skeleton n : SSet.{u}).obj _ := ⟨x.val, by
        rw [X.skeleton_obj_eq_top hk]
        trivial⟩
      have hy := ConcreteCategory.congr_hom h (coverNormalizedSimplex (i ≫ α) (y, (1 : G)) 1)
      rw [ModuleCat.comp_apply, ModuleCat.comp_apply, coverNormalizedChainComplexMap_simplex] at hy
      exact hy
    apply ModuleCat.hom_ext
    ext x
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using
      LinearMap.congr_fun he (e x)
  exact ((coverNormalizedChainComplex_shortExact i α).map_of_exact
    (eval _ _ k)).isIso_f_iff.mp (isIso_of_mono_of_epi f)

private theorem relativeProjectionIso (k : ℕ) (hk : n ≤ k) :
    IsIso ((cokernel.π (coverNormalizedChainComplexMap (X.skeleton n).ι α)).f k) := by
  let i := (X.skeleton n).ι
  let : (X.skeleton n : SSet.{u}).HasDimensionLT n := dimension X _
  exact ((coverNormalizedChainComplex_shortExact i α).map_of_exact
    (eval _ _ k)).isIso_g_iff.mpr (ModuleCat.isZero_iff_subsingleton.mpr
      (coverNormalizedChainComplex_subsingleton_of_hasDimensionLT (i ≫ α) n k hk))

/-- Relative homology in degree `n` is the absolute chain group modulo the
image of the next differential. The absolute differential out of degree
`n` need not vanish. -/
noncomputable def relativeTopIso (hn : 0 < n) :
    (relativeChains α n).homology n ≅ (coverNormalizedChainComplex α).opcycles n := by
  let C := relativeChains α n
  let p := cokernel.π (coverNormalizedChainComplexMap (X.skeleton n).ι α)
  have hι : IsIso (C.homologyι n) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact C.isIso_homologyι _ k (ChainComplex.next_nat_succ k)
      ((relativeChainsZero α _ k (by omega)).eq_of_tgt _ _)
  have hp : IsIso (opcyclesMap p n) := by
    apply ShortComplex.isIso_opcyclesMap_of_isIso_of_epi' ((shortComplexFunctor _ _ n).map p)
    · exact relativeProjectionIso α n n le_rfl
    · have : IsIso (p.f ((ComplexShape.down ℕ).prev n)) :=
        relativeProjectionIso α n _ (by rw [ChainComplex.prev]; omega)
      exact inferInstanceAs (Epi (p.f ((ComplexShape.down ℕ).prev n)))
  exact asIso (C.homologyι n) ≪≫ (asIso (opcyclesMap p n)).symm

end Relative

/-- The relative chains for the actual pair of the cover and its strict
skeleton have projective homology in degree `n` and no other homology. -/
theorem relativeHomology (X : KanCat.{u}) (n : ℕ) (hn : 0 < n)
    (h : IsHomotopyRetractOfCWComplex (toTop.obj X.obj) n)
    {G : Type u} [Group G] (α : X.obj ⟶ BG G) :
    Module.Projective (MonoidAlgebra ℤ G) ((relativeChains α n).homology n) ∧
    ∀ k, k ≠ n → IsZero ((relativeChains α n).homology k) := by
  have := projectiveOpcycles X n h α
  refine ⟨Module.Projective.of_equiv (relativeTopIso α n hn).symm.toLinearEquiv, ?_⟩
  intro k hk
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · exact (ExactAt.of_isZero (relativeChainsZero α n k hlt)).isZero_homology
  let p := cokernel.π (coverNormalizedChainComplexMap (X.obj.skeleton n).ι α)
  have hp : QuasiIsoAt p k := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_trans hn hgt))
    rw [quasiIsoAt_iff' p (l + 2) (l + 1) l (ChainComplex.prev _ _) (ChainComplex.next_nat_succ l)]
    have : IsIso (p.f (l + 2)) := relativeProjectionIso α n _ (by omega)
    have : IsIso (p.f (l + 1)) := relativeProjectionIso α n _ (by omega)
    have : IsIso (p.f l) := relativeProjectionIso α n _ (by omega)
    exact @ShortComplex.quasiIso_of_epi_of_isIso_of_mono _ _ _ _ _ _ _
      ((shortComplexFunctor' _ _ (l + 2) (l + 1) l).map p)
      (inferInstanceAs (Epi (p.f (l + 2)))) (inferInstanceAs (IsIso (p.f (l + 1))))
      (inferInstanceAs (Mono (p.f l)))
  exact (isZeroCoverHomology X n h α k hgt).of_iso (isoOfQuasiIsoAt p k).symm

/-!
### Arbitrary free stabilization

Adapted for the explicit countable direct sum in Wall, Theorem E, from
[AxiomMath/Stacks, EilenbergSwindle](https://github.com/AxiomMath/Stacks/blob/f56a316ddf7a930906d88b78d6f9a2668cffd0cf/StacksFrontier/Algebra/Module/EilenbergSwindle.lean)
and [BigProjective](https://github.com/AxiomMath/Stacks/blob/f56a316ddf7a930906d88b78d6f9a2668cffd0cf/StacksFrontier/Algebra/Module/EilenbergSwindle/BigProjective.lean)
(Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`). The free module here
is a countable sum of the original free module, so no assumption on its rank is needed.
-/

/-- A linear map `i : P → M` with a retraction `s : M → P` splits `M` as `P × ker s`. -/
private noncomputable def splitLinearEquiv {R M P : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    (i : P →ₗ[R] M) (s : M →ₗ[R] P) (h : s.comp i = LinearMap.id) :
    M ≃ₗ[R] P × LinearMap.ker s := by
  have hi (x : P) : s (i x) = x := DFunLike.congr_fun h x
  let f : M →ₗ[R] P × LinearMap.ker s :=
    { toFun := fun x ↦ (s x, ⟨x - i (s x), by
          rw [LinearMap.mem_ker, map_sub, hi, sub_self]⟩)
      map_add' := by
        intro x y
        apply Prod.ext
        · simp
        · apply Subtype.ext
          change x + y - i (s (x + y)) = (x - i (s x)) + (y - i (s y))
          simp only [map_add]
          abel
      map_smul' := by
        intro r x
        apply Prod.ext
        · simp
        · apply Subtype.ext
          change r • x - i (s (r • x)) = r • (x - i (s x))
          simp [smul_sub] }
  let g : (P × LinearMap.ker s) →ₗ[R] M := i.coprod (LinearMap.ker s).subtype
  refine LinearEquiv.ofLinearMap f g ?_ ?_
  · apply DFunLike.ext _ _
    rintro ⟨x, y⟩
    apply Prod.ext
    · change s (i x + y) = x
      rw [map_add, hi, LinearMap.mem_ker.mp y.property, add_zero]
    · apply Subtype.ext
      change i x + y - i (s (i x + y)) = y
      rw [map_add, hi, LinearMap.mem_ker.mp y.property, add_zero]
      abel
  · apply DFunLike.ext _ _
    intro x
    change i (s x) + (x - i (s x)) = x
    abel

/-- Codomain product split of a finsupp:
`(α →₀ M × N) ≃ₗ[R] (α →₀ M) × (α →₀ N)`. -/
private noncomputable def prodSplit (R α M N : Type*) [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] :
    (α →₀ M × N) ≃ₗ[R] (α →₀ M) × (α →₀ N) where
  toFun f := (f.mapRange Prod.fst rfl, f.mapRange Prod.snd rfl)
  invFun p := Finsupp.zipWith Prod.mk rfl p.1 p.2
  left_inv f := by ext a <;> simp
  right_inv := by rintro ⟨g, h⟩; ext a <;> simp
  map_add' x y := by ext a <;> simp
  map_smul' c x := by ext a <;> simp

/-- Shift isomorphism `(ℕ →₀ A) ≃ₗ[R] A × (ℕ →₀ A)`.
(Named `finsuppShiftNat` to avoid a clash with `CategoryTheory.shift` in the
stacks environment.) -/
private noncomputable def finsuppShiftNat (R A : Type*) [Semiring R] [AddCommMonoid A]
    [Module R A] : (ℕ →₀ A) ≃ₗ[R] A × (ℕ →₀ A) :=
  (Finsupp.domLCongr
      (Classical.choice (nonempty_equiv_of_countable (α := Unit ⊕ ℕ) (β := ℕ))).symm).trans
    ((Finsupp.sumFinsuppLEquivProdFinsupp R).trans
      ((Finsupp.uniqueLinearEquiv R A ()).prodCongr (LinearEquiv.refl R _)))

/-- The countable sum of the free module containing a projective summand
absorbs one additional copy of that summand. -/
theorem freeStabilization {R P : Type u} [Ring R] [AddCommGroup P] [Module R P]
    [Module.Projective R P] :
    ∃ J : Type u, Module.Free R (P × (J →₀ R)) := by
  obtain ⟨M, _, _, _, i, s, hi⟩ := Module.Projective.iff_split.mp
    (inferInstance : Module.Projective R P)
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup R
  let e₀ : M ≃ₗ[R] P × LinearMap.ker s := splitLinearEquiv i s hi
  let e₁ : (ℕ →₀ M) ≃ₗ[R] (ℕ →₀ P × LinearMap.ker s) := Finsupp.mapRange.linearEquiv e₀
  let e := e₁.trans
    (prodSplit R ℕ P (LinearMap.ker s))
  let a : (P × (ℕ →₀ M)) ≃ₗ[R] (ℕ →₀ M) :=
    ((LinearEquiv.refl R P).prodCongr e).trans
      ((LinearEquiv.prodAssoc R P (ℕ →₀ P) (ℕ →₀ LinearMap.ker s)).symm.trans
        (((finsuppShiftNat R P).symm.prodCongr (LinearEquiv.refl R _)).trans e.symm))
  let b := Module.Free.chooseBasis R (ℕ →₀ M)
  exact ⟨_, Module.Free.of_equiv (a.symm.trans ((LinearEquiv.refl R P).prodCongr b.repr))⟩

open ConnectedWallConverseAssembly WallBoundary NullCellStabilization
open scoped Simplicial

/-- Attach the spheres from Wall's free stabilization to the actual
`m`-skeleton. Their new generators occur in degree `m + 1` in the
relative homology of the lifted mapping cylinder of the collapse extension. -/
theorem stabilizedHomology (X : KanCat.{u}) (m : ℕ)
    (h : IsHomotopyRetractOfCWComplex (toTop.obj X.obj) (m + 1 : ℕ))
    {G : Type u} [Group G] (α : X.obj ⟶ BG G)
    (z : (X.obj.skeleton (m + 1) : SSet.{u}) _⦋0⦌) :
    ∃ J : Type u,
      let g := NullCellStabilization.extend _ z m J (X.obj.skeleton (m + 1)).ι
      let C := liftedCylinderRelativeChains g α
      Module.Free (MonoidAlgebra ℤ G) (C.homology (m + 1)) ∧
        ∀ k, k ≠ m + 1 → IsZero (C.homology k) := by
  let : X.obj.KanComplex := X.property
  let i := (X.obj.skeleton (m + 1)).ι
  let f := coverNormalizedChainComplexMap i α
  let S := ShortComplex.cokernelSequence f
  have : QuasiIso (wallRelativeConeToCokernel S) :=
    quasiIso_wallRelativeConeToCokernel S (coverNormalizedChainComplex_shortExact i α)
  let e k := isoOfQuasiIsoAt (wallRelativeConeToCokernel S) k
  obtain ⟨hP, hOther⟩ := relativeHomology X (m + 1) (by omega) h α
  let R := MonoidAlgebra ℤ G
  let H := (homotopyCofiber f).homology (m + 1)
  let : Module.Projective R (S.X₃.homology (m + 1)) := hP
  have : Module.Projective R H := Module.Projective.of_equiv (e (m + 1)).symm.toLinearEquiv
  obtain ⟨J, hF⟩ := freeStabilization (R := R) (P := H)
  let F := (ModuleCat.free R).obj J
  let g := NullCellStabilization.extend _ z m J i
  let eCyl k := homotopyCofiber_homologyIso_coverNormalizedRelative g α k
  let eStab k := nullCellRelativeConeHomologyIso i α z m J k
  let E := (eCyl (m + 1)).symm ≪≫ eStab (m + 1) ≪≫
    wallStabilizedConeTerminalHomologyIso f m F ≪≫ ModuleCat.biprodIsoProd H F
  let : Module.Free (MonoidAlgebra ℤ G) (ModuleCat.of R (H × F)) := hF
  refine ⟨J, Module.Free.of_equiv E.symm.toLinearEquiv, ?_⟩
  intro k hk
  apply (eCyl k).isZero_iff.mp
  apply (eStab k).isZero_iff.mpr
  rw [← exactAt_iff_isZero_homology, wallStabilizedCone_exactAt_iff f m F k hk,
    exactAt_iff_isZero_homology]
  exact (e k).isZero_iff.mpr (hOther k hk)

end HigherToposTheory.WallSkeleton

module

public import HigherToposTheory.Chapter4.PointwiseKanExtensionBoundary
public import HigherToposTheory.Chapter4.RelativeInitialProductBoundary
import all HigherToposTheory.Chapter4.RelativeInitialProductBoundary
public import HigherToposTheory.Chapter4.RelativeColimits
public import HigherToposTheory.Chapter4.RelativeColimitBaseChange
public import HigherToposTheory.Chapter4.RelativeInitialityComparison
public import HigherToposTheory.Chapter4.RelativeColimitInvariance
public import HigherToposTheory.Chapter4.ParametrizedFatUndercategoryFiberNaturality
import all HigherToposTheory.Chapter2.ProductSimplexTests
import all HigherToposTheory.Chapter4.PointwiseKanExtensionDegenerateLink

/-!
# Relative initiality in the boundary-cell lift

The boundary-cell proof of HTT Lemma 4.3.2.12 uses a relative comma colimit
to identify a relative initial vertex in an undercategory. Relative
initiality in the first parameter fiber then gives the strict product-boundary
filler in the total comparison.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (leftAnodyneExtensions)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.PointwiseKanExtension

private theorem isRelativeInitialVertex_iff_isRelativeInitial {C D : SSet.{u}}
    (p : C ⟶ D) (x : C _⦋0⦌) :
    IsRelativeInitialVertex p x ↔ IsRelativeInitial p x := by
  rw [isRelativeInitial_iff_isRelativeColimit_empty, SSet.comp_const]
  change trivialKanFibrations _ ↔
    trivialKanFibrations (simplicialUndercategoryRelativeComparison _ _ _)
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  exact ((MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
    (simplicialUndercategoryRelativeComparisonIsoShared _ _ _)).symm

/-- The relative colimit of the actual comma cone singles out a relative
initial vertex of the postcomposition map on its ordinary undercategory. -/
theorem isRelativeInitial_undercategory_of_isRelativeColimitDiagram {K C D : SSet.{u}}
    (p : C ⟶ D) (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (hf : IsRelativeColimitDiagram p f) :
    IsRelativeInitial (simplicialUndercategoryPostcomp (simplicialJoinInl K Δ[0] ≫ f) p)
      ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ f)).symm ⟨f, rfl⟩) :=
  (isRelativeColimit_iff_isRelativeInitial_undercategory p f).1
    ((HigherToposTheory.isRelativeColimitDiagram_iff_shared p f).2
      ((isRelativeColimitDiagram_iff_rlp p f).1 hf))

/-- Restrict an outside-cell cone on its diagram while fixing its apex. -/
noncomputable abbrev restrictRelativeCone {K L C : SSet.{u}} (i : K ⟶ L)
    (f : simplicialJoin L (Δ[0] : SSet.{u}) ⟶ C) : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C :=
  simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ f

/-- The first-vertex restriction of the actual outside link is a trivial Kan
fibration. Restricting the relative comma colimit along it keeps the chosen
apex and produces the cone on the outside link used by the joined cell. -/
theorem isRelativeColimitDiagram_restrictOutsideCellFirstVertexLink
    {B C D : SSet.{u}} [B.Quasicategory] [C.Quasicategory] [D.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) (s : OutsideSimplex P)
    (p : C ⟶ D) [InnerFibration p]
    (f : simplicialJoin (cellLink P (outsideVertexIndex (outsideCellFirstVertex P s))) Δ[0] ⟶ C)
    (hf : IsRelativeColimitDiagram p f) :
    IsRelativeColimitDiagram p (restrictRelativeCone (outsideCellFirstVertexLink P s) f) := by
  let R := outsideCellFirstVertexLink P s
  have hR : trivialKanFibrations R := by
    have transport {A K T : SSet.{u}} (i : A ⟶ B) (σ : K ⟶ B) (k : T ⟶ K)
        {τ : T ⟶ B} (h : k ≫ σ = τ) (hk : leftAnodyneExtensions k) :
        trivialKanFibrations (linkRestriction i k h) := by
      subst τ
      exact trivialKanFibrations_linkRestrict i σ k hk
    exact transport _ _ _ (outsideCellFirstVertex_map P s).symm
      (leftAnodyneExtensions_firstVertex _)
  have hcofinal : IsCofinal R := isCofinal_of_trivialKanFibrations hR
  have hc : HigherToposTheory.IsRelativeColimitDiagram p f :=
    (HigherToposTheory.isRelativeColimitDiagram_iff_shared p f).2
      ((isRelativeColimitDiagram_iff_rlp p f).1 hf)
  have hrestrict : HigherToposTheory.IsRelativeColimitDiagram p (restrictRelativeCone R f) :=
    (trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal p hcofinal f).1 hc
  exact (isRelativeColimitDiagram_iff_rlp _ _).2
    ((HigherToposTheory.isRelativeColimitDiagram_iff_shared _ _).1 hrestrict)

open ParametrizedFatUndercategory

private theorem innerFibration_constantShapeMap {C D S : SSet.{u}} (p : C ⟶ D)
    [InnerFibration p] : InnerFibration (constantShapeMap S p).left := by
  rw [constantShapeMap_left]
  exact ⟨innerFibrations.of_isPullback (isPullback_whiskerRight_fst (T := S) p).flip
    (mem_innerFibrations p)⟩

private theorem pullback_postcomp_eq_baseChangeMap {S : SSet.{u}} {K X Y : Over S}
    (q : K ⟶ X) (p : X ⟶ Y) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    ((Over.pullback s).map (postcomp q p)).left = baseChangeMap (Over.w (postcomp q p)) s := by
  apply pullback.hom_ext
  · simp [Over.pullback_map_left]
  · simp [Over.pullback_map_left]

/-- A relative colimit of the evaluated diagram gives relative initiality
in the strict parameter fiber, at the image of that specified cone. -/
theorem isRelativeInitial_parametrizedFiber_of_isRelativeColimitDiagram
    {K C D S : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (q : constantShape K S ⟶ constantShape C S) (p : C ⟶ D) [InnerFibration p]
    (s : (Δ[0] : SSet.{u}) ⟶ S) (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (hdiagram : simplicialJoinInl K Δ[0] ≫ f = constantShapeDiagramAtVertex q s)
    (hf : IsRelativeColimitDiagram p f) :
    IsRelativeInitial (baseChangeMap (Over.w (postcomp q (constantShapeMap S p))) s)
      ((constantShapeVertexThinComparison q s).app (op ⦋0⦌)
        ((simplicialUndercategoryVertexEquiv (constantShapeDiagramAtVertex q s)).symm ⟨f, hdiagram⟩)) := by
  let q' := q ≫ constantShapeMap S p
  let φ := postcomp q (constantShapeMap S p)
  let source := constantShapeDiagramAtVertex q s
  let target := constantShapeDiagramAtVertex q' s
  have htarget : source ≫ p = target := (constantShapeDiagramAtVertex_postcomp q p s).symm
  let top := simplicialUndercategoryChange source (𝟙 K) p
    (by rw [Category.id_comp, htarget])
  have htop (t : K ⟶ D) (ht : source ≫ p = t) :
      InnerFibration (simplicialUndercategoryChange source (𝟙 K) p
        (by rw [Category.id_comp, ht])) := by
    subst t
    exact innerFibration_simplicialUndercategoryPostcomp source p
  let : InnerFibration top := htop target htarget
  let : (simplicialUndercategory source).Quasicategory := quasicategory_simplicialUndercategory _
  let : (simplicialUndercategory target).Quasicategory := quasicategory_simplicialUndercategory _
  let : InnerFibration (constantShapeMap S p).left := innerFibration_constantShapeMap p
  let : InnerFibration φ.left := innerFibration_postcomp_constantShape K q _
  let bottom := baseChangeMap (Over.w φ) s
  let : InnerFibration bottom := innerFibration_baseChangeMap (Over.w φ) s
  let : InnerFibration (pullback.snd (obj q).hom s) := by
    let : InnerFibration (obj q).hom := (isCartesianFibration_parametrizedProductProjection K q).innerFibration
    infer_instance
  let : InnerFibration (pullback.snd (obj q').hom s) := by
    let : InnerFibration (obj q').hom := (isCartesianFibration_parametrizedProductProjection K q').innerFibration
    infer_instance
  let : ((Over.pullback s).obj (obj q)).left.Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (obj q).hom s)
  let : ((Over.pullback s).obj (obj q')).left.Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (obj q').hom s)
  have comm : top ≫ constantShapeVertexThinComparison q' s =
      constantShapeVertexThinComparison q s ≫ bottom := by
    change top ≫ constantShapeVertexThinComparison q' s =
      constantShapeVertexThinComparison q s ≫ baseChangeMap (Over.w φ) s
    rw [← pullback_postcomp_eq_baseChangeMap q (constantShapeMap S p) s]
    exact (constantShapeVertexThinComparison_postcomp q p s).symm
  let c := (simplicialUndercategoryVertexEquiv source).symm ⟨f, hdiagram⟩
  apply (isRelativeInitial_iff_of_categoricalEquivalences comm
    (categoricalEquivalences_constantShapeVertexThinComparison q s)
    (categoricalEquivalences_constantShapeVertexThinComparison q' s) c).1
  have init (a : K ⟶ C) (ha : simplicialJoinInl K Δ[0] ≫ f = a)
      (b : K ⟶ D) (hb : a ≫ p = b) :
      IsRelativeInitial (simplicialUndercategoryChange a (𝟙 K) p
        (by rw [Category.id_comp, hb]))
        ((simplicialUndercategoryVertexEquiv a).symm ⟨f, ha⟩) := by
    subst a
    subst b
    exact isRelativeInitial_undercategory_of_isRelativeColimitDiagram p f hf
  exact init source hdiagram target htarget

/-- Apply the first-fiber initiality criterion of HTT 4.3.1.14 to the
original first vertex of the actual product-boundary square. -/
theorem hasLift_productBoundary_of_fiber_isRelativeInitial {C D S : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] [S.Quasicategory]
    {p : C ⟶ D} {q : C ⟶ S} {r : D ⟶ S} (w : p ≫ r = q)
    [InnerFibration p] [InnerFibration r] (hq : IsCartesianFibration q)
    (hpres : ∀ e : (Δ[1] : SSet.{u}) ⟶ C, IsCartesianEdge q e → IsCartesianEdge r (e ≫ p))
    (m n : ℕ) {f : (productBoundary m (n + 1) : SSet.{u}) ⟶ C}
    {g : (Δ[m] : SSet.{u}) ⊗ (Δ[n + 1] : SSet.{u}) ⟶ D}
    (sq : CommSq f (productBoundary m (n + 1)).ι p g)
    (hfirst : let x := f.app (op ⦋0⦌) (productBoundaryFirstVertex m n)
      IsRelativeInitial (baseChangeMap w (SSet.const (q.app (op ⦋0⦌) x)))
        (strictFiberVertex q x rfl)) : sq.HasLift := by
  let x := f.app (op ⦋0⦌) (productBoundaryFirstVertex m n)
  exact hasLift_productBoundary_of_isRelativeInitialVertex m n sq
    ((isRelativeInitialVertex_iff_isRelativeInitial p x).2
      (isRelativeInitial_of_fiber_isRelativeInitial w hq hpres x hfirst))

/-- A parametrized product boundary lifts when its first vertex is the
image, in the actual parameter fiber, of the specified relative comma colimit. -/
theorem hasLift_productBoundary_of_parametrizedCommaColimit
    {K C D S : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [S.Quasicategory]
    (q : constantShape K S ⟶ constantShape C S) (p : C ⟶ D) [InnerFibration p]
    (m n : ℕ) {b : (productBoundary m (n + 1) : SSet.{u}) ⟶ (obj q).left}
    {g : (Δ[m] : SSet.{u}) ⊗ (Δ[n + 1] : SSet.{u}) ⟶ (obj (q ≫ constantShapeMap S p)).left}
    (sq : CommSq b (productBoundary m (n + 1)).ι (postcomp q (constantShapeMap S p)).left g)
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (hf : IsRelativeColimitDiagram p f)
    (hdiagram : let x := b.app (op ⦋0⦌) (productBoundaryFirstVertex m n)
      simplicialJoinInl K Δ[0] ≫ f = constantShapeDiagramAtVertex q (SSet.const ((obj q).hom.app (op ⦋0⦌) x)))
    (hvertex : let x := b.app (op ⦋0⦌) (productBoundaryFirstVertex m n)
      let s : (Δ[0] : SSet.{u}) ⟶ S := SSet.const ((obj q).hom.app (op ⦋0⦌) x)
      strictFiberVertex (obj q).hom x rfl =
        (constantShapeVertexThinComparison q s).app (op ⦋0⦌)
          ((simplicialUndercategoryVertexEquiv (constantShapeDiagramAtVertex q s)).symm ⟨f, hdiagram⟩)) :
    sq.HasLift := by
  let : InnerFibration (constantShapeMap S p).left := innerFibration_constantShapeMap p
  let : InnerFibration (postcomp q (constantShapeMap S p)).left :=
    innerFibration_postcomp_constantShape K q _
  let hq := isCartesianFibration_parametrizedProductProjection K q
  let hr := isCartesianFibration_parametrizedProductProjection K (q ≫ constantShapeMap S p)
  let : InnerFibration (obj q).hom := hq.innerFibration
  let : InnerFibration (obj (q ≫ constantShapeMap S p)).hom := hr.innerFibration
  let : (obj q).left.Quasicategory := quasicategory_of_innerFibration (obj q).hom
  let : (obj (q ≫ constantShapeMap S p)).left.Quasicategory :=
    quasicategory_of_innerFibration (obj (q ≫ constantShapeMap S p)).hom
  apply hasLift_productBoundary_of_fiber_isRelativeInitial
    (postcomp_constantShapeMap_hom q p) hq (fun _ he ↦ isCartesianEdge_postcomp_constantShapeMap K q p he)
    m n sq
  dsimp only
  rw [hvertex]
  exact isRelativeInitial_parametrizedFiber_of_isRelativeColimitDiagram q p _ f hdiagram hf

/-- The first product-boundary vertex in the parameter-boundary piece. -/
abbrev parameterBoundaryFirstVertex (m n : ℕ) :
    ((Δ[m] : SSet.{u}) ⊗ (∂Δ[n + 1] : SSet.{u})) _⦋0⦌ :=
  (stdSimplex.obj₀Equiv.symm 0, LeanFormalizations.Quasicategories.boundaryFirstVertex n)

/-- Extend the two prescribed families of a parametrized product-boundary
problem. The first vertex lies on the parameter-boundary piece, so its cone
is tested there before gluing that piece to the boundary of the probe. -/
theorem exists_parametrizedProductExtension_of_relativeCommaColimit
    {K C D S : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [S.Quasicategory]
    (q : constantShape K S ⟶ constantShape C S) (p : C ⟶ D) [InnerFibration p]
    (m n : ℕ)
    (a : (∂Δ[m] : SSet.{u}) ⊗ (Δ[n + 1] : SSet.{u}) ⟶ (obj q).left)
    (b : (Δ[m] : SSet.{u}) ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ (obj q).left)
    (g : (Δ[m] : SSet.{u}) ⊗ (Δ[n + 1] : SSet.{u}) ⟶ (obj (q ≫ constantShapeMap S p)).left)
    (hab : (SSet.boundary m).ι ▷ (∂Δ[n + 1] : SSet.{u}) ≫ b =
      (∂Δ[m] : SSet.{u}) ◁ (SSet.boundary (n + 1)).ι ≫ a)
    (ha : a ≫ (postcomp q (constantShapeMap S p)).left = (SSet.boundary m).ι ▷ Δ[n + 1] ≫ g)
    (hb : b ≫ (postcomp q (constantShapeMap S p)).left = Δ[m] ◁ (SSet.boundary (n + 1)).ι ≫ g)
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (hf : IsRelativeColimitDiagram p f)
    (hdiagram :
      let x := b.app (op ⦋0⦌) (parameterBoundaryFirstVertex m n)
      simplicialJoinInl K Δ[0] ≫ f = constantShapeDiagramAtVertex q (SSet.const ((obj q).hom.app (op ⦋0⦌) x)))
    (hvertex :
      let x := b.app (op ⦋0⦌) (parameterBoundaryFirstVertex m n)
      let s : (Δ[0] : SSet.{u}) ⟶ S := SSet.const ((obj q).hom.app (op ⦋0⦌) x)
      strictFiberVertex (obj q).hom x rfl =
        (constantShapeVertexThinComparison q s).app (op ⦋0⦌)
          ((simplicialUndercategoryVertexEquiv (constantShapeDiagramAtVertex q s)).symm ⟨f, hdiagram⟩)) :
    ∃ F : (Δ[m] : SSet.{u}) ⊗ (Δ[n + 1] : SSet.{u}) ⟶ (obj q).left,
      (SSet.boundary m).ι ▷ Δ[n + 1] ≫ F = a ∧
        Δ[m] ◁ (SSet.boundary (n + 1)).ι ≫ F = b ∧
        F ≫ (postcomp q (constantShapeMap S p)).left = g := by
  let po := productBoundary_isPushout.{u} m (n + 1)
  let top := po.desc b a hab
  have hb' : Subcomplex.unionProd.ι₁ (SSet.boundary m) (SSet.boundary (n + 1)) ≫ top = b :=
    po.inl_desc _ _ _
  have ha' : Subcomplex.unionProd.ι₂ (SSet.boundary m) (SSet.boundary (n + 1)) ≫ top = a :=
    po.inr_desc _ _ _
  have sq : CommSq top (productBoundary m (n + 1)).ι (postcomp q (constantShapeMap S p)).left g := ⟨by
    apply po.hom_ext
    · rw [← Category.assoc, hb', ← Category.assoc, Subcomplex.unionProd.ι₁_ι]
      exact hb
    · rw [← Category.assoc, ha', ← Category.assoc, Subcomplex.unionProd.ι₂_ι]
      exact ha⟩
  have hx : top.app (op ⦋0⦌) (productBoundaryFirstVertex m n) =
      b.app (op ⦋0⦌) (parameterBoundaryFirstVertex m n) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hb' (op ⦋0⦌)) _
  have hcorner (x : (obj q).left _⦋0⦌)
      (hx' : x = b.app (op ⦋0⦌) (parameterBoundaryFirstVertex m n))
      (hd : simplicialJoinInl K Δ[0] ≫ f =
        constantShapeDiagramAtVertex q (SSet.const ((obj q).hom.app (op ⦋0⦌) x))) :
      strictFiberVertex (obj q).hom x rfl =
        (constantShapeVertexThinComparison q (SSet.const ((obj q).hom.app (op ⦋0⦌) x))).app
          (op ⦋0⦌) ((simplicialUndercategoryVertexEquiv _).symm ⟨f, hd⟩) := by
    subst x
    exact hvertex
  obtain ⟨F⟩ := (hasLift_productBoundary_of_parametrizedCommaColimit q p m n sq f hf
    (by simpa only [hx] using hdiagram) (hcorner _ hx _)).exists_lift
  refine ⟨F.l, ?_, ?_, F.fac_right⟩
  · rw [← Subcomplex.unionProd.ι₂_ι, Category.assoc, F.fac_left, ha']
  · rw [← Subcomplex.unionProd.ι₁_ι, Category.assoc, F.fac_left, hb']

end HigherToposTheory.PointwiseKanExtension

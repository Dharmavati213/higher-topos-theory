module

public import HigherToposTheory.Chapter4.PointwiseKanExtensionBoundaryInitiality
public import HigherToposTheory.Chapter4.PointwiseKanExtensionBoundarySections
public import HigherToposTheory.Chapter4.PointwiseKanExtensionBoundaryVertex
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Lifting a nondegenerate relative boundary cell

The local square on an outside cell is presented as a square in an ordinary
fat undercategory. Its two sections over the parameter boundary then glue
using relative initiality at the first product vertex.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (snd)
open LeanFormalizations.Quasicategories (boundaryFirstVertex sectionSpace sectionSpaceRestriction)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.PointwiseKanExtension

noncomputable section

open ParametrizedFatUndercategory

/-- A vertex in a pullback to a point is determined by its first projection. -/
private theorem strictFiberPoint_fst_injective {C S : SSet.{u}} (p : C ⟶ S)
    (s : (Δ[0] : SSet.{u}) ⟶ S) :
    Function.Injective ((pullback.fst p s).app (op ⦋0⦌)) := by
  intro x y h
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply SSet.yonedaEquiv.injective
    simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using h
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

set_option backward.isDefEq.respectTransparency false in
/-- The square in the ordinary fat undercategory lifts when its first
product vertex represents the specified relative colimit cone. -/
theorem hasLift_boundaryFamilyFat_of_relativeCommaColimit
    {K D E : SSet.{u}} [D.Quasicategory] [E.Quasicategory]
    (m n : ℕ) (p : D ⟶ E) [InnerFibration p]
    (q : K ⟶ (ihom (Δ[n + 1] : SSet.{u})).obj D)
    {a : (∂Δ[m] : SSet.{u}) ⟶ fatUndercategory q}
    {b : (Δ[m] : SSet.{u}) ⟶ fatUndercategory
      (q ≫ (boundaryFamilyComparison (SSet.boundary (n + 1)).ι p).π)}
    (sq : CommSq a (SSet.boundary m).ι
      (fatUndercategoryPostcomp q (boundaryFamilyComparison (SSet.boundary (n + 1)).ι p).π) b)
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D) (hf : IsRelativeColimitDiagram p f)
    (t : (Δ[0] : SSet.{u}) ⟶ Δ[n + 1])
    (ht :
      let j := (SSet.boundary (n + 1) : (Δ[n + 1] : SSet.{u}).Subcomplex).ι
      let qS := parameterHomEquiv (Δ[n + 1] : SSet.{u}) K D q
      let bS := sectionHomEquivOver q j Δ[m] (b ≫ boundaryFamilyFatFst j p q)
      let x := bS.left.app (op ⦋0⦌) (parameterBoundaryFirstVertex m n)
      t = SSet.const ((obj qS).hom.app (op ⦋0⦌) x))
    (hdiagram : simplicialJoinInl K Δ[0] ≫ f =
      constantShapeDiagramAtVertex (parameterHomEquiv (Δ[n + 1] : SSet.{u}) K D q) t)
    (hvertex :
      let j := (SSet.boundary (n + 1) : (Δ[n + 1] : SSet.{u}).Subcomplex).ι
      let qS := parameterHomEquiv (Δ[n + 1] : SSet.{u}) K D q
      let bS := sectionHomEquivOver q j Δ[m] (b ≫ boundaryFamilyFatFst j p q)
      let x := bS.left.app (op ⦋0⦌) (parameterBoundaryFirstVertex m n)
      (pullback.fst (obj qS).hom t).app (op ⦋0⦌)
        ((constantShapeVertexThinComparison qS t).app (op ⦋0⦌)
          ((simplicialUndercategoryVertexEquiv (constantShapeDiagramAtVertex qS t)).symm ⟨f, hdiagram⟩)) =
        x) :
    sq.HasLift := by
  dsimp only at ht
  subst t
  let i := (SSet.boundary m : (Δ[m] : SSet.{u}).Subcomplex).ι
  let j := (SSet.boundary (n + 1) : (Δ[n + 1] : SSet.{u}).Subcomplex).ι
  let aS := sectionHomEquiv q (∂Δ[m] : SSet.{u}) a
  let bS := sectionHomEquivOver q j Δ[m] (b ≫ boundaryFamilyFatFst j p q)
  let gS := boundaryFamilyTargetSection q p (b ≫ boundaryFamilyFatSnd j p q)
  obtain ⟨hab, ha, hb⟩ := boundaryFamilySections_compatible i j p q sq
  obtain ⟨F, hFa, hFb, hFg⟩ := exists_parametrizedProductExtension_of_relativeCommaColimit
    (parameterHomEquiv (Δ[n + 1] : SSet.{u}) K D q) p m n aS.left bS.left gS.left hab ha hb
    f hf hdiagram (by
      apply strictFiberPoint_fst_injective
      rw [strictFiberVertex_fst]
      exact hvertex.symm)
  exact hasLift_boundaryFamilyFat_of_productExtension i j p q sq F hFa hFb hFg

set_option backward.isDefEq.respectTransparency false in
/-- The relative colimit of the first comma diagram supplies the local
extension for the actual outside cell. -/
theorem relativeBoundaryCellLifts {B D E : SSet.{u}}
    [B.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) (n : ℕ) (p : D ⟶ E) (G : B ⟶ E)
    (hp : categoricalFibrations p)
    (f : (∂Δ[n + 1] : SSet.{u}) ⊗ B ⟶ D) (hf : f ≫ p = snd _ _ ≫ G) :
    RelativeBoundaryCellLifts P n p G f hf := by
  let : InnerFibration p := ((SSet.categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges p).1 hp).1
  let j := (SSet.boundary (n + 1)).ι
  let Q := boundaryFamilyComparison j p
  let H := boundaryFamilyBase j p G f hf
  intro s _ hcolim a ha
  let i := (SSet.boundary s.1).ι
  let K := cellLink P s
  have sq : CommSq a (outsideCellBoundary P s) Q.π (outsideCellEvaluation P s ≫ H) := ⟨ha⟩
  have hLift := hasLift_join_of_fatUndercategoryLift i Q.π
    (categoricalFibrations_boundaryFamilyComparison j p hp) sq (by
      intro q a' b' hb sq'
      let b₀ := b' ≫ boundaryFamilyFatFst j p q
      have hb₀ : (fatUndercategoryHomEquiv _ _ b₀).val =
          fatJoinComparison K Δ[s.1] ≫ outsideCellEvaluation P s ≫ H ≫ Q.fst := by
        rw [fatUndercategoryHomEquiv_boundaryFamilyFatFst, hb]
        simp only [Category.assoc, K, Q]
      let c := restrictRelativeCone (outsideCellFirstVertexLink P s)
        (inducedCommaCone P (boundaryFamilyFirstVertex n f) (outsideCellFirstVertex P s).val)
      have hc : IsRelativeColimitDiagram p c :=
        isRelativeColimitDiagram_restrictOutsideCellFirstVertexLink P s p _ hcolim
      obtain ⟨hdiagram, hcorner⟩ := boundaryCellFirstFiberVertex P s n p G f hf q b₀ hb₀
      let t := boundaryFirstVertexMap n
      let qS := parameterHomEquiv (Δ[n + 1] : SSet.{u}) K D q
      refine hasLift_boundaryFamilyFat_of_relativeCommaColimit s.1 n p q sq' c hc (t ≫ j) ?_ hdiagram ?_
      · exact (sectionHomEquivOver_vertex_base q j b₀
          (SSet.stdSimplex.obj₀Equiv.symm 0) (boundaryFirstVertex n)).symm
      · have hfst := congrArg (fun x ↦
          (pullback.fst (obj qS).hom (t ≫ j)).app (op ⦋0⦌) x) hcorner
        exact hfst.symm.trans (sectionProbeVertexInFiber_first_fst_app s.1 n q b₀))
  obtain ⟨F⟩ := hLift.exists_lift
  exact ⟨F.l, F.fac_left, F.fac_right⟩

/-- Extend the boundary family with the original base and the prescribed
restriction to the full subcategory. -/
theorem exists_boundaryFamilyExtension {B D E : SSet.{u}}
    [B.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) (n : ℕ) (p : D ⟶ E) (G : B ⟶ E)
    (hp : categoricalFibrations p)
    (f : (∂Δ[n + 1] : SSet.{u}) ⊗ B ⟶ D) (hf : f ≫ p = snd _ _ ≫ G)
    (g : (Δ[n + 1] : SSet.{u}) ⊗ (fullSubcategory B P : SSet.{u}) ⟶ D)
    (hg : g ≫ p = snd _ _ ≫ (fullSubcategory B P).ι ≫ G)
    (hfg : (SSet.boundary (n + 1)).ι ▷ _ ≫ g = _ ◁ (fullSubcategory B P).ι ≫ f)
    (hKan : IsPointwiseRelativeLeftKanExtension P
      (boundaryFamilyFirstVertex n ((SSet.boundary (n + 1)).ι ▷ _ ≫ g)) p G
      (boundaryFamilyFirstVertex n f)) :
    ∃ F : (Δ[n + 1] : SSet.{u}) ⊗ B ⟶ D,
      (SSet.boundary (n + 1)).ι ▷ B ≫ F = f ∧
      _ ◁ (fullSubcategory B P).ι ≫ F = g ∧ F ≫ p = snd _ _ ≫ G :=
  exists_boundaryFamilyExtension_of_relativeBoundaryCellLifts P n p G hp f hf g hg hfg hKan
    (relativeBoundaryCellLifts P n p G hp f hf)

/-- The lift with the restricted first vertex written using the bottom
simplex of the section-space square. -/
theorem hasLift_sectionSpaceRestriction_of_restrictedFamily {B D E : SSet.{u}}
    [B.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) (n : ℕ) (p : D ⟶ E) (G : B ⟶ E)
    (hp : categoricalFibrations p)
    {f : (∂Δ[n + 1] : SSet.{u}) ⟶ sectionSpace p G}
    {g : (Δ[n + 1] : SSet.{u}) ⟶ sectionSpace p ((fullSubcategory B P).ι ≫ G)}
    (sq : CommSq f (SSet.boundary (n + 1)).ι
      (sectionSpaceRestriction (fullSubcategory B P).ι p G) g)
    (hKan : IsPointwiseRelativeLeftKanExtension P
      (boundaryFamilyFirstVertex n
        (sectionSpaceParameterFamily p ((fullSubcategory B P).ι ≫ G)
          ((SSet.boundary (n + 1)).ι ≫ g))) p G
      (boundaryFamilyFirstVertex n (sectionSpaceParameterFamily p G f))) :
    sq.HasLift :=
  hasLift_sectionSpaceRestriction_of_relativeBoundaryCellLifts P n p G hp sq hKan
    (relativeBoundaryCellLifts P n p G hp _ (sectionSpaceParameterFamily_base p G f))

/-- **HTT Lemma 4.3.2.12.** A positive-dimensional boundary in the fixed-base
relative functor space fills provided its first vertex is a pointwise left
Kan extension of its restriction to the full subcategory. -/
theorem hasLift_sectionSpaceRestriction {B D E : SSet.{u}}
    [B.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) (n : ℕ) (p : D ⟶ E) (G : B ⟶ E)
    (hp : categoricalFibrations p)
    {f : (∂Δ[n + 1] : SSet.{u}) ⟶ sectionSpace p G}
    {g : (Δ[n + 1] : SSet.{u}) ⟶ sectionSpace p ((fullSubcategory B P).ι ≫ G)}
    (sq : CommSq f (SSet.boundary (n + 1)).ι
      (sectionSpaceRestriction (fullSubcategory B P).ι p G) g)
    (hKan : IsPointwiseRelativeLeftKanExtension P
      ((fullSubcategory B P).ι ≫ boundaryFamilyFirstVertex n (sectionSpaceParameterFamily p G f)) p G
      (boundaryFamilyFirstVertex n (sectionSpaceParameterFamily p G f))) :
    sq.HasLift := by
  apply hasLift_sectionSpaceRestriction_of_restrictedFamily P n p G hp sq
  rw [← sq.w, sectionSpaceParameterFamily_restriction,
    ← parameterVertexInclusion_boundary, parameterVertexInclusion_naturality_assoc,
    parameterVertexInclusion_boundary]
  exact hKan

end

end HigherToposTheory.PointwiseKanExtension

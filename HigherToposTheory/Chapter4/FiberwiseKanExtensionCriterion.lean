module

public import HigherToposTheory.Chapter4.FiberwiseKanExtensionMaps
import HigherToposTheory.Chapter3.CocartesianSliceExponentials
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianComposition
public import HigherToposTheory.Chapter4.GeneralLeftKanExtension
import all HigherToposTheory.Chapter4.GeneralLeftKanFactorizationChoice
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
import LeanFormalizations.Quasicategories.CategoricalInverses
import HigherToposTheory.Chapter2.LocallyCartesianConsequences
import LeanFormalizations.Quasicategories.LeftRightFibrations
import LeanFormalizations.Quasicategories.BoundaryFactorization
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import LeanFormalizations.Quasicategories.CategoricalEquivalences
import LeanFormalizations.Quasicategories.InnerAnodyneVertices
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure

/-!
# The strict-fiber Kan criterion

The pointwise test on the strict zero fiber, applied to a coCartesian family over an interval.
A prescribed diagram on a categorical-equivalence presentation carries the original left Kan condition.
-/

section

@[expose] public section

open CategoryTheory Limits SSet Opposite MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory (fst snd tensorProductIsBinaryProduct)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.FiberwiseKanMap

open LeftKanExtension PointwiseKanExtension

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {M B D : SSet.{u}}

abbrev fiberTime (b : M ⟶ B) (t : M ⟶ Δ[1]) (s : B _⦋0⦌) : Fiber b s ⟶ Δ[1] :=
  fiberIn b s ≫ t

abbrev zeroSpatial (b : M ⟶ B) (t : M ⟶ Δ[1]) : zeroFiber t ⟶ B :=
  zeroFiberInclusion t ≫ b

/-- The strict zero fiber of the strict base fiber is the base fiber of the
strict zero fiber. Both constructions use the same map to the given total space. -/
def zeroBaseFiberIso (b : M ⟶ B) (t : M ⟶ Δ[1]) (s : B _⦋0⦌) :
    zeroFiber (fiberTime b t s) ≅ Fiber (zeroSpatial b t) s := by
  let i := zeroFiberInclusion (fiberTime b t s)
  let j := fiberIn b s
  let k := zeroFiberInclusion t
  let l := fiberIn (zeroSpatial b t) s
  have hj : j ≫ b = pullback.snd b (point s) ≫ point s := pullback.condition
  have hk : k ≫ t = pullback.snd t zeroEndpoint ≫ zeroEndpoint := pullback.condition
  let h : zeroFiber (fiberTime b t s) ⟶ zeroFiber t := pullback.lift (i ≫ j) (pullback.snd (fiberTime b t s) zeroEndpoint)
    (by rw [Category.assoc]; exact pullback.condition)
  let g : Fiber (zeroSpatial b t) s ⟶ Fiber b s := pullback.lift (l ≫ k) (pullback.snd (zeroSpatial b t) (point s))
    (by rw [Category.assoc]; exact pullback.condition)
  have hh : h ≫ k = i ≫ j := pullback.lift_fst _ _ _
  have hg : g ≫ j = l ≫ k := pullback.lift_fst _ _ _
  let H : zeroFiber (fiberTime b t s) ⟶ Fiber (zeroSpatial b t) s := pullback.lift h (i ≫ pullback.snd b (point s)) (by
    change h ≫ k ≫ b = (i ≫ pullback.snd b (point s)) ≫ point s
    rw [← Category.assoc h, hh, Category.assoc, hj, Category.assoc])
  let G : Fiber (zeroSpatial b t) s ⟶ zeroFiber (fiberTime b t s) := pullback.lift g (l ≫ pullback.snd t zeroEndpoint) (by
    change g ≫ j ≫ t = (l ≫ pullback.snd t zeroEndpoint) ≫ zeroEndpoint
    rw [← Category.assoc g, hg, Category.assoc, hk, Category.assoc])
  have hH : H ≫ l = h := pullback.lift_fst _ _ _
  have hG : G ≫ i = g := pullback.lift_fst _ _ _
  refine ⟨H, G, ?_, ?_⟩
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · change (H ≫ G) ≫ i ≫ j = (𝟙 _) ≫ i ≫ j
        rw [Category.id_comp, Category.assoc H, ← Category.assoc G, hG, hg,
          ← Category.assoc H, hH, hh]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · change (G ≫ H) ≫ l ≫ k = (𝟙 _) ≫ l ≫ k
        rw [Category.id_comp, Category.assoc G, ← Category.assoc H, hH, hh,
          ← Category.assoc G, hG, hg]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

@[reassoc]
theorem zeroBaseFiberIso_hom (b : M ⟶ B) (t : M ⟶ Δ[1]) (s : B _⦋0⦌) :
    (zeroBaseFiberIso b t s).hom ≫ fiberMap (p := zeroSpatial b t) (q := b) rfl s =
      zeroFiberInclusion (fiberTime b t s) := by
  apply pullback.hom_ext
  · change ((zeroBaseFiberIso b t s).hom ≫ fiberMap rfl s) ≫ fiberIn b s =
        zeroFiberInclusion (fiberTime b t s) ≫ fiberIn b s
    rw [Category.assoc, fiberMap_fst, ← Category.assoc]
    simp only [zeroBaseFiberIso, zeroFiberInclusion, fiberIn, pullback.lift_fst]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A change of the displayed source of an inclusion by an isomorphism
compares the actual comma cones by an isomorphism of their indexing shapes. -/
def sourceLinkIso {A A' V : SSet.{u}} {i : A ⟶ V} {i' : A' ⟶ V}
    (e : A ≅ A') (w : e.hom ≫ i' = i) (y : Δ[0] ⟶ V) :
    relativeLink i y ≅ relativeLink i' y where
  hom := pullback.lift (pullback.fst _ _) (linkProjection i y ≫ e.hom)
    (by rw [Category.assoc, w]; exact pullback.condition)
  inv := pullback.lift (pullback.fst _ _) (linkProjection i' y ≫ e.inv)
    (by rw [Category.assoc, ← w, Iso.inv_hom_id_assoc]; exact pullback.condition)
  hom_inv_id := by
    apply pullback.hom_ext
    · simp
    · simp
  inv_hom_id := by
    apply pullback.hom_ext
    · simp
    · simp

@[reassoc]
theorem sourceLinkIso_evaluation {A A' V : SSet.{u}} {i : A ⟶ V} {i' : A' ⟶ V}
    (e : A ≅ A') (w : e.hom ≫ i' = i) (y : Δ[0] ⟶ V) :
    simplicialJoinBifunctor.map ((sourceLinkIso e w y).hom ×ₘ 𝟙 _) ≫ linkEvaluation i' y =
      linkEvaluation i y := by
  rw [linkEvaluation_on_probe, sourceLinkIso, pullback.lift_fst]
  have h := linkEvaluation_on_probe i y (𝟙 (relativeLink i y))
  simpa only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] using h.symm

theorem isColimit_zeroBaseFiber_iff [D.Quasicategory] (b : M ⟶ B) (t : M ⟶ Δ[1])
    (G : M ⟶ D) (hb : IsCocartesianFibration b) (hzero : IsCocartesianFibration (zeroSpatial b t))
    (hpres : ∀ e, IsCocartesianEdge (zeroSpatial b t) e →
      IsCocartesianEdge b (e ≫ zeroFiberInclusion t))
    (s : B _⦋0⦌) (y : Δ[0] ⟶ Fiber b s) :
    IsColimitDiagram (linkEvaluation (zeroFiberInclusion t) (y ≫ fiberIn b s) ≫ G) ↔
      IsColimitDiagram (linkEvaluation (zeroFiberInclusion (fiberTime b t s)) y ≫
        fiberIn b s ≫ G) := by
  let A := sourceLinkIso (zeroBaseFiberIso b t s) (zeroBaseFiberIso_hom b t s) y
  let j := fiberCommaIn (p := zeroSpatial b t) (q := b) rfl s y
  have hj : IsCofinal j := isCofinal_fiberCommaIn rfl hzero hb hpres s y
  refine (isColimitDiagram_restrict_iff hj _).trans ?_
  rw [← Category.assoc, fiberCommaIn_evaluation]
  rw [Category.assoc]
  exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso A.hom) _).trans
    (by rw [← Category.assoc, sourceLinkIso_evaluation])

theorem zeroFiberCriterion_of_preservation [D.Quasicategory] (b : M ⟶ B) (t : M ⟶ Δ[1])
    (G : M ⟶ D) (hb : IsCocartesianFibration b) (hzero : IsCocartesianFibration (zeroSpatial b t))
    (hpres : ∀ e, IsCocartesianEdge (zeroSpatial b t) e →
      IsCocartesianEdge b (e ≫ zeroFiberInclusion t)) :
    IsLeftKanFromZeroFiber t G ↔
      ∀ s : B _⦋0⦌, IsLeftKanFromZeroFiber (fiberTime b t s) (fiberIn b s ≫ G) := by
  constructor
  · intro h s x
    let y := yonedaEquiv.symm x
    have hv : yonedaEquiv.symm (yonedaEquiv (y ≫ fiberIn b s)) = y ≫ fiberIn b s :=
      Equiv.symm_apply_apply _ _
    have hc := h (yonedaEquiv (y ≫ fiberIn b s))
    rw [zeroFiberCone, hv] at hc
    exact (isColimit_zeroBaseFiber_iff b t G hb hzero hpres s y).1 hc
  · intro h x
    let s := yonedaEquiv (yonedaEquiv.symm x ≫ b : Δ[0] ⟶ B)
    let y : Δ[0] ⟶ Fiber b s := pullback.lift (yonedaEquiv.symm x) (𝟙 _)
      (by
        change yonedaEquiv.symm x ≫ b = (𝟙 _) ≫ SSet.const s
        rw [Category.id_comp, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply])
    have hy : y ≫ fiberIn b s = yonedaEquiv.symm x := pullback.lift_fst _ _ _
    rw [zeroFiberCone, ← hy]
    have hv : yonedaEquiv.symm (yonedaEquiv y) = y := Equiv.symm_apply_apply _ _
    have hc := h s (yonedaEquiv y)
    rw [zeroFiberCone, hv] at hc
    exact (isColimit_zeroBaseFiber_iff b t G hb hzero hpres s y).2 hc

end
end HigherToposTheory.FiberwiseKanMap

end

section

@[expose] public section

open CategoryTheory Limits SSet Opposite MonoidalCategory MorphismProperty
open CartesianMonoidalCategory (fst snd tensorProductIsBinaryProduct)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.FiberwiseKanMap

open LeftKanExtension
open LeanFormalizations.Quasicategories (cocartesianFibrations_of_isPullback
  cocartesianFibrations_comp cocartesianFibrations_of_isTerminal)

noncomputable section

variable {M B D : SSet.{u}}

abbrev spatial (r : M ⟶ B ⊗ (Δ[1] : SSet.{u})) : M ⟶ B := r ≫ fst _ _
abbrev temporal (r : M ⟶ B ⊗ (Δ[1] : SSet.{u})) : M ⟶ Δ[1] := r ≫ snd _ _

private theorem zeroSection_isPullback (B : SSet.{u}) :
    IsPullback (SSet.ι₀ : B ⟶ B ⊗ Δ[1]) (stdSimplex.isTerminalObj₀.from B)
      (snd B Δ[1]) zeroEndpoint := by
  let w : CommSq (SSet.ι₀ : B ⟶ B ⊗ Δ[1]) (stdSimplex.isTerminalObj₀.from B)
      (snd B Δ[1]) zeroEndpoint := ⟨by rw [SSet.ι₀_snd, SSet.comp_const]⟩
  apply IsPullback.of_isLimit' w
  apply PullbackCone.IsLimit.mk _ (fun c ↦ c.fst ≫ fst B Δ[1])
  · intro c
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, SSet.ι₀_fst, Category.comp_id]
    · rw [Category.assoc, SSet.ι₀_snd, SSet.comp_const, c.condition, SSet.comp_const]
  · intro c
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · intro c m hm _
    rw [← hm, Category.assoc, SSet.ι₀_fst, Category.comp_id]

private theorem zeroSpatial_isPullback (r : M ⟶ B ⊗ (Δ[1] : SSet.{u})) :
    IsPullback (zeroFiberInclusion (temporal r)) (zeroSpatial (spatial r) (temporal r)) r SSet.ι₀ := by
  have outer : IsPullback (zeroFiberInclusion (temporal r))
      (zeroSpatial (spatial r) (temporal r) ≫ stdSimplex.isTerminalObj₀.from B)
      (r ≫ snd B Δ[1]) zeroEndpoint := by
    rw [stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (pullback.snd (temporal r) zeroEndpoint)]
    exact IsPullback.of_hasPullback (temporal r) zeroEndpoint
  refine IsPullback.of_bot outer ?_ (zeroSection_isPullback B)
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, SSet.ι₀_fst, Category.comp_id]
  · rw [Category.assoc, Category.assoc, SSet.ι₀_snd, SSet.comp_const]
    change zeroFiberInclusion (temporal r) ≫ temporal r = _
    rw [pullback.condition]
    simp only [zeroEndpoint, SSet.comp_const]

private theorem fstIsPullback (B : SSet.{u}) :
    IsPullback (snd B Δ[1]) (fst B Δ[1]) (terminal.from (Δ[1] : SSet.{u})) (terminal.from B) :=
  (IsPullback.of_isLimit_binaryFan_of_isTerminal (tensorProductIsBinaryProduct B Δ[1])
    terminalIsTerminal).flip

theorem spatial_isCocartesianFibration
    (r : M ⟶ B ⊗ (Δ[1] : SSet.{u})) (hr : IsCocartesianFibration r) :
    IsCocartesianFibration (spatial r) := by
  have hT := cocartesianFibrations_of_isTerminal (terminal.from (Δ[1] : SSet.{u}))
    terminalIsTerminal
  have hF := cocartesianFibrations_of_isPullback (fstIsPullback B) hT
  exact (isCocartesianFibration_iff_shared _).2
    (cocartesianFibrations_comp r (fst B Δ[1]) ((isCocartesianFibration_iff_shared _).1 hr) hF)

theorem zeroFiberCriterion [D.Quasicategory]
    (r : M ⟶ B ⊗ (Δ[1] : SSet.{u})) (hr : IsCocartesianFibration r) (G : M ⟶ D) :
    IsLeftKanFromZeroFiber (temporal r) G ↔ ∀ s : B _⦋0⦌,
      IsLeftKanFromZeroFiber (fiberTime (spatial r) (temporal r) s)
        (fiberIn (spatial r) s ≫ G) := by
  have hT := cocartesianFibrations_of_isTerminal (terminal.from (Δ[1] : SSet.{u}))
    terminalIsTerminal
  have hF := cocartesianFibrations_of_isPullback (fstIsPullback B) hT
  have hS := spatial_isCocartesianFibration r hr
  have hZero := (isCocartesianFibration_iff_shared _).2
    (cocartesianFibrations_of_isPullback (zeroSpatial_isPullback r)
      ((isCocartesianFibration_iff_shared _).1 hr))
  apply zeroFiberCriterion_of_preservation _ _ G hS hZero
  intro e he
  have he' := (CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback hr
    (zeroSpatial_isPullback r) e).1 he
  have hF' := (isCocartesianFibration_iff_shared _).2 hF
  have hT' := (isCocartesianFibration_iff_shared _).2 hT
  apply (isCocartesianEdge_iff_shared _ _).2
  apply LeanFormalizations.Quasicategories.isCocartesianEdge_comp r (fst B Δ[1])
  · exact (isCocartesianEdge_iff_shared _ _).1 he'
  · apply (isCocartesianEdge_iff_shared _ _).1
    apply (CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback hT'
      (fstIsPullback B) _).2
    have hz : ((e ≫ zeroFiberInclusion (temporal r)) ≫ r) ≫ snd B Δ[1] =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      rw [Category.assoc, Category.assoc, ← show temporal r = r ≫ snd B Δ[1] from rfl,
        pullback.condition, ← Category.assoc]
      simp only [zeroEndpoint, SSet.comp_const]
    rw [hz]
    apply (isCocartesianEdge_iff_shared _ _).2
    let : (⊤_ SSet.{u}).Quasicategory :=
      (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
    let : InnerFibration (terminal.from (Δ[1] : SSet.{u})) := ⟨hT.1⟩
    exact LeanFormalizations.Quasicategories.isCocartesianEdge_const _ _

end
end HigherToposTheory.FiberwiseKanMap

end

section

public section

open CategoryTheory Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

open LeftKanExtension PointwiseKanExtension

private theorem isLeftKanFromZeroFiber_iff_of_agreement {A Q D : SSet.{u}} [D.Quasicategory]
    (j : A ⟶ Q) (hj : categoricalEquivalences j) (p : Q ⟶ Δ[1]) {F G : Q ⟶ D}
    (h : j ≫ F = j ≫ G) : IsLeftKanFromZeroFiber p F ↔ IsLeftKanFromZeroFiber p G := by
  have hClass : functionSpaceIsoClass F = functionSpaceIsoClass G := by
    apply (hj D).injective
    rw [pre_functionSpaceIsoClass, pre_functionSpaceIsoClass, h]
  obtain ⟨e⟩ : Nonempty (HomotopyCategory.mk (functionSpaceVertexEquiv Q D F) ≅
      HomotopyCategory.mk (functionSpaceVertexEquiv Q D G)) := Quotient.exact hClass
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let : InnerFibration (terminal.from D) := (quasicategory_iff_innerFibration D).1 inferInstance
  rw [isLeftKanFromZeroFiber_iff_pointwise, isLeftKanFromZeroFiber_iff_pointwise]
  simpa only [terminal.comp_from] using
    (isPointwiseRelativeLeftKanExtension_iff_of_homotopyIso (zeroVertices p) (terminal.from D) e)

theorem isLeftKanExtensionAlong_iff_onPresentation
    {K K' Q D : SSet.{u}} [Q.Quasicategory] [D.Quasicategory]
    {δ : K ⟶ K'} {F : LeftExtensionCylinder δ ⟶ D}
    (p : Q ⟶ Δ[1]) (j : LeftExtensionCylinder δ ⟶ Q)
    (hj : categoricalEquivalences j) (over : j ≫ p = LeftExtensionCylinder.projection δ)
    (G : Q ⟶ D) (fac : j ≫ G = F) :
    IsLeftKanExtensionAlong F ↔ IsLeftKanFromZeroFiber p G := by
  constructor
  · intro hF
    let d := factorizationData (monomorphisms SSet.{u}) (monomorphisms SSet.{u}).rlp j
    have hd : categoricalEquivalences d.p := categoricalEquivalence_of_rlp_monomorphisms d.hp
    have hi : categoricalEquivalences d.i := categoricalEquivalences.of_postcomp _ _ hd (d.fac.symm ▸ hj)
    let : Mono d.i := d.hi
    let : InnerFibration d.p := ⟨fun _ _ m hm ↦ d.hp m (innerHornInclusions_le_monomorphisms m hm)⟩
    let : d.Z.Quasicategory := quasicategory_of_innerFibration d.p
    have hOver : d.i ≫ d.p ≫ p = LeftExtensionCylinder.projection δ := by
      rw [← Category.assoc, d.fac, over]
    obtain ⟨H, hH, hKan⟩ := hF.exists_factorization_diagram (d.p ≫ p) d.i hi hOver
    have hSame : d.i ≫ H = d.i ≫ d.p ≫ G := by
      rw [hH, ← Category.assoc, d.fac, fac]
    exact (isLeftKanFromZeroFiber_iff_of_equivalence rfl hd G).1
      ((isLeftKanFromZeroFiber_iff_of_agreement d.i hi (d.p ≫ p) hSame).1 hKan)
  · intro h
    exact ⟨⟨Q, inferInstance, p, j, hj, over, G, fac, h⟩⟩


end HigherToposTheory

end

section

@[expose] public section

open CategoryTheory Limits SSet Opposite MonoidalCategory MorphismProperty
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.FiberwiseKanMap

open LeftKanExtension

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {X Y S B M D : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {δ : X ⟶ Y}

@[reassoc]
theorem cylinderIn_time (w : δ ≫ q = p) (s : S _⦋0⦌) :
    cylinderIn w s ≫ LeftExtensionCylinder.projection δ =
      LeftExtensionCylinder.projection (fiberMap w s) := by
  apply pushout.hom_ext
  · rw [cylinderIn_prism_assoc, LeftExtensionCylinder.prismIn_projection,
      LeftExtensionCylinder.prismIn_projection]
    simp
  · rw [cylinderIn_target_assoc, LeftExtensionCylinder.targetIn_projection,
      LeftExtensionCylinder.targetIn_projection, SSet.comp_const]

abbrev imageVertex (i : S ⟶ B) (s : S _⦋0⦌) : B _⦋0⦌ := i.app (op ⦋0⦌) s

/-- The strict cylinders of all original fibers feed into the strict fibers of
the presentation and have the same composites into the presentation as the
restrictions of the original cylinder map. -/
def ComparesFiberCylinders (w : δ ≫ q = p) (i : S ⟶ B)
    (r : M ⟶ B ⊗ (Δ[1] : SSet.{u})) (j : LeftExtensionCylinder δ ⟶ M) : Prop :=
  ∀ s : S _⦋0⦌, ∃ jₛ : LeftExtensionCylinder (fiberMap w s) ⟶
      Fiber (spatial r) (imageVertex i s),
    categoricalEquivalences jₛ ∧ jₛ ≫ fiberIn (spatial r) (imageVertex i s) = cylinderIn w s ≫ j

/-- For an exact factorization of the supplied cylinder diagram, the two
directional Kan-extension implications are given by the actual fiber cones. -/
theorem fiberwise_of_presentedCylinder [M.Quasicategory] [D.Quasicategory]
    (w : δ ≫ q = p) (i : S ⟶ B) (hi : innerAnodyneExtensions i)
    (r : M ⟶ B ⊗ (Δ[1] : SSet.{u})) (hr : IsCocartesianFibration r)
    (j : LeftExtensionCylinder δ ⟶ M) (hj : categoricalEquivalences j)
    (ht : j ≫ temporal r = LeftExtensionCylinder.projection δ)
    (hjs : ComparesFiberCylinders w i r j)
    (G : M ⟶ D) {f₀ : X ⟶ D} (α : LeftExtension δ f₀) (hG : j ≫ G = α.toCylinder) :
    α.IsLeftKan ↔ ∀ s : S _⦋0⦌, (restrictExtension w s α).IsLeftKan := by
  have hiSurj : Function.Surjective (imageVertex i) := hi.bijective_app_zero.2
  have hVertices :
      (∀ t : B _⦋0⦌, IsLeftKanFromZeroFiber (fiberTime (spatial r) (temporal r) t)
          (fiberIn (spatial r) t ≫ G)) ↔
      ∀ s : S _⦋0⦌, IsLeftKanFromZeroFiber (fiberTime (spatial r) (temporal r) (imageVertex i s))
          (fiberIn (spatial r) (imageVertex i s) ≫ G) := by
    refine ⟨fun h s ↦ h _, fun h t ↦ ?_⟩
    obtain ⟨s, rfl⟩ := hiSurj t
    exact h s
  have hFiber (s : S _⦋0⦌) : (restrictExtension w s α).IsLeftKan ↔
      IsLeftKanFromZeroFiber (fiberTime (spatial r) (temporal r) (imageVertex i s))
        (fiberIn (spatial r) (imageVertex i s) ≫ G) := by
    obtain ⟨jₛ, hjₛ, hcomp⟩ := hjs s
    let : InnerFibration (spatial r) :=
      ⟨((isCocartesianFibration_iff_shared _).1 (spatial_isCocartesianFibration r hr)).1⟩
    let : InnerFibration (pullback.snd (spatial r) (point (imageVertex i s))) :=
      ⟨innerFibrations.of_isPullback (IsPullback.of_hasPullback (spatial r) (point (imageVertex i s)))
        (mem_innerFibrations _)⟩
    let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
    let : (Fiber (spatial r) (imageVertex i s)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd (spatial r) (point (imageVertex i s)))
    apply isLeftKanExtensionAlong_iff_onPresentation _ jₛ hjₛ
    · rw [fiberTime, ← Category.assoc, hcomp, Category.assoc, ht, cylinderIn_time]
    · rw [← Category.assoc, hcomp, Category.assoc, hG, restrictExtension_toCylinder]
  exact (isLeftKanExtensionAlong_iff_onPresentation (temporal r) j hj ht G hG).trans
    ((zeroFiberCriterion r hr G).trans (hVertices.trans (forall_congr' fun s ↦ (hFiber s).symm)))

/-- A presentation of the original extension cylinder that compares every
strict fiber yields the two implications for the supplied transformation.
A mono/trivial-Kan factorization makes the original cylinder inclusion
monomorphic before extending the prescribed diagram. -/
theorem fiberwise_of_cylinderComparison [M.Quasicategory] [D.Quasicategory]
    (w : δ ≫ q = p) (i : S ⟶ B) (hi : innerAnodyneExtensions i)
    (r : M ⟶ B ⊗ (Δ[1] : SSet.{u})) (hr : IsCocartesianFibration r)
    (j : LeftExtensionCylinder δ ⟶ M) (hj : categoricalEquivalences j)
    (ht : j ≫ temporal r = LeftExtensionCylinder.projection δ)
    (hjs : ComparesFiberCylinders w i r j)
    {f₀ : X ⟶ D} (α : LeftExtension δ f₀) :
    α.IsLeftKan ↔ ∀ s : S _⦋0⦌, (restrictExtension w s α).IsLeftKan := by
  let d := factorizationData (monomorphisms SSet.{u}) (monomorphisms SSet.{u}).rlp j
  let r' := d.p ≫ r
  have hp : categoricalEquivalences d.p :=
    SSet.categoricalEquivalence_of_rlp_monomorphisms d.hp
  have hj' : categoricalEquivalences d.i :=
    categoricalEquivalences.of_postcomp _ _ hp (d.fac.symm ▸ hj)
  let : Mono d.i := d.hi
  let : InnerFibration d.p :=
    ⟨fun _ _ m hm ↦ d.hp m (innerHornInclusions_le_monomorphisms m hm)⟩
  let : d.Z.Quasicategory := quasicategory_of_innerFibration d.p
  have hpLeft : LeanFormalizations.Quasicategories.leftFibrations d.p := by
    rintro _ _ _ @⟨n, a, ha⟩
    exact d.hp _ (show Mono (horn (n + 1) a).ι by infer_instance)
  have hr' : IsCocartesianFibration r' := (isCocartesianFibration_iff_shared _).2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_comp d.p r
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_leftFibrations d.p hpLeft)
      ((isCocartesianFibration_iff_shared _).1 hr))
  have hSpace : d.p ≫ spatial r = spatial r' := (Category.assoc _ _ _).symm
  have ht' : d.i ≫ temporal r' = LeftExtensionCylinder.projection δ := by
    change d.i ≫ (d.p ≫ r) ≫ snd _ _ = _
    rw [Category.assoc d.p, ← Category.assoc d.i, d.fac]
    exact ht
  have hjs' : ComparesFiberCylinders w i r' d.i := by
    intro s
    obtain ⟨jₛ, hjₛ, hcomp⟩ := hjs s
    let a := imageVertex i s
    let v : Fiber (spatial r') a ⟶ Fiber (spatial r) a :=
      baseChangeMap hSpace (point a)
    have hv : categoricalEquivalences v :=
      SSet.categoricalEquivalence_of_rlp_monomorphisms
        ((monomorphisms SSet.{u}).rlp.of_isPullback (isPullback_baseChangeMap hSpace (point a)) d.hp)
    let z : LeftExtensionCylinder (fiberMap w s) ⟶ Fiber (spatial r') a :=
      pullback.lift (cylinderIn w s ≫ d.i) (jₛ ≫ pullback.snd (spatial r) (point a)) (by
        rw [Category.assoc, ← hSpace, ← Category.assoc d.i, d.fac, ← Category.assoc, ← hcomp,
          Category.assoc]
        change jₛ ≫ pullback.fst (spatial r) (point a) ≫ spatial r = _
        rw [pullback.condition, Category.assoc])
    have hz : z ≫ v = jₛ := by
      apply pullback.hom_ext
      · change (z ≫ v) ≫ fiberIn (spatial r) a = jₛ ≫ fiberIn (spatial r) a
        rw [Category.assoc, baseChangeMap_fst, ← Category.assoc, pullback.lift_fst,
          Category.assoc, d.fac, hcomp]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    exact ⟨z, categoricalEquivalences.of_postcomp _ _ hv (hz.symm ▸ hjₛ),
      pullback.lift_fst _ _ _⟩
  let sq : CommSq α.toCylinder d.i (terminal.from D) (terminal.from d.Z) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨l⟩ := (((quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance)
    d.i ⟨inferInstance, hj'⟩).sq_hasLift sq |>.exists_lift
  exact fiberwise_of_presentedCylinder w i hi r' hr' d.i hj' ht' hjs' l.l α l.fac_left



end
end HigherToposTheory.FiberwiseKanMap

end

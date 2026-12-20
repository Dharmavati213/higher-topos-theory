module

public import HigherToposTheory.Chapter2.CoherentRelativeFirstFiberNaturality
public import HigherToposTheory.Chapter2.ContravariantModelStructure
public import HigherToposTheory.Chapter4.RightFibrationConeComparison
public import HigherToposTheory.Chapter3.CartesianInnerAnodynePullbacks
public import HigherToposTheory.Chapter1.GeometricKanComparison
public import HigherToposTheory.Chapter4.ContravariantRightFibrationRecognition
import HigherToposTheory.Chapter4.CategoricalIntervals
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter2.ContravariantRightFibrationEquivalence
import HigherToposTheory.Chapter2.RightMappingQuillenEquivalence
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations
import LeanFormalizations.Quasicategories.CoherentInnerHornRealization
import LeanFormalizations.Quasicategories.StraighteningInnerAnodyne
import LeanFormalizations.Quasicategories.TerminalSimplexEvaluation

/-!
# Transport of the first-fiber map along inner anodyne extensions

For [HTT Proposition 2.2.3.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=105),
the original strict fiber and the coherent Hom into the original cone apex
can be compared with their counterparts over a quasicategory replacement.
The strict fiber map is an isomorphism and the actual map of attached cones
is inner anodyne. Naturality then transports the weak-equivalence test.

The rectangular cone argument gives a split monomorphism in the Kan
homotopy category over a quasicategory. It needs a quasicategory to fill the
pure base horns and to apply HTT Proposition 2.2.4.1 to the rectangular cone.
Transport extends the split monomorphism to arbitrary bases. Invertibility
holds for monomorphic right fibrations over any simplicial base. The
degreewise image of an extension gives a monomorphic extension to a
quasicategory, where the attached and rectangular cones are isomorphic.
The same cone comparison is an isomorphism when lifts are determined by
their last vertices. This gives the result for product projections with
a discrete factor over any base. On a fixed base, contravariant
equivalences of right fibrations identify the original first-fiber arrows.
The general case reduces to the marked coherent Hom comparison over a
quasicategory.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open CategoryTheory.CartesianMonoidalCategory (fst snd lift)
open CategoryTheory.MonoidalCategory
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap realizedHomMap)
open scoped Simplicial CategoryTheory.Prod

set_option backward.isDefEq.respectTransparency false

universe u

namespace HigherToposTheory

noncomputable section

variable {X Y S T : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ T} {i : X ⟶ Y} {b : S ⟶ T}

/-- In an exact pullback square, the original induced map of strict vertex fibers is an
isomorphism. -/
theorem isIso_relativeFirstFiberBaseChange (h : IsPullback i p q b) (s : S _⦋0⦌) :
    IsIso (relativeFirstFiberBaseChange p q i b h.w s) := by
  let x := (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
  let y := (SSet.const (b.app (op ⦋0⦌) s) : (Δ[0] : SSet.{u}) ⟶ T)
  have hy : x ≫ b = y := SSet.const_comp s b
  let f := relativeFirstFiberBaseChange p q i b h.w s
  have hf₁ : f ≫ pullback.fst q y = pullback.fst p x ≫ i :=
    relativeFirstFiberBaseChange_fst p q i b h.w s
  have hf₂ : f ≫ pullback.snd q y = pullback.snd p x :=
    relativeFirstFiberBaseChange_snd p q i b h.w s
  have hp : IsPullback (pullback.fst p x ≫ i) (pullback.snd p x) q y :=
    hy ▸ (IsPullback.of_hasPullback p x).paste_horiz h
  have he : f = hp.isoPullback.hom := by
    apply pullback.hom_ext
    · exact hf₁.trans hp.isoPullback_hom_fst.symm
    · exact hf₂.trans hp.isoPullback_hom_snd.symm
  rw [show relativeFirstFiberBaseChange p q i b h.w s = f from rfl, he]
  infer_instance

/-- Exact pullback of an inner anodyne extension along a right fibration yields
a right anodyne map of total simplicial sets. -/
theorem rightAnodyneExtensions_of_isPullback_of_innerAnodyne
    (h : IsPullback i p q b) (hb : innerAnodyneExtensions b) (hq : rightFibrations q) :
    rightAnodyneExtensions i := by
  let F := SSet.opFunctor.{u}
  let : F.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have h' := h.flip.map F
  have hi : leftAnodyneExtensions (F.map i) := by
    change leftFibrations.llp (F.map i)
    rw [← h'.isoPullback_hom_snd]
    exact leftFibrations.llp.comp_mem _ _ (leftFibrations.llp.of_isIso _)
      (leftAnodyne_pullback_of_innerAnodyne_of_leftFibrations (F.map b) (F.map q)
        (innerAnodyneExtensions_op hb) ((rightFibrations_iff_op_leftFibrations q).1 hq))
  have hi' := (leftAnodyneExtensions_iff_op_rightAnodyneExtensions (F.map i)).1 hi
  let e := SSet.opFunctorCompOpFunctorIso.{u}
  have he : Arrow.mk (F.map (F.map i)) ≅ Arrow.mk i :=
    Arrow.isoMk (e.app X) (e.app Y) (e.hom.naturality i).symm
  exact (rightFibrations.llp.arrow_mk_iso_iff he).1 hi'

/-- An inner anodyne base map and a right anodyne total map give an inner anodyne
map of the actual attached right cones. -/
theorem innerAnodyneExtensions_relativeFirstFiberConeMap (w : i ≫ q = p ≫ b)
    (hi : rightAnodyneExtensions i) (hb : innerAnodyneExtensions b) :
    innerAnodyneExtensions (relativeFirstFiberConeMap p q i b w) := by
  let L := simplicialJoinInl X (Δ[0] : SSet.{u})
  let u₁ : pushout L p ⟶ pushout L (i ≫ q) :=
    pushout.desc (pushout.inl L (i ≫ q)) (b ≫ pushout.inr L (i ≫ q))
      (by rw [pushout.condition, ← Category.assoc p b]; exact congrArg (· ≫ _) w)
  let u₂ := Straightening.relativeRightConeMap (q := q) i (rfl : i ≫ q = i ≫ q)
  have h₁ : IsPushout b (pushout.inr L p) (pushout.inr L (i ≫ q)) u₁ := by
    apply IsPushout.of_left _ (pushout.inr_desc _ _ _).symm (IsPushout.of_hasPushout L p).flip
    rw [show pushout.inl L p ≫ u₁ = pushout.inl L (i ≫ q) from pushout.inl_desc _ _ _]
    exact Eq.mp (congrArg (fun a ↦ IsPushout a L (pushout.inr L (i ≫ q))
      (pushout.inl L (i ≫ q))) w) (IsPushout.of_hasPushout L (i ≫ q)).flip
  have he : u₁ ≫ u₂ = relativeFirstFiberConeMap p q i b w := by
    unfold relativeFirstFiberConeMap
    apply pushout.hom_ext
    · change (pushout.inl L p ≫ u₁) ≫ u₂ = _
      rw [show pushout.inl L p ≫ u₁ = Straightening.cone (i ≫ q) from pushout.inl_desc _ _ _,
        show Straightening.cone (i ≫ q) ≫ u₂ = _ from Straightening.cone_map i rfl]
      exact (simplicialRelativeRightConeMap_join p q i b w).symm
    · change (pushout.inr L p ≫ u₁) ≫ u₂ = _
      rw [show pushout.inr L p ≫ u₁ = b ≫ Straightening.base (i ≫ q) from pushout.inr_desc _ _ _,
        Category.assoc, show Straightening.base (i ≫ q) ≫ u₂ = _ from Straightening.base_map i rfl]
      exact (simplicialRelativeRightConeMap_base p q i b w).symm
  rw [← he]
  exact innerAnodyneExtensions.comp_mem _ _ (of_isPushout h₁.flip hb)
    (Straightening.innerAnodyneExtensions_relativeRightConeMap i rfl hi)

/-- The Book's original first-fiber map, transported along its identity-label cone
isomorphism, is the pinned shared straightening map. -/
theorem coherentFirstFiberComparison_identity_eq_shared (p : X ⟶ S) (s : S _⦋0⦌) :
    coherentFirstFiberComparison p (𝟙 (coherentRealization.obj S)) s ≫
      homMap (coherentRelativeConeIdentityIso p).hom
        (coherentRelativeConeIdentityIso_label p s) (coherentRelativeConeIdentityIso_apex p) =
      Straightening.fiberToStraightening coherentRealization coherentRealizationObjectsIso p s := by
  rw [coherentFirstFiberComparison_identity, rightMappingComparison_eq_shared, ← Functor.map_comp_assoc]
  have h : simplicialRelativeRightConeFiberLift p s ≫
      (rightMappingSpaceIso (simplicialRelativeRightConeLabel p s)
        (simplicialRelativeRightConeApex p)).hom = Straightening.fiberLift p s := by
    apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ _ _).injective
    apply Subtype.ext
    rw [rightMappingSpaceIso_probe]
    exact (simplicialRelativeRightConeFiberLift_join p s).trans (Straightening.fiberLift_join p s).symm
  rw [h]
  rfl

local notation "R" => coherentRealization
local notation "v" => coherentRealizationObjectsIso

local notation "L" => toKanHomotopyCategory

/-- The original first-fiber arrow viewed in the Kan homotopy category. -/
abbrev coherentFirstFiberKanArrow (p : X ⟶ S) (s : S _⦋0⦌) : Arrow KanHomotopyCategory.{u} :=
  Arrow.mk ((L).map (coherentFirstFiberComparison p (𝟙 (coherentRealization.obj S)) s))

private def firstFiberIdentityArrowIso (p : X ⟶ S) (s : S _⦋0⦌) :
    coherentFirstFiberKanArrow p s ≅ Arrow.mk ((L).map (Straightening.fiberToStraightening R v p s)) := by
  let j := homMap (coherentRelativeConeIdentityIso p).hom
    (coherentRelativeConeIdentityIso_label p s) (coherentRelativeConeIdentityIso_apex p)
  let : IsIso j := CoherentWeight.isIso_homMap_iso (coherentRelativeConeIdentityIso p) _ _
  refine Arrow.isoMk (Iso.refl _) (asIso ((L).map j)) ?_
  change 𝟙 _ ≫ (L).map (Straightening.fiberToStraightening R v p s) =
    (L).map (coherentFirstFiberComparison p (𝟙 (coherentRealization.obj S)) s) ≫ (L).map j
  rw [Category.id_comp, ← (L).map_comp, coherentFirstFiberComparison_identity_eq_shared]

private theorem geometricWeakEquivalence_markedHomMap
    {U V : SSet.{u}} {f : U ⟶ V} (hf : innerAnodyneExtensions f)
    {x y : U _⦋0⦌} {a c : V _⦋0⦌}
    (hx : f.app (op ⦋0⦌) x = a) (hy : f.app (op ⦋0⦌) y = c) :
    simplicialGeometricWeakEquivalences (realizedHomMap R v f hx hy) := by
  subst a
  subst c
  exact simplicialGeometricWeakEquivalences_realizedHomMap_of_innerAnodyneExtensions hf x y

private theorem geometricWeakEquivalence_markedHomMap_of_categoricalEquivalence
    {U V : SSet.{u}} {f : U ⟶ V} (hf : SimplicialMap.IsCategoricalEquivalence f)
    {x y : U _⦋0⦌} {a c : V _⦋0⦌}
    (hx : f.app (op ⦋0⦌) x = a) (hy : f.app (op ⦋0⦌) y = c) :
    simplicialGeometricWeakEquivalences (realizedHomMap R v f hx hy) := by
  subst a
  subst c
  have h := (SimplicialMap.isGeometricEquivalence_iff f).1 hf |>.1
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
    ((SimplicialMap.isFullyFaithful_iff (L) f).1 h x y)

private def firstFiberArrowIsoOfBaseChange (w : i ≫ q = p ≫ b) (s : S _⦋0⦌)
    (hF : simplicialGeometricWeakEquivalences (relativeFirstFiberBaseChange p q i b w s))
    (hH : simplicialGeometricWeakEquivalences (realizedHomMap R v (relativeFirstFiberConeMap p q i b w)
      (relativeFirstFiberBaseChange_label p q i b w s) (relativeFirstFiberBaseChange_apex p q i b w))) :
    coherentFirstFiberKanArrow p s ≅ coherentFirstFiberKanArrow q (b.app (op ⦋0⦌) s) := by
  let F := relativeFirstFiberBaseChange p q i b w s
  let H := realizedHomMap R v (relativeFirstFiberConeMap p q i b w)
    (relativeFirstFiberBaseChange_label p q i b w s) (relativeFirstFiberBaseChange_apex p q i b w)
  let : IsIso ((L).map (rightMappingRealization.map F)) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      ((geometricWeakEquivalence_rightMappingRealization_map_iff _).2 hF)
  let : IsIso ((L).map H) := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ hH
  have hnat := congrArg (L).map (coherentRelativeFirstFiber_naturality p q i b w s)
  simp only [Functor.map_comp] at hnat
  let e := Arrow.isoMk' ((L).map (Straightening.fiberToStraightening R v p s))
    ((L).map (Straightening.fiberToStraightening R v q (b.app (op ⦋0⦌) s)))
    (asIso ((L).map ((LeanFormalizations.Quasicategories.rightMappingRealization R v).map F)))
    (asIso ((L).map H)) hnat
  exact firstFiberIdentityArrowIso p s ≪≫ e ≪≫ (firstFiberIdentityArrowIso q _).symm

/-- In the Kan homotopy category, exact right-fibration extension across an inner
anodyne base map compares the two original first-fiber arrows by an isomorphism.
Its legs come from the actual fiber and attached-cone maps. -/
def coherentFirstFiberComparisonArrowIsoOfIsPullback
    (h : IsPullback i p q b) (hb : innerAnodyneExtensions b) (hq : rightFibrations q)
    (s : S _⦋0⦌) :
    coherentFirstFiberKanArrow p s ≅ coherentFirstFiberKanArrow q (b.app (op ⦋0⦌) s) := by
  let C := relativeFirstFiberConeMap p q i b h.w
  let : IsIso (relativeFirstFiberBaseChange p q i b h.w s) := isIso_relativeFirstFiberBaseChange h s
  have hC : innerAnodyneExtensions C := innerAnodyneExtensions_relativeFirstFiberConeMap h.w
    (rightAnodyneExtensions_of_isPullback_of_innerAnodyne h hb hq) hb
  exact firstFiberArrowIsoOfBaseChange h.w s (simplicialGeometricWeakEquivalences.of_isIso _)
    (geometricWeakEquivalence_markedHomMap hC _ _)

/-- A contravariant equivalence of right fibrations over a fixed simplicial base identifies
their original first-fiber comparisons in the Kan homotopy category. -/
def coherentFirstFiberComparisonArrowIsoOfContravariantHEquivalence
    {P Q : Over S} (f : P ⟶ Q) (hp : rightFibrations P.hom) (hq : rightFibrations Q.hom)
    (hf : contravariantHEquivalences S f) (s : S _⦋0⦌) :
    coherentFirstFiberKanArrow P.hom s ≅ coherentFirstFiberKanArrow Q.hom s := by
  let w : f.left ≫ Q.hom = P.hom ≫ 𝟙 S := f.w.trans (Category.comp_id _).symm
  refine firstFiberArrowIsoOfBaseChange w s ?_ ?_
  · have he : relativeFirstFiberBaseChange P.hom Q.hom f.left (𝟙 S) w s =
        vertexFiberMap P.hom Q.hom f.left f.w (SSet.const s) := by
      apply pullback.hom_ext
      · exact (relativeFirstFiberBaseChange_fst P.hom Q.hom f.left (𝟙 S) w s).trans
          (pullback.lift_fst _ _ _).symm
      · exact (relativeFirstFiberBaseChange_snd P.hom Q.hom f.left (𝟙 S) w s).trans
          (pullback.lift_snd _ _ _).symm
    rw [he]
    exact simplicialGeometricWeakEquivalences_of_homotopyInverse
      (rightFibrationPointwiseEquivalence_of_contravariantHEquivalences f hp hq hf (SSet.const s))
  · let C := relativeFirstFiberConeMap P.hom Q.hom f.left (𝟙 S) w
    have he : C = Straightening.relativeRightConeMap f.left f.w := by
      apply pushout.hom_ext
      · exact (simplicialRelativeRightConeMap_join P.hom Q.hom f.left (𝟙 S) w).trans
          (Straightening.cone_map f.left f.w).symm
      · rw [show Straightening.base P.hom ≫ C = 𝟙 S ≫ Straightening.base Q.hom from
          simplicialRelativeRightConeMap_base P.hom Q.hom f.left (𝟙 S) w,
          Category.id_comp, Straightening.base_map]
    have hc : SimplicialMap.IsCategoricalEquivalence C := he ▸
      isCategoricalEquivalence_relativeRightConeMap_of_contravariantHEquivalence f hf
    exact geometricWeakEquivalence_markedHomMap_of_categoricalEquivalence hc _ _

/-- A contravariant equivalence of right fibrations preserves and reflects whether
the original first-fiber map is a geometric weak equivalence. -/
theorem simplicialGeometricWeakEquivalences_coherentFirstFiberComparison_iff_of_contravariantHEquivalence
    {P Q : Over S} (f : P ⟶ Q) (hp : rightFibrations P.hom) (hq : rightFibrations Q.hom)
    (hf : contravariantHEquivalences S f) (s : S _⦋0⦌) :
    simplicialGeometricWeakEquivalences (coherentFirstFiberComparison P.hom (𝟙 (coherentRealization.obj S)) s) ↔
      simplicialGeometricWeakEquivalences (coherentFirstFiberComparison Q.hom (𝟙 (coherentRealization.obj S)) s) := by
  simp only [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  exact (MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (coherentFirstFiberComparisonArrowIsoOfContravariantHEquivalence f hp hq hf s)

/-- The geometric weak-equivalence test of the original first-fiber map is invariant
under exact right-fibration extension across an inner anodyne map of bases. -/
theorem simplicialGeometricWeakEquivalences_coherentFirstFiberComparison_iff_of_isPullback
    (h : IsPullback i p q b) (hb : innerAnodyneExtensions b) (hq : rightFibrations q)
    (s : S _⦋0⦌) :
    simplicialGeometricWeakEquivalences (coherentFirstFiberComparison p (𝟙 (coherentRealization.obj S)) s) ↔
      simplicialGeometricWeakEquivalences
        (coherentFirstFiberComparison q (𝟙 (coherentRealization.obj T)) (b.app (op ⦋0⦌) s)) := by
  simp only [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  exact (MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (coherentFirstFiberComparisonArrowIsoOfIsPullback h hb hq s)

/-- Over any simplicial base, the original first-fiber map of a right fibration is
a split monomorphism in the Kan homotopy category. -/
theorem isSplitMono_coherentFirstFiberComparison_of_rightFibrations (p : X ⟶ S)
    (hp : rightFibrations p) (s : S _⦋0⦌) :
    IsSplitMono ((L).map (coherentFirstFiberComparison p (𝟙 (coherentRealization.obj S)) s)) := by
  obtain ⟨T, Y, b, q, i, hT, hb, hq, h⟩ := exists_rightFibration_extension_to_quasicategory hp
  let e := coherentFirstFiberComparisonArrowIsoOfIsPullback h hb hq s
  obtain ⟨⟨r, hr⟩⟩ := (isSplitMono_coherentFirstFiberComparison_of_quasicategory q hq
    (b.app (op ⦋0⦌) s)).exists_splitMono
  change (coherentFirstFiberKanArrow q (b.app (op ⦋0⦌) s)).hom ≫ r = 𝟙 _ at hr
  refine IsSplitMono.mk' ⟨e.hom.right ≫ r ≫ e.inv.left, ?_⟩
  change (coherentFirstFiberKanArrow p s).hom ≫ e.hom.right ≫ r ≫ e.inv.left = 𝟙 _
  rw [← e.hom.w_assoc, ← Category.assoc _ r, hr, Category.id_comp]
  exact congrArg (fun f : coherentFirstFiberKanArrow p s ⟶ coherentFirstFiberKanArrow p s ↦ f.left) e.hom_inv_id

/-- Over a quasicategory, the remaining geometric weak-equivalence assertion is exactly
the assertion on the marked coherent Hom of the constant-family map into the rectangular cone. -/
theorem simplicialGeometricWeakEquivalences_coherentFirstFiberComparison_iff_rectangular
    [S.Quasicategory] (p : X ⟶ S) (hp : rightFibrations p) (s : S _⦋0⦌) :
    simplicialGeometricWeakEquivalences (coherentFirstFiberComparison p (𝟙 (coherentRealization.obj S)) s) ↔
      simplicialGeometricWeakEquivalences (relativeRightConeToRectangularHomMap p s) := by
  let f := coherentFirstFiberComparison p (𝟙 (coherentRealization.obj S)) s
  let g := relativeRightConeToRectangularHomMap p s
  let j := homMap (coherentRelativeConeIdentityIso p).hom
    (coherentRelativeConeIdentityIso_label p s) (coherentRelativeConeIdentityIso_apex p)
  let : IsIso j := CoherentWeight.isIso_homMap_iso (coherentRelativeConeIdentityIso p) _ _
  let : IsIso ((L).map f ≫ (L).map j ≫ (L).map g) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_coherentFirstFiberComparison_comp_rectangular p hp s)
  simp only [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  change IsIso ((L).map f) ↔ IsIso ((L).map g)
  constructor
  · intro hf
    let : IsIso ((L).map j ≫ (L).map g) := IsIso.of_isIso_comp_left ((L).map f) _
    exact IsIso.of_isIso_comp_left ((L).map j) ((L).map g)
  · intro hg
    exact IsIso.of_isIso_comp_right ((L).map f) ((L).map j ≫ (L).map g)

/-- Over a quasicategory, the original first-fiber map is a geometric weak equivalence
for a right fibration with unique lifts of simplices from their last vertices. -/
theorem simplicialGeometricWeakEquivalences_coherentFirstFiberComparison_of_lastVertexLiftsAreUnique
    [S.Quasicategory] (p : X ⟶ S) (hp : rightFibrations p)
    (hu : LastVertexLiftsAreUnique p) (s : S _⦋0⦌) :
    simplicialGeometricWeakEquivalences
      (coherentFirstFiberComparison p (𝟙 (coherentRealization.obj S)) s) := by
  apply (simplicialGeometricWeakEquivalences_coherentFirstFiberComparison_iff_rectangular p hp s).2
  let : IsIso (relativeRightConeToRectangular p) :=
    isIso_relativeRightConeToRectangular_of_lastVertexLiftsAreUnique p hu
  let : IsIso (relativeRightConeToRectangularHomMap p s) := isIso_relativeRightConeToRectangularHomMap p s
  exact simplicialGeometricWeakEquivalences.of_isIso _

/-- Over a quasicategory, the original first-fiber map of a monomorphic right fibration
is a geometric weak equivalence. -/
theorem simplicialGeometricWeakEquivalences_coherentFirstFiberComparison_of_quasicategory_of_mono
    [S.Quasicategory] (p : X ⟶ S) [Mono p] (hp : rightFibrations p) (s : S _⦋0⦌) :
    simplicialGeometricWeakEquivalences
      (coherentFirstFiberComparison p (𝟙 (coherentRealization.obj S)) s) :=
  simplicialGeometricWeakEquivalences_coherentFirstFiberComparison_of_lastVertexLiftsAreUnique p hp
    (fun _ _ _ h _ ↦ (cancel_mono p).1 h) s

private theorem lastVertexLiftsAreUnique_discreteProjection (B : SSet.{u}) (A : Type u) :
    LastVertexLiftsAreUnique (fst B ((SimplicialObject.const (Type u)).obj A)) := by
  intro n a b hbase hv
  apply CartesianMonoidalCategory.hom_ext
  · exact hbase
  · let D := (SimplicialObject.const (Type u)).obj A
    let endpoint : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n))
    have hs : endpoint ≫ a ≫ snd B D = endpoint ≫ b ≫ snd B D := by
      simpa only [Category.assoc] using congrArg (· ≫ snd B D) hv
    rw [SSet.stdSimplex.hom_to_const_eq (a ≫ snd B D),
      SSet.stdSimplex.hom_to_const_eq (b ≫ snd B D)]
    apply congrArg SSet.const
    have h := congrArg SSet.yonedaEquiv hs
    rwa [SSet.stdSimplex.hom_to_const_eq (a ≫ snd B D),
      SSet.stdSimplex.hom_to_const_eq (b ≫ snd B D), SSet.comp_const, SSet.comp_const,
      SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h

/-- The original first-fiber map for the projection of a product with a discrete simplicial
set is a geometric weak equivalence over any simplicial base. -/
theorem simplicialGeometricWeakEquivalences_coherentFirstFiberComparison_discreteProjection
    (B : SSet.{u}) (A : Type u) (s : B _⦋0⦌) :
    simplicialGeometricWeakEquivalences
      (coherentFirstFiberComparison (fst B ((SimplicialObject.const (Type u)).obj A))
        (𝟙 (coherentRealization.obj B)) s) := by
  let D := (SimplicialObject.const (Type u)).obj A
  let F := factorizationData innerAnodyneExtensions innerFibrations (terminal.from B)
  let : F.Z.Quasicategory := (quasicategory_iff_of_isTerminal F.p terminalIsTerminal).2 ⟨F.hp⟩
  have hp : rightFibrations (fst F.Z D) :=
    rightFibrations.of_isPullback (IsPullback.of_isLimit_binaryFan_of_isTerminal
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct F.Z D) terminalIsTerminal).flip
      ((rightFibrations_terminal_iff_kanComplex D).2 (kanComplex_const A))
  have h : IsPullback (F.i ▷ D) (fst B D) (fst F.Z D) F.i := by
    apply IsPullback.mk' (CartesianMonoidalCategory.whiskerRight_fst F.i D)
    · intro U f g h₁ h₂
      apply CartesianMonoidalCategory.hom_ext
      · exact h₂
      · simpa only [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd] using
          congrArg (· ≫ snd F.Z D) h₁
    · intro U f g hw
      refine ⟨lift g (f ≫ snd F.Z D), ?_, CartesianMonoidalCategory.lift_fst _ _⟩
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          CartesianMonoidalCategory.lift_fst_assoc, hw]
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.lift_snd]
  exact (simplicialGeometricWeakEquivalences_coherentFirstFiberComparison_iff_of_isPullback h F.hi hp s).2
    (simplicialGeometricWeakEquivalences_coherentFirstFiberComparison_of_lastVertexLiftsAreUnique
      (fst F.Z D) hp (lastVertexLiftsAreUnique_discreteProjection F.Z A) _)

/-- The inclusion of the degreewise image of a right fibration is a right fibration.
A right horn contains the last vertex, which lifts to the total space. Right anodyneness
of the last vertex then gives a lift of the whole simplex into the total space. -/
theorem rightFibrations_subcomplex_range (q : Y ⟶ T) (hq : rightFibrations q) :
    rightFibrations (Subcomplex.range q).ι := by
  rintro _ _ _ @⟨n, k, hk⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  let vertex : (Λ[n + 1, k] : SSet.{u}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)), by
      apply (SSet.mem_horn_iff_notMem_range _ k).2
      refine ⟨0, hk.ne, ?_⟩
      rintro ⟨a, ha⟩
      have hz := congrArg Fin.val ha
      change n + 1 = 0 at hz
      omega⟩
  obtain ⟨y, hy⟩ := (f.app (op ⦋0⦌) vertex).property
  let j : (Δ[0] : SSet.{u}) ⟶ Δ[n + 1] := SSet.const vertex.val
  have he : CommSq (SSet.const y) j q g := by
    constructor
    rw [SSet.const_comp, SSet.const_comp]
    have hw := ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) vertex
    change (f.app (op ⦋0⦌) vertex).val = g.app (op ⦋0⦌) vertex.val at hw
    exact congrArg SSet.const (hy.trans hw)
  let : HasLiftingProperty j q := rightAnodyneExtensions_stdSimplex_lastVertex (n + 1) q hq
  have hr : Subfunctor.range g ≤ Subfunctor.range q := by
    intro d z hz
    obtain ⟨w, rfl⟩ := hz
    exact ⟨he.lift.app d w,
      ConcreteCategory.congr_hom (congr_app he.fac_right d) w⟩
  let l := Subfunctor.lift g hr
  refine ⟨⟨⟨l, ?_, Subfunctor.lift_ι g hr⟩⟩⟩
  apply (cancel_mono (Subcomplex.range q).ι).1
  rw [Category.assoc, Subfunctor.lift_ι, sq.w]

private theorem isPullback_toRange_of_isPullback [Mono p] (h : IsPullback i p q b) :
    IsPullback (i ≫ Subcomplex.toRange q) p (Subcomplex.range q).ι b := by
  have hw : (i ≫ Subcomplex.toRange q) ≫ (Subcomplex.range q).ι = p ≫ b := by
    rw [Category.assoc, Subcomplex.toRange_ι, h.w]
  apply IsPullback.of_forall_isPullback_app
  intro d
  have hd := (Types.isPullback_iff _ _ _ _).1 (h.app d)
  refine (Types.isPullback_iff _ _ _ _).2 ⟨congr_app hw d, ?_, ?_⟩
  · intro x y hxy
    exact (CategoryTheory.mono_iff_injective _).1
      ((NatTrans.mono_iff_mono_app p).1 inferInstance d) hxy.2
  · intro z s hzs
    obtain ⟨y, hy⟩ := z.property
    obtain ⟨x, hxi, hxp⟩ := hd.2.2 y s (hy.trans hzs)
    exact ⟨x, Subtype.ext ((congrArg (q.app d) hxi).trans hy), hxp⟩

/-- HTT Proposition 2.2.3.15 for a monomorphic right fibration over any simplicial base. -/
theorem simplicialGeometricWeakEquivalences_coherentFirstFiberComparison_of_mono
    (p : X ⟶ S) [Mono p] (hp : rightFibrations p) (s : S _⦋0⦌) :
    simplicialGeometricWeakEquivalences
      (coherentFirstFiberComparison p (𝟙 (coherentRealization.obj S)) s) := by
  obtain ⟨T, Y, b, q, i, hT, hb, hq, h⟩ := exists_rightFibration_extension_to_quasicategory hp
  let : T.Quasicategory := hT
  have hq' := rightFibrations_subcomplex_range q hq
  exact (simplicialGeometricWeakEquivalences_coherentFirstFiberComparison_iff_of_isPullback
    (isPullback_toRange_of_isPullback h) hb hq' s).2
    (simplicialGeometricWeakEquivalences_coherentFirstFiberComparison_of_quasicategory_of_mono
      (Subcomplex.range q).ι hq' _)

/-- The original first-fiber map of a trivial Kan fibration over any simplicial base
is a geometric weak equivalence. -/
theorem simplicialGeometricWeakEquivalences_coherentFirstFiberComparison_of_trivialKanFibration
    (p : X ⟶ S) (hp : (monomorphisms SSet.{u}).rlp p) (s : S _⦋0⦌) :
    simplicialGeometricWeakEquivalences
      (coherentFirstFiberComparison p (𝟙 (coherentRealization.obj S)) s) := by
  let f : Over.mk p ⟶ Over.mk (𝟙 S) := Over.homMk p (Category.comp_id p)
  have hpr : rightFibrations p := by
    rintro _ _ _ ⟨_, _⟩
    exact hp _ inferInstance
  exact (simplicialGeometricWeakEquivalences_coherentFirstFiberComparison_iff_of_contravariantHEquivalence
    f hpr (rightFibrations.id_mem S) (contravariantHEquivalences_of_rlp_monomorphisms f hp) s).2
    (simplicialGeometricWeakEquivalences_coherentFirstFiberComparison_of_mono
      (𝟙 S) (rightFibrations.id_mem S) s)

/-- For HTT Proposition 2.2.3.15, it suffices to prove the geometric weak-equivalence
claim for every right fibration whose base is a quasicategory. -/
theorem simplicialGeometricWeakEquivalences_coherentFirstFiberComparison_of_quasicategory_case
    (H : ∀ {U V : SSet.{u}} [V.Quasicategory] (r : U ⟶ V), rightFibrations r →
      ∀ t : V _⦋0⦌, simplicialGeometricWeakEquivalences
        (coherentFirstFiberComparison r (𝟙 (coherentRealization.obj V)) t))
    (p : X ⟶ S) (hp : rightFibrations p) (s : S _⦋0⦌) :
    simplicialGeometricWeakEquivalences (coherentFirstFiberComparison p (𝟙 (coherentRealization.obj S)) s) := by
  obtain ⟨T, Y, b, q, i, hT, hb, hq, h⟩ := exists_rightFibration_extension_to_quasicategory hp
  exact (simplicialGeometricWeakEquivalences_coherentFirstFiberComparison_iff_of_isPullback h hb hq s).2
    (H q hq _)

end
end HigherToposTheory

module

public import HigherToposTheory.Chapter4.PointwiseKanExtensionExistence
public import LeanFormalizations.Quasicategories.UndercategoryRelativeComparison
import LeanFormalizations.Quasicategories.CofinalRestriction
import LeanFormalizations.Quasicategories.JoinInnerAnodyneExtensions
import LeanFormalizations.Quasicategories.PrefixPointJoinHornPushout
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import LeanFormalizations.Quasicategories.UndercategoryRelativeLifting

/-!
# Relative positive-dimensional cells for pointwise left Kan extensions

In [HTT Lemma 4.3.2.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=300),
printed pp. 282–283 (April 9, 2017), the map on the joined boundary of a positive-dimensional
cell already restricts at vertex zero to a relative colimit diagram. We use the comparison
of undercategories in [HTT Definition 4.3.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=279)
to fill that boundary over the prescribed map of the cell to the base.

Restriction from the simplex link to the first-vertex comma simplicial set is a trivial Kan
fibration. Its right-anodyne section lets us fill on the comma shape and then extend over the
whole link by the joined pushout lifting property of HTT Lemma 2.1.2.3.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.PointwiseKanExtension

noncomputable section

open LeanFormalizations.Quasicategories
  (joinExtensionsRelativeComparison hasLift_of_joinExtensionsRelativeComparison
    prefixPointJoinBoundaryToBoundary prefixPointJoinBoundaryToBoundary_ι
    prefixPointJoinBoundary_isPushout prefixPointJoinStdIso prefixPointJoinStdIso_base
    prefixPointJoinStdIso_point simplicialJoinAssociator simplicialJoinAssociator_naturality
    simplicialJoinInl_comp_associator simplicialJoinMapInl_comp_associator)

/-- The undercategory test for a `p`-colimit diagram from HTT Definition 4.3.1.1.
The definition of the comparison also makes sense for an arbitrary map `p`. -/
abbrev IsRelativeColimitDiagram {K D E : SSet.{u}} (p : D ⟶ E)
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D) : Prop :=
  trivialKanFibrations (joinExtensionsRelativeComparison (simplicialJoinInl K Δ[0]) c p)

/-- The comparison in the definition of a relative colimit lifts against every monomorphism. -/
theorem isRelativeColimitDiagram_iff_rlp {K D E : SSet.{u}} (p : D ⟶ E)
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D) :
    IsRelativeColimitDiagram p c ↔
      (monomorphisms SSet.{u}).rlp
        (joinExtensionsRelativeComparison (simplicialJoinInl K Δ[0]) c p) := by
  rw [SSet.rlp_monomorphisms]

set_option backward.isDefEq.respectTransparency false in
/-- The positive-dimensional boundary lift in HTT Lemma 4.3.2.13. If the first-vertex
cone of the joined boundary is a relative colimit, it extends over the full joined
simplex, with the prescribed map to the base. -/
theorem exists_relativeJoinedBoundaryExtension {L D E : SSet.{u}} (p : D ⟶ E)
    (n : ℕ) {c : simplicialJoin L Δ[0] ⟶ D} (hc : IsRelativeColimitDiagram p c)
    (b : simplicialJoin L (∂Δ[n + 1] : SSet.{u}) ⟶ D)
    (g : simplicialJoin L Δ[n + 1] ⟶ E)
    (hb : b ≫ p = simplicialJoinBifunctor.map (𝟙 L ×ₘ (SSet.boundary (n + 1)).ι) ≫ g)
    (hfirst : simplicialJoinBifunctor.map (𝟙 L ×ₘ boundaryFirstVertexMap n) ≫ b = c) :
    ∃ f : simplicialJoin L Δ[n + 1] ⟶ D,
      simplicialJoinBifunctor.map (𝟙 L ×ₘ (SSet.boundary (n + 1)).ι) ≫ f = b ∧ f ≫ p = g := by
  let J := simplicialJoinFixedLeft L
  let P : SSet.{u} := Δ[0]
  let A : SSet.{u} := ∂Δ[n]
  let B : SSet.{u} := Δ[n]
  let j : A ⟶ B := (SSet.boundary n).ι
  let k : L ⟶ simplicialJoin L P := simplicialJoinInl L P
  let eA : simplicialJoin (simplicialJoin L P) A ≅ simplicialJoin L (simplicialJoin P A) :=
    simplicialJoinAssociator L P A
  let eB : simplicialJoin (simplicialJoin L P) B ≅ simplicialJoin L (simplicialJoin P B) :=
    simplicialJoinAssociator L P B
  let shape := eB ≪≫ J.mapIso (prefixPointJoinStdIso n)
  let boundary := J.map (SSet.boundary (n + 1)).ι
  let left := eA.hom ≫ J.map (prefixPointJoinBoundaryToBoundary n)
  let right := J.map (SSet.boundary.ι (0 : Fin (n + 2)))
  let : PreservesColimitsOfShape WalkingSpan J :=
    simplicialJoinFixedLeft_preservesConnectedColimits WalkingSpan L
  have po : IsPushout (simplicialJoinBifunctor.map (k ×ₘ 𝟙 A))
      (simplicialJoinBifunctor.map (𝟙 L ×ₘ j)) left right := by
    refine ((prefixPointJoinBoundary_isPushout n).map J).of_iso'
      (Iso.refl _) eA (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp only [Iso.refl_hom, Category.id_comp]
      exact (simplicialJoinMapInl_comp_associator L P A).symm
    · simp [j, J]
    · simp only [left, Iso.refl_hom, Category.comp_id]
    · simp [right]
  have hleft : left ≫ boundary = simplicialJoinBifunctor.map (𝟙 (simplicialJoin L P) ×ₘ j) ≫
      shape.hom := by
    have h : simplicialJoinBifunctor.map (𝟙 (simplicialJoin L P) ×ₘ j) ≫ eB.hom =
        eA.hom ≫ J.map (simplicialJoinBifunctor.map (𝟙 P ×ₘ j)) :=
      by
        have h := simplicialJoinAssociator_naturality (𝟙 L) (𝟙 P) j
        rw [← prod_id, LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id] at h
        exact h
    have hprefix : prefixPointJoinBoundaryToBoundary n ≫ (SSet.boundary (n + 1)).ι =
        simplicialJoinBifunctor.map (𝟙 P ×ₘ j) ≫ (prefixPointJoinStdIso n).hom :=
      prefixPointJoinBoundaryToBoundary_ι n
    change (eA.hom ≫ J.map (prefixPointJoinBoundaryToBoundary n)) ≫
      J.map (SSet.boundary (n + 1)).ι =
        simplicialJoinBifunctor.map (𝟙 (simplicialJoin L P) ×ₘ j) ≫
          eB.hom ≫ J.map (prefixPointJoinStdIso n).hom
    rw [Category.assoc, ← J.map_comp, hprefix, J.map_comp, ← Category.assoc eA.hom, ← h,
      Category.assoc]
  have hright : right ≫ boundary = simplicialJoinBifunctor.map (k ×ₘ 𝟙 B) ≫ shape.hom := by
    change J.map (SSet.boundary.ι (0 : Fin (n + 2))) ≫ J.map (SSet.boundary (n + 1)).ι =
      simplicialJoinBifunctor.map (k ×ₘ 𝟙 B) ≫ eB.hom ≫ J.map (prefixPointJoinStdIso n).hom
    have hassoc : simplicialJoinBifunctor.map (k ×ₘ 𝟙 B) ≫ eB.hom =
        J.map (simplicialJoinInr P B) := simplicialJoinMapInl_comp_associator L P B
    rw [← Category.assoc, hassoc]
    have hbase : simplicialJoinInr P B ≫ (prefixPointJoinStdIso n).hom =
        SSet.stdSimplex.δ (0 : Fin (n + 2)) := prefixPointJoinStdIso_base n
    rw [← J.map_comp, ← J.map_comp, SSet.boundary.ι_ι, hbase]
  have hshape : simplicialJoinInl (simplicialJoin L P) B ≫ shape.hom =
      J.map (firstVertex (n + 1)) := by
    change simplicialJoinInl (simplicialJoin L P) B ≫ eB.hom ≫ J.map (prefixPointJoinStdIso n).hom =
      J.map (firstVertex (n + 1))
    have hassoc : simplicialJoinInl (simplicialJoin L P) B ≫ eB.hom =
        J.map (simplicialJoinInl P B) := simplicialJoinInl_comp_associator L P B
    rw [← Category.assoc, hassoc]
    have hpoint : simplicialJoinInl P B ≫ (prefixPointJoinStdIso n).hom =
        firstVertex (n + 1) := prefixPointJoinStdIso_point n
    rw [← J.map_comp, hpoint]
  have htip : simplicialJoinInl (simplicialJoin L P) A ≫ left = J.map (boundaryFirstVertexMap n) := by
    let : Mono boundary := simplicialJoin_map_mono (𝟙 L) (SSet.boundary (n + 1)).ι
    apply (cancel_mono boundary).1
    rw [Category.assoc, hleft, ← Category.assoc, simplicialJoinInl_naturality,
      Category.id_comp, hshape]
    change J.map _ = J.map _ ≫ J.map _
    rw [← J.map_comp, boundaryFirstVertexMap_ι]
  let v := boundary ≫ shape.inv
  have hs : left ≫ v = simplicialJoinBifunctor.map (𝟙 (simplicialJoin L P) ×ₘ j) := by
    rw [← Category.assoc, hleft, Category.assoc, shape.hom_inv_id, Category.comp_id]
  have ht : right ≫ v = simplicialJoinBifunctor.map (k ×ₘ 𝟙 B) := by
    rw [← Category.assoc, hright, Category.assoc, shape.hom_inv_id, Category.comp_id]
  have sq : CommSq b v p (shape.hom ≫ g) := ⟨by
    rw [Category.assoc, shape.inv_hom_id_assoc]
    exact hb⟩
  have hrlp := (isRelativeColimitDiagram_iff_rlp p c).1 hc
  have hcActual : simplicialJoinInl (simplicialJoin L P) A ≫ left ≫ b = c := by
    rw [← Category.assoc, htip]
    exact hfirst
  have hcomp : HasLiftingProperty j
      (joinExtensionsRelativeComparison k (simplicialJoinInl (simplicialJoin L P) A ≫ left ≫ b) p) :=
    hcActual.symm ▸ hrlp j (monomorphisms.infer_property (SSet.boundary n).ι)
  obtain ⟨lift⟩ := (hasLift_of_joinExtensionsRelativeComparison j k p po hs ht sq hcomp).exists_lift
  exact ⟨shape.inv ≫ lift.l, lift.fac_left, by
    rw [Category.assoc, lift.fac_right, shape.inv_hom_id_assoc]⟩

/-- Extend a lift from the smaller left factor of a join along a right-anodyne map. -/
theorem exists_joinedLift_of_rightAnodyne {K L A B D E : SSet.{u}}
    {s : K ⟶ L} (hs : LeanFormalizations.Quasicategories.rightAnodyneExtensions s)
    (j : A ⟶ B) [Mono j] (p : D ⟶ E) [SSet.InnerFibration p]
    (b : simplicialJoin L A ⟶ D) (g : simplicialJoin L B ⟶ E)
    (f : simplicialJoin K B ⟶ D)
    (hf : simplicialJoinBifunctor.map (𝟙 K ×ₘ j) ≫ f =
      simplicialJoinBifunctor.map (s ×ₘ 𝟙 A) ≫ b)
    (hb : b ≫ p = simplicialJoinBifunctor.map (𝟙 L ×ₘ j) ≫ g)
    (hbase : f ≫ p = simplicialJoinBifunctor.map (s ×ₘ 𝟙 B) ≫ g) :
    ∃ f' : simplicialJoin L B ⟶ D,
      simplicialJoinBifunctor.map (𝟙 L ×ₘ j) ≫ f' = b ∧ f' ≫ p = g := by
  let P := Functor.PushoutObjObj.ofHasPushout (Functor.curry.obj simplicialJoinBifunctor) s j
  let top := P.isPushout.desc b f hf.symm
  have w : top ≫ p = P.ι ≫ g := by
    apply P.isPushout.hom_ext
    · rw [← Category.assoc, P.isPushout.inl_desc, P.inl_ι_assoc]
      exact hb
    · rw [← Category.assoc, P.isPushout.inr_desc, P.inr_ι_assoc]
      exact hbase
  have h := LeanFormalizations.Quasicategories.innerAnodyneExtensions_of_isPushout_of_rightAnodyne_join
    s hs j P.isPushout.flip P.inr_ι P.inl_ι p ((SSet.innerFibration_iff p).1 inferInstance)
  let v : P.pt ⟶ simplicialJoin L B := P.ι
  let inl : simplicialJoin L A ⟶ P.pt := P.inl
  let sq : CommSq top v p g := ⟨w⟩
  obtain ⟨lift⟩ := (h.sq_hasLift sq).exists_lift
  refine ⟨lift.l, ?_, lift.fac_right⟩
  have hι : inl ≫ v = simplicialJoinBifunctor.map (𝟙 L ×ₘ j) := P.inl_ι
  calc
    _ = (inl ≫ v) ≫ lift.l := congrArg (· ≫ lift.l) hι.symm
    _ = inl ≫ top := Category.assoc _ _ _ |>.trans (congrArg (inl ≫ ·) lift.fac_left)
    _ = b := P.isPushout.inl_desc b f hf.symm

/-- The relative boundary lift also works when the first-vertex cone is restricted
along a trivial Kan fibration `r`. A right-anodyne section transports the lifting problem
to the colimit diagram, then lets that lift extend back over the whole join. -/
theorem exists_relativeJoinedBoundaryExtension_of_trivialKanFibrations {K L D E : SSet.{u}}
    (p : D ⟶ E) [SSet.InnerFibration p] (n : ℕ) {r : L ⟶ K} (hr : trivialKanFibrations r)
    {c : simplicialJoin K Δ[0] ⟶ D} (hc : IsRelativeColimitDiagram p c)
    (b : simplicialJoin L (∂Δ[n + 1] : SSet.{u}) ⟶ D)
    (g : simplicialJoin L Δ[n + 1] ⟶ E)
    (hb : b ≫ p = simplicialJoinBifunctor.map (𝟙 L ×ₘ (SSet.boundary (n + 1)).ι) ≫ g)
    (hfirst : simplicialJoinBifunctor.map (𝟙 L ×ₘ boundaryFirstVertexMap n) ≫ b =
      simplicialJoinBifunctor.map (r ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c) :
    ∃ f : simplicialJoin L Δ[n + 1] ⟶ D,
      simplicialJoinBifunctor.map (𝟙 L ×ₘ (SSet.boundary (n + 1)).ι) ≫ f = b ∧ f ≫ p = g := by
  have hrlp : (monomorphisms SSet.{u}).rlp r := by rwa [SSet.rlp_monomorphisms]
  obtain ⟨s, _, hs, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms hrlp
  let A : SSet.{u} := ∂Δ[n + 1]
  let B : SSet.{u} := Δ[n + 1]
  let j : A ⟶ B := (SSet.boundary (n + 1)).ι
  let t : (Δ[0] : SSet.{u}) ⟶ A := boundaryFirstVertexMap n
  let b' := simplicialJoinBifunctor.map (s ×ₘ 𝟙 A) ≫ b
  let g' := simplicialJoinBifunctor.map (s ×ₘ 𝟙 B) ≫ g
  have hb' : b' ≫ p = simplicialJoinBifunctor.map (𝟙 K ×ₘ j) ≫ g' := by
    change b ≫ p = simplicialJoinBifunctor.map (𝟙 L ×ₘ j) ≫ g at hb
    calc
      _ = simplicialJoinBifunctor.map (s ×ₘ 𝟙 A) ≫
          simplicialJoinBifunctor.map (𝟙 L ×ₘ j) ≫ g := by
        rw [← hb, ← Category.assoc]
      _ = _ := by
        simp only [g', ← Category.assoc, ← simplicialJoinBifunctor.map_comp, prod_comp,
          Category.id_comp, Category.comp_id]
  have hfirst' : simplicialJoinBifunctor.map (𝟙 K ×ₘ t) ≫ b' = c := by
    have hc' : simplicialJoinBifunctor.map (𝟙 L ×ₘ t) ≫ b =
        simplicialJoinBifunctor.map (r ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c := hfirst
    calc
      _ = simplicialJoinBifunctor.map (s ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          simplicialJoinBifunctor.map (𝟙 L ×ₘ t) ≫ b := by
        simp only [b', ← Category.assoc, ← simplicialJoinBifunctor.map_comp, prod_comp,
          Category.id_comp, Category.comp_id]
      _ = c := by
        rw [hc', ← Category.assoc, ← simplicialJoinBifunctor.map_comp, prod_comp, Category.id_comp, hs,
          ← prod_id, simplicialJoinBifunctor.map_id, Category.id_comp]
  obtain ⟨f, hf, hfbase⟩ := exists_relativeJoinedBoundaryExtension p n hc b' g' hb' hfirst'
  exact exists_joinedLift_of_rightAnodyne
    (LeanFormalizations.Quasicategories.rightAnodyneExtensions_of_section hrlp s hs)
    (SSet.boundary (n + 1)).ι p b g f hf hb hfbase

/-- **HTT Lemma 4.3.2.13**, positive-dimensional relative cell step. A boundary
compatible with the chosen relative comma colimit and the prescribed base map
extends over the actual link cell. The lift retains the chosen cone on the link
over vertex zero and the original diagram on the left factor of the join. -/
theorem exists_relativeLinkCellExtension {A B D E : SSet.{u}} [B.Quasicategory]
    (i : A ⟶ B) (F : A ⟶ D) (p : D ⟶ E) [SSet.InnerFibration p]
    (n : ℕ) (σ : (Δ[n + 1] : SSet.{u}) ⟶ B)
    (c : simplicialJoin (relativeLink i (firstVertex (n + 1) ≫ σ)) Δ[0] ⟶ D)
    (hc : IsRelativeColimitDiagram p c)
    (hcF : simplicialJoinInl _ _ ≫ c = linkProjection i (firstVertex (n + 1) ≫ σ) ≫ F)
    (b : simplicialJoin (relativeLink i σ) (∂Δ[n + 1] : SSet.{u}) ⟶ D)
    (g : simplicialJoin (relativeLink i σ) Δ[n + 1] ⟶ E)
    (hb : b ≫ p = linkCellBoundary i n σ ≫ g)
    (hfirst : simplicialJoinBifunctor.map (𝟙 _ ×ₘ boundaryFirstVertexMap n) ≫ b =
      simplicialJoinBifunctor.map (linkRestrict i σ (firstVertex (n + 1)) ×ₘ 𝟙 _) ≫ c) :
    ∃ f : simplicialJoin (relativeLink i σ) Δ[n + 1] ⟶ D,
      linkCellBoundary i n σ ≫ f = b ∧ f ≫ p = g ∧
      simplicialJoinBifunctor.map (𝟙 _ ×ₘ firstVertex (n + 1)) ≫ f =
        simplicialJoinBifunctor.map (linkRestrict i σ (firstVertex (n + 1)) ×ₘ 𝟙 _) ≫ c ∧
      simplicialJoinInl _ _ ≫ f = linkProjection i σ ≫ F := by
  let r := linkRestrict i σ (firstVertex (n + 1))
  let c' := simplicialJoinBifunctor.map (r ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c
  have hr : trivialKanFibrations r :=
    trivialKanFibrations_linkRestrict i σ _ (leftAnodyneExtensions_firstVertex (n + 1))
  obtain ⟨f, hf, hbase⟩ :=
    exists_relativeJoinedBoundaryExtension_of_trivialKanFibrations p n hr hc b g hb hfirst
  have hvertex : simplicialJoinBifunctor.map (𝟙 _ ×ₘ firstVertex (n + 1)) ≫ f = c' := by
    calc
      _ = simplicialJoinBifunctor.map (𝟙 _ ×ₘ boundaryFirstVertexMap n) ≫
          linkCellBoundary i n σ ≫ f := by
        rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp,
          boundaryFirstVertexMap_ι]
      _ = c' := by rw [hf, hfirst]
  refine ⟨f, hf, hbase, hvertex, ?_⟩
  have hincl : simplicialJoinInl (relativeLink i σ) Δ[0] ≫
      simplicialJoinBifunctor.map (𝟙 (relativeLink i σ) ×ₘ firstVertex (n + 1)) =
      simplicialJoinInl (relativeLink i σ) Δ[n + 1] := by
    rw [simplicialJoinInl_naturality, Category.id_comp]
  rw [← hincl, Category.assoc, hvertex]
  dsimp only [c']
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hcF]
  exact linkRestrict_projection_assoc i σ (firstVertex (n + 1)) F

/-- Attach the positive-dimensional cell by its entire joined boundary over a fixed map
of the pushout to the base. -/
theorem exists_relativeLinkCellPushoutExtension {A B D E W : SSet.{u}} [B.Quasicategory]
    (i : A ⟶ B) (F : A ⟶ D) (p : D ⟶ E) [SSet.InnerFibration p]
    (n : ℕ) (σ : (Δ[n + 1] : SSet.{u}) ⟶ B)
    (attach : simplicialJoin (relativeLink i σ) (∂Δ[n + 1] : SSet.{u}) ⟶ W)
    (G : W ⟶ D) (H : pushout attach (linkCellBoundary i n σ) ⟶ E)
    (hG : G ≫ p = pushout.inl _ _ ≫ H)
    (c : simplicialJoin (relativeLink i (firstVertex (n + 1) ≫ σ)) Δ[0] ⟶ D)
    (hc : IsRelativeColimitDiagram p c)
    (hcF : simplicialJoinInl _ _ ≫ c = linkProjection i (firstVertex (n + 1) ≫ σ) ≫ F)
    (hfirst : simplicialJoinBifunctor.map (𝟙 _ ×ₘ boundaryFirstVertexMap n) ≫ attach ≫ G =
      simplicialJoinBifunctor.map (linkRestrict i σ (firstVertex (n + 1)) ×ₘ 𝟙 _) ≫ c) :
    ∃ G' : pushout attach (linkCellBoundary i n σ) ⟶ D,
      pushout.inl _ _ ≫ G' = G ∧ G' ≫ p = H ∧
      simplicialJoinInl _ _ ≫ pushout.inr _ _ ≫ G' = linkProjection i σ ≫ F ∧
      simplicialJoinBifunctor.map (𝟙 _ ×ₘ firstVertex (n + 1)) ≫ pushout.inr _ _ ≫ G' =
        simplicialJoinBifunctor.map (linkRestrict i σ (firstVertex (n + 1)) ×ₘ 𝟙 _) ≫ c := by
  have hb : (attach ≫ G) ≫ p = linkCellBoundary i n σ ≫ (pushout.inr _ _ ≫ H) := by
    rw [Category.assoc, hG, ← Category.assoc, pushout.condition, Category.assoc]
  obtain ⟨f, hf, hbase, hvertex, hincl⟩ :=
    exists_relativeLinkCellExtension i F p n σ c hc hcF (attach ≫ G) (pushout.inr _ _ ≫ H)
      hb hfirst
  let G' := pushout.desc G f hf.symm
  refine ⟨G', pushout.inl_desc _ _ _, ?_, ?_, ?_⟩
  · apply pushout.hom_ext
    · rw [← Category.assoc, pushout.inl_desc]
      exact hG
    · rw [← Category.assoc, pushout.inr_desc]
      exact hbase
  · rw [pushout.inr_desc, hincl]
  · rw [pushout.inr_desc, hvertex]

end

end HigherToposTheory.PointwiseKanExtension

module

public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.RelativeUndercategories
public import HigherToposTheory.Chapter3.MarkedOpposite
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.CartesianEdges
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter2.RelativeOvercategories
import HigherToposTheory.Chapter2.RelativeSliceFibrations
import HigherToposTheory.Chapter2.SliceCategoricalEquivalences
import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter3.MarkedAnodyneOvercategories
import HigherToposTheory.Chapter3.MarkedInducedPrism
import HigherToposTheory.Chapter3.MarkedPushoutProducts
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.Cofinality
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CoherentSourceLeftAnodyne
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.Quasicategories.OneSidedFibrationsKanBase
import LeanFormalizations.Quasicategories.OvercategoryOpposite
import LeanFormalizations.Quasicategories.RightAnodyneCartesianProduct

/-!
# CoCartesian natural transformation invariance of relative colimits

HTT Proposition 4.3.1.9 (April 9, 2017, printed pp. 264–265,
[PDF pp. 282–283](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=282)).

## Main results

- **Dual of HTT Proposition 3.1.1.11**
  (`trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_markedAnodyne_op`):
  For an inner fibration `p : X ⟶ S`, a map `f : A ⟶ B` of marked simplicial sets whose opposite
  is marked anodyne, and a map `q : B.obj ⟶ X` sending marked edges of `B` to `p`-coCartesian
  edges of `X`, the relative undercategory comparison
  `simplicialUndercategoryRelativeComparison f.hom q p` is a trivial Kan fibration.
- **CoCartesian natural transformations**
  (`trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_isCocartesian_natTrans`):
  For an inner fibration `p : X ⟶ S` of ∞-categories, a simplicial set `K`, and a map
  `h : Δ[1] ⊗ K ⟶ X` sending `Δ[1] × {x}` to a `p`-coCartesian edge for every vertex `x` of `K`,
  the relative undercategory comparison for `{0} × K ↪ Δ[1] × K` is a trivial Kan fibration.
- **CoCartesian edges over degenerate edges**
  (`trivialKanFibrations_simplicialUndercategoryRestrict_of_isCocartesianEdge_degenerate`):
  For an inner fibration `p : X ⟶ S` of ∞-categories and a `p`-coCartesian edge `f : Δ[1] ⟶ X`
  whose image `f ≫ p` is a degenerate edge of `S`, the restriction `X_{f/} ⟶ X_{x/}` at the
  source vertex `x = δ 1 ≫ f` is a trivial Kan fibration.
- **HTT Proposition 4.3.1.9**
  (`trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCocartesian_homotopy`):
  Let `p : X ⟶ S` be an inner fibration of ∞-categories, `K` a simplicial set, and
  `h : Δ[1] ⊗ (K ⋆ Δ[0]) ⟶ X` a natural transformation from `h₀ = h|_{\{0\} \times K^{\triangleright}}`
  to `h₁ = h|_{\{1\} \times K^{\triangleright}}`. If `h|_{\Delta^1 \times \{x\}}` is `p`-coCartesian
  for every vertex `x` of `K ⋆ Δ[0]` and `h|_{\Delta^1 \times \{\infty\}} ≫ p` is a degenerate
  edge of `S`, then `h₀` is a `p`-colimit diagram if and only if `h₁` is a `p`-colimit diagram.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Opposite SSet
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Opposite slice duality and the dual of HTT Proposition 3.1.1.11 -/

private def pullbackMapIso {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : SSet.{u}}
    {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁} {f₂ : X₂ ⟶ Z₂} {g₂ : Y₂ ⟶ Z₂}
    (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂) (eZ : Z₁ ≅ Z₂)
    (h1 : f₁ ≫ eZ.hom = eX.hom ≫ f₂) (h2 : g₁ ≫ eZ.hom = eY.hom ≫ g₂) :
    pullback f₁ g₁ ≅ pullback f₂ g₂ where
  hom := pullback.lift (pullback.fst f₁ g₁ ≫ eX.hom) (pullback.snd f₁ g₁ ≫ eY.hom) (by
    rw [Category.assoc, ← h1, Category.assoc, ← h2, ← Category.assoc, ← Category.assoc,
      pullback.condition])
  inv := pullback.lift (pullback.fst f₂ g₂ ≫ eX.inv) (pullback.snd f₂ g₂ ≫ eY.inv) (by
    have h1' : f₂ ≫ eZ.inv = eX.inv ≫ f₁ := by
      rw [Iso.comp_inv_eq, Category.assoc, h1, Iso.inv_hom_id_assoc]
    have h2' : g₂ ≫ eZ.inv = eY.inv ≫ g₁ := by
      rw [Iso.comp_inv_eq, Category.assoc, h2, Iso.inv_hom_id_assoc]
    rw [Category.assoc, ← h1', Category.assoc, ← h2', ← Category.assoc, ← Category.assoc,
      pullback.condition])
  hom_inv_id := by
    apply pullback.hom_ext <;> simp [Category.assoc]
  inv_hom_id := by
    apply pullback.hom_ext <;> simp [Category.assoc]

private theorem innerFibration_of_isPullback' {X' X S' S : SSet.{u}}
    {fst : X' ⟶ X} {snd : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S}
    (pb : IsPullback fst snd p g) (hp : InnerFibration p) : InnerFibration snd :=
  (SSet.innerFibration_iff snd).2
    (SSet.innerFibrations.of_isPullback pb ((SSet.innerFibration_iff p).1 hp))

private theorem trivialKanFibrations_op_iff {X Y : SSet.{u}} (f : X ⟶ Y) :
    trivialKanFibrations (SSet.opFunctor.map f) ↔ trivialKanFibrations f := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  constructor
  · intro hf A B i hi
    let : Mono i := hi
    have hiOp : monomorphisms SSet.{u} (SSet.opFunctor.map i) :=
      inferInstanceAs (Mono (SSet.opEquivalence.{u}.functor.map i))
    exact (SSet.opEquivalence.{u}.functor.hasLiftingProperty_iff_of_isEquivalence i f).1
      (hf _ hiOp)
  · intro hf A B i hi
    let : Mono i := hi
    have hiOp : monomorphisms SSet.{u} (SSet.opFunctor.map i) :=
      inferInstanceAs (Mono (SSet.opEquivalence.{u}.functor.map i))
    have h1 : HasLiftingProperty (SSet.opFunctor.map i) f := hf _ hiOp
    have h2 : HasLiftingProperty (SSet.opFunctor.map (SSet.opFunctor.map i))
        (SSet.opFunctor.map f) :=
      (SSet.opEquivalence.{u}.functor.hasLiftingProperty_iff_of_isEquivalence
        (SSet.opFunctor.map i) f).2 h1
    let e : Arrow.mk (SSet.opFunctor.map (SSet.opFunctor.map i)) ≅ Arrow.mk i :=
      Arrow.isoMk (SSet.opEquivalence.{u}.counitIso.app A)
        (SSet.opEquivalence.{u}.counitIso.app B)
        (SSet.opEquivalence.{u}.counitIso.hom.naturality i).symm
    exact (HasLiftingProperty.iff_of_arrow_iso_left e (SSet.opFunctor.map f)).1 h2

private theorem trivialKanFibrations_of_arrow_iso {X Y X' Y' : SSet.{u}}
    {f : X ⟶ Y} {g : X' ⟶ Y'} (e : Arrow.mk f ≅ Arrow.mk g)
    (hf : trivialKanFibrations f) : trivialKanFibrations g := by
  intro A B i hi
  exact (HasLiftingProperty.iff_of_arrow_iso_right i e).1 (hf i hi)

private theorem trivialKanFibrations_of_isPullback {X' X Y' Y : SSet.{u}}
    {fst : X' ⟶ X} {snd : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (pb : IsPullback fst snd f g) (hf : trivialKanFibrations f) :
    trivialKanFibrations snd := by
  intro A B i hi
  have : HasLiftingProperty i f := hf i hi
  constructor
  intro t b sq
  have sq' : CommSq (t ≫ fst) i f (b ≫ g) := ⟨by
    rw [Category.assoc, pb.w, ← Category.assoc, sq.w, Category.assoc]⟩
  refine ⟨⟨{
    l := pb.lift sq'.lift b sq'.fac_right
    fac_left := by
      apply pb.hom_ext
      · rw [Category.assoc, pb.lift_fst, sq'.fac_left]
      · rw [Category.assoc, pb.lift_snd, sq.w]
    fac_right := pb.lift_snd _ _ _
  }⟩⟩

private theorem trivialKanFibrations_comp {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : trivialKanFibrations f) (hg : trivialKanFibrations g) :
    trivialKanFibrations (f ≫ g) := by
  intro A B i hi
  have : HasLiftingProperty i f := hf i hi
  have : HasLiftingProperty i g := hg i hi
  infer_instance

private theorem categoricalEquivalences_of_trivialKanFibrations {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : trivialKanFibrations f) : SSet.categoricalEquivalences f := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hf
  exact SSet.categoricalEquivalence_of_rlp_monomorphisms hf

private theorem quasicategoryIsofibrations_of_isLeftFibration' {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : IsLeftFibration p) : SSet.quasicategoryIsofibrations p := by
  rw [isLeftFibration_iff_leftFibrations] at hp
  rw [SSet.quasicategoryIsofibrations_iff]
  refine ⟨(SSet.innerFibration_iff p).2
    (LeanFormalizations.Quasicategories.leftFibrations_le_innerFibrations _ hp),
    ⟨fun {a b} sq ↦ ?_⟩⟩
  let : (SSet.coherentIso.{u}).KanComplex := (SSet.modelCategoryQuillen.fibration_iff _).2
    (fun _ _ j hj ↦ SSet.coherentIso.rlp_terminal_from j
      (SSet.modelCategoryQuillen.J_le_monomorphisms _ hj))
  have hq : LeanFormalizations.Quasicategories.leftFibrations (pullback.snd p b) :=
    LeanFormalizations.Quasicategories.leftFibrations.of_isPullback
      (IsPullback.of_hasPullback p b) hp
  have : HomotopicalAlgebra.Fibration (pullback.snd p b) :=
    LeanFormalizations.Quasicategories.fibration_of_leftFibrations_of_kanComplex _ hq
  have han : SSet.anodyneExtensions SSet.coherentIso.sourceInclusion.{u} :=
    LeanFormalizations.Quasicategories.leftAnodyneExtensions_le_anodyneExtensions _
      LeanFormalizations.Quasicategories.leftAnodyneExtensions_coherentSource
  have sq' : CommSq (pullback.lift a SSet.coherentIso.sourceInclusion sq.w)
      SSet.coherentIso.sourceInclusion (pullback.snd p b) (𝟙 _) := ⟨by simp⟩
  have := han _ (HomotopicalAlgebra.mem_fibrations (pullback.snd p b))
  refine ⟨⟨{ l := sq'.lift ≫ pullback.fst p b, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [sq'.fac_left_assoc, pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, sq'.fac_right_assoc, Category.id_comp]

private theorem trivialKanFibrations_iff_categoricalEquivalences_of_isLeftFibration
    {X S : SSet.{u}} [S.Quasicategory] {f : X ⟶ S} (hf : IsLeftFibration f) :
    trivialKanFibrations f ↔ SSet.categoricalEquivalences f := by
  have hcf : SSet.categoricalFibrations f :=
    (SSet.categoricalFibrations_iff_quasicategoryIsofibrations f).2
      (quasicategoryIsofibrations_of_isLeftFibration' hf)
  rw [trivialKanFibrations_eq_rlp_monomorphisms,
    ← SSet.categoricalFibrations_inf_categoricalEquivalences]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hcf, h⟩⟩

private theorem trivialKanFibrations_iff_of_square_categoricalEquivalences
    {A B C D : SSet.{u}} [B.Quasicategory] [D.Quasicategory]
    {f : A ⟶ B} {g : C ⟶ D} {u : A ⟶ C} {v : B ⟶ D}
    (hsq : f ≫ v = u ≫ g) (hf : IsLeftFibration f) (hg : IsLeftFibration g)
    (hu : SSet.categoricalEquivalences u) (hv : SSet.categoricalEquivalences v) :
    trivialKanFibrations f ↔ trivialKanFibrations g := by
  rw [trivialKanFibrations_iff_categoricalEquivalences_of_isLeftFibration hf,
    trivialKanFibrations_iff_categoricalEquivalences_of_isLeftFibration hg]
  constructor
  · intro hf'
    have hfv : SSet.categoricalEquivalences (f ≫ v) := SSet.categoricalEquivalences.comp_mem _ _ hf' hv
    rw [hsq] at hfv
    exact SSet.categoricalEquivalences.of_precomp u g hu hfv
  · intro hg'
    have hug : SSet.categoricalEquivalences (u ≫ g) := SSet.categoricalEquivalences.comp_mem _ _ hu hg'
    rw [← hsq] at hug
    exact SSet.categoricalEquivalences.of_postcomp f v hv hug

private theorem mono_simplicialJoinInl' (X Y : SSet.{u}) : Mono (simplicialJoinInl X Y) := by
  let E : SSet.{u} := (⊥ : Subcomplex Y)
  have hE : IsInitial E := Subcomplex.isInitialBot
  let j : E ⟶ Y := (⊥ : Subcomplex Y).ι
  have : Mono j := inferInstance
  have : Mono (simplicialJoinBifunctor.map (𝟙 X ×ₘ j)) := simplicialJoin_map_mono (𝟙 X) j
  have h : simplicialJoinInl X Y =
      (simplicialJoinRightUnitIso hE X).hom ≫ simplicialJoinBifunctor.map (𝟙 X ×ₘ j) := by
    rw [simplicialJoinRightUnitIso_hom, simplicialJoinInl_naturality, Category.id_comp]
  rw [h]
  exact mono_comp _ _

/-- Abstract pasting lemma: given a morphism of cospans `(a, b, c) : (f, g) ⟶ (f', g')`,
if `A ⟶ A' ×_{B'} B` and `C ⟶ C'` are trivial Kan fibrations, then the induced map on pullbacks
`A ×_B C ⟶ A' ×_{B'} C'` is a trivial Kan fibration. -/
private theorem trivialKanFibrations_pullbackMap_of_relativeComparison_and_right
    {A B C A' B' C' : SSet.{u}}
    {f : A ⟶ B} {g : C ⟶ B} {f' : A' ⟶ B'} {g' : C' ⟶ B'}
    {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'}
    (hab : f ≫ b = a ≫ f') (hcb : g ≫ b = c ≫ g')
    (hRel : trivialKanFibrations (pullback.lift a f hab.symm : A ⟶ pullback f' b))
    (hc : trivialKanFibrations c) :
    trivialKanFibrations
      (pullback.lift (pullback.fst f g ≫ a) (pullback.snd f g ≫ c)
        (by rw [Category.assoc, Category.assoc, ← hab, ← hcb, ← Category.assoc, ← Category.assoc,
          pullback.condition]) : pullback f g ⟶ pullback f' g') := by
  let Q := pullback f' (c ≫ g')
  let ψ' : pullback f g ⟶ Q :=
    pullback.lift (pullback.fst f g ≫ a) (pullback.snd f g)
      (by rw [Category.assoc, ← hab, ← Category.assoc, pullback.condition, Category.assoc, hcb])
  let ψ'' : Q ⟶ pullback f' g' :=
    pullback.lift (pullback.fst f' (c ≫ g')) (pullback.snd f' (c ≫ g') ≫ c)
      (by rw [pullback.condition, Category.assoc])
  have hfac : ψ' ≫ ψ'' = pullback.lift (pullback.fst f g ≫ a) (pullback.snd f g ≫ c)
      (by rw [Category.assoc, Category.assoc, ← hab, ← hcb, ← Category.assoc, ← Category.assoc,
        pullback.condition]) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, pullback.lift_snd]
  rw [← hfac]
  -- `ψ'` is a pullback of `θ := pullback.lift a f hab.symm : A ⟶ pullback f' b`.
  let θ : A ⟶ pullback f' b := pullback.lift a f hab.symm
  let qMap : Q ⟶ pullback f' b :=
    pullback.lift (pullback.fst f' (c ≫ g')) (pullback.snd f' (c ≫ g') ≫ g)
      (by rw [Category.assoc, hcb, pullback.condition])
  have hsq1 : pullback.fst f g ≫ θ = ψ' ≫ qMap := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd,
        ← Category.assoc, pullback.lift_snd, pullback.condition]
  have hpb1 : IsPullback (pullback.fst f g) ψ' θ qMap := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk _ _ hsq1) fun s ↦ ?_)
    have hs1 : s.fst ≫ a = s.snd ≫ pullback.fst f' (c ≫ g') := by
      have h := congrArg (· ≫ pullback.fst f' b) s.condition
      simpa only [θ, qMap, Category.assoc, pullback.lift_fst] using h
    have hs2 : s.fst ≫ f = (s.snd ≫ pullback.snd f' (c ≫ g')) ≫ g := by
      have h := congrArg (· ≫ pullback.snd f' b) s.condition
      simpa only [θ, qMap, Category.assoc, pullback.lift_snd] using h
    refine ⟨pullback.lift s.fst (s.snd ≫ pullback.snd f' (c ≫ g')) hs2, pullback.lift_fst _ _ _, ?_, ?_⟩
    · dsimp only [PullbackCone.mk_snd]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, hs1]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
    · intro m hm₁ hm₂
      dsimp only [PullbackCone.mk_pt, PullbackCone.mk_fst, PullbackCone.mk_snd] at m hm₁ hm₂
      apply pullback.hom_ext
      · exact hm₁.trans (pullback.lift_fst _ _ _).symm
      · calc m ≫ pullback.snd f g
            = m ≫ ψ' ≫ pullback.snd f' (c ≫ g') := by rw [pullback.lift_snd]
          _ = (m ≫ ψ') ≫ pullback.snd f' (c ≫ g') := (Category.assoc _ _ _).symm
          _ = s.snd ≫ pullback.snd f' (c ≫ g') := congrArg (· ≫ pullback.snd _ _) hm₂
          _ = pullback.lift s.fst (s.snd ≫ pullback.snd f' (c ≫ g')) hs2 ≫ pullback.snd f g :=
              (pullback.lift_snd _ _ _).symm
  -- `ψ''` is a pullback of `c : C ⟶ C'`.
  have hpb2 : IsPullback (pullback.snd f' (c ≫ g')) ψ'' c (pullback.snd f' g') := by
    refine IsPullback.of_isLimit
      (PullbackCone.isLimitAux' (PullbackCone.mk _ _ (pullback.lift_snd _ _ _).symm) fun s ↦ ?_)
    have hs : (s.snd ≫ pullback.fst f' g') ≫ f' = s.fst ≫ c ≫ g' := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, ← s.condition, Category.assoc]
    refine ⟨pullback.lift (s.snd ≫ pullback.fst f' g') s.fst hs, pullback.lift_snd _ _ _, ?_, ?_⟩
    · dsimp only [PullbackCone.mk_snd]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
      · calc (pullback.lift (s.snd ≫ pullback.fst f' g') s.fst hs ≫ ψ'') ≫ pullback.snd f' g'
            = pullback.lift (s.snd ≫ pullback.fst f' g') s.fst hs ≫ (ψ'' ≫ pullback.snd f' g') :=
              Category.assoc _ _ _
          _ = pullback.lift (s.snd ≫ pullback.fst f' g') s.fst hs ≫
                (pullback.snd f' (c ≫ g') ≫ c) := congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)
          _ = (pullback.lift (s.snd ≫ pullback.fst f' g') s.fst hs ≫
                pullback.snd f' (c ≫ g')) ≫ c := (Category.assoc _ _ _).symm
          _ = s.fst ≫ c := congrArg (· ≫ c) (pullback.lift_snd _ _ _)
          _ = s.snd ≫ pullback.snd f' g' := s.condition
    · intro m hm₁ hm₂
      dsimp only [PullbackCone.mk_pt, PullbackCone.mk_fst, PullbackCone.mk_snd] at m hm₁ hm₂
      apply pullback.hom_ext
      · calc m ≫ pullback.fst f' (c ≫ g')
            = m ≫ ψ'' ≫ pullback.fst f' g' := by rw [pullback.lift_fst]
          _ = (m ≫ ψ'') ≫ pullback.fst f' g' := (Category.assoc _ _ _).symm
          _ = s.snd ≫ pullback.fst f' g' := congrArg (· ≫ pullback.fst _ _) hm₂
          _ = pullback.lift (s.snd ≫ pullback.fst f' g') s.fst hs ≫ pullback.fst f' (c ≫ g') :=
              (pullback.lift_fst _ _ _).symm
      · exact hm₁.trans (pullback.lift_snd _ _ _).symm
  exact trivialKanFibrations_comp (trivialKanFibrations_of_isPullback hpb1 hRel)
    (trivialKanFibrations_of_isPullback hpb2 hc)

private theorem undercategoryChange_id_hom {A B X S : SSet.{u}}
    (p : B ⟶ X) {r : A ⟶ S} (i : A ⟶ B) (q : X ⟶ S) (h : i ≫ p ≫ q = r) :
    (simplicialUndercategoryHomEquiv r (simplicialUndercategory p)
      (simplicialUndercategoryChange p i q h)).val =
    simplicialJoinBifunctor.map (i ×ₘ 𝟙 _) ≫
      (simplicialUndercategoryHomEquiv p _ (𝟙 _)).val ≫ q := by
  simpa only [Category.id_comp] using simplicialUndercategoryHomEquiv_change p i q h (𝟙 _)

private theorem undercategoryChange_comp' {A B C' X Y Z : SSet.{u}}
    (p : C' ⟶ X) {r : B ⟶ Y} {s : A ⟶ Z}
    (i : B ⟶ C') (q : X ⟶ Y) (h₁ : i ≫ p ≫ q = r)
    (j : A ⟶ B) (t : Y ⟶ Z) (h₂ : j ≫ r ≫ t = s) :
    simplicialUndercategoryChange p i q h₁ ≫ simplicialUndercategoryChange r j t h₂ =
      simplicialUndercategoryChange p (j ≫ i) (q ≫ t)
        (by rw [Category.assoc, ← Category.assoc i, ← Category.assoc (i ≫ p),
          Category.assoc i, h₁, h₂]) := by
  apply (simplicialUndercategoryHomEquiv s (simplicialUndercategory p)).injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_change, undercategoryChange_id_hom,
    undercategoryChange_id_hom, ← Category.assoc (simplicialJoinBifunctor.map _),
    ← Category.assoc (simplicialJoinBifunctor.map _), ← CategoryTheory.Functor.map_comp,
    prod_comp, Category.id_comp, Category.assoc, Category.assoc]

private theorem joinExtensionsOpIso_postcomp' {K C D : SSet.{u}} (q : K ⟶ C) (p : C ⟶ D) :
    SSet.opFunctor.map (LeanFormalizations.Quasicategories.joinExtensionsPostcomp q p) ≫
        (LeanFormalizations.Quasicategories.joinExtensionsOpIso (q ≫ p)).hom =
      (LeanFormalizations.Quasicategories.joinExtensionsOpIso q).hom ≫
        LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp
          (SSet.opFunctor.map q) (SSet.opFunctor.map p) ≫
        (eqToIso (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions
          (SSet.opFunctor.map_comp q p).symm)).hom := by
  have hcast_right : ∀ {g : K.op ⟶ D.op} (hg : SSet.opFunctor.map q ≫ SSet.opFunctor.map p = g)
      (d : SimplexCategoryᵒᵖ)
      (x : (LeanFormalizations.Quasicategories.leftJoinExtensions
        (SSet.opFunctor.map q ≫ SSet.opFunctor.map p)).obj d),
      (((eqToIso (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions hg)).hom.app d)
        x).right = x.right := by
    rintro _ rfl d x; rfl
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  apply Under.UnderMorphism.ext
  have hL : (((SSet.opFunctor.map (LeanFormalizations.Quasicategories.joinExtensionsPostcomp q p) ≫
      (LeanFormalizations.Quasicategories.joinExtensionsOpIso (q ≫ p)).hom).app d) s).right =
      (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K d.unop).inv ≫
        SSet.opFunctor.map ((SSet.opObjEquiv s).right ≫ p) :=
    LeanFormalizations.Quasicategories.joinExtensionsOpIso_hom_app_right (q ≫ p) d _
  have hR : (((LeanFormalizations.Quasicategories.joinExtensionsOpIso q).hom ≫
      LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp
        (SSet.opFunctor.map q) (SSet.opFunctor.map p) ≫
      (eqToIso (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions
        (SSet.opFunctor.map_comp q p).symm)).hom).app d s).right =
      ((LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K d.unop).inv ≫
        SSet.opFunctor.map (SSet.opObjEquiv s).right) ≫ SSet.opFunctor.map p := by
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    rw [hcast_right (SSet.opFunctor.map_comp q p).symm d]
    change (((LeanFormalizations.Quasicategories.joinExtensionsOpIso q).hom.app d s).right) ≫
        SSet.opFunctor.map p = _
    rw [LeanFormalizations.Quasicategories.joinExtensionsOpIso_hom_app_right]
    rfl
  rw [hL, hR, Category.assoc]
  exact congrArg (_ ≫ ·) (SSet.opFunctor.map_comp _ _)

private theorem simplicialUndercategoryChange_eq_joinExtensionsPostcomp {K C D : SSet.{u}}
    (q : K ⟶ C) (p : C ⟶ D) :
    simplicialUndercategoryChange (r := q ≫ p) q (𝟙 K) p (by simp) =
      LeanFormalizations.Quasicategories.joinExtensionsPostcomp q p := by
  apply SSet.hom_ext
  rintro ⟨n⟩
  apply ConcreteCategory.hom_ext
  intro s
  apply Under.UnderMorphism.ext
  let T := SSet.stdSimplex.obj n
  let x : T ⟶ simplicialUndercategory q := SSet.yonedaEquiv.symm s
  have ht := (simplicialUndercategoryHomEquiv_change q (𝟙 K) p (r := q ≫ p) (by simp) x).trans
    (by
      have hid : simplicialJoinBifunctor.map (𝟙 K ×ₘ 𝟙 T) = 𝟙 _ := by
        rw [← prod_id]; exact simplicialJoinBifunctor.map_id _
      rw [hid, Category.id_comp])
  rw [simplicialUndercategoryHomEquiv_stdSimplex_right,
    simplicialUndercategoryHomEquiv_stdSimplex_right, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply] at ht
  exact ht

private theorem simplicialUndercategoryChange_eq_joinExtensionsRestrict {K L C : SSet.{u}}
    (i : K ⟶ L) (q : L ⟶ C) :
    simplicialUndercategoryChange (r := i ≫ q) q i (𝟙 C) (by simp) =
      LeanFormalizations.Quasicategories.joinExtensionsRestrict i q := by
  apply SSet.hom_ext
  rintro ⟨n⟩
  apply ConcreteCategory.hom_ext
  intro s
  apply Under.UnderMorphism.ext
  let T := SSet.stdSimplex.obj n
  let x : T ⟶ simplicialUndercategory q := SSet.yonedaEquiv.symm s
  have ht := (simplicialUndercategoryHomEquiv_change q i (𝟙 C) (r := i ≫ q) (by simp) x).trans
    (congrArg (simplicialJoinBifunctor.map (i ×ₘ 𝟙 T) ≫ ·) (Category.comp_id _))
  rw [simplicialUndercategoryHomEquiv_stdSimplex_right,
    simplicialUndercategoryHomEquiv_stdSimplex_right, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply] at ht
  exact ht

private def undercategoryOpIso {K C : SSet.{u}} (q : K ⟶ C) :
    (simplicialUndercategory q).op ≅ simplicialOvercategory (SSet.opFunctor.map q) :=
  LeanFormalizations.Quasicategories.joinExtensionsOpIso q ≪≫
    (simplicialOvercategoryIsoShared (SSet.opFunctor.map q)).symm

private theorem undercategoryOpIso_postcomp {K C D : SSet.{u}} (q : K ⟶ C) (p : C ⟶ D) :
    SSet.opFunctor.map (simplicialUndercategoryChange (r := q ≫ p) q (𝟙 K) p (by simp)) ≫
        (undercategoryOpIso (q ≫ p)).hom =
      (undercategoryOpIso q).hom ≫
        simplicialOvercategoryChange (r := SSet.opFunctor.map q ≫ SSet.opFunctor.map p)
          (SSet.opFunctor.map q) (𝟙 K.op) (SSet.opFunctor.map p) (by simp) ≫
        (eqToIso (congrArg simplicialOvercategory (SSet.opFunctor.map_comp q p).symm)).hom := by
  have hcast : ∀ {g : K.op ⟶ D.op} (hg : SSet.opFunctor.map q ≫ SSet.opFunctor.map p = g),
      (eqToIso (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions hg)).hom ≫
        (simplicialOvercategoryIsoShared g).inv =
      (simplicialOvercategoryIsoShared (SSet.opFunctor.map q ≫ SSet.opFunctor.map p)).inv ≫
        (eqToIso (congrArg simplicialOvercategory hg)).hom := by
    rintro _ rfl; simp
  dsimp only [undercategoryOpIso, Iso.trans_hom, Iso.symm_hom]
  rw [simplicialUndercategoryChange_eq_joinExtensionsPostcomp q p]
  calc SSet.opFunctor.map (LeanFormalizations.Quasicategories.joinExtensionsPostcomp q p) ≫
        (LeanFormalizations.Quasicategories.joinExtensionsOpIso (q ≫ p)).hom ≫
        (simplicialOvercategoryIsoShared (SSet.opFunctor.map (q ≫ p))).inv
      = (SSet.opFunctor.map (LeanFormalizations.Quasicategories.joinExtensionsPostcomp q p) ≫
          (LeanFormalizations.Quasicategories.joinExtensionsOpIso (q ≫ p)).hom) ≫
        (simplicialOvercategoryIsoShared (SSet.opFunctor.map (q ≫ p))).inv :=
        (Category.assoc _ _ _).symm
    _ = (LeanFormalizations.Quasicategories.joinExtensionsOpIso q).hom ≫
        LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp
          (SSet.opFunctor.map q) (SSet.opFunctor.map p) ≫
        (eqToIso (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions
          (SSet.opFunctor.map_comp q p).symm)).hom ≫
        (simplicialOvercategoryIsoShared (SSet.opFunctor.map (q ≫ p))).inv := by
        rw [joinExtensionsOpIso_postcomp']
        simp only [Category.assoc]
    _ = (LeanFormalizations.Quasicategories.joinExtensionsOpIso q).hom ≫
        (LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp
          (SSet.opFunctor.map q) (SSet.opFunctor.map p) ≫
        (simplicialOvercategoryIsoShared (SSet.opFunctor.map q ≫ SSet.opFunctor.map p)).inv) ≫
        (eqToIso (congrArg simplicialOvercategory (SSet.opFunctor.map_comp q p).symm)).hom := by
        rw [hcast (SSet.opFunctor.map_comp q p).symm]
        simp only [Category.assoc]
    _ = ((LeanFormalizations.Quasicategories.joinExtensionsOpIso q).hom ≫
        (simplicialOvercategoryIsoShared (SSet.opFunctor.map q)).inv) ≫
        simplicialOvercategoryChange (r := SSet.opFunctor.map q ≫ SSet.opFunctor.map p)
          (SSet.opFunctor.map q) (𝟙 K.op) (SSet.opFunctor.map p) (by simp) ≫
        (eqToIso (congrArg simplicialOvercategory (SSet.opFunctor.map_comp q p).symm)).hom := by
        have hOver : LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp
              (SSet.opFunctor.map q) (SSet.opFunctor.map p) ≫
            (simplicialOvercategoryIsoShared (SSet.opFunctor.map q ≫ SSet.opFunctor.map p)).inv =
            (simplicialOvercategoryIsoShared (SSet.opFunctor.map q)).inv ≫
              simplicialOvercategoryPostcomp (SSet.opFunctor.map q) (SSet.opFunctor.map p) := by
          rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
            simplicialOvercategoryIsoShared_postcomp]
        rw [hOver]
        simp only [simplicialOvercategoryPostcomp, Category.assoc]

private theorem undercategoryOpIso_restrict {K L C : SSet.{u}} (i : K ⟶ L) (q : L ⟶ C) :
    SSet.opFunctor.map (simplicialUndercategoryChange (r := i ≫ q) q i (𝟙 C) (by simp)) ≫
        (undercategoryOpIso (i ≫ q)).hom =
      (undercategoryOpIso q).hom ≫
        simplicialOvercategoryRestrict (p := SSet.opFunctor.map q)
          (r := SSet.opFunctor.map i ≫ SSet.opFunctor.map q) (SSet.opFunctor.map i) rfl ≫
        (eqToIso (congrArg simplicialOvercategory (SSet.opFunctor.map_comp i q).symm)).hom := by
  have hcast : ∀ {g : K.op ⟶ C.op} (hg : SSet.opFunctor.map i ≫ SSet.opFunctor.map q = g),
      eqToHom (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions hg) ≫
        (simplicialOvercategoryIsoShared g).inv =
      (simplicialOvercategoryIsoShared (SSet.opFunctor.map i ≫ SSet.opFunctor.map q)).inv ≫
        (eqToIso (congrArg simplicialOvercategory hg)).hom := by
    rintro _ rfl; simp
  dsimp only [undercategoryOpIso, Iso.trans_hom, Iso.symm_hom]
  rw [simplicialUndercategoryChange_eq_joinExtensionsRestrict i q]
  calc SSet.opFunctor.map (LeanFormalizations.Quasicategories.joinExtensionsRestrict i q) ≫
        (LeanFormalizations.Quasicategories.joinExtensionsOpIso (i ≫ q)).hom ≫
        (simplicialOvercategoryIsoShared (SSet.opFunctor.map (i ≫ q))).inv
      = (SSet.opFunctor.map (LeanFormalizations.Quasicategories.joinExtensionsRestrict i q) ≫
          (LeanFormalizations.Quasicategories.joinExtensionsOpIso (i ≫ q)).hom) ≫
        (simplicialOvercategoryIsoShared (SSet.opFunctor.map (i ≫ q))).inv :=
        (Category.assoc _ _ _).symm
    _ = (LeanFormalizations.Quasicategories.joinExtensionsOpIso q).hom ≫
        LeanFormalizations.Quasicategories.leftJoinExtensionsRestrict
          (SSet.opFunctor.map i) (SSet.opFunctor.map q) ≫
        eqToHom (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions
          (SSet.opFunctor.map_comp i q).symm) ≫
        (simplicialOvercategoryIsoShared (SSet.opFunctor.map (i ≫ q))).inv := by
        rw [LeanFormalizations.Quasicategories.joinExtensionsOpIso_restrict]
        simp only [Category.assoc]
    _ = (LeanFormalizations.Quasicategories.joinExtensionsOpIso q).hom ≫
        (LeanFormalizations.Quasicategories.leftJoinExtensionsRestrict
          (SSet.opFunctor.map i) (SSet.opFunctor.map q) ≫
        (simplicialOvercategoryIsoShared (SSet.opFunctor.map i ≫ SSet.opFunctor.map q)).inv) ≫
        (eqToIso (congrArg simplicialOvercategory (SSet.opFunctor.map_comp i q).symm)).hom := by
        rw [hcast (SSet.opFunctor.map_comp i q).symm]
        simp only [Category.assoc]
    _ = ((LeanFormalizations.Quasicategories.joinExtensionsOpIso q).hom ≫
        (simplicialOvercategoryIsoShared (SSet.opFunctor.map q)).inv) ≫
        simplicialOvercategoryRestrict (p := SSet.opFunctor.map q)
          (r := SSet.opFunctor.map i ≫ SSet.opFunctor.map q) (SSet.opFunctor.map i) rfl ≫
        (eqToIso (congrArg simplicialOvercategory (SSet.opFunctor.map_comp i q).symm)).hom := by
        have hOver : LeanFormalizations.Quasicategories.leftJoinExtensionsRestrict
              (SSet.opFunctor.map i) (SSet.opFunctor.map q) ≫
            (simplicialOvercategoryIsoShared (SSet.opFunctor.map i ≫ SSet.opFunctor.map q)).inv =
            (simplicialOvercategoryIsoShared (SSet.opFunctor.map q)).inv ≫
              simplicialOvercategoryRestrict (p := SSet.opFunctor.map q)
                (r := SSet.opFunctor.map i ≫ SSet.opFunctor.map q) (SSet.opFunctor.map i) rfl := by
          rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
            simplicialOvercategoryRestrict_isoShared]
        rw [hOver]
        simp only [Category.assoc]

private theorem yonedaEquiv_opEdgeMap' {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    SSet.yonedaEquiv (LeanFormalizations.Quasicategories.opEdgeMap e) =
      SSet.opObjEquiv.symm (SSet.yonedaEquiv e) := by
  dsimp only [LeanFormalizations.Quasicategories.opEdgeMap]
  rw [SSet.yonedaEquiv_comp]
  apply SSet.opObjEquiv.injective
  rw [Equiv.apply_symm_apply]
  change e.app (op ⦋1⦌) (SSet.opObjEquiv (SSet.yonedaEquiv (SSet.stdSimplex.opIso ⦋1⦌).inv)) =
    SSet.yonedaEquiv e
  have h1 : SSet.opObjEquiv (SSet.yonedaEquiv (SSet.stdSimplex.opIso.{u} ⦋1⦌).inv) =
      SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
    apply SSet.stdSimplex.objEquiv.injective
    ext j
    fin_cases j <;> rfl
  rw [h1]
  rfl

private theorem opEdgeMap_unopEdge {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X.op) :
    LeanFormalizations.Quasicategories.opEdgeMap (MarkedSSet.unopEdge e) = e := by
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_opEdgeMap', MarkedSSet.yonedaEquiv_unopEdge]
  exact SSet.opObjEquiv.symm_apply_apply _

private def opRelativeComparisonIso {A B X S : SSet.{u}} (i : A ⟶ B) (q : B ⟶ X) (p : X ⟶ S) :
    Arrow.mk (SSet.opFunctor.map (simplicialUndercategoryRelativeComparison i q p)) ≅
      Arrow.mk (simplicialOvercategoryRelativeComparison
        (SSet.opFunctor.map i) (SSet.opFunctor.map q) (SSet.opFunctor.map p)) := by
  let fL := simplicialUndercategoryChange (r := i ≫ q ≫ p) (i ≫ q) (𝟙 A) p (by simp)
  let gL := simplicialUndercategoryChange (r := i ≫ q ≫ p) (q ≫ p) i (𝟙 S) (by simp)
  let fR := simplicialOvercategoryChange
    (r := SSet.opFunctor.map i ≫ SSet.opFunctor.map q ≫ SSet.opFunctor.map p)
    (SSet.opFunctor.map i ≫ SSet.opFunctor.map q) (𝟙 A.op) (SSet.opFunctor.map p) (by simp)
  let gR := simplicialOvercategoryRestrict
    (p := SSet.opFunctor.map q ≫ SSet.opFunctor.map p)
    (r := SSet.opFunctor.map i ≫ SSet.opFunctor.map q ≫ SSet.opFunctor.map p)
    (SSet.opFunctor.map i) rfl
  let eTop : (simplicialUndercategory q).op ≅ simplicialOvercategory (SSet.opFunctor.map q) :=
    undercategoryOpIso q
  let e1 : (simplicialUndercategory (i ≫ q)).op ≅
      simplicialOvercategory (SSet.opFunctor.map i ≫ SSet.opFunctor.map q) :=
    undercategoryOpIso (i ≫ q) ≪≫
      eqToIso (congrArg simplicialOvercategory (SSet.opFunctor.map_comp i q))
  let e2 : (simplicialUndercategory (q ≫ p)).op ≅
      simplicialOvercategory (SSet.opFunctor.map q ≫ SSet.opFunctor.map p) :=
    undercategoryOpIso (q ≫ p) ≪≫
      eqToIso (congrArg simplicialOvercategory (SSet.opFunctor.map_comp q p))
  let e3 : (simplicialUndercategory (i ≫ q ≫ p)).op ≅
      simplicialOvercategory
        (SSet.opFunctor.map i ≫ SSet.opFunctor.map q ≫ SSet.opFunctor.map p) :=
    undercategoryOpIso (i ≫ q ≫ p) ≪≫
      eqToIso (congrArg simplicialOvercategory
        (by rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_comp]))
  have hcast_post : ∀ {K C D : SSet.{u}} {r₁ r₂ : K ⟶ C} (hr : r₁ = r₂) (u : C ⟶ D),
      (eqToIso (congrArg simplicialOvercategory hr)).hom ≫
        simplicialOvercategoryChange (r := r₂ ≫ u) r₂ (𝟙 K) u (by simp) =
      simplicialOvercategoryChange (r := r₁ ≫ u) r₁ (𝟙 K) u (by simp) ≫
        (eqToIso (congrArg simplicialOvercategory (congrArg (· ≫ u) hr))).hom := by
    rintro K C D _ _ rfl u; simp
  have hcast_rest : ∀ {K L D : SSet.{u}} (j : K ⟶ L) {r₁ r₂ : L ⟶ D} (hr : r₁ = r₂),
      (eqToIso (congrArg simplicialOvercategory hr)).hom ≫
        simplicialOvercategoryRestrict (p := r₂) (r := j ≫ r₂) j rfl =
      simplicialOvercategoryRestrict (p := r₁) (r := j ≫ r₁) j rfl ≫
        (eqToIso (congrArg simplicialOvercategory (congrArg (j ≫ ·) hr))).hom := by
    rintro K L D j _ _ rfl; simp
  have hsq1 : SSet.opFunctor.map fL ≫ e3.hom = e1.hom ≫ fR := by
    dsimp only [fL, fR, e1, e3, Iso.trans_hom]
    have hAssoc : (i ≫ q) ≫ p = i ≫ q ≫ p := Category.assoc i q p
    have hfL_eq : simplicialUndercategoryChange (r := i ≫ q ≫ p) (i ≫ q) (𝟙 A) p (by simp) =
        simplicialUndercategoryChange (r := (i ≫ q) ≫ p) (i ≫ q) (𝟙 A) p (by simp) ≫
        (eqToIso (congrArg simplicialUndercategory hAssoc)).hom := by
      have h : ∀ {g : A ⟶ S} (hg : (i ≫ q) ≫ p = g),
          simplicialUndercategoryChange (r := (i ≫ q) ≫ p) (i ≫ q) (𝟙 A) p (by simp) ≫
            (eqToIso (congrArg simplicialUndercategory hg)).hom =
          simplicialUndercategoryChange (r := g) (i ≫ q) (𝟙 A) p (by rw [← hg, Category.id_comp]) := by
        rintro _ rfl; simp
      exact (h hAssoc).symm
    have he_assoc : SSet.opFunctor.map (eqToIso (congrArg simplicialUndercategory hAssoc)).hom ≫
        (undercategoryOpIso (i ≫ q ≫ p)).hom =
        (undercategoryOpIso ((i ≫ q) ≫ p)).hom ≫
          (eqToIso (congrArg simplicialOvercategory (congrArg SSet.opFunctor.map hAssoc))).hom := by
      have h : ∀ {g : A ⟶ S} (hg : (i ≫ q) ≫ p = g),
          SSet.opFunctor.map (eqToIso (congrArg simplicialUndercategory hg)).hom ≫
            (undercategoryOpIso g).hom =
          (undercategoryOpIso ((i ≫ q) ≫ p)).hom ≫
            (eqToIso (congrArg simplicialOvercategory (congrArg SSet.opFunctor.map hg))).hom := by
        rintro _ rfl; simp
      exact h hAssoc
    have hpost := undercategoryOpIso_postcomp (i ≫ q) p
    have h1 : SSet.opFunctor.map (simplicialUndercategoryChange (r := i ≫ q ≫ p) (i ≫ q) (𝟙 A) p
        (by simp)) ≫ (undercategoryOpIso (i ≫ q ≫ p)).hom =
        (undercategoryOpIso (i ≫ q)).hom ≫
          simplicialOvercategoryChange (r := SSet.opFunctor.map (i ≫ q) ≫ SSet.opFunctor.map p)
            (SSet.opFunctor.map (i ≫ q)) (𝟙 A.op) (SSet.opFunctor.map p) (by simp) ≫
          (eqToIso (congrArg simplicialOvercategory
            (by rw [← SSet.opFunctor.map_comp, hAssoc]))).hom := by
      calc SSet.opFunctor.map (simplicialUndercategoryChange (r := i ≫ q ≫ p) (i ≫ q) (𝟙 A) p
              (by simp)) ≫ (undercategoryOpIso (i ≫ q ≫ p)).hom
          = (SSet.opFunctor.map (simplicialUndercategoryChange (r := (i ≫ q) ≫ p) (i ≫ q) (𝟙 A) p
              (by simp)) ≫ SSet.opFunctor.map (eqToIso (congrArg simplicialUndercategory hAssoc)).hom) ≫
              (undercategoryOpIso (i ≫ q ≫ p)).hom :=
            congrArg (· ≫ (undercategoryOpIso (i ≫ q ≫ p)).hom)
              ((congrArg SSet.opFunctor.map hfL_eq).trans (SSet.opFunctor.map_comp _ _))
        _ = SSet.opFunctor.map (simplicialUndercategoryChange (r := (i ≫ q) ≫ p) (i ≫ q) (𝟙 A) p
              (by simp)) ≫
            (SSet.opFunctor.map (eqToIso (congrArg simplicialUndercategory hAssoc)).hom ≫
              (undercategoryOpIso (i ≫ q ≫ p)).hom) := Category.assoc _ _ _
        _ = (SSet.opFunctor.map (simplicialUndercategoryChange (r := (i ≫ q) ≫ p) (i ≫ q) (𝟙 A) p
              (by simp)) ≫ (undercategoryOpIso ((i ≫ q) ≫ p)).hom) ≫
            (eqToIso (congrArg simplicialOvercategory (congrArg SSet.opFunctor.map hAssoc))).hom :=
            (congrArg (_ ≫ ·) he_assoc).trans (Category.assoc _ _ _).symm
        _ = (undercategoryOpIso (i ≫ q)).hom ≫
            simplicialOvercategoryChange (r := SSet.opFunctor.map (i ≫ q) ≫ SSet.opFunctor.map p)
              (SSet.opFunctor.map (i ≫ q)) (𝟙 A.op) (SSet.opFunctor.map p) (by simp) ≫
            ((eqToIso (congrArg simplicialOvercategory (SSet.opFunctor.map_comp (i ≫ q) p).symm)).hom ≫
              (eqToIso (congrArg simplicialOvercategory (congrArg SSet.opFunctor.map hAssoc))).hom) := by
            rw [hpost]; simp only [Category.assoc]
        _ = _ := by simp only [eqToIso.hom, eqToHom_trans]
    calc SSet.opFunctor.map (simplicialUndercategoryChange (r := i ≫ q ≫ p) (i ≫ q) (𝟙 A) p
            (by simp)) ≫ (undercategoryOpIso (i ≫ q ≫ p)).hom ≫
            (eqToIso (congrArg simplicialOvercategory
              (by rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_comp]))).hom
        = (SSet.opFunctor.map (simplicialUndercategoryChange (r := i ≫ q ≫ p) (i ≫ q) (𝟙 A) p
            (by simp)) ≫ (undercategoryOpIso (i ≫ q ≫ p)).hom) ≫
            (eqToIso (congrArg simplicialOvercategory
              (by rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_comp]))).hom :=
            (Category.assoc _ _ _).symm
      _ = (undercategoryOpIso (i ≫ q)).hom ≫
            (simplicialOvercategoryChange (r := SSet.opFunctor.map (i ≫ q) ≫ SSet.opFunctor.map p)
              (SSet.opFunctor.map (i ≫ q)) (𝟙 A.op) (SSet.opFunctor.map p) (by simp) ≫
            (eqToIso (congrArg simplicialOvercategory
              (congrArg (· ≫ SSet.opFunctor.map p) (SSet.opFunctor.map_comp i q)))).hom) ≫
            (eqToIso (congrArg simplicialOvercategory (Category.assoc _ _ _))).hom := by
            rw [h1]; simp only [Category.assoc, eqToIso.hom, eqToHom_trans]
      _ = (undercategoryOpIso (i ≫ q)).hom ≫
            ((eqToIso (congrArg simplicialOvercategory (SSet.opFunctor.map_comp i q))).hom ≫
            simplicialOvercategoryChange
              (r := (SSet.opFunctor.map i ≫ SSet.opFunctor.map q) ≫ SSet.opFunctor.map p)
              (SSet.opFunctor.map i ≫ SSet.opFunctor.map q) (𝟙 A.op) (SSet.opFunctor.map p)
              (by simp)) ≫
            (eqToIso (congrArg simplicialOvercategory (Category.assoc _ _ _))).hom :=
            congrArg ((undercategoryOpIso (i ≫ q)).hom ≫ · ≫ _)
              (hcast_post (SSet.opFunctor.map_comp i q) (SSet.opFunctor.map p)).symm
      _ = ((undercategoryOpIso (i ≫ q)).hom ≫
            (eqToIso (congrArg simplicialOvercategory (SSet.opFunctor.map_comp i q))).hom) ≫
            (simplicialOvercategoryChange
              (r := (SSet.opFunctor.map i ≫ SSet.opFunctor.map q) ≫ SSet.opFunctor.map p)
              (SSet.opFunctor.map i ≫ SSet.opFunctor.map q) (𝟙 A.op) (SSet.opFunctor.map p)
              (by simp) ≫
            (eqToIso (congrArg simplicialOvercategory (Category.assoc _ _ _))).hom) := by
            simp only [Category.assoc]
      _ = ((undercategoryOpIso (i ≫ q)).hom ≫
            (eqToIso (congrArg simplicialOvercategory (SSet.opFunctor.map_comp i q))).hom) ≫
            simplicialOvercategoryChange
              (r := SSet.opFunctor.map i ≫ SSet.opFunctor.map q ≫ SSet.opFunctor.map p)
              (SSet.opFunctor.map i ≫ SSet.opFunctor.map q) (𝟙 A.op) (SSet.opFunctor.map p)
              (by simp) := by
            have hAss : ∀ {g : A.op ⟶ S.op}
                (hg : (SSet.opFunctor.map i ≫ SSet.opFunctor.map q) ≫ SSet.opFunctor.map p = g),
                simplicialOvercategoryChange
                  (r := (SSet.opFunctor.map i ≫ SSet.opFunctor.map q) ≫ SSet.opFunctor.map p)
                  (SSet.opFunctor.map i ≫ SSet.opFunctor.map q) (𝟙 A.op) (SSet.opFunctor.map p)
                  (by simp) ≫ (eqToIso (congrArg simplicialOvercategory hg)).hom =
                simplicialOvercategoryChange (r := g)
                  (SSet.opFunctor.map i ≫ SSet.opFunctor.map q) (𝟙 A.op) (SSet.opFunctor.map p)
                  (by rw [Category.id_comp, hg]) := by
              rintro _ rfl; simp
            exact congrArg (_ ≫ ·) (hAss (Category.assoc _ _ _))
  have hsq2 : SSet.opFunctor.map gL ≫ e3.hom = e2.hom ≫ gR := by
    dsimp only [gL, gR, e2, e3, Iso.trans_hom]
    have hcr := hcast_rest (SSet.opFunctor.map i) (SSet.opFunctor.map_comp q p)
    calc SSet.opFunctor.map (simplicialUndercategoryChange (r := i ≫ q ≫ p) (q ≫ p) i (𝟙 S)
            (by simp)) ≫ (undercategoryOpIso (i ≫ q ≫ p)).hom ≫
            (eqToIso (congrArg simplicialOvercategory
              (by rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_comp]))).hom
        = (SSet.opFunctor.map (simplicialUndercategoryChange (r := i ≫ q ≫ p) (q ≫ p) i (𝟙 S)
            (by simp)) ≫ (undercategoryOpIso (i ≫ q ≫ p)).hom) ≫
            (eqToIso (congrArg simplicialOvercategory
              (by rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_comp]))).hom :=
            (Category.assoc _ _ _).symm
      _ = (undercategoryOpIso (q ≫ p)).hom ≫
            (simplicialOvercategoryRestrict (p := SSet.opFunctor.map (q ≫ p))
              (r := SSet.opFunctor.map i ≫ SSet.opFunctor.map (q ≫ p))
              (SSet.opFunctor.map i) rfl ≫
            (eqToIso (congrArg simplicialOvercategory
              (congrArg (SSet.opFunctor.map i ≫ ·) (SSet.opFunctor.map_comp q p)))).hom) := by
            rw [undercategoryOpIso_restrict i (q ≫ p)]
            simp only [Category.assoc, eqToIso.hom, eqToHom_trans]
      _ = ((undercategoryOpIso (q ≫ p)).hom ≫
            (eqToIso (congrArg simplicialOvercategory (SSet.opFunctor.map_comp q p))).hom) ≫
            simplicialOvercategoryRestrict
              (p := SSet.opFunctor.map q ≫ SSet.opFunctor.map p)
              (r := SSet.opFunctor.map i ≫ SSet.opFunctor.map q ≫ SSet.opFunctor.map p)
              (SSet.opFunctor.map i) rfl :=
            (congrArg ((undercategoryOpIso (q ≫ p)).hom ≫ ·) hcr.symm).trans
              (Category.assoc _ _ _).symm
  have hpbOp : IsPullback (SSet.opFunctor.map (pullback.fst fL gL))
      (SSet.opFunctor.map (pullback.snd fL gL)) (SSet.opFunctor.map fL) (SSet.opFunctor.map gL) :=
    SSet.opEquivalence.{u}.functor.map_isPullback (IsPullback.of_hasPullback fL gL)
  let eBot : (pullback fL gL).op ≅ pullback fR gR :=
    hpbOp.isoPullback ≪≫ pullbackMapIso e1 e2 e3 hsq1 hsq2
  have heBot_fst : eBot.hom ≫ pullback.fst fR gR =
      SSet.opFunctor.map (pullback.fst fL gL) ≫ e1.hom :=
    calc (hpbOp.isoPullback.hom ≫ (pullbackMapIso e1 e2 e3 hsq1 hsq2).hom) ≫ pullback.fst fR gR
        = hpbOp.isoPullback.hom ≫ ((pullbackMapIso e1 e2 e3 hsq1 hsq2).hom ≫ pullback.fst fR gR) :=
          Category.assoc _ _ _
      _ = hpbOp.isoPullback.hom ≫
            (pullback.fst (SSet.opFunctor.map fL) (SSet.opFunctor.map gL) ≫ e1.hom) :=
          congrArg (hpbOp.isoPullback.hom ≫ ·) (pullback.lift_fst _ _ _)
      _ = (hpbOp.isoPullback.hom ≫
            pullback.fst (SSet.opFunctor.map fL) (SSet.opFunctor.map gL)) ≫ e1.hom :=
          (Category.assoc _ _ _).symm
      _ = SSet.opFunctor.map (pullback.fst fL gL) ≫ e1.hom :=
          congrArg (· ≫ e1.hom) hpbOp.isoPullback_hom_fst
  have heBot_snd : eBot.hom ≫ pullback.snd fR gR =
      SSet.opFunctor.map (pullback.snd fL gL) ≫ e2.hom :=
    calc (hpbOp.isoPullback.hom ≫ (pullbackMapIso e1 e2 e3 hsq1 hsq2).hom) ≫ pullback.snd fR gR
        = hpbOp.isoPullback.hom ≫ ((pullbackMapIso e1 e2 e3 hsq1 hsq2).hom ≫ pullback.snd fR gR) :=
          Category.assoc _ _ _
      _ = hpbOp.isoPullback.hom ≫
            (pullback.snd (SSet.opFunctor.map fL) (SSet.opFunctor.map gL) ≫ e2.hom) :=
          congrArg (hpbOp.isoPullback.hom ≫ ·) (pullback.lift_snd _ _ _)
      _ = (hpbOp.isoPullback.hom ≫
            pullback.snd (SSet.opFunctor.map fL) (SSet.opFunctor.map gL)) ≫ e2.hom :=
          (Category.assoc _ _ _).symm
      _ = SSet.opFunctor.map (pullback.snd fL gL) ≫ e2.hom :=
          congrArg (· ≫ e2.hom) hpbOp.isoPullback_hom_snd
  refine Arrow.isoMk (f := Arrow.mk (SSet.opFunctor.map (simplicialUndercategoryRelativeComparison i q p)))
    (g := Arrow.mk (simplicialOvercategoryRelativeComparison
      (SSet.opFunctor.map i) (SSet.opFunctor.map q) (SSet.opFunctor.map p))) eTop eBot ?_
  apply Eq.symm
  apply pullback.hom_ext
  · calc (SSet.opFunctor.map (simplicialUndercategoryRelativeComparison i q p) ≫ eBot.hom) ≫
            pullback.fst fR gR
        = SSet.opFunctor.map (simplicialUndercategoryRelativeComparison i q p) ≫
            (eBot.hom ≫ pullback.fst fR gR) := Category.assoc _ _ _
      _ = SSet.opFunctor.map (simplicialUndercategoryRelativeComparison i q p) ≫
            (SSet.opFunctor.map (pullback.fst fL gL) ≫ e1.hom) :=
            congrArg (_ ≫ ·) heBot_fst
      _ = (SSet.opFunctor.map (simplicialUndercategoryRelativeComparison i q p) ≫
            SSet.opFunctor.map (pullback.fst fL gL)) ≫ e1.hom := (Category.assoc _ _ _).symm
      _ = SSet.opFunctor.map (simplicialUndercategoryRelativeComparison i q p ≫
            pullback.fst fL gL) ≫ e1.hom :=
            congrArg (· ≫ e1.hom) (SSet.opFunctor.map_comp _ _).symm
      _ = SSet.opFunctor.map (simplicialUndercategoryChange (r := i ≫ q) q i (𝟙 X) (by simp)) ≫
            e1.hom :=
            congrArg (fun t ↦ SSet.opFunctor.map t ≫ e1.hom)
              (simplicialUndercategoryRelativeComparison_fst i q p)
      _ = eTop.hom ≫
            simplicialOvercategoryRestrict (p := SSet.opFunctor.map q)
              (r := SSet.opFunctor.map i ≫ SSet.opFunctor.map q) (SSet.opFunctor.map i) rfl := by
            dsimp only [eTop, e1, Iso.trans_hom]
            rw [← Category.assoc, undercategoryOpIso_restrict i q, Category.assoc, Category.assoc]
            simp
      _ = eTop.hom ≫
            (simplicialOvercategoryRelativeComparison (SSet.opFunctor.map i)
              (SSet.opFunctor.map q) (SSet.opFunctor.map p) ≫ pullback.fst fR gR) :=
            congrArg (eTop.hom ≫ ·) (simplicialOvercategoryRelativeComparison_fst _ _ _).symm
      _ = (eTop.hom ≫ simplicialOvercategoryRelativeComparison (SSet.opFunctor.map i)
            (SSet.opFunctor.map q) (SSet.opFunctor.map p)) ≫ pullback.fst fR gR :=
            (Category.assoc _ _ _).symm
  · calc (SSet.opFunctor.map (simplicialUndercategoryRelativeComparison i q p) ≫ eBot.hom) ≫
            pullback.snd fR gR
        = SSet.opFunctor.map (simplicialUndercategoryRelativeComparison i q p) ≫
            (eBot.hom ≫ pullback.snd fR gR) := Category.assoc _ _ _
      _ = SSet.opFunctor.map (simplicialUndercategoryRelativeComparison i q p) ≫
            (SSet.opFunctor.map (pullback.snd fL gL) ≫ e2.hom) :=
            congrArg (_ ≫ ·) heBot_snd
      _ = (SSet.opFunctor.map (simplicialUndercategoryRelativeComparison i q p) ≫
            SSet.opFunctor.map (pullback.snd fL gL)) ≫ e2.hom := (Category.assoc _ _ _).symm
      _ = SSet.opFunctor.map (simplicialUndercategoryRelativeComparison i q p ≫
            pullback.snd fL gL) ≫ e2.hom :=
            congrArg (· ≫ e2.hom) (SSet.opFunctor.map_comp _ _).symm
      _ = SSet.opFunctor.map (simplicialUndercategoryChange (r := q ≫ p) q (𝟙 B) p (by simp)) ≫
            e2.hom :=
            congrArg (fun t ↦ SSet.opFunctor.map t ≫ e2.hom)
              (simplicialUndercategoryRelativeComparison_snd i q p)
      _ = eTop.hom ≫
            simplicialOvercategoryChange (r := SSet.opFunctor.map q ≫ SSet.opFunctor.map p)
              (SSet.opFunctor.map q) (𝟙 B.op) (SSet.opFunctor.map p) (by simp) := by
            dsimp only [eTop, e2, Iso.trans_hom]
            rw [← Category.assoc, undercategoryOpIso_postcomp q p, Category.assoc, Category.assoc]
            simp
      _ = eTop.hom ≫
            (simplicialOvercategoryRelativeComparison (SSet.opFunctor.map i)
              (SSet.opFunctor.map q) (SSet.opFunctor.map p) ≫ pullback.snd fR gR) :=
            congrArg (eTop.hom ≫ ·) (simplicialOvercategoryRelativeComparison_snd _ _ _).symm
      _ = (eTop.hom ≫ simplicialOvercategoryRelativeComparison (SSet.opFunctor.map i)
            (SSet.opFunctor.map q) (SSet.opFunctor.map p)) ≫ pullback.snd fR gR :=
            (Category.assoc _ _ _).symm

/-- **Dual of HTT Proposition 3.1.1.11** for undercategories and coCartesian edges.
For an inner fibration `p : X ⟶ S`, a map `f : A ⟶ B` of marked simplicial sets whose opposite
`MarkedSSet.oppositeFunctor.map f` is marked anodyne, and a map `q : B.obj ⟶ X` sending every
marked edge of `B` to a `p`-coCartesian edge of `X`, the relative undercategory comparison
`simplicialUndercategoryRelativeComparison f.hom q p` is a trivial Kan fibration. -/
theorem trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_markedAnodyne_op
    {A B : MarkedSSet.{u}} {f : A ⟶ B}
    (hf : MarkedSSet.markedAnodyne (MarkedSSet.oppositeFunctor.map f))
    {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] (q : B.obj ⟶ X)
    (hq : ∀ e ∈ B.marked, IsCocartesianEdge p (e ≫ q)) :
    trivialKanFibrations (simplicialUndercategoryRelativeComparison f.hom q p) := by
  have hOp : trivialKanFibrations (simplicialOvercategoryRelativeComparison
      (SSet.opFunctor.map f.hom) (SSet.opFunctor.map q) (SSet.opFunctor.map p)) := by
    have : InnerFibration (SSet.opFunctor.map p) :=
      (SSet.innerFibration_iff _).2
        ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations p).1
          ((SSet.innerFibration_iff p).1 inferInstance))
    refine MarkedSSet.trivialKanFibrations_simplicialOvercategoryRelativeComparison_of_markedAnodyne
      hf (SSet.opFunctor.map p) (SSet.opFunctor.map q) ?_
    intro e he
    let e' : (Δ[1] : SSet.{u}) ⟶ B.obj.op := e
    have he' : MarkedSSet.unopEdge e' ∈ B.marked := he
    have hcocart : IsCocartesianEdge p (MarkedSSet.unopEdge e' ≫ q) := hq _ he'
    have hcart : IsCartesianEdge (SSet.opFunctor.map p)
        (LeanFormalizations.Quasicategories.opEdgeMap (MarkedSSet.unopEdge e' ≫ q)) := hcocart
    have hcomp : LeanFormalizations.Quasicategories.opEdgeMap (MarkedSSet.unopEdge e' ≫ q) =
        e' ≫ SSet.opFunctor.map q := by
      rw [LeanFormalizations.Quasicategories.opEdgeMap_comp, opEdgeMap_unopEdge]
    rwa [hcomp] at hcart
  exact (trivialKanFibrations_op_iff _).1
    (trivialKanFibrations_of_arrow_iso (opRelativeComparisonIso f.hom q p).symm hOp)

/-! ### Section 2: CoCartesian natural transformations and degenerate-base coCartesian edges -/

private theorem opFunctor_map_stdSimplex_δ_one :
    SSet.opFunctor.map (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        (SSet.stdSimplex.opIso ⦋1⦌).hom =
      (SSet.stdSimplex.opIso ⦋0⦌).hom ≫ SSet.stdSimplex.δ (0 : Fin 2) := by
  apply (cancel_epi (SSet.stdSimplex.opIso ⦋0⦌).inv).1
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.objEquiv.injective
  ext j
  fin_cases j
  rfl

private theorem range_δ_zero_eq_lastHornOne :
    Subcomplex.range (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      Λ[1, Fin.last 1] := by
  rw [SSet.stdSimplex.range_δ]
  refine le_antisymm (SSet.face_le_horn (0 : Fin 2) (Fin.last 1) (by decide)) ?_
  rw [SSet.horn_eq_iSup]
  refine iSup_le ?_
  intro j
  have hj : j.val = (0 : Fin 2) :=
    (by decide : ∀ k : Fin 2, k ≠ Fin.last 1 → k = 0) j.val j.property
  rw [hj]

private def lastHornOneIsoPoint : (Λ[1, Fin.last 1] : SSet.{u}) ≅ Δ[0] where
  hom := stdSimplex.isTerminalObj₀.from _
  inv := (horn 1 (Fin.last 1)).lift (SSet.stdSimplex.δ (0 : Fin 2))
    range_δ_zero_eq_lastHornOne.le
  hom_inv_id := by
    apply (cancel_mono (horn 1 (Fin.last 1)).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro s
    have hs : s.val ∈ (Subcomplex.range (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])).obj d := by
      rw [range_δ_zero_eq_lastHornOne]
      exact s.property
    rcases hs with ⟨t, ht⟩
    have ht' : (stdSimplex.isTerminalObj₀.from (Λ[1, Fin.last 1] : SSet.{u})).app d s = t := by
      apply SSet.stdSimplex.objEquiv.injective
      ext j
      have h1 := ((SSet.stdSimplex.objEquiv
        ((stdSimplex.isTerminalObj₀.from (Λ[1, Fin.last 1] : SSet.{u})).app d s)).toOrderHom j).isLt
      have h2 := ((SSet.stdSimplex.objEquiv t).toOrderHom j).isLt
      dsimp only [SimplexCategory.len_mk] at h1 h2
      omega
    change (SSet.stdSimplex.δ (0 : Fin 2)).app d
      ((stdSimplex.isTerminalObj₀.from (Λ[1, Fin.last 1] : SSet.{u})).app d s) = s.val
    rw [ht', ht]
  inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem lastHornOneIsoPoint_inv_ι :
    lastHornOneIsoPoint.{u}.inv ≫ (horn 1 (Fin.last 1)).ι =
      SSet.stdSimplex.δ (0 : Fin 2) :=
  Subcomplex.lift_ι _ range_δ_zero_eq_lastHornOne.le

private def markedIncl₀ (K : SSet.{u}) :
    MarkedSSet.flat.obj K ⟶ MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ⊗ MarkedSSet.flat.obj K where
  hom := lift (stdSimplex.isTerminalObj₀.from K ≫ SSet.stdSimplex.δ (1 : Fin 2)) (𝟙 K)
  map_mem {e} he := by
    rcases he with ⟨x, rfl⟩
    refine ⟨trivial, ?_⟩
    change (SSet.const x ≫ lift _ (𝟙 K)) ≫ snd _ _ ∈ (MarkedSSet.flat.obj K).marked
    rw [Category.assoc, lift_snd, Category.comp_id]
    exact ⟨x, rfl⟩

private theorem markedAnodyne_op_markedIncl₀ (K : SSet.{u}) :
    MarkedSSet.markedAnodyne (MarkedSSet.oppositeFunctor.map (markedIncl₀ K)) := by
  have hBase : MarkedSSet.markedAnodyne
      (MarkedSSet.lastHornInclusion.{u} 0 ▷ MarkedSSet.flat.obj K.op) :=
    MarkedSSet.markedAnodyne_whiskerRight (MarkedSSet.markedAnodyne_lastHornInclusion 0)
      (MarkedSSet.flat.obj K.op)
  let domL := (MarkedSSet.stdSimplexFinalEdgeMarked.{u} 0).comap (horn 1 (Fin.last 1)).ι
  let codL := MarkedSSet.stdSimplexFinalEdgeMarked.{u} 0
  have hmem_codL : ∀ e : (Δ[1] : SSet.{u}) ⟶ Δ[1], e ∈ codL.marked := by
    intro e
    let m : ⦋1⦌ ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv (SSet.yonedaEquiv e)
    have h0 : m.toOrderHom 0 = 0 ∨ m.toOrderHom 0 = 1 :=
      match m.toOrderHom 0 with
      | ⟨0, _⟩ => Or.inl rfl
      | ⟨1, _⟩ => Or.inr rfl
    have h1 : m.toOrderHom 1 = 0 ∨ m.toOrderHom 1 = 1 :=
      match m.toOrderHom 1 with
      | ⟨0, _⟩ => Or.inl rfl
      | ⟨1, _⟩ => Or.inr rfl
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · have he : e = SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
        apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.objEquiv.injective
        ext j; fin_cases j <;> [exact congrArg Fin.val h0; exact congrArg Fin.val h1]
      rw [he]; exact codL.const_mem _
    · have he : e = 𝟙 Δ[1] := by
        apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.objEquiv.injective
        ext j; fin_cases j <;> [exact congrArg Fin.val h0; exact congrArg Fin.val h1]
      rw [he]; exact Or.inl (by
        change 𝟙 Δ[1] = SSet.stdSimplex.map (SimplexCategory.Hom.mk _)
        apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.objEquiv.injective
        ext j; fin_cases j <;> rfl)
    · exact absurd (h0 ▸ h1 ▸ m.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)) (by decide)
    · have he : e = SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
        apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.objEquiv.injective
        ext j; fin_cases j <;> [exact congrArg Fin.val h0; exact congrArg Fin.val h1]
      rw [he]; exact codL.const_mem _
  let eDom : domL ⊗ MarkedSSet.flat.obj K.op ≅ (MarkedSSet.flat.obj K).op :=
    { hom :=
        { hom := snd (Λ[1, Fin.last 1] : SSet.{u}) K.op
          map_mem := by
            intro e he
            let e' : (Δ[1] : SSet.{u}) ⟶ domL.obj ⊗ K.op := e
            rcases he.2 with ⟨x, hx⟩
            have hx' : e' ≫ snd domL.obj K.op = SSet.const x := hx.symm
            change MarkedSSet.unopEdge (e' ≫ snd domL.obj K.op) ∈ (MarkedSSet.flat.obj K).marked
            rw [hx', MarkedSSet.unopEdge_const]
            exact ⟨SSet.opObjEquiv x, rfl⟩ }
      inv :=
        { hom := lift (stdSimplex.isTerminalObj₀.from K.op ≫ lastHornOneIsoPoint.inv) (𝟙 K.op)
          map_mem := by
            intro e he
            refine ⟨hmem_codL _, ?_⟩
            change (e ≫ lift _ (𝟙 K.op)) ≫ snd _ _ ∈ (MarkedSSet.flat.obj K.op).marked
            rw [Category.assoc, lift_snd, Category.comp_id]
            rcases he with ⟨x, hx⟩
            refine ⟨SSet.opObjEquiv.symm x, ?_⟩
            apply MarkedSSet.unopEdge_injective
            rw [← hx, MarkedSSet.unopEdge_const, Equiv.apply_symm_apply] }
      hom_inv_id := by
        apply MarkedSSet.hom_ext
        change snd (Λ[1, Fin.last 1] : SSet.{u}) K.op ≫
            lift (stdSimplex.isTerminalObj₀.from K.op ≫ lastHornOneIsoPoint.inv) (𝟙 K.op) =
          𝟙 ((Λ[1, Fin.last 1] : SSet.{u}) ⊗ K.op)
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, Category.id_comp]
          apply (cancel_mono lastHornOneIsoPoint.hom).1
          exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply MarkedSSet.hom_ext
        change lift (stdSimplex.isTerminalObj₀.from K.op ≫ lastHornOneIsoPoint.inv) (𝟙 K.op) ≫
            snd (Λ[1, Fin.last 1] : SSet.{u}) K.op = 𝟙 K.op
        exact lift_snd _ _ }
  let eOp := SSet.opEquivalence.{u}
  let uProd : eOp.inverse.obj (eOp.functor.obj (Δ[1] : SSet.{u}) ⊗ eOp.functor.obj K) ⟶
      (Δ[1] : SSet.{u}) ⊗ K :=
    lift (eOp.inverse.map (fst (eOp.functor.obj (Δ[1] : SSet.{u})) (eOp.functor.obj K)) ≫
        (eOp.unitIso.inv.app Δ[1] : eOp.inverse.obj (eOp.functor.obj Δ[1]) ⟶ Δ[1]))
      (eOp.inverse.map (snd (eOp.functor.obj (Δ[1] : SSet.{u})) (eOp.functor.obj K)) ≫
        (eOp.unitIso.inv.app K : eOp.inverse.obj (eOp.functor.obj K) ⟶ K))
  let opProdHom : (Δ[1] : SSet.{u}).op ⊗ K.op ⟶ ((Δ[1] : SSet.{u}) ⊗ K).op :=
    eOp.counitIso.inv.app (eOp.functor.obj (Δ[1] : SSet.{u}) ⊗ eOp.functor.obj K) ≫
      eOp.functor.map uProd
  let opProdInv : ((Δ[1] : SSet.{u}) ⊗ K).op ⟶ (Δ[1] : SSet.{u}).op ⊗ K.op :=
    lift (SSet.opFunctor.map (fst (Δ[1] : SSet.{u}) K))
      (SSet.opFunctor.map (snd (Δ[1] : SSet.{u}) K))
  have htri : ∀ Z : SSet.{u},
      eOp.counitIso.inv.app (eOp.functor.obj Z) ≫
        eOp.functor.map (eOp.unitIso.inv.app Z : eOp.inverse.obj (eOp.functor.obj Z) ⟶ Z) =
      𝟙 (eOp.functor.obj Z) := by
    intro Z
    have h := eOp.functor_unitIso_comp Z
    calc eOp.counitIso.inv.app (eOp.functor.obj Z) ≫ eOp.functor.map (eOp.unitIso.inv.app Z)
        = (eOp.counitIso.inv.app (eOp.functor.obj Z) ≫ eOp.functor.map (eOp.unitIso.inv.app Z)) ≫
            𝟙 (eOp.functor.obj Z) := (Category.comp_id _).symm
      _ = (eOp.counitIso.inv.app (eOp.functor.obj Z) ≫ eOp.functor.map (eOp.unitIso.inv.app Z)) ≫
            (eOp.functor.map (eOp.unitIso.hom.app Z) ≫
              eOp.counitIso.hom.app (eOp.functor.obj Z)) := by
          rw [h]
      _ = eOp.counitIso.inv.app (eOp.functor.obj Z) ≫
            eOp.functor.map (eOp.unitIso.inv.app Z ≫ eOp.unitIso.hom.app Z) ≫
            eOp.counitIso.hom.app (eOp.functor.obj Z) := by
          simp only [eOp.functor.map_comp, Category.assoc]
      _ = eOp.counitIso.inv.app (eOp.functor.obj Z) ≫
            eOp.functor.map (𝟙 ((eOp.functor ⋙ eOp.inverse).obj Z)) ≫
            eOp.counitIso.hom.app (eOp.functor.obj Z) := by
          rw [Iso.inv_hom_id_app]
      _ = 𝟙 (eOp.functor.obj Z) := by
          change eOp.counitIso.inv.app (eOp.functor.obj Z) ≫
            eOp.functor.map (𝟙 (eOp.inverse.obj (eOp.functor.obj Z))) ≫
            eOp.counitIso.hom.app (eOp.functor.obj Z) = _
          rw [eOp.functor.map_id]
          change eOp.counitIso.inv.app (eOp.functor.obj Z) ≫
            𝟙 ((eOp.inverse ⋙ eOp.functor).obj (eOp.functor.obj Z)) ≫
            eOp.counitIso.hom.app (eOp.functor.obj Z) = _
          rw [Category.id_comp, Iso.inv_hom_id_app]; rfl
  have hopProd_fst : opProdHom ≫ SSet.opFunctor.map (fst (Δ[1] : SSet.{u}) K) =
      fst (Δ[1] : SSet.{u}).op K.op := by
    calc (eOp.counitIso.inv.app _ ≫ eOp.functor.map uProd) ≫ eOp.functor.map (fst (Δ[1] : SSet.{u}) K)
        = eOp.counitIso.inv.app _ ≫ eOp.functor.map (uProd ≫ fst (Δ[1] : SSet.{u}) K) := by
          rw [Category.assoc, ← eOp.functor.map_comp]
      _ = eOp.counitIso.inv.app _ ≫
            (eOp.functor.map (eOp.inverse.map (fst (eOp.functor.obj Δ[1]) (eOp.functor.obj K))) ≫
              eOp.functor.map (eOp.unitIso.inv.app Δ[1])) := by
          dsimp only [uProd]
          rw [lift_fst, eOp.functor.map_comp]
      _ = (eOp.counitIso.inv.app _ ≫
            eOp.functor.map (eOp.inverse.map (fst (eOp.functor.obj Δ[1]) (eOp.functor.obj K)))) ≫
            eOp.functor.map (eOp.unitIso.inv.app Δ[1]) := (Category.assoc _ _ _).symm
      _ = (fst (eOp.functor.obj Δ[1]) (eOp.functor.obj K) ≫
            eOp.counitIso.inv.app (eOp.functor.obj Δ[1])) ≫
            eOp.functor.map (eOp.unitIso.inv.app Δ[1]) := by
          exact congrArg (· ≫ eOp.functor.map (eOp.unitIso.inv.app Δ[1]))
            (eOp.counitIso.inv.naturality (fst (eOp.functor.obj Δ[1]) (eOp.functor.obj K))).symm
      _ = fst (eOp.functor.obj (Δ[1] : SSet.{u})) (eOp.functor.obj K) := by
          rw [Category.assoc, htri, Category.comp_id]
  have hopProd_snd : opProdHom ≫ SSet.opFunctor.map (snd (Δ[1] : SSet.{u}) K) =
      snd (Δ[1] : SSet.{u}).op K.op := by
    calc (eOp.counitIso.inv.app _ ≫ eOp.functor.map uProd) ≫ eOp.functor.map (snd (Δ[1] : SSet.{u}) K)
        = eOp.counitIso.inv.app _ ≫ eOp.functor.map (uProd ≫ snd (Δ[1] : SSet.{u}) K) := by
          rw [Category.assoc, ← eOp.functor.map_comp]
      _ = eOp.counitIso.inv.app _ ≫
            (eOp.functor.map (eOp.inverse.map (snd (eOp.functor.obj Δ[1]) (eOp.functor.obj K))) ≫
              eOp.functor.map (eOp.unitIso.inv.app K)) := by
          dsimp only [uProd]
          rw [lift_snd, eOp.functor.map_comp]
      _ = (eOp.counitIso.inv.app _ ≫
            eOp.functor.map (eOp.inverse.map (snd (eOp.functor.obj Δ[1]) (eOp.functor.obj K)))) ≫
            eOp.functor.map (eOp.unitIso.inv.app K) := (Category.assoc _ _ _).symm
      _ = (snd (eOp.functor.obj Δ[1]) (eOp.functor.obj K) ≫
            eOp.counitIso.inv.app (eOp.functor.obj K)) ≫
            eOp.functor.map (eOp.unitIso.inv.app K) := by
          exact congrArg (· ≫ eOp.functor.map (eOp.unitIso.inv.app K))
            (eOp.counitIso.inv.naturality (snd (eOp.functor.obj Δ[1]) (eOp.functor.obj K))).symm
      _ = snd (eOp.functor.obj (Δ[1] : SSet.{u})) (eOp.functor.obj K) := by
          rw [Category.assoc, htri, Category.comp_id]
  let opProdIso : (Δ[1] : SSet.{u}).op ⊗ K.op ≅ ((Δ[1] : SSet.{u}) ⊗ K).op :=
    { hom := opProdHom
      inv := opProdInv
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, Category.id_comp]; exact hopProd_fst
        · rw [Category.assoc, lift_snd, Category.id_comp]; exact hopProd_snd
      inv_hom_id := by
        let f : eOp.functor.obj ((Δ[1] : SSet.{u}) ⊗ K) ⟶
            eOp.functor.obj ((Δ[1] : SSet.{u}) ⊗ K) := opProdInv ≫ opProdHom
        change f = 𝟙 _
        apply eOp.fullyFaithfulInverse.map_injective
        let uInv : eOp.inverse.obj (eOp.functor.obj ((Δ[1] : SSet.{u}) ⊗ K)) ⟶
            (Δ[1] : SSet.{u}) ⊗ K := eOp.unitIso.inv.app ((Δ[1] : SSet.{u}) ⊗ K)
        have : IsIso uInv := inferInstanceAs (IsIso (eOp.unitIso.inv.app _))
        apply (cancel_mono uInv).1
        rw [eOp.inverse.map_id, Category.id_comp]
        apply CartesianMonoidalCategory.hom_ext
        · have hf1 : f ≫ eOp.functor.map (fst (Δ[1] : SSet.{u}) K) =
              eOp.functor.map (fst (Δ[1] : SSet.{u}) K) := by
            change (opProdInv ≫ opProdHom) ≫ SSet.opFunctor.map (fst (Δ[1] : SSet.{u}) K) =
              SSet.opFunctor.map (fst (Δ[1] : SSet.{u}) K)
            rw [Category.assoc, hopProd_fst, lift_fst]
          calc (eOp.inverse.map f ≫ uInv) ≫ fst (Δ[1] : SSet.{u}) K
              = eOp.inverse.map f ≫
                  (eOp.inverse.map (eOp.functor.map (fst (Δ[1] : SSet.{u}) K)) ≫
                    eOp.unitIso.inv.app Δ[1]) := by
                rw [Category.assoc]
                exact congrArg (_ ≫ ·) (eOp.unitIso.inv.naturality (fst (Δ[1] : SSet.{u}) K)).symm
            _ = eOp.inverse.map (f ≫ eOp.functor.map (fst (Δ[1] : SSet.{u}) K)) ≫
                  eOp.unitIso.inv.app Δ[1] := by
                rw [← Category.assoc, ← eOp.inverse.map_comp]
            _ = eOp.inverse.map (eOp.functor.map (fst (Δ[1] : SSet.{u}) K)) ≫
                  eOp.unitIso.inv.app Δ[1] := by
                rw [hf1]
            _ = uInv ≫ fst (Δ[1] : SSet.{u}) K :=
                eOp.unitIso.inv.naturality (fst (Δ[1] : SSet.{u}) K)
        · have hf2 : f ≫ eOp.functor.map (snd (Δ[1] : SSet.{u}) K) =
              eOp.functor.map (snd (Δ[1] : SSet.{u}) K) := by
            change (opProdInv ≫ opProdHom) ≫ SSet.opFunctor.map (snd (Δ[1] : SSet.{u}) K) =
              SSet.opFunctor.map (snd (Δ[1] : SSet.{u}) K)
            rw [Category.assoc, hopProd_snd, lift_snd]
          calc (eOp.inverse.map f ≫ uInv) ≫ snd (Δ[1] : SSet.{u}) K
              = eOp.inverse.map f ≫
                  (eOp.inverse.map (eOp.functor.map (snd (Δ[1] : SSet.{u}) K)) ≫
                    eOp.unitIso.inv.app K) := by
                rw [Category.assoc]
                exact congrArg (_ ≫ ·) (eOp.unitIso.inv.naturality (snd (Δ[1] : SSet.{u}) K)).symm
            _ = eOp.inverse.map (f ≫ eOp.functor.map (snd (Δ[1] : SSet.{u}) K)) ≫
                  eOp.unitIso.inv.app K := by
                rw [← Category.assoc, ← eOp.inverse.map_comp]
            _ = eOp.inverse.map (eOp.functor.map (snd (Δ[1] : SSet.{u}) K)) ≫
                  eOp.unitIso.inv.app K := by
                rw [hf2]
            _ = uInv ≫ snd (Δ[1] : SSet.{u}) K :=
                eOp.unitIso.inv.naturality (snd (Δ[1] : SSet.{u}) K) }
  let eCodSSet : (Δ[1] : SSet.{u}) ⊗ K.op ≅ ((Δ[1] : SSet.{u}) ⊗ K).op :=
    whiskerRightIso (SSet.stdSimplex.opIso ⦋1⦌).symm K.op ≪≫ opProdIso
  have heCod_snd : eCodSSet.hom ≫ SSet.opFunctor.map (snd (Δ[1] : SSet.{u}) K) =
      snd (Δ[1] : SSet.{u}) K.op := by
    dsimp only [eCodSSet]
    rw [Iso.trans_hom, Category.assoc, hopProd_snd, whiskerRightIso_hom, whiskerRight_snd]
  have heCod_inv_snd : eCodSSet.inv ≫ snd (Δ[1] : SSet.{u}) K.op =
      SSet.opFunctor.map (snd (Δ[1] : SSet.{u}) K) := by
    rw [← heCod_snd, Iso.inv_hom_id_assoc]
  let eCod : codL ⊗ MarkedSSet.flat.obj K.op ≅
      (MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ⊗ MarkedSSet.flat.obj K).op :=
    { hom :=
        { hom := eCodSSet.hom
          map_mem := by
            intro e he
            let e' : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ K.op := e
            rcases he.2 with ⟨x, hx⟩
            have hx' : e' ≫ snd (Δ[1] : SSet.{u}) K.op = SSet.const x := hx.symm
            change MarkedSSet.unopEdge (e' ≫ eCodSSet.hom) ∈
              (MarkedSSet.sharp.obj Δ[1] ⊗ MarkedSSet.flat.obj K).marked
            refine ⟨trivial, ?_⟩
            change MarkedSSet.unopEdge (e' ≫ eCodSSet.hom) ≫ snd Δ[1] K ∈
              (MarkedSSet.flat.obj K).marked
            rw [← MarkedSSet.unopEdge_comp, Category.assoc, heCod_snd, hx', MarkedSSet.unopEdge_const]
            exact ⟨SSet.opObjEquiv x, rfl⟩ }
      inv :=
        { hom := eCodSSet.inv
          map_mem := by
            intro e he
            let e' : (Δ[1] : SSet.{u}) ⟶ ((Δ[1] : SSet.{u}) ⊗ K).op := e
            refine ⟨hmem_codL _, ?_⟩
            change (e' ≫ eCodSSet.inv) ≫ snd (Δ[1] : SSet.{u}) K.op ∈
              (MarkedSSet.flat.obj K.op).marked
            rw [Category.assoc, heCod_inv_snd]
            have h2 : MarkedSSet.unopEdge e' ≫ snd (Δ[1] : SSet.{u}) K ∈
                (MarkedSSet.flat.obj K).marked := he.2
            rcases h2 with ⟨x, hx⟩
            refine ⟨SSet.opObjEquiv.symm x, ?_⟩
            apply MarkedSSet.unopEdge_injective
            rw [MarkedSSet.unopEdge_comp, ← hx, MarkedSSet.unopEdge_const, Equiv.apply_symm_apply] }
      hom_inv_id := MarkedSSet.hom_ext eCodSSet.hom_inv_id
      inv_hom_id := MarkedSSet.hom_ext eCodSSet.inv_hom_id }
  have hsq : (MarkedSSet.lastHornInclusion.{u} 0 ▷ MarkedSSet.flat.obj K.op) ≫ eCod.hom =
      eDom.hom ≫ MarkedSSet.oppositeFunctor.map (markedIncl₀ K) := by
    apply MarkedSSet.hom_ext
    let inc : K ⟶ (Δ[1] : SSet.{u}) ⊗ K :=
      lift (stdSimplex.isTerminalObj₀.from K ≫ SSet.stdSimplex.δ (1 : Fin 2)) (𝟙 K)
    change (((horn 1 (Fin.last 1)).ι ▷ K.op) ≫
        (((SSet.stdSimplex.opIso ⦋1⦌).inv ▷ K.op) ≫ opProdIso.hom)) =
      snd (Λ[1, Fin.last 1] : SSet.{u}) K.op ≫ SSet.opFunctor.map inc
    apply (Iso.cancel_iso_inv_right _ _ opProdIso).1
    apply CartesianMonoidalCategory.hom_ext
    · apply (cancel_mono (SSet.stdSimplex.opIso ⦋1⦌).hom).1
      have hopProd_inv_fst : opProdIso.inv ≫ fst (Δ[1] : SSet.{u}).op K.op =
          SSet.opFunctor.map (fst (Δ[1] : SSet.{u}) K) := by
        rw [← hopProd_fst, Iso.inv_hom_id_assoc]
      calc ((((horn 1 (Fin.last 1)).ι ▷ K.op) ≫
              (((SSet.stdSimplex.opIso ⦋1⦌).inv ▷ K.op) ≫ opProdIso.hom)) ≫
            opProdIso.inv) ≫ fst (Δ[1] : SSet.{u}).op K.op ≫
            (SSet.stdSimplex.opIso ⦋1⦌).hom
          = ((horn 1 (Fin.last 1)).ι ▷ K.op) ≫
              ((SSet.stdSimplex.opIso ⦋1⦌).inv ▷ K.op) ≫
              fst (Δ[1] : SSet.{u}).op K.op ≫ (SSet.stdSimplex.opIso ⦋1⦌).hom := by
            simp only [Category.assoc, Iso.hom_inv_id_assoc]
        _ = fst (Λ[1, Fin.last 1] : SSet.{u}) K.op ≫ (horn 1 (Fin.last 1)).ι := by
            rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc, Iso.inv_hom_id, Category.comp_id]
        _ = snd (Λ[1, Fin.last 1] : SSet.{u}) K.op ≫
              stdSimplex.isTerminalObj₀.from K.op ≫ SSet.stdSimplex.δ (0 : Fin 2) := by
            rw [← lastHornOneIsoPoint_inv_ι]
            have hpt : fst (Λ[1, Fin.last 1] : SSet.{u}) K.op =
                (snd (Λ[1, Fin.last 1] : SSet.{u}) K.op ≫
                  stdSimplex.isTerminalObj₀.from K.op) ≫ lastHornOneIsoPoint.inv := by
              apply (cancel_mono lastHornOneIsoPoint.hom).1
              exact stdSimplex.isTerminalObj₀.hom_ext _ _
            rw [hpt, Category.assoc, Category.assoc]
        _ = snd (Λ[1, Fin.last 1] : SSet.{u}) K.op ≫
              (SSet.opFunctor.map (stdSimplex.isTerminalObj₀.from K) ≫
                (SSet.stdSimplex.opIso ⦋0⦌).hom) ≫ SSet.stdSimplex.δ (0 : Fin 2) :=
            congrArg (fun t ↦ snd (Λ[1, Fin.last 1] : SSet.{u}) K.op ≫ t ≫
              SSet.stdSimplex.δ (0 : Fin 2)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
        _ = snd (Λ[1, Fin.last 1] : SSet.{u}) K.op ≫
              SSet.opFunctor.map (stdSimplex.isTerminalObj₀.from K) ≫
              SSet.opFunctor.map (SSet.stdSimplex.δ (1 : Fin 2)) ≫
              (SSet.stdSimplex.opIso ⦋1⦌).hom := by
            rw [Category.assoc, opFunctor_map_stdSimplex_δ_one]
        _ = snd (Λ[1, Fin.last 1] : SSet.{u}) K.op ≫
              SSet.opFunctor.map (inc ≫ fst (Δ[1] : SSet.{u}) K) ≫
              (SSet.stdSimplex.opIso ⦋1⦌).hom := by
            dsimp only [inc]
            rw [lift_fst, SSet.opFunctor.map_comp, Category.assoc]
        _ = ((snd (Λ[1, Fin.last 1] : SSet.{u}) K.op ≫
              SSet.opFunctor.map inc) ≫ opProdIso.inv) ≫
              fst (Δ[1] : SSet.{u}).op K.op ≫ (SSet.stdSimplex.opIso ⦋1⦌).hom := by
            rw [Category.assoc, Category.assoc, ← Category.assoc opProdIso.inv, hopProd_inv_fst,
              ← Category.assoc (SSet.opFunctor.map inc), ← SSet.opFunctor.map_comp]
    · have hopProd_inv_snd : opProdIso.inv ≫ snd (Δ[1] : SSet.{u}).op K.op =
          SSet.opFunctor.map (snd (Δ[1] : SSet.{u}) K) := by
        rw [← hopProd_snd, Iso.inv_hom_id_assoc]
      calc ((((horn 1 (Fin.last 1)).ι ▷ K.op) ≫
              (((SSet.stdSimplex.opIso ⦋1⦌).inv ▷ K.op) ≫ opProdIso.hom)) ≫
            opProdIso.inv) ≫ snd (Δ[1] : SSet.{u}).op K.op
          = ((horn 1 (Fin.last 1)).ι ▷ K.op) ≫
              ((SSet.stdSimplex.opIso ⦋1⦌).inv ▷ K.op) ≫ snd (Δ[1] : SSet.{u}).op K.op := by
            simp only [Category.assoc, Iso.hom_inv_id_assoc]
        _ = snd (Λ[1, Fin.last 1] : SSet.{u}) K.op := by
            rw [whiskerRight_snd, whiskerRight_snd]
        _ = snd (Λ[1, Fin.last 1] : SSet.{u}) K.op ≫
              SSet.opFunctor.map (inc ≫ snd (Δ[1] : SSet.{u}) K) := by
            dsimp only [inc]
            rw [lift_snd, SSet.opFunctor.map_id, Category.comp_id]
        _ = ((snd (Λ[1, Fin.last 1] : SSet.{u}) K.op ≫
              SSet.opFunctor.map inc) ≫ opProdIso.inv) ≫
              snd (Δ[1] : SSet.{u}).op K.op := by
            simp only [Category.assoc, hopProd_inv_snd, ← SSet.opFunctor.map_comp]
  exact (MarkedSSet.markedAnodyne.arrow_mk_iso_iff (Arrow.isoMk eDom eCod hsq.symm)).1 hBase

private theorem isCocartesianEdge_const {X S : SSet.{u}} [S.Quasicategory] (p : X ⟶ S)
    [InnerFibration p] (x : X _⦋0⦌) :
    IsCocartesianEdge p (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) := by
  change IsCartesianEdge (SSet.opFunctor.map p)
    (LeanFormalizations.Quasicategories.opEdgeMap (SSet.const x))
  have hconst : LeanFormalizations.Quasicategories.opEdgeMap (SSet.const x :
      (Δ[1] : SSet.{u}) ⟶ X) = SSet.const (SSet.opObjEquiv.symm x) := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_opEdgeMap']
    rfl
  rw [hconst]
  have : S.op.Quasicategory := quasicategory_op
  have : InnerFibration (SSet.opFunctor.map p) :=
    (SSet.innerFibration_iff _).2
      ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations p).1
        ((SSet.innerFibration_iff p).1 inferInstance))
  exact isPCartesianEdge_const (SSet.opFunctor.map p) (SSet.opObjEquiv.symm x)

/-- For an inner fibration `p : X ⟶ S` of ∞-categories, a simplicial set `K`, and a map
`h : Δ[1] ⊗ K ⟶ X` sending `Δ[1] × {x}` to a `p`-coCartesian edge for every vertex `x` of `K`,
the relative undercategory comparison for `{0} × K ↪ Δ[1] × K` is a trivial Kan fibration. -/
theorem trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_isCocartesian_natTrans
    {K X S : SSet.{u}} [S.Quasicategory] (p : X ⟶ S) [InnerFibration p]
    (h : (Δ[1] : SSet.{u}) ⊗ K ⟶ X)
    (hcocart : ∀ x : K _⦋0⦌,
      IsCocartesianEdge p (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ h)) :
    trivialKanFibrations (simplicialUndercategoryRelativeComparison
      (lift (stdSimplex.isTerminalObj₀.from K ≫ SSet.stdSimplex.δ (1 : Fin 2)) (𝟙 K)) h p) := by
  refine trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_markedAnodyne_op
    (f := markedIncl₀ K) (markedAnodyne_op_markedIncl₀ K) p h ?_
  intro e he
  let e' : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ K := e
  rcases he.2 with ⟨x, hx⟩
  have hx' : e' ≫ snd (Δ[1] : SSet.{u}) K = SSet.const x := hx.symm
  let m : ⦋1⦌ ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (e' ≫ fst (Δ[1] : SSet.{u}) K))
  have hm_le : m.toOrderHom 0 ≤ m.toOrderHom 1 := m.toOrderHom.monotone (by decide)
  have h0_cases : m.toOrderHom 0 = 0 ∨ m.toOrderHom 0 = 1 :=
    match m.toOrderHom 0 with
    | ⟨0, _⟩ => Or.inl rfl
    | ⟨1, _⟩ => Or.inr rfl
  have h1_cases : m.toOrderHom 1 = 0 ∨ m.toOrderHom 1 = 1 :=
    match m.toOrderHom 1 with
    | ⟨0, _⟩ => Or.inl rfl
    | ⟨1, _⟩ => Or.inr rfl
  have hconst_case : ∀ c : Fin 2, m.toOrderHom 0 = c → m.toOrderHom 1 = c →
      IsCocartesianEdge p (e' ≫ h) := by
    intro c hc0 hc1
    let v : (Δ[1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm c
    have he_fst : e' ≫ fst (Δ[1] : SSet.{u}) K = SSet.const v := by
      apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.objEquiv.injective
      ext j
      fin_cases j
      · exact congrArg Fin.val hc0
      · exact congrArg Fin.val hc1
    have he_eq : e' = SSet.const (SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm v)
        (SSet.yonedaEquiv.symm x))) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [he_fst, SSet.const_comp, ← SSet.yonedaEquiv_comp, lift_fst, Equiv.apply_symm_apply]
      · rw [hx', SSet.const_comp, ← SSet.yonedaEquiv_comp, lift_snd, Equiv.apply_symm_apply]
    rw [he_eq, SSet.const_comp]
    exact isCocartesianEdge_const p _
  rcases h0_cases with h0 | h0 <;> rcases h1_cases with h1 | h1
  · exact hconst_case 0 h0 h1
  · have he_fst : e' ≫ fst (Δ[1] : SSet.{u}) K = 𝟙 Δ[1] := by
      apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.objEquiv.injective
      ext j
      fin_cases j
      · exact congrArg Fin.val h0
      · exact congrArg Fin.val h1
    have he_eq : e' = lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [he_fst, lift_fst]
      · rw [hx', lift_snd]
    change IsCocartesianEdge p (e' ≫ h)
    rw [he_eq]
    exact hcocart x
  · rw [h0, h1] at hm_le
    exact absurd hm_le (by decide)
  · exact hconst_case 1 h0 h1

/-- For an inner fibration `p : X ⟶ S` of ∞-categories and a `p`-coCartesian edge `f : Δ[1] ⟶ X`
whose image `f ≫ p` is degenerate in `S`, the undercategory restriction `X_{f/} ⟶ X_{x/}` along
`δ 1 : Δ[0] ⟶ Δ[1]` (the source vertex `x`) is a trivial Kan fibration. -/
theorem trivialKanFibrations_simplicialUndercategoryRestrict_of_isCocartesianEdge_degenerate
    {X S : SSet.{u}} [X.Quasicategory] [S.Quasicategory] (p : X ⟶ S) [InnerFibration p]
    (f : (Δ[1] : SSet.{u}) ⟶ X) (hf : IsCocartesianEdge p f)
    (hdeg : ∃ s : S _⦋0⦌, f ≫ p = SSet.const s) :
    trivialKanFibrations
      (simplicialUndercategoryChange (r := SSet.stdSimplex.δ (1 : Fin 2) ≫ f)
        f (SSet.stdSimplex.δ (1 : Fin 2)) (𝟙 X) (by simp)) := by
  let pX : X ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from X
  let pS : S ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from S
  have : InnerFibration pX :=
    (quasicategory_iff_of_isTerminal pX stdSimplex.isTerminalObj₀).1 inferInstance
  have : InnerFibration pS :=
    (quasicategory_iff_of_isTerminal pS stdSimplex.isTerminalObj₀).1 inferInstance
  have hf_pX : IsCocartesianEdge pX f := by
    obtain ⟨s, hs⟩ := hdeg
    change IsCartesianEdge (SSet.opFunctor.map pX)
      (LeanFormalizations.Quasicategories.opEdgeMap f)
    have hcomp_eq : SSet.opFunctor.map pX = SSet.opFunctor.map p ≫ SSet.opFunctor.map pS := by
      rw [← SSet.opFunctor.map_comp]
      exact congrArg SSet.opFunctor.map (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [hcomp_eq]
    have h1 : IsCartesianEdge (SSet.opFunctor.map p)
        (LeanFormalizations.Quasicategories.opEdgeMap f) := hf
    have h2 : IsCartesianEdge (SSet.opFunctor.map pS)
        (LeanFormalizations.Quasicategories.opEdgeMap f ≫ SSet.opFunctor.map p) := by
      rw [← LeanFormalizations.Quasicategories.opEdgeMap_comp, hs]
      have hconst : LeanFormalizations.Quasicategories.opEdgeMap (SSet.const s :
          (Δ[1] : SSet.{u}) ⟶ S) = SSet.const (SSet.opObjEquiv.symm s) := by
        apply SSet.yonedaEquiv.injective
        rw [yonedaEquiv_opEdgeMap']
        rfl
      rw [hconst]
      have : (Δ[0] : SSet.{u}).op.Quasicategory := quasicategory_op
      have : InnerFibration (SSet.opFunctor.map pS) :=
        (SSet.innerFibration_iff _).2
          ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations pS).1
            ((SSet.innerFibration_iff pS).1 inferInstance))
      exact isPCartesianEdge_const (SSet.opFunctor.map pS) (SSet.opObjEquiv.symm s)
    exact isCartesianEdge_comp (SSet.opFunctor.map p) (SSet.opFunctor.map pS) _ h1 h2
  let h : (Δ[1] : SSet.{u}) ⊗ Δ[0] ⟶ X := fst (Δ[1] : SSet.{u}) Δ[0] ≫ f
  have hRel : trivialKanFibrations (simplicialUndercategoryRelativeComparison
      (lift (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) ≫ SSet.stdSimplex.δ (1 : Fin 2))
        (𝟙 Δ[0])) h pX) := by
    refine trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_isCocartesian_natTrans
      pX h ?_
    intro x
    dsimp only [h]
    rw [← Category.assoc, lift_fst, Category.id_comp]
    exact hf_pX
  let i0 : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[0] :=
    lift (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) ≫ SSet.stdSimplex.δ (1 : Fin 2)) (𝟙 Δ[0])
  have hi0_fst : i0 ≫ fst (Δ[1] : SSet.{u}) Δ[0] = SSet.stdSimplex.δ (1 : Fin 2) := by
    dsimp only [i0]
    rw [lift_fst, stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from Δ[0]) (𝟙 _),
      Category.id_comp]
  have hi0_h : i0 ≫ h = SSet.stdSimplex.δ (1 : Fin 2) ≫ f := by
    dsimp only [h]
    rw [← Category.assoc, hi0_fst]
  let eProd : (Δ[1] : SSet.{u}) ⊗ Δ[0] ≅ Δ[1] :=
    { hom := fst (Δ[1] : SSet.{u}) Δ[0]
      inv := lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1])
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := lift_fst _ _ }
  let eTop : simplicialUndercategory h ≅ simplicialUndercategory f :=
    { hom := simplicialUndercategoryChange (r := f) h eProd.inv (𝟙 X) (by
        dsimp only [h, eProd]
        rw [Category.comp_id, ← Category.assoc, lift_fst, Category.id_comp])
      inv := simplicialUndercategoryChange (r := h) f eProd.hom (𝟙 X) (by
        dsimp only [h, eProd]; rw [Category.comp_id])
      hom_inv_id := by
        rw [undercategoryChange_comp']
        apply (simplicialUndercategoryHomEquiv h (simplicialUndercategory h)).injective
        apply Subtype.ext
        rw [undercategoryChange_id_hom, eProd.hom_inv_id, Category.comp_id, Category.comp_id,
          ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
      inv_hom_id := by
        rw [undercategoryChange_comp']
        apply (simplicialUndercategoryHomEquiv f (simplicialUndercategory f)).injective
        apply Subtype.ext
        rw [undercategoryChange_id_hom, eProd.inv_hom_id, Category.comp_id, Category.comp_id,
          ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] }
  have hTerm : ∀ {M : SSet.{u}} (r : M ⟶ (Δ[0] : SSet.{u})), IsTerminal (simplicialUndercategory r) := by
    intro M r
    refine IsTerminal.ofUniqueHom
      (fun Z ↦ (simplicialUndercategoryHomEquiv r Z).symm
        ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩) ?_
    intro Z m
    apply (simplicialUndercategoryHomEquiv r Z).injective
    apply Subtype.ext
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let fP := simplicialUndercategoryChange (r := i0 ≫ h ≫ pX) (i0 ≫ h) (𝟙 Δ[0]) pX (by simp)
  let gP := simplicialUndercategoryChange (r := i0 ≫ h ≫ pX) (h ≫ pX) i0 (𝟙 Δ[0]) (by simp)
  have : IsIso gP :=
    ⟨(hTerm (h ≫ pX)).from _, (hTerm (h ≫ pX)).hom_ext _ _, (hTerm (i0 ≫ h ≫ pX)).hom_ext _ _⟩
  have : IsIso (pullback.fst fP gP) := inferInstance
  let eBot : pullback fP gP ≅ simplicialUndercategory (SSet.stdSimplex.δ (1 : Fin 2) ≫ f) :=
    asIso (pullback.fst fP gP) ≪≫ eqToIso (congrArg simplicialUndercategory hi0_h)
  have hsq : simplicialUndercategoryRelativeComparison i0 h pX ≫ eBot.hom =
      eTop.hom ≫ simplicialUndercategoryChange (r := SSet.stdSimplex.δ (1 : Fin 2) ≫ f)
        f (SSet.stdSimplex.δ (1 : Fin 2)) (𝟙 X) (by simp) := by
    dsimp only [eBot, eTop, Iso.trans_hom, asIso_hom]
    rw [← Category.assoc, simplicialUndercategoryRelativeComparison_fst, undercategoryChange_comp']
    have hcast : ∀ {r' : (Δ[0] : SSet.{u}) ⟶ X} (hr : i0 ≫ h = r'),
        simplicialUndercategoryChange (r := i0 ≫ h) h i0 (𝟙 X) (by simp) ≫
          (eqToIso (congrArg simplicialUndercategory hr)).hom =
        simplicialUndercategoryChange (r := r') h i0 (𝟙 X) (by rw [Category.comp_id, hr]) := by
      rintro _ rfl; simp
    rw [hcast hi0_h]
    have hcomp : SSet.stdSimplex.δ (1 : Fin 2) ≫ eProd.inv = i0 := by
      dsimp only [eProd, i0]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.comp_id, lift_fst,
          stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from Δ[0]) (𝟙 _),
          Category.id_comp]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    apply (simplicialUndercategoryHomEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ f)
      (simplicialUndercategory h)).injective
    apply Subtype.ext
    rw [undercategoryChange_id_hom, undercategoryChange_id_hom, hcomp, Category.comp_id,
      Category.comp_id, Category.comp_id]
  exact trivialKanFibrations_of_arrow_iso (Arrow.isoMk eTop eBot hsq.symm) hRel

/-! ### Section 3: Right-anodyne products and HTT Proposition 4.3.1.9 -/

private theorem isRightAnodyne_delta0 :
    IsRightAnodyne (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  have hInr : IsRightAnodyne (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]) :=
    (isRightAnodyne_iff_rightAnodyneExtensions _).2
      (LeanFormalizations.Quasicategories.rightAnodyneExtensions_simplicialJoinInr_point Δ[0])
  have hEq : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      SSet.stdSimplex.δ (0 : Fin 2) := by
    rw [simplicialJoinStdIso_inr]
    change SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) =
      SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
    congr 1
    ext j
    fin_cases j
    rfl
  rw [← hEq]
  intro X Y r hr
  have : HasLiftingProperty (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]) r := hInr r hr
  infer_instance

private theorem isRightAnodyne_whiskerRight {A B : SSet.{u}} {i : A ⟶ B} (hi : IsRightAnodyne i)
    (K : SSet.{u}) : IsRightAnodyne (i ▷ K) := by
  rw [isRightAnodyne_iff_rightAnodyneExtensions] at hi ⊢
  let E : SSet.{u} := (⊥ : Subcomplex K)
  have hE : IsInitial E := Subcomplex.isInitialBot
  let j : E ⟶ K := (⊥ : Subcomplex K).ι
  have : Mono j := inferInstance
  let sq : (curriedTensor SSet.{u}).PushoutObjObj j i :=
    Functor.PushoutObjObj.ofIsInitialLeft (curriedTensor SSet.{u}) j i hE
  have hsq : LeanFormalizations.Quasicategories.rightAnodyneExtensions sq.ι :=
    LeanFormalizations.Quasicategories.rightAnodyneExtensions_cartesianPushoutProduct hi sq
  have hArrow : Arrow.mk sq.ι ≅ Arrow.mk (i ▷ K) :=
    Arrow.isoMk (β_ K A) (β_ K B) (BraidedCategory.braiding_naturality_right K i).symm
  intro X Y r hr
  exact (HasLiftingProperty.iff_of_arrow_iso_left hArrow r).1 (hsq r hr)

private theorem isRightAnodyne_whiskerLeft (K : SSet.{u}) {A B : SSet.{u}} {i : A ⟶ B}
    (hi : IsRightAnodyne i) : IsRightAnodyne (K ◁ i) := by
  have hR := isRightAnodyne_whiskerRight hi K
  have hArrow : Arrow.mk (i ▷ K) ≅ Arrow.mk (K ◁ i) :=
    Arrow.isoMk (β_ A K) (β_ B K) (BraidedCategory.braiding_naturality_left i K).symm
  intro X Y r hr
  exact (HasLiftingProperty.iff_of_arrow_iso_left hArrow r).1 (hR r hr)

private theorem isRightAnodyne_incl₁ (A : SSet.{u}) :
    IsRightAnodyne (lift (stdSimplex.isTerminalObj₀.from A ≫ SSet.stdSimplex.δ (0 : Fin 2)) (𝟙 A)) := by
  have hW : IsRightAnodyne (SSet.stdSimplex.δ (0 : Fin 2) ▷ A) :=
    isRightAnodyne_whiskerRight isRightAnodyne_delta0 A
  let e : (Δ[0] : SSet.{u}) ⊗ A ≅ A :=
    { hom := snd (Δ[0] : SSet.{u}) A
      inv := lift (stdSimplex.isTerminalObj₀.from A) (𝟙 A)
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp]
      inv_hom_id := lift_snd _ _ }
  have hsq : (SSet.stdSimplex.δ (0 : Fin 2) ▷ A) ≫ 𝟙 _ =
      e.hom ≫ lift (stdSimplex.isTerminalObj₀.from A ≫ SSet.stdSimplex.δ (0 : Fin 2)) (𝟙 A) := by
    rw [Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerRight_fst, Category.assoc, lift_fst, ← Category.assoc]
      exact congrArg (· ≫ SSet.stdSimplex.δ (0 : Fin 2)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id]
  intro X Y r hr
  exact (HasLiftingProperty.iff_of_arrow_iso_left (Arrow.isoMk e (Iso.refl _) hsq.symm) r).1
    (hW r hr)

private theorem isRightAnodyne_apexEdge (K : SSet.{u}) :
    IsRightAnodyne (lift (𝟙 (Δ[1] : SSet.{u}))
      (stdSimplex.isTerminalObj₀.from Δ[1] ≫ simplicialJoinInr K (Δ[0] : SSet.{u}))) := by
  have hInr : IsRightAnodyne (simplicialJoinInr K (Δ[0] : SSet.{u})) :=
    (isRightAnodyne_iff_rightAnodyneExtensions _).2
      (LeanFormalizations.Quasicategories.rightAnodyneExtensions_simplicialJoinInr_point K)
  have hW : IsRightAnodyne ((Δ[1] : SSet.{u}) ◁ simplicialJoinInr K (Δ[0] : SSet.{u})) :=
    isRightAnodyne_whiskerLeft Δ[1] hInr
  let e : (Δ[1] : SSet.{u}) ⊗ Δ[0] ≅ Δ[1] :=
    { hom := fst (Δ[1] : SSet.{u}) Δ[0]
      inv := lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1])
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := lift_fst _ _ }
  have hsq : ((Δ[1] : SSet.{u}) ◁ simplicialJoinInr K (Δ[0] : SSet.{u})) ≫ 𝟙 _ =
      e.hom ≫ lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ simplicialJoinInr K Δ[0]) := by
    rw [Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerLeft_fst, Category.assoc, lift_fst, Category.comp_id]
    · rw [whiskerLeft_snd, Category.assoc, lift_snd, ← Category.assoc]
      exact congrArg (· ≫ simplicialJoinInr K Δ[0]) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  intro X Y r hr
  exact (HasLiftingProperty.iff_of_arrow_iso_left (Arrow.isoMk e (Iso.refl _) hsq.symm) r).1
    (hW r hr)

private theorem categoricalEquivalences_undercategoryRestrict_of_isRightAnodyne
    {A B C : SSet.{u}} [C.Quasicategory] {j : A ⟶ B} (hj : IsRightAnodyne j) (q : B ⟶ C) :
    SSet.categoricalEquivalences
      (simplicialUndercategoryChange (r := j ≫ q) q j (𝟙 C) (by simp)) :=
  (isCofinal_of_isRightAnodyne hj).categoricalEquivalences_simplicialUndercategoryRestrict q

private theorem mono_whiskerLeft' (Z : SSet.{u}) {A B : SSet.{u}} (f : A ⟶ B) [Mono f] :
    Mono (Z ◁ f) := by
  constructor
  intro W g₁ g₂ h
  apply CartesianMonoidalCategory.hom_ext
  · have h1 := congrArg (· ≫ fst Z B) h
    simpa only [Category.assoc, whiskerLeft_fst] using h1
  · apply (cancel_mono f).1
    have h2 := congrArg (· ≫ snd Z B) h
    simpa only [Category.assoc, whiskerLeft_snd] using h2

/-- **HTT Proposition 4.3.1.9**. Let `p : X ⟶ S` be an inner fibration of ∞-categories, `K` a
simplicial set, and `h : Δ[1] ⊗ (K ⋆ Δ[0]) ⟶ X` a natural transformation from
`h₀ = h|_{\{0\} \times K^{\triangleright}}` to `h₁ = h|_{\{1\} \times K^{\triangleright}}`.
Suppose that:
1. For every vertex `x` of `K ⋆ Δ[0]`, the edge `h|_{\Delta^1 \times \{x\}}` is `p`-coCartesian.
2. The composite `Δ[1] × {∞} ↪ Δ[1] × (K ⋆ Δ[0]) --h--> X --p--> S` is a degenerate edge of `S`.

Then `h₀` is a `p`-colimit diagram if and only if `h₁` is a `p`-colimit diagram. -/
theorem trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCocartesian_homotopy
    {K X S : SSet.{u}} [X.Quasicategory] [S.Quasicategory]
    (p : X ⟶ S) [InnerFibration p]
    (h : (Δ[1] : SSet.{u}) ⊗ simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X)
    (hcocart : ∀ x : (simplicialJoin K (Δ[0] : SSet.{u})) _⦋0⦌,
      IsCocartesianEdge p (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ h))
    (hdeg : ∃ s : S _⦋0⦌,
      lift (𝟙 (Δ[1] : SSet.{u}))
        (stdSimplex.isTerminalObj₀.from Δ[1] ≫ simplicialJoinInr K (Δ[0] : SSet.{u})) ≫ h ≫ p =
        SSet.const s) :
    trivialKanFibrations (simplicialUndercategoryRelativeComparison
      (simplicialJoinInl K (Δ[0] : SSet.{u}))
      (lift (stdSimplex.isTerminalObj₀.from _ ≫ SSet.stdSimplex.δ (1 : Fin 2)) (𝟙 _) ≫ h) p) ↔
    trivialKanFibrations (simplicialUndercategoryRelativeComparison
      (simplicialJoinInl K (Δ[0] : SSet.{u}))
      (lift (stdSimplex.isTerminalObj₀.from _ ≫ SSet.stdSimplex.δ (0 : Fin 2)) (𝟙 _) ≫ h) p) := by
  let K' : SSet.{u} := simplicialJoin K (Δ[0] : SSet.{u})
  let inlK : K ⟶ K' := simplicialJoinInl K (Δ[0] : SSet.{u})
  let : Mono inlK := mono_simplicialJoinInl' K (Δ[0] : SSet.{u})
  let j : (Δ[1] : SSet.{u}) ⊗ K ⟶ (Δ[1] : SSet.{u}) ⊗ K' := (Δ[1] : SSet.{u}) ◁ inlK
  have : Mono j := mono_whiskerLeft' Δ[1] inlK
  let i₀K : K ⟶ (Δ[1] : SSet.{u}) ⊗ K :=
    lift (stdSimplex.isTerminalObj₀.from K ≫ SSet.stdSimplex.δ (1 : Fin 2)) (𝟙 K)
  let i₁K : K ⟶ (Δ[1] : SSet.{u}) ⊗ K :=
    lift (stdSimplex.isTerminalObj₀.from K ≫ SSet.stdSimplex.δ (0 : Fin 2)) (𝟙 K)
  let i₀K' : K' ⟶ (Δ[1] : SSet.{u}) ⊗ K' :=
    lift (stdSimplex.isTerminalObj₀.from K' ≫ SSet.stdSimplex.δ (1 : Fin 2)) (𝟙 K')
  let i₁K' : K' ⟶ (Δ[1] : SSet.{u}) ⊗ K' :=
    lift (stdSimplex.isTerminalObj₀.from K' ≫ SSet.stdSimplex.δ (0 : Fin 2)) (𝟙 K')
  have : Mono i₀K' := by
    have hfac : i₀K' ≫ snd (Δ[1] : SSet.{u}) K' = 𝟙 K' := lift_snd _ _
    exact mono_of_mono_fac hfac
  have hi₀_nat : inlK ≫ i₀K' = i₀K ≫ j := by
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [i₀K', i₀K, j]
      rw [Category.assoc, lift_fst, Category.assoc, whiskerLeft_fst, lift_fst, ← Category.assoc]
      exact congrArg (· ≫ SSet.stdSimplex.δ (1 : Fin 2)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · dsimp only [i₀K', i₀K, j]
      rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, whiskerLeft_snd,
        lift_snd_assoc, Category.id_comp]
  have hi₁_nat : inlK ≫ i₁K' = i₁K ≫ j := by
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [i₁K', i₁K, j]
      rw [Category.assoc, lift_fst, Category.assoc, whiskerLeft_fst, lift_fst, ← Category.assoc]
      exact congrArg (· ≫ SSet.stdSimplex.δ (0 : Fin 2)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · dsimp only [i₁K', i₁K, j]
      rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, whiskerLeft_snd,
        lift_snd_assoc, Category.id_comp]
  let hBar := h
  let h0Bar : K' ⟶ X := i₀K' ≫ hBar
  let h1Bar : K' ⟶ X := i₁K' ≫ hBar
  let hRest : (Δ[1] : SSet.{u}) ⊗ K ⟶ X := j ≫ hBar
  have h0_eq : inlK ≫ h0Bar = i₀K ≫ hRest := by
    dsimp only [h0Bar, hRest]; rw [← Category.assoc, hi₀_nat, Category.assoc]
  have hLF_mid : IsLeftFibration (simplicialUndercategoryRelativeComparison j hBar p) :=
    isLeftFibration_simplicialUndercategoryRelativeComparison j hBar p
  have hLF_0 : IsLeftFibration (simplicialUndercategoryRelativeComparison inlK h0Bar p) :=
    isLeftFibration_simplicialUndercategoryRelativeComparison inlK h0Bar p
  have hLF_1 : IsLeftFibration (simplicialUndercategoryRelativeComparison inlK h1Bar p) :=
    isLeftFibration_simplicialUndercategoryRelativeComparison inlK h1Bar p
  have : (simplicialUndercategory hBar).Quasicategory := quasicategory_simplicialUndercategory hBar
  have : (simplicialUndercategory h0Bar).Quasicategory := quasicategory_simplicialUndercategory h0Bar
  have : (simplicialUndercategory h1Bar).Quasicategory := quasicategory_simplicialUndercategory h1Bar
  have : (simplicialUndercategory hRest).Quasicategory := quasicategory_simplicialUndercategory hRest
  have : (simplicialUndercategory (inlK ≫ h0Bar)).Quasicategory :=
    quasicategory_simplicialUndercategory (inlK ≫ h0Bar)
  have : (simplicialUndercategory (inlK ≫ h1Bar)).Quasicategory :=
    quasicategory_simplicialUndercategory (inlK ≫ h1Bar)
  have : (simplicialUndercategory (hBar ≫ p)).Quasicategory :=
    quasicategory_simplicialUndercategory (hBar ≫ p)
  have : (simplicialUndercategory (h0Bar ≫ p)).Quasicategory :=
    quasicategory_simplicialUndercategory (h0Bar ≫ p)
  have : (simplicialUndercategory (h1Bar ≫ p)).Quasicategory :=
    quasicategory_simplicialUndercategory (h1Bar ≫ p)
  have : (simplicialUndercategory (j ≫ hBar ≫ p)).Quasicategory :=
    quasicategory_simplicialUndercategory (j ≫ hBar ≫ p)
  have : (simplicialUndercategory (inlK ≫ h0Bar ≫ p)).Quasicategory :=
    quasicategory_simplicialUndercategory (inlK ≫ h0Bar ≫ p)
  have : (simplicialUndercategory (inlK ≫ h1Bar ≫ p)).Quasicategory :=
    quasicategory_simplicialUndercategory (inlK ≫ h1Bar ≫ p)
  let Pmid := pullback
    (simplicialUndercategoryChange (r := j ≫ hBar ≫ p) (j ≫ hBar) (𝟙 _) p (by simp))
    (simplicialUndercategoryChange (r := j ≫ hBar ≫ p) (hBar ≫ p) j (𝟙 S) (by simp))
  let P0 := pullback
    (simplicialUndercategoryChange (r := inlK ≫ h0Bar ≫ p) (inlK ≫ h0Bar) (𝟙 K) p (by simp))
    (simplicialUndercategoryChange (r := inlK ≫ h0Bar ≫ p) (h0Bar ≫ p) inlK (𝟙 S) (by simp))
  let P1 := pullback
    (simplicialUndercategoryChange (r := inlK ≫ h1Bar ≫ p) (inlK ≫ h1Bar) (𝟙 K) p (by simp))
    (simplicialUndercategoryChange (r := inlK ≫ h1Bar ≫ p) (h1Bar ≫ p) inlK (𝟙 S) (by simp))
  have hLF_midR : IsLeftFibration
      (simplicialUndercategoryChange (r := j ≫ hBar ≫ p) (hBar ≫ p) j (𝟙 S) (by simp)) :=
    isLeftFibration_simplicialUndercategoryRestrict j (hBar ≫ p)
  have hLF_0R : IsLeftFibration
      (simplicialUndercategoryChange (r := inlK ≫ h0Bar ≫ p) (h0Bar ≫ p) inlK (𝟙 S) (by simp)) :=
    isLeftFibration_simplicialUndercategoryRestrict inlK (h0Bar ≫ p)
  have hLF_1R : IsLeftFibration
      (simplicialUndercategoryChange (r := inlK ≫ h1Bar ≫ p) (h1Bar ≫ p) inlK (𝟙 S) (by simp)) :=
    isLeftFibration_simplicialUndercategoryRestrict inlK (h1Bar ≫ p)
  have : InnerFibration (pullback.fst
      (simplicialUndercategoryChange (r := j ≫ hBar ≫ p) (j ≫ hBar) (𝟙 _) p (by simp))
      (simplicialUndercategoryChange (r := j ≫ hBar ≫ p) (hBar ≫ p) j (𝟙 S) (by simp))) :=
    innerFibration_of_isPullback' (IsPullback.of_hasPullback _ _).flip
      ((SSet.quasicategoryIsofibrations_iff _).1
        (quasicategoryIsofibrations_of_isLeftFibration' hLF_midR)).1
  have : InnerFibration (pullback.fst
      (simplicialUndercategoryChange (r := inlK ≫ h0Bar ≫ p) (inlK ≫ h0Bar) (𝟙 K) p (by simp))
      (simplicialUndercategoryChange (r := inlK ≫ h0Bar ≫ p) (h0Bar ≫ p) inlK (𝟙 S) (by simp))) :=
    innerFibration_of_isPullback' (IsPullback.of_hasPullback _ _).flip
      ((SSet.quasicategoryIsofibrations_iff _).1
        (quasicategoryIsofibrations_of_isLeftFibration' hLF_0R)).1
  have : InnerFibration (pullback.fst
      (simplicialUndercategoryChange (r := inlK ≫ h1Bar ≫ p) (inlK ≫ h1Bar) (𝟙 K) p (by simp))
      (simplicialUndercategoryChange (r := inlK ≫ h1Bar ≫ p) (h1Bar ≫ p) inlK (𝟙 S) (by simp))) :=
    innerFibration_of_isPullback' (IsPullback.of_hasPullback _ _).flip
      ((SSet.quasicategoryIsofibrations_iff _).1
        (quasicategoryIsofibrations_of_isLeftFibration' hLF_1R)).1
  have : Pmid.Quasicategory := SSet.quasicategory_of_innerFibration (pullback.fst _ _)
  have : P0.Quasicategory := SSet.quasicategory_of_innerFibration (pullback.fst _ _)
  have : P1.Quasicategory := SSet.quasicategory_of_innerFibration (pullback.fst _ _)
  -- Step 1: Right square (`mid ⟶ 1`) — both horizontal maps are categorical equivalences.
  let α : simplicialUndercategory hBar ⟶ simplicialUndercategory h1Bar :=
    simplicialUndercategoryChange (r := h1Bar) hBar i₁K' (𝟙 X) (by simp [h1Bar])
  let βL : simplicialUndercategory (j ≫ hBar) ⟶ simplicialUndercategory (inlK ≫ h1Bar) :=
    simplicialUndercategoryChange (r := inlK ≫ h1Bar) (j ≫ hBar) i₁K (𝟙 X) (by
      rw [Category.comp_id, ← Category.assoc, ← hi₁_nat, Category.assoc])
  let βR : simplicialUndercategory (hBar ≫ p) ⟶ simplicialUndercategory (h1Bar ≫ p) :=
    simplicialUndercategoryChange (r := h1Bar ≫ p) (hBar ≫ p) i₁K' (𝟙 S) (by simp [h1Bar])
  let βB : simplicialUndercategory (j ≫ hBar ≫ p) ⟶ simplicialUndercategory (inlK ≫ h1Bar ≫ p) :=
    simplicialUndercategoryChange (r := inlK ≫ h1Bar ≫ p) (j ≫ hBar ≫ p) i₁K (𝟙 S) (by
      rw [Category.comp_id, ← Category.assoc, ← hi₁_nat, Category.assoc, Category.assoc])
  have hβL_sq : simplicialUndercategoryChange (r := j ≫ hBar ≫ p) (j ≫ hBar) (𝟙 _) p (by simp) ≫
      βB = βL ≫
      simplicialUndercategoryChange (r := inlK ≫ h1Bar ≫ p) (inlK ≫ h1Bar) (𝟙 K) p (by simp) :=
    (undercategoryChange_comp' _ _ _ _ _ _ _).trans (by
      rw [undercategoryChange_comp']; simp only [Category.id_comp, Category.comp_id])
  have hβR_sq : simplicialUndercategoryChange (r := j ≫ hBar ≫ p) (hBar ≫ p) j (𝟙 S) (by simp) ≫
      βB = βR ≫
      simplicialUndercategoryChange (r := inlK ≫ h1Bar ≫ p) (h1Bar ≫ p) inlK (𝟙 S) (by simp) := by
    rw [undercategoryChange_comp', undercategoryChange_comp']
    have hcomp : i₁K ≫ j = inlK ≫ i₁K' := hi₁_nat.symm
    congr 1
  let β : Pmid ⟶ P1 :=
    pullback.lift (pullback.fst _ _ ≫ βL) (pullback.snd _ _ ≫ βR)
      (calc (pullback.fst _ _ ≫ βL) ≫
            simplicialUndercategoryChange (r := inlK ≫ h1Bar ≫ p) (inlK ≫ h1Bar) (𝟙 K) p (by simp)
          = pullback.fst _ _ ≫ (βL ≫
              simplicialUndercategoryChange (r := inlK ≫ h1Bar ≫ p) (inlK ≫ h1Bar) (𝟙 K) p
                (by simp)) := Category.assoc _ _ _
        _ = pullback.fst _ _ ≫
              (simplicialUndercategoryChange (r := j ≫ hBar ≫ p) (j ≫ hBar) (𝟙 _) p (by simp) ≫
                βB) := congrArg (_ ≫ ·) hβL_sq.symm
        _ = (pullback.fst _ _ ≫
              simplicialUndercategoryChange (r := j ≫ hBar ≫ p) (j ≫ hBar) (𝟙 _) p (by simp)) ≫
              βB := (Category.assoc _ _ _).symm
        _ = (pullback.snd _ _ ≫
              simplicialUndercategoryChange (r := j ≫ hBar ≫ p) (hBar ≫ p) j (𝟙 S) (by simp)) ≫
              βB := congrArg (· ≫ βB) pullback.condition
        _ = pullback.snd _ _ ≫
              (simplicialUndercategoryChange (r := j ≫ hBar ≫ p) (hBar ≫ p) j (𝟙 S) (by simp) ≫
                βB) := Category.assoc _ _ _
        _ = pullback.snd _ _ ≫ (βR ≫
              simplicialUndercategoryChange (r := inlK ≫ h1Bar ≫ p) (h1Bar ≫ p) inlK (𝟙 S)
                (by simp)) := congrArg (_ ≫ ·) hβR_sq
        _ = (pullback.snd _ _ ≫ βR) ≫
              simplicialUndercategoryChange (r := inlK ≫ h1Bar ≫ p) (h1Bar ≫ p) inlK (𝟙 S)
                (by simp) := (Category.assoc _ _ _).symm)
  have hsq_R : simplicialUndercategoryRelativeComparison j hBar p ≫ β =
      α ≫ simplicialUndercategoryRelativeComparison inlK h1Bar p := by
    apply pullback.hom_ext
    · calc (simplicialUndercategoryRelativeComparison j hBar p ≫ β) ≫ pullback.fst _ _
          = simplicialUndercategoryRelativeComparison j hBar p ≫ (β ≫ pullback.fst _ _) :=
            Category.assoc _ _ _
        _ = simplicialUndercategoryRelativeComparison j hBar p ≫ (pullback.fst _ _ ≫ βL) :=
            congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)
        _ = (simplicialUndercategoryRelativeComparison j hBar p ≫ pullback.fst _ _) ≫ βL :=
            (Category.assoc _ _ _).symm
        _ = simplicialUndercategoryChange (r := j ≫ hBar) hBar j (𝟙 X) (by simp) ≫ βL :=
            congrArg (· ≫ βL) (simplicialUndercategoryRelativeComparison_fst j hBar p)
        _ = α ≫ simplicialUndercategoryChange (r := inlK ≫ h1Bar) h1Bar inlK (𝟙 X) (by simp) := by
            rw [undercategoryChange_comp', undercategoryChange_comp']
            have hcomp : i₁K ≫ j = inlK ≫ i₁K' := hi₁_nat.symm
            congr 1
        _ = α ≫ (simplicialUndercategoryRelativeComparison inlK h1Bar p ≫ pullback.fst _ _) :=
            congrArg (α ≫ ·) (simplicialUndercategoryRelativeComparison_fst inlK h1Bar p).symm
        _ = (α ≫ simplicialUndercategoryRelativeComparison inlK h1Bar p) ≫ pullback.fst _ _ :=
            (Category.assoc _ _ _).symm
    · calc (simplicialUndercategoryRelativeComparison j hBar p ≫ β) ≫ pullback.snd _ _
          = simplicialUndercategoryRelativeComparison j hBar p ≫ (β ≫ pullback.snd _ _) :=
            Category.assoc _ _ _
        _ = simplicialUndercategoryRelativeComparison j hBar p ≫ (pullback.snd _ _ ≫ βR) :=
            congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)
        _ = (simplicialUndercategoryRelativeComparison j hBar p ≫ pullback.snd _ _) ≫ βR :=
            (Category.assoc _ _ _).symm
        _ = simplicialUndercategoryChange (r := hBar ≫ p) hBar (𝟙 _) p (by simp) ≫ βR :=
            congrArg (· ≫ βR) (simplicialUndercategoryRelativeComparison_snd j hBar p)
        _ = α ≫ simplicialUndercategoryChange (r := h1Bar ≫ p) h1Bar (𝟙 K') p (by simp) := by
            rw [undercategoryChange_comp', undercategoryChange_comp']
            simp only [Category.comp_id, Category.id_comp]
        _ = α ≫ (simplicialUndercategoryRelativeComparison inlK h1Bar p ≫ pullback.snd _ _) :=
            congrArg (α ≫ ·) (simplicialUndercategoryRelativeComparison_snd inlK h1Bar p).symm
        _ = (α ≫ simplicialUndercategoryRelativeComparison inlK h1Bar p) ≫ pullback.snd _ _ :=
            (Category.assoc _ _ _).symm
  have hα_eq : SSet.categoricalEquivalences α :=
    categoricalEquivalences_undercategoryRestrict_of_isRightAnodyne (isRightAnodyne_incl₁ K') hBar
  have hβL_eq : SSet.categoricalEquivalences βL := by
    have h1 := categoricalEquivalences_undercategoryRestrict_of_isRightAnodyne
      (isRightAnodyne_incl₁ K) (j ≫ hBar)
    have hEq : i₁K ≫ j ≫ hBar = inlK ≫ h1Bar := by
      rw [← Category.assoc, ← hi₁_nat, Category.assoc]
    have hIso : ∀ {r' : K ⟶ X} (hr : i₁K ≫ j ≫ hBar = r'),
        simplicialUndercategoryChange (r := i₁K ≫ j ≫ hBar) (j ≫ hBar) i₁K (𝟙 X) (by simp) ≫
          (eqToIso (congrArg simplicialUndercategory hr)).hom =
        simplicialUndercategoryChange (r := r') (j ≫ hBar) i₁K (𝟙 X) (by rw [Category.comp_id, hr]) := by
      rintro _ rfl; simp
    have hβL_eq' : βL =
        simplicialUndercategoryChange (r := i₁K ≫ j ≫ hBar) (j ≫ hBar) i₁K (𝟙 X) (by simp) ≫
          (eqToIso (congrArg simplicialUndercategory hEq)).hom := (hIso hEq).symm
    rw [hβL_eq']
    exact SSet.categoricalEquivalences.comp_mem _ _ h1 (MorphismProperty.of_isIso _ _)
  have hβR_eq : SSet.categoricalEquivalences βR :=
    categoricalEquivalences_undercategoryRestrict_of_isRightAnodyne
      (isRightAnodyne_incl₁ K') (hBar ≫ p)
  have hβB_eq : SSet.categoricalEquivalences βB := by
    have h1 := categoricalEquivalences_undercategoryRestrict_of_isRightAnodyne
      (isRightAnodyne_incl₁ K) (j ≫ hBar ≫ p)
    have hEq : i₁K ≫ j ≫ hBar ≫ p = inlK ≫ h1Bar ≫ p := by
      rw [← Category.assoc, ← hi₁_nat, Category.assoc, Category.assoc]
    have hIso : ∀ {r' : K ⟶ S} (hr : i₁K ≫ j ≫ hBar ≫ p = r'),
        simplicialUndercategoryChange (r := i₁K ≫ j ≫ hBar ≫ p) (j ≫ hBar ≫ p) i₁K (𝟙 S) (by simp) ≫
          (eqToIso (congrArg simplicialUndercategory hr)).hom =
        simplicialUndercategoryChange (r := r') (j ≫ hBar ≫ p) i₁K (𝟙 S)
          (by rw [Category.comp_id, hr]) := by
      rintro _ rfl; simp
    have hβB_eq' : βB =
        simplicialUndercategoryChange (r := i₁K ≫ j ≫ hBar ≫ p) (j ≫ hBar ≫ p) i₁K (𝟙 S) (by simp) ≫
          (eqToIso (congrArg simplicialUndercategory hEq)).hom := (hIso hEq).symm
    rw [hβB_eq']
    exact SSet.categoricalEquivalences.comp_mem _ _ h1 (MorphismProperty.of_isIso _ _)
  have hβ_eq : SSet.categoricalEquivalences β :=
    categoricalEquivalences_of_pullbackMap
      (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)
      (quasicategoryIsofibrations_of_isLeftFibration' hLF_midR)
      (quasicategoryIsofibrations_of_isLeftFibration' hLF_1R)
      hβL_sq hβR_sq hβL_eq hβB_eq hβR_eq
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hIff_R : trivialKanFibrations (simplicialUndercategoryRelativeComparison j hBar p) ↔
      trivialKanFibrations (simplicialUndercategoryRelativeComparison inlK h1Bar p) :=
    trivialKanFibrations_iff_of_square_categoricalEquivalences hsq_R hLF_mid hLF_1 hα_eq hβ_eq
  -- Step 2: Top-left arrow `φ : X_{hBar/} ⟶ X_{h0Bar/}` is a categorical equivalence.
  let φ : simplicialUndercategory hBar ⟶ simplicialUndercategory h0Bar :=
    simplicialUndercategoryChange (r := h0Bar) hBar i₀K' (𝟙 X) (by simp [h0Bar])
  let apexEdge : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ K' :=
    lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ simplicialJoinInr K (Δ[0] : SSet.{u}))
  let f : (Δ[1] : SSet.{u}) ⟶ X := apexEdge ≫ hBar
  have hapex_sq : SSet.stdSimplex.δ (1 : Fin 2) ≫ apexEdge =
      simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ i₀K' := by
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [apexEdge, i₀K']
      rw [Category.assoc, lift_fst, Category.comp_id, Category.assoc, lift_fst, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext
          (simplicialJoinInr K Δ[0] ≫ stdSimplex.isTerminalObj₀.from K') (𝟙 _), Category.id_comp]
    · dsimp only [apexEdge, i₀K']
      rw [Category.assoc, lift_snd, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext
          (SSet.stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 _),
        Category.id_comp, Category.assoc, lift_snd, Category.comp_id]
  have hf_cocart : IsCocartesianEdge p f := by
    have hEq : apexEdge = lift (𝟙 (Δ[1] : SSet.{u}))
        (SSet.const (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u})))) := by
      dsimp only [apexEdge]
      congr 1
      apply SSet.hom_ext
      rintro ⟨n⟩
      apply ConcreteCategory.hom_ext
      intro s
      have h1 : (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app (op n) s =
          (Δ[0] : SSet.{u}).map (SimplexCategory.const n ⦋0⦌ 0).op
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
        apply SSet.stdSimplex.objEquiv.injective; ext j; rfl
      change (simplicialJoinInr K (Δ[0] : SSet.{u})).app (op n)
          ((stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app (op n) s) = _
      rw [h1]
      exact congrArg (fun k ↦ k (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))
        ((simplicialJoinInr K (Δ[0] : SSet.{u})).naturality
          (SimplexCategory.const n ⦋0⦌ 0).op)
    dsimp only [f]
    rw [hEq]
    exact hcocart _
  have hf_deg : ∃ s : S _⦋0⦌, f ≫ p = SSet.const s := by
    obtain ⟨s, hs⟩ := hdeg
    exact ⟨s, by dsimp only [f]; rw [Category.assoc]; exact hs⟩
  have hφ_eq : SSet.categoricalEquivalences φ := by
    let vL : simplicialUndercategory hBar ⟶ simplicialUndercategory f :=
      simplicialUndercategoryChange (r := f) hBar apexEdge (𝟙 X) (by simp [f])
    let vR : simplicialUndercategory h0Bar ⟶ simplicialUndercategory (SSet.stdSimplex.δ (1 : Fin 2) ≫ f) :=
      simplicialUndercategoryChange (r := SSet.stdSimplex.δ (1 : Fin 2) ≫ f)
        h0Bar (simplicialJoinInr K (Δ[0] : SSet.{u})) (𝟙 X) (by
          dsimp only [h0Bar, f]; rw [Category.comp_id, ← Category.assoc, ← hapex_sq, Category.assoc])
    let bot : simplicialUndercategory f ⟶ simplicialUndercategory (SSet.stdSimplex.δ (1 : Fin 2) ≫ f) :=
      simplicialUndercategoryChange (r := SSet.stdSimplex.δ (1 : Fin 2) ≫ f)
        f (SSet.stdSimplex.δ (1 : Fin 2)) (𝟙 X) (by simp)
    have hvL_eq : SSet.categoricalEquivalences vL :=
      categoricalEquivalences_undercategoryRestrict_of_isRightAnodyne (isRightAnodyne_apexEdge K) hBar
    have hvR_eq : SSet.categoricalEquivalences vR := by
      have hInr : IsRightAnodyne (simplicialJoinInr K (Δ[0] : SSet.{u})) :=
        (isRightAnodyne_iff_rightAnodyneExtensions _).2
          (LeanFormalizations.Quasicategories.rightAnodyneExtensions_simplicialJoinInr_point K)
      have h1 := categoricalEquivalences_undercategoryRestrict_of_isRightAnodyne hInr h0Bar
      have hEq : simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ h0Bar =
          SSet.stdSimplex.δ (1 : Fin 2) ≫ f := by
        dsimp only [h0Bar, f]; rw [← Category.assoc, ← hapex_sq, Category.assoc]
      have hIso : ∀ {r' : (Δ[0] : SSet.{u}) ⟶ X}
          (hr : simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ h0Bar = r'),
          simplicialUndercategoryChange (r := simplicialJoinInr K Δ[0] ≫ h0Bar) h0Bar
            (simplicialJoinInr K Δ[0]) (𝟙 X) (by simp) ≫
            (eqToIso (congrArg simplicialUndercategory hr)).hom =
          simplicialUndercategoryChange (r := r') h0Bar (simplicialJoinInr K Δ[0]) (𝟙 X)
            (by rw [Category.comp_id, hr]) := by
        rintro _ rfl; simp
      have hvR_eq' : vR = simplicialUndercategoryChange (r := simplicialJoinInr K Δ[0] ≫ h0Bar)
          h0Bar (simplicialJoinInr K Δ[0]) (𝟙 X) (by simp) ≫
          (eqToIso (congrArg simplicialUndercategory hEq)).hom := (hIso hEq).symm
      rw [hvR_eq']
      exact SSet.categoricalEquivalences.comp_mem _ _ h1 (MorphismProperty.of_isIso _ _)
    have hbot_eq : SSet.categoricalEquivalences bot :=
      categoricalEquivalences_of_trivialKanFibrations
        (trivialKanFibrations_simplicialUndercategoryRestrict_of_isCocartesianEdge_degenerate
          p f hf_cocart hf_deg)
    have hsq_φ : φ ≫ vR = vL ≫ bot := by
      rw [undercategoryChange_comp', undercategoryChange_comp']
      congr 1; simp [hapex_sq]
    have hcomp : SSet.categoricalEquivalences (vL ≫ bot) :=
      SSet.categoricalEquivalences.comp_mem _ _ hvL_eq hbot_eq
    rw [← hsq_φ] at hcomp
    exact SSet.categoricalEquivalences.of_postcomp φ vR hvR_eq hcomp
  -- Step 3: Bottom-left arrow `ψ : Pmid ⟶ P0` is a trivial Kan fibration (hence categorical equivalence).
  let ψL : simplicialUndercategory (j ≫ hBar) ⟶ simplicialUndercategory (inlK ≫ h0Bar) :=
    simplicialUndercategoryChange (r := inlK ≫ h0Bar) (j ≫ hBar) i₀K (𝟙 X) (by
      rw [Category.comp_id, ← Category.assoc, ← hi₀_nat, Category.assoc])
  let ψR : simplicialUndercategory (hBar ≫ p) ⟶ simplicialUndercategory (h0Bar ≫ p) :=
    simplicialUndercategoryChange (r := h0Bar ≫ p) (hBar ≫ p) i₀K' (𝟙 S) (by simp [h0Bar])
  let ψB : simplicialUndercategory (j ≫ hBar ≫ p) ⟶ simplicialUndercategory (inlK ≫ h0Bar ≫ p) :=
    simplicialUndercategoryChange (r := inlK ≫ h0Bar ≫ p) (j ≫ hBar ≫ p) i₀K (𝟙 S) (by
      rw [Category.comp_id, ← Category.assoc, ← hi₀_nat, Category.assoc, Category.assoc])
  have hψL_sq : simplicialUndercategoryChange (r := j ≫ hBar ≫ p) (j ≫ hBar) (𝟙 _) p (by simp) ≫
      ψB = ψL ≫
      simplicialUndercategoryChange (r := inlK ≫ h0Bar ≫ p) (inlK ≫ h0Bar) (𝟙 K) p (by simp) :=
    (undercategoryChange_comp' _ _ _ _ _ _ _).trans (by
      rw [undercategoryChange_comp']; simp only [Category.id_comp, Category.comp_id])
  have hψR_sq : simplicialUndercategoryChange (r := j ≫ hBar ≫ p) (hBar ≫ p) j (𝟙 S) (by simp) ≫
      ψB = ψR ≫
      simplicialUndercategoryChange (r := inlK ≫ h0Bar ≫ p) (h0Bar ≫ p) inlK (𝟙 S) (by simp) := by
    rw [undercategoryChange_comp', undercategoryChange_comp']
    have hcomp : i₀K ≫ j = inlK ≫ i₀K' := hi₀_nat.symm
    congr 1
  let ψ : Pmid ⟶ P0 :=
    pullback.lift (pullback.fst _ _ ≫ ψL) (pullback.snd _ _ ≫ ψR)
      (calc (pullback.fst _ _ ≫ ψL) ≫
            simplicialUndercategoryChange (r := inlK ≫ h0Bar ≫ p) (inlK ≫ h0Bar) (𝟙 K) p (by simp)
          = pullback.fst _ _ ≫ (ψL ≫
              simplicialUndercategoryChange (r := inlK ≫ h0Bar ≫ p) (inlK ≫ h0Bar) (𝟙 K) p
                (by simp)) := Category.assoc _ _ _
        _ = pullback.fst _ _ ≫
              (simplicialUndercategoryChange (r := j ≫ hBar ≫ p) (j ≫ hBar) (𝟙 _) p (by simp) ≫
                ψB) := congrArg (_ ≫ ·) hψL_sq.symm
        _ = (pullback.fst _ _ ≫
              simplicialUndercategoryChange (r := j ≫ hBar ≫ p) (j ≫ hBar) (𝟙 _) p (by simp)) ≫
              ψB := (Category.assoc _ _ _).symm
        _ = (pullback.snd _ _ ≫
              simplicialUndercategoryChange (r := j ≫ hBar ≫ p) (hBar ≫ p) j (𝟙 S) (by simp)) ≫
              ψB := congrArg (· ≫ ψB) pullback.condition
        _ = pullback.snd _ _ ≫
              (simplicialUndercategoryChange (r := j ≫ hBar ≫ p) (hBar ≫ p) j (𝟙 S) (by simp) ≫
                ψB) := Category.assoc _ _ _
        _ = pullback.snd _ _ ≫ (ψR ≫
              simplicialUndercategoryChange (r := inlK ≫ h0Bar ≫ p) (h0Bar ≫ p) inlK (𝟙 S)
                (by simp)) := congrArg (_ ≫ ·) hψR_sq
        _ = (pullback.snd _ _ ≫ ψR) ≫
              simplicialUndercategoryChange (r := inlK ≫ h0Bar ≫ p) (h0Bar ≫ p) inlK (𝟙 S)
                (by simp) := (Category.assoc _ _ _).symm)
  have hsq_L : simplicialUndercategoryRelativeComparison j hBar p ≫ ψ =
      φ ≫ simplicialUndercategoryRelativeComparison inlK h0Bar p := by
    apply pullback.hom_ext
    · calc (simplicialUndercategoryRelativeComparison j hBar p ≫ ψ) ≫ pullback.fst _ _
          = simplicialUndercategoryRelativeComparison j hBar p ≫ (ψ ≫ pullback.fst _ _) :=
            Category.assoc _ _ _
        _ = simplicialUndercategoryRelativeComparison j hBar p ≫ (pullback.fst _ _ ≫ ψL) :=
            congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)
        _ = (simplicialUndercategoryRelativeComparison j hBar p ≫ pullback.fst _ _) ≫ ψL :=
            (Category.assoc _ _ _).symm
        _ = simplicialUndercategoryChange (r := j ≫ hBar) hBar j (𝟙 X) (by simp) ≫ ψL :=
            congrArg (· ≫ ψL) (simplicialUndercategoryRelativeComparison_fst j hBar p)
        _ = φ ≫ simplicialUndercategoryChange (r := inlK ≫ h0Bar) h0Bar inlK (𝟙 X) (by simp) := by
            rw [undercategoryChange_comp', undercategoryChange_comp']
            have hcomp : i₀K ≫ j = inlK ≫ i₀K' := hi₀_nat.symm
            congr 1
        _ = φ ≫ (simplicialUndercategoryRelativeComparison inlK h0Bar p ≫ pullback.fst _ _) :=
            congrArg (φ ≫ ·) (simplicialUndercategoryRelativeComparison_fst inlK h0Bar p).symm
        _ = (φ ≫ simplicialUndercategoryRelativeComparison inlK h0Bar p) ≫ pullback.fst _ _ :=
            (Category.assoc _ _ _).symm
    · calc (simplicialUndercategoryRelativeComparison j hBar p ≫ ψ) ≫ pullback.snd _ _
          = simplicialUndercategoryRelativeComparison j hBar p ≫ (ψ ≫ pullback.snd _ _) :=
            Category.assoc _ _ _
        _ = simplicialUndercategoryRelativeComparison j hBar p ≫ (pullback.snd _ _ ≫ ψR) :=
            congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)
        _ = (simplicialUndercategoryRelativeComparison j hBar p ≫ pullback.snd _ _) ≫ ψR :=
            (Category.assoc _ _ _).symm
        _ = simplicialUndercategoryChange (r := hBar ≫ p) hBar (𝟙 _) p (by simp) ≫ ψR :=
            congrArg (· ≫ ψR) (simplicialUndercategoryRelativeComparison_snd j hBar p)
        _ = φ ≫ simplicialUndercategoryChange (r := h0Bar ≫ p) h0Bar (𝟙 K') p (by simp) := by
            rw [undercategoryChange_comp', undercategoryChange_comp']
            simp only [Category.comp_id, Category.id_comp]
        _ = φ ≫ (simplicialUndercategoryRelativeComparison inlK h0Bar p ≫ pullback.snd _ _) :=
            congrArg (φ ≫ ·) (simplicialUndercategoryRelativeComparison_snd inlK h0Bar p).symm
        _ = (φ ≫ simplicialUndercategoryRelativeComparison inlK h0Bar p) ≫ pullback.snd _ _ :=
            (Category.assoc _ _ _).symm
  have hθ_triv : trivialKanFibrations
      (pullback.lift ψL
        (simplicialUndercategoryChange (r := j ≫ hBar ≫ p) (j ≫ hBar) (𝟙 _) p (by simp))
        hψL_sq.symm : simplicialUndercategory (j ≫ hBar) ⟶
          pullback (simplicialUndercategoryChange (r := inlK ≫ h0Bar ≫ p) (inlK ≫ h0Bar) (𝟙 K) p
            (by simp)) ψB) := by
    have hNatTriv : trivialKanFibrations
        (simplicialUndercategoryRelativeComparison i₀K hRest p) := by
      refine trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_isCocartesian_natTrans
        p hRest ?_
      intro x
      dsimp only [hRest, j]
      have hEq : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ ((Δ[1] : SSet.{u}) ◁ inlK) =
          lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (inlK.app (op ⦋0⦌) x)) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, whiskerLeft_fst, lift_fst, lift_fst]
        · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd, SSet.const_comp]
      rw [← Category.assoc, hEq]
      exact hcocart (inlK.app (op ⦋0⦌) x)
    let eD : simplicialUndercategory (i₀K ≫ hRest) ≅ simplicialUndercategory (inlK ≫ h0Bar) :=
      eqToIso (congrArg simplicialUndercategory h0_eq.symm)
    have h0p_eq : i₀K ≫ hRest ≫ p = inlK ≫ h0Bar ≫ p := by
      rw [← Category.assoc, ← h0_eq, Category.assoc]
    let eB : simplicialUndercategory (i₀K ≫ hRest ≫ p) ≅
        simplicialUndercategory (inlK ≫ h0Bar ≫ p) :=
      eqToIso (congrArg simplicialUndercategory h0p_eq)
    let eP : simplicialUndercategory (hRest ≫ p) ≅ simplicialUndercategory (j ≫ hBar ≫ p) :=
      eqToIso (congrArg simplicialUndercategory (Category.assoc j hBar p))
    have hCast1 : ∀ {g : K ⟶ X} (hg : i₀K ≫ hRest = g),
        simplicialUndercategoryChange (r := i₀K ≫ hRest) hRest i₀K (𝟙 X) (by simp) ≫
          (eqToIso (congrArg simplicialUndercategory hg)).hom =
        simplicialUndercategoryChange (r := g) hRest i₀K (𝟙 X) (by rw [Category.comp_id, hg]) := by
      rintro _ rfl; simp
    have hCast2 : ∀ {g : (Δ[1] : SSet.{u}) ⊗ K ⟶ S} (hg : hRest ≫ p = g),
        simplicialUndercategoryChange (r := hRest ≫ p) hRest (𝟙 _) p (by simp) ≫
          (eqToIso (congrArg simplicialUndercategory hg)).hom =
        simplicialUndercategoryChange (r := g) hRest (𝟙 _) p (by rw [Category.id_comp, hg]) := by
      rintro _ rfl; simp
    have hCast3 : ∀ {g₁ : K ⟶ X} {g₂ : K ⟶ S} (h1 : i₀K ≫ hRest = g₁) (h2 : i₀K ≫ hRest ≫ p = g₂),
        (eqToIso (congrArg simplicialUndercategory h1)).hom ≫
          simplicialUndercategoryChange (r := g₂) g₁ (𝟙 K) p (by
            rw [Category.id_comp, ← h1, ← h2, Category.assoc]) =
        simplicialUndercategoryChange (r := i₀K ≫ hRest ≫ p) (i₀K ≫ hRest) (𝟙 K) p (by simp) ≫
          (eqToIso (congrArg simplicialUndercategory h2)).hom := by
      rintro _ _ rfl rfl; simp
    have hCast4 : ∀ {g₁ : (Δ[1] : SSet.{u}) ⊗ K ⟶ S} {g₂ : K ⟶ S}
        (h1 : hRest ≫ p = g₁) (h2 : i₀K ≫ hRest ≫ p = g₂),
        (eqToIso (congrArg simplicialUndercategory h1)).hom ≫
          simplicialUndercategoryChange (r := g₂) g₁ i₀K (𝟙 S) (by
            rw [Category.comp_id, ← h1, ← h2]) =
        simplicialUndercategoryChange (r := i₀K ≫ hRest ≫ p) (hRest ≫ p) i₀K (𝟙 S) (by simp) ≫
          (eqToIso (congrArg simplicialUndercategory h2)).hom := by
      rintro _ _ rfl rfl; simp
    let eCod : pullback
        (simplicialUndercategoryChange (r := i₀K ≫ hRest ≫ p) (i₀K ≫ hRest) (𝟙 K) p (by simp))
        (simplicialUndercategoryChange (r := i₀K ≫ hRest ≫ p) (hRest ≫ p) i₀K (𝟙 S) (by simp)) ≅
        pullback (simplicialUndercategoryChange (r := inlK ≫ h0Bar ≫ p) (inlK ≫ h0Bar) (𝟙 K) p
          (by simp)) ψB :=
      pullbackMapIso eD eP eB (hCast3 h0_eq.symm h0p_eq).symm
        (hCast4 (Category.assoc j hBar p) h0p_eq).symm
    have hsq_θ : simplicialUndercategoryRelativeComparison i₀K hRest p ≫ eCod.hom =
        𝟙 (simplicialUndercategory (j ≫ hBar)) ≫ pullback.lift ψL
          (simplicialUndercategoryChange (r := j ≫ hBar ≫ p) (j ≫ hBar) (𝟙 _) p (by simp))
          hψL_sq.symm := by
      apply pullback.hom_ext
      · calc (simplicialUndercategoryRelativeComparison i₀K hRest p ≫ eCod.hom) ≫ pullback.fst _ _
            = simplicialUndercategoryRelativeComparison i₀K hRest p ≫ (eCod.hom ≫ pullback.fst _ _) :=
              Category.assoc _ _ _
          _ = simplicialUndercategoryRelativeComparison i₀K hRest p ≫ (pullback.fst _ _ ≫ eD.hom) :=
              congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)
          _ = (simplicialUndercategoryRelativeComparison i₀K hRest p ≫ pullback.fst _ _) ≫ eD.hom :=
              (Category.assoc _ _ _).symm
          _ = simplicialUndercategoryChange (r := i₀K ≫ hRest) hRest i₀K (𝟙 X) (by simp) ≫ eD.hom :=
              congrArg (· ≫ eD.hom) (simplicialUndercategoryRelativeComparison_fst i₀K hRest p)
          _ = ψL := hCast1 h0_eq.symm
          _ = (𝟙 _ ≫ pullback.lift ψL _ hψL_sq.symm) ≫ pullback.fst _ _ :=
              ((congrArg (· ≫ pullback.fst _ _) (Category.id_comp _)).trans
                (pullback.lift_fst _ _ _)).symm
      · calc (simplicialUndercategoryRelativeComparison i₀K hRest p ≫ eCod.hom) ≫ pullback.snd _ _
            = simplicialUndercategoryRelativeComparison i₀K hRest p ≫ (eCod.hom ≫ pullback.snd _ _) :=
              Category.assoc _ _ _
          _ = simplicialUndercategoryRelativeComparison i₀K hRest p ≫ (pullback.snd _ _ ≫ eP.hom) :=
              congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)
          _ = (simplicialUndercategoryRelativeComparison i₀K hRest p ≫ pullback.snd _ _) ≫ eP.hom :=
              (Category.assoc _ _ _).symm
          _ = simplicialUndercategoryChange (r := hRest ≫ p) hRest (𝟙 _) p (by simp) ≫ eP.hom :=
              congrArg (· ≫ eP.hom) (simplicialUndercategoryRelativeComparison_snd i₀K hRest p)
          _ = simplicialUndercategoryChange (r := j ≫ hBar ≫ p) (j ≫ hBar) (𝟙 _) p (by simp) :=
              hCast2 (Category.assoc j hBar p)
          _ = (𝟙 _ ≫ pullback.lift ψL _ hψL_sq.symm) ≫ pullback.snd _ _ :=
              ((congrArg (· ≫ pullback.snd _ _) (Category.id_comp _)).trans
                (pullback.lift_snd _ _ _)).symm
    exact trivialKanFibrations_of_arrow_iso
      (Arrow.isoMk (Iso.refl (simplicialUndercategory (j ≫ hBar))) eCod hsq_θ.symm) hNatTriv
  have hψR_triv : trivialKanFibrations ψR := by
    have hLF_ψR : IsLeftFibration ψR :=
      isLeftFibration_simplicialUndercategoryRestrict i₀K' (hBar ≫ p)
    rw [trivialKanFibrations_iff_categoricalEquivalences_of_isLeftFibration hLF_ψR]
    let vL : simplicialUndercategory (hBar ≫ p) ⟶ simplicialUndercategory (f ≫ p) :=
      simplicialUndercategoryChange (r := f ≫ p) (hBar ≫ p) apexEdge (𝟙 S) (by
        dsimp only [f]; rw [Category.comp_id, Category.assoc])
    let vR : simplicialUndercategory (h0Bar ≫ p) ⟶
        simplicialUndercategory (SSet.stdSimplex.δ (1 : Fin 2) ≫ f ≫ p) :=
      simplicialUndercategoryChange (r := SSet.stdSimplex.δ (1 : Fin 2) ≫ f ≫ p)
        (h0Bar ≫ p) (simplicialJoinInr K (Δ[0] : SSet.{u})) (𝟙 S) (by
          dsimp only [h0Bar, f]
          rw [Category.comp_id, ← Category.assoc, ← Category.assoc, ← hapex_sq, Category.assoc,
            Category.assoc, Category.assoc])
    let bot : simplicialUndercategory (f ≫ p) ⟶
        simplicialUndercategory (SSet.stdSimplex.δ (1 : Fin 2) ≫ f ≫ p) :=
      simplicialUndercategoryChange (r := SSet.stdSimplex.δ (1 : Fin 2) ≫ f ≫ p)
        (f ≫ p) (SSet.stdSimplex.δ (1 : Fin 2)) (𝟙 S) (by simp)
    have hvL_eq : SSet.categoricalEquivalences vL := by
      have h1 := categoricalEquivalences_undercategoryRestrict_of_isRightAnodyne
        (isRightAnodyne_apexEdge K) (hBar ≫ p)
      have hEq : apexEdge ≫ hBar ≫ p = f ≫ p := (Category.assoc _ _ _).symm
      have hIso : ∀ {r' : (Δ[1] : SSet.{u}) ⟶ S} (hr : apexEdge ≫ hBar ≫ p = r'),
          simplicialUndercategoryChange (r := apexEdge ≫ hBar ≫ p) (hBar ≫ p) apexEdge (𝟙 S)
            (by simp) ≫ (eqToIso (congrArg simplicialUndercategory hr)).hom =
          simplicialUndercategoryChange (r := r') (hBar ≫ p) apexEdge (𝟙 S)
            (by rw [Category.comp_id, hr]) := by
        rintro _ rfl; simp
      have hvL_eq' : vL = simplicialUndercategoryChange (r := apexEdge ≫ hBar ≫ p) (hBar ≫ p)
          apexEdge (𝟙 S) (by simp) ≫ (eqToIso (congrArg simplicialUndercategory hEq)).hom :=
        (hIso hEq).symm
      rw [hvL_eq']
      exact SSet.categoricalEquivalences.comp_mem _ _ h1 (MorphismProperty.of_isIso _ _)
    have hvR_eq : SSet.categoricalEquivalences vR := by
      have hInr : IsRightAnodyne (simplicialJoinInr K (Δ[0] : SSet.{u})) :=
        (isRightAnodyne_iff_rightAnodyneExtensions _).2
          (LeanFormalizations.Quasicategories.rightAnodyneExtensions_simplicialJoinInr_point K)
      have h1 := categoricalEquivalences_undercategoryRestrict_of_isRightAnodyne hInr (h0Bar ≫ p)
      have hEq : simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ h0Bar ≫ p =
          SSet.stdSimplex.δ (1 : Fin 2) ≫ f ≫ p := by
        dsimp only [h0Bar, f]
        rw [← Category.assoc, ← Category.assoc, ← hapex_sq, Category.assoc, Category.assoc,
          Category.assoc]
      have hIso : ∀ {r' : (Δ[0] : SSet.{u}) ⟶ S}
          (hr : simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ h0Bar ≫ p = r'),
          simplicialUndercategoryChange (r := simplicialJoinInr K Δ[0] ≫ h0Bar ≫ p) (h0Bar ≫ p)
            (simplicialJoinInr K Δ[0]) (𝟙 S) (by simp) ≫
            (eqToIso (congrArg simplicialUndercategory hr)).hom =
          simplicialUndercategoryChange (r := r') (h0Bar ≫ p) (simplicialJoinInr K Δ[0]) (𝟙 S)
            (by rw [Category.comp_id, hr]) := by
        rintro _ rfl; simp
      have hvR_eq' : vR =
          simplicialUndercategoryChange (r := simplicialJoinInr K Δ[0] ≫ h0Bar ≫ p) (h0Bar ≫ p)
            (simplicialJoinInr K Δ[0]) (𝟙 S) (by simp) ≫
            (eqToIso (congrArg simplicialUndercategory hEq)).hom := (hIso hEq).symm
      rw [hvR_eq']
      exact SSet.categoricalEquivalences.comp_mem _ _ h1 (MorphismProperty.of_isIso _ _)
    have hbot_eq : SSet.categoricalEquivalences bot := by
      obtain ⟨s, hs⟩ := hf_deg
      have : InnerFibration (𝟙 S) := (SSet.innerFibration_iff (𝟙 S)).2 (MorphismProperty.of_isIso _ _)
      have hcocart_id : IsCocartesianEdge (𝟙 S) (f ≫ p) := by
        rw [hs]
        exact isCocartesianEdge_const (𝟙 S) s
      exact categoricalEquivalences_of_trivialKanFibrations
        (trivialKanFibrations_simplicialUndercategoryRestrict_of_isCocartesianEdge_degenerate
          (𝟙 S) (f ≫ p) hcocart_id ⟨s, by rw [Category.comp_id, hs]⟩)
    have hsq_ψR : ψR ≫ vR = vL ≫ bot := by
      rw [undercategoryChange_comp', undercategoryChange_comp']
      congr 1; simp [hapex_sq]
    have hcomp : SSet.categoricalEquivalences (vL ≫ bot) :=
      SSet.categoricalEquivalences.comp_mem _ _ hvL_eq hbot_eq
    rw [← hsq_ψR] at hcomp
    exact SSet.categoricalEquivalences.of_postcomp ψR vR hvR_eq hcomp
  have hψ_eq : SSet.categoricalEquivalences ψ :=
    categoricalEquivalences_of_trivialKanFibrations
      (trivialKanFibrations_pullbackMap_of_relativeComparison_and_right
        hψL_sq hψR_sq hθ_triv hψR_triv)
  have hIff_L : trivialKanFibrations (simplicialUndercategoryRelativeComparison j hBar p) ↔
      trivialKanFibrations (simplicialUndercategoryRelativeComparison inlK h0Bar p) :=
    trivialKanFibrations_iff_of_square_categoricalEquivalences hsq_L hLF_mid hLF_0 hφ_eq hψ_eq
  exact hIff_L.symm.trans hIff_R

end

end HigherToposTheory

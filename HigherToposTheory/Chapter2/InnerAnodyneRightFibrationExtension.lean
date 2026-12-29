module

public import LeanFormalizations.Quasicategories.LeftRightFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
import LeanFormalizations.Quasicategories.QuasicategoryReplacement
import LeanFormalizations.Quasicategories.OneSidedReplacementPairing
import LeanFormalizations.Quasicategories.OneSidedFibrationFiberwiseEquivalence
import LeanFormalizations.Quasicategories.VertexReplacementInnerHorn
import LeanFormalizations.Quasicategories.LeftFibrationStrictCap
import LeanFormalizations.Quasicategories.LeftFibrationExtensionClosure
import LeanFormalizations.Quasicategories.LeftFibrationHornAttachment
import LeanFormalizations.Quasicategories.LeftFibrationCoproductExtensions
import LeanFormalizations.Quasicategories.CartesianLeftFibrationSequences
import LeanFormalizations.Quasicategories.CartesianLeftFibrationColimits
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.LeftFibrationSmooth
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks
import HigherToposTheory.Chapter2.SimplicialFactorizations

/-!
# Strict extension along an inner anodyne map

The strict extension argument of [Hebestreit, Heuts, and Ruit, Proposition 5.8](https://arxiv.org/pdf/2111.00069#page=28)
starts with the inner-horn unit. The two pullback tests for the left and right replacements
turn the vertex test into a strict-fiber equivalence on the restriction of the left replacement.
The strict cap gives an exact pullback for each generating horn. Cartesian gluing and
Cartesian sequential colimits then preserve the prescribed fibration.
-/

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {A B E : SSet.{u}}

private theorem leftAnodyne_horn_vertex_unit {n : ℕ} (i : Fin (n + 2))
    (hi₀ : 0 < i) (hi₁ : i < Fin.last (n + 1)) (a : (Δ[0] : SSet.{u}) ⟶ Λ[n + 1, i]) :
    ∃ L : MapFactorizationData leftAnodyneExtensions leftFibrations (a ≫ (horn (n + 1) i).ι),
      leftAnodyneExtensions (factoredBaseChangeUnit (horn (n + 1) i).ι a L).left := by
  let h := (horn.{u} (n + 1) i).ι
  obtain ⟨v, hv⟩ := stdSimplex.map_surjective (a ≫ h)
  let v₀ := v.toOrderHom 0
  have hConst : v = SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ v₀ :=
    SimplexCategory.Hom.ext_zero_left _ _ rfl
  let L : MapFactorizationData leftAnodyneExtensions leftFibrations (a ≫ h) :=
    { Z := (simplexTail v₀).toSSet
      i := simplexTailPoint v₀
      p := (simplexTail v₀).ι
      fac := (simplexTailPoint_ι v₀).trans (by simpa only [hConst] using hv)
      hi := leftAnodyneExtensions_simplexTailPoint v₀
      hp := leftFibrations_simplexTail v₀ }
  obtain ⟨j, hj, hFst, hSnd⟩ := exists_leftAnodyneExtensions_simplexTailPoint_pullback_innerHorn
    i v₀ hi₀ hi₁
  have he : (factoredBaseChangeUnit h a L).left = j := by
    apply pullback.hom_ext
    · change _ ≫ pullback.fst L.p h = _ ≫ pullback.fst L.p h
      exact (factoredBaseChangeUnit_fst h a L).trans hFst.symm
    · change _ ≫ pullback.snd L.p h = _ ≫ pullback.snd L.p h
      rw [factoredBaseChangeUnit_snd]
      apply (cancel_mono h).1
      rw [Category.assoc]
      exact hv.symm.trans ((congrArg stdSimplex.map hConst).trans hSnd.symm)
  exact ⟨L, he.symm ▸ hj⟩

private theorem kanIso_left_unit_vertexFibers (f : A ⟶ B)
    (hv : ∀ a : (Δ[0] : SSet.{u}) ⟶ A,
      ∃ L : MapFactorizationData leftAnodyneExtensions leftFibrations (a ≫ f),
        leftAnodyneExtensions (factoredBaseChangeUnit f a L).left)
    (p : E ⟶ A) (hp : leftFibrations p)
    (L : MapFactorizationData leftAnodyneExtensions leftFibrations (p ≫ f))
    (a : (Δ[0] : SSet.{u}) ⟶ A) :
    IsIso (toKanHomotopyCategory.map ((Over.pullback a).map (factoredBaseChangeUnit f p L)).left) := by
  let l := factoredBaseChangeUnit f p L
  have hL : leftFibrations ((Over.pullback f).obj (Over.mk L.p)).hom :=
    leftFibrations.pullback_snd _ _ L.hp
  apply kanIso_pullback_of_leftFibrations_of_rightFibrationTests l hp hL
  intro T q hq
  let R := factorizationData rightAnodyneExtensions rightFibrations (q ≫ f)
  let r := factoredBaseChangeUnit f q R
  apply (kanIso_pullback_factoredBaseChangeUnit_iff f p q L R).2
  apply kanIso_pullback_of_rightFibrations_of_vertexFibers r hq
    (rightFibrations.pullback_snd _ _ R.hp) _ p
  intro v
  obtain ⟨L₀, hL₀⟩ := hv v
  apply (kanIso_pullback_factoredBaseChangeUnit_iff f v q L₀ R).1
  exact isIso_toKanHomotopyCategory_map_of_anodyneExtensions
    (leftAnodyneExtensions_le_anodyneExtensions _ (leftAnodyne_pullback_of_rightFibrations hq _ hL₀))

private theorem leftAnodyne_innerHorn_unit {n : ℕ} (i : Fin (n + 2))
    (hi₀ : 0 < i) (hi₁ : i < Fin.last (n + 1)) {E : SSet.{u}}
    (p : E ⟶ Λ[n + 1, i]) (hp : leftFibrations p)
    (L : MapFactorizationData leftAnodyneExtensions leftFibrations (p ≫ (horn (n + 1) i).ι)) :
    leftAnodyneExtensions (factoredBaseChangeUnit (horn (n + 1) i).ι p L).left := by
  let h := (horn.{u} (n + 1) i).ι
  let l := factoredBaseChangeUnit h p L
  let : Mono L.i := anodyneExtensions_le_monomorphisms _
    (leftAnodyneExtensions_le_anodyneExtensions _ L.hi)
  have : Mono (l.left ≫ pullback.fst L.p h) := by
    change Mono ((factoredBaseChangeUnit h p L).left ≫ _)
    rw [factoredBaseChangeUnit_fst]
    infer_instance
  let : Mono l.left := mono_of_mono _ (pullback.fst L.p h)
  exact leftAnodyne_of_mono_of_leftFibrations_of_vertexFibers l hp
    (leftFibrations.pullback_snd _ _ L.hp)
    (kanIso_left_unit_vertexFibers h (leftAnodyne_horn_vertex_unit i hi₀ hi₁) p hp L)

private theorem admitsLeftFibrationExtensions_innerHorn {n : ℕ} (i : Fin (n + 2))
    (hi₀ : 0 < i) (hi₁ : i < Fin.last (n + 1)) :
    admitsLeftFibrationExtensions (horn.{u} (n + 1) i).ι := by
  intro E p hp
  let A := horn.{u} (n + 1) i
  let L := factorizationData leftAnodyneExtensions leftFibrations (p ≫ A.ι)
  let l := factoredBaseChangeUnit A.ι p L
  have hl := leftAnodyne_innerHorn_unit i hi₀ hi₁ p hp L
  let sq := (Subcomplex.isPullback_fromPreimage A L.p).flip
  let e := l.left ≫ sq.isoPullback.inv
  let U := Subcomplex.range e
  let k := Subcomplex.toRange e
  have he : leftAnodyneExtensions e := leftFibrations.llp.comp_mem _ _ hl
    (leftFibrations.llp.of_isIso _)
  let : Mono e := anodyneExtensions_le_monomorphisms _
    (leftAnodyneExtensions_le_anodyneExtensions _ he)
  let : IsIso k := inferInstanceAs (IsIso (Subcomplex.toRange e))
  have hL : leftAnodyneExtensions U.ι :=
    (leftFibrations.llp.cancel_left_of_respectsIso k U.ι).1 (by
      change leftAnodyneExtensions (Subcomplex.toRange e ≫ (Subcomplex.range e).ι)
      rwa [Subcomplex.toRange_ι])
  have hBase : k ≫ U.ι ≫ A.fromPreimage L.p = p := by
    rw [← Category.assoc, Subcomplex.toRange_ι]
    calc
      e ≫ A.fromPreimage L.p = l.left ≫ pullback.snd L.p A.ι := by
        change (l.left ≫ sq.isoPullback.inv) ≫ A.fromPreimage L.p = _
        rw [Category.assoc]
        exact congrArg (l.left ≫ ·) sq.isoPullback_inv_snd
      _ = p := factoredBaseChangeUnit_snd A.ι p L
  have hU : leftFibrations (U.ι ≫ A.fromPreimage L.p) :=
    (leftFibrations.cancel_left_of_respectsIso k _).1 (hBase.symm ▸ hp)
  obtain ⟨j, hj, _, hpb⟩ := exists_leftFibration_strictCap A L.hp U hU hL
  have hpb₀ : IsPullback k p (U.ι ≫ A.fromPreimage L.p) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨hBase.trans (Category.comp_id p).symm⟩
  exact ⟨_, _, k ≫ j, hj, by simpa only [Category.id_comp] using hpb₀.paste_horiz hpb⟩

private theorem admitsLeftFibrationExtensions_coproducts {P : MorphismProperty SSet.{u}}
    (hP : P ≤ admitsLeftFibrationExtensions) :
    coproducts.{u} P ≤ admitsLeftFibrationExtensions := by
  intro X Y f hf
  obtain ⟨I, hf⟩ := (coproducts_iff P f).1 hf
  obtain ⟨F, G, cF, cG, hF, hG, η, hη⟩ := hf
  let A (i : I) := F.obj ⟨i⟩
  let B (i : I) := G.obj ⟨i⟩
  let g (i : I) : A i ⟶ B i := η.app ⟨i⟩
  let cA := (Cocone.precompose (Discrete.natIsoFunctor (F := F)).hom).obj (Cofan.mk (∐ A) (Limits.Sigma.ι A))
  let cB := (Cocone.precompose (Discrete.natIsoFunctor (F := G)).hom).obj (Cofan.mk (∐ B) (Limits.Sigma.ι B))
  let hA : IsColimit cA := (IsColimit.precomposeHomEquiv _ _).2 (coproductIsCoproduct A)
  let hB : IsColimit cB := (IsColimit.precomposeHomEquiv _ _).2 (coproductIsCoproduct B)
  let eF := hF.coconePointUniqueUpToIso hA
  let eG := hB.coconePointUniqueUpToIso hG
  have hgf : eF.hom ≫ Limits.Sigma.map g ≫ eG.hom =
      hF.desc (Cocone.mk cG.pt (η ≫ cG.ι)) := by
    apply hF.hom_ext
    rintro ⟨i⟩
    have hFi : cF.ι.app ⟨i⟩ ≫ eF.hom = Limits.Sigma.ι A i := by
      simpa [eF, cA, Discrete.natIsoFunctor] using
        hF.comp_coconePointUniqueUpToIso_hom hA ⟨i⟩
    have hGi : Limits.Sigma.ι B i ≫ eG.hom = cG.ι.app ⟨i⟩ := by
      simpa [eG, cB, Discrete.natIsoFunctor] using
        hB.comp_coconePointUniqueUpToIso_hom hG ⟨i⟩
    rw [hF.fac, ← Category.assoc, hFi, Limits.Sigma.ι_map_assoc, hGi]
    rfl
  rw [← hgf]
  have h : admitsLeftFibrationExtensions (Limits.Sigma.map g) :=
    fun {_} p hp ↦ exists_leftFibration_extension_sigmaMap g (fun i ↦ hP _ (hη ⟨i⟩)) p hp
  exact admitsLeftFibrationExtensions.comp_mem _ _ (admitsLeftFibrationExtensions.of_isIso _)
    (admitsLeftFibrationExtensions.comp_mem _ _ h (admitsLeftFibrationExtensions.of_isIso _))

private theorem admitsLeftFibrationExtensions_pushouts {P : MorphismProperty SSet.{u}}
    (hP : P ≤ admitsLeftFibrationExtensions) (hMono : P ≤ monomorphisms SSet.{u}) :
    P.pushouts ≤ admitsLeftFibrationExtensions := by
  rintro C D c ⟨A, B, b, a, d, hb, sq⟩ E p hp
  let : Mono b := hMono _ hb
  let ha := IsPullback.of_hasPullback p a
  obtain ⟨F, q, e, hq, he⟩ := hP _ hb _ (leftFibrations.of_isPullback ha hp)
  obtain ⟨r, hr, hrp, _⟩ := leftFibrations_glue_pushout sq hp hq he.isoPullback
    he.isoPullback_hom_snd
  exact ⟨_, r, _, hr, hrp⟩

private theorem admitsLeftFibrationExtensions_sequence {X Y : SSet.{u}} {f : X ⟶ Y}
    (c : admitsLeftFibrationExtensions.TransfiniteCompositionOfShape ℕ f) :
    admitsLeftFibrationExtensions f := by
  intro E p hp
  let p₀ := p ≫ c.isoBot.inv
  have hp₀ : leftFibrations p₀ := leftFibrations.comp_mem _ _ hp (leftFibrations.of_isIso _)
  have hStep (n : ℕ) : admitsLeftFibrationExtensions (c.F.map (homOfLE (n.le_add_right 1))) :=
    c.map_mem n (not_isMax_of_lt (Nat.lt_succ_self n))
  obtain ⟨G, π, e, he, hπ, hCart⟩ := exists_cartesian_leftFibrationSequence c.F hStep p₀ hp₀
  let q := colimit.desc G (Cocone.mk Y (π ≫ c.incl))
  have hq (n : ℕ) : colimit.ι G n ≫ q = π.app n ≫ c.incl.app n := colimit.ι_desc _ _
  have h₀ : IsPullback e.hom p (π.app 0) c.isoBot.inv := IsPullback.of_horiz_isIso ⟨he⟩
  have hColimit := isPullback_cocone_of_cartesian π hCart (colimit.isColimit G) c.isColimit q hq 0
  exact ⟨_, q, _, leftFibrations_of_cartesian_colimit π hCart (colimit.isColimit G)
    c.isColimit q hq hπ, c.fac ▸ h₀.paste_horiz hColimit⟩

private theorem innerAnodyneExtensions_le_admitsLeftFibrationExtensions :
    innerAnodyneExtensions.{u} ≤ admitsLeftFibrationExtensions := by
  rw [innerAnodyneExtensions_eq_retracts_transfiniteCompositionsOfShape, retracts_le_iff]
  have hHorn : innerHornInclusions.{u} ≤ admitsLeftFibrationExtensions := by
    rintro _ _ _ @⟨n, i, h₀, h₁⟩
    exact admitsLeftFibrationExtensions_innerHorn i h₀ h₁
  have hMono : coproducts.{u} innerHornInclusions.{u} ≤ monomorphisms SSet.{u} :=
    (coproducts_le_iff.mpr (le_llp_rlp innerHornInclusions)).trans
      (innerAnodyneExtensions_le.trans anodyneExtensions_le_monomorphisms)
  intro X Y f hf
  obtain ⟨c⟩ := hf
  exact admitsLeftFibrationExtensions_sequence (c.ofLE
    (admitsLeftFibrationExtensions_pushouts (admitsLeftFibrationExtensions_coproducts hHorn) hMono))

/-- A right fibration extends along an inner anodyne map with an exact pullback
square over that map. This is the right-handed form of HHR Proposition 5.8. -/
public theorem exists_rightFibration_extension_of_innerAnodyne {S T X : SSet.{u}}
    {i : S ⟶ T} (hi : innerAnodyneExtensions i) {p : X ⟶ S} (hp : rightFibrations p) :
    ∃ (Y : SSet.{u}) (q : Y ⟶ T) (e : X ⟶ Y), rightFibrations q ∧ IsPullback e p q i := by
  let F := SSet.opFunctor.{u}
  let : F.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let k := SSet.opFunctorCompOpFunctorIso.{u}
  obtain ⟨Y, q, e, hq, he⟩ :=
    innerAnodyneExtensions_le_admitsLeftFibrationExtensions _ (innerAnodyneExtensions_op hi)
      (F.map p) ((rightFibrations_iff_op_leftFibrations p).1 hp)
  have hSource : IsPullback (k.inv.app X) p (F.map (F.map p)) (k.inv.app S) :=
    IsPullback.of_horiz_isIso ⟨(k.inv.naturality p).symm⟩
  have hTarget : IsPullback (𝟙 _) (F.map q) (F.map q ≫ k.hom.app T) (k.hom.app T) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have hBase : (k.inv.app S ≫ F.map (F.map i)) ≫ k.hom.app T = i := by
    change (k.inv.app S ≫ (SSet.opFunctor ⋙ SSet.opFunctor).map i) ≫ k.hom.app T = i
    rw [← k.inv.naturality i, Category.assoc, k.inv_hom_id_app, Category.comp_id]
    rfl
  refine ⟨_, _, k.inv.app X ≫ F.map e,
    rightFibrations.comp_mem _ _ ((leftFibrations_iff_op_rightFibrations q).1 hq)
      (rightFibrations.of_isIso (k.hom.app T)), ?_⟩
  have h := (hSource.paste_horiz (he.map F)).paste_horiz hTarget
  change IsPullback ((k.inv.app X ≫ F.map e) ≫ 𝟙 _) p (F.map q ≫ k.hom.app T)
    ((k.inv.app S ≫ F.map (F.map i)) ≫ k.hom.app T) at h
  rwa [Category.comp_id, hBase] at h

/-- Every right fibration over a simplicial set is the exact pullback of a right
fibration over some quasicategory along an inner anodyne inclusion. -/
public theorem exists_rightFibration_extension_to_quasicategory {S X : SSet.{u}}
    {p : X ⟶ S} (hp : rightFibrations p) :
    ∃ (T Y : SSet.{u}) (i : S ⟶ T) (q : Y ⟶ T) (e : X ⟶ Y),
      T.Quasicategory ∧ innerAnodyneExtensions i ∧ rightFibrations q ∧ IsPullback e p q i := by
  let F := factorizationData innerAnodyneExtensions innerFibrations (terminal.from S)
  obtain ⟨Y, q, e, hq, he⟩ := exists_rightFibration_extension_of_innerAnodyne F.hi hp
  exact ⟨F.Z, Y, F.i, q, e, (quasicategory_iff_of_isTerminal F.p terminalIsTerminal).2 ⟨F.hp⟩,
    F.hi, hq, he⟩

end
end HigherToposTheory

module

public import HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
public import HigherToposTheory.Chapter3.CartesianInnerAnodynePullbacks
public import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter3.MarkedPushoutProducts
public import HigherToposTheory.Chapter3.ForgetMarkedBaseChange
public import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import LeanFormalizations.Quasicategories.InnerAnodyneVertices
import LeanFormalizations.Quasicategories.TriangleLongEdgeAnodyne
public import HigherToposTheory.Chapter3.MarkedPrismBaseChange

/-!
# Marked anodyne maps and one-sided fibrations

Pullback of a marked anodyne map along a maximally marked left fibration is a
Cartesian equivalence over the point. The proof tests the four families of
HTT Definition 3.1.1.1. For the marking of a composition, the long-edge left
anodyne inclusion produces a triangle whose two successive edges are already
marked. We also transport sharp left anodyne maps along marked Cartesian
fibrations using the opposite of the right anodyne calculation.

See [Hebestreit–Heuts–Ruit, Lemma 5.14](https://arxiv.org/pdf/2111.00069#page=31)
and [Proposition 5.1](https://arxiv.org/pdf/2111.00069#page=25).
-/

public section

section

open CategoryTheory Limits SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

set_option backward.isDefEq.respectTransparency false

namespace HigherToposTheory.MarkedSSet

private theorem markedAnodyne_of_isIso_hom_of_kanComplex
    {X Y : MarkedSSet.{u}} (f : X ⟶ Y) [IsIso f.hom] [Y.obj.KanComplex]
    (hY : ∀ e : (Δ[1] : SSet.{u}) ⟶ Y.obj, e ∈ Y.marked) :
    markedAnodyne f := by
  apply (markedAnodyne_iff_llp_rlp _).2
  intro A B p hp
  refine ⟨fun {a b} sq ↦ ?_⟩
  let g : Y.obj ⟶ A.obj := inv f.hom ≫ a.hom
  have hg : g ≫ p.hom = b.hom := by
    rw [Category.assoc]
    rw [← show f.hom ≫ b.hom = a.hom ≫ p.hom from (congrArg Hom.hom sq.w).symm,
      IsIso.inv_hom_id_assoc]
  have h : HasLiftingProperty (flatToSharp.app Y.obj) p :=
    hp _ (markedAnodyne_flatToSharp Y.obj)
  have hmark := (hasLiftingProperty_flatToSharp_iff p Y.obj).1 h g (fun k ↦ by
    change (k ≫ g) ≫ p.hom ∈ B.marked
    rw [Category.assoc, hg]
    exact b.map_mem (hY k))
  let d : Y ⟶ A := ⟨g, fun {e} _ ↦ hmark e⟩
  exact CommSq.HasLift.mk' ⟨d, hom_ext (IsIso.hom_inv_id_assoc _ _), hom_ext hg⟩

private theorem markedAnodyne_pullback_kanGenerator
    {K D E : SSet.{u}} [K.KanComplex]
    {A B : MarkedSSet.{u}} (p : E ⟶ D) (hp : leftFibrations p)
    (u : sharp.obj K ⟶ sharp.obj D) {f : A ⟶ B}
    {a : A ⟶ flat.obj K} {b : B ⟶ sharp.obj K} {r : B ⟶ sharp.obj E}
    (sq : IsPullback a f (flatToSharp.app K) b)
    (sq' : IsPullback b r u (sharp.map p)) : markedAnodyne f := by
  let s := sq.map forget
  let t := sq'.map forget
  let : IsIso (forget.map (flatToSharp.app K)) := inferInstanceAs (IsIso (𝟙 K))
  let : IsIso f.hom := s.isIso_snd_of_isIso
  have hb : leftFibrations b.hom := leftFibrations.of_isPullback t.flip hp
  have : Fibration b.hom := fibration_of_leftFibrations_of_kanComplex b.hom hb
  have : B.obj.KanComplex := isFibrant_of_fibration b.hom
  apply markedAnodyne_of_isIso_hom_of_kanComplex f
  intro e
  exact (mem_marked_iff_of_isPullback sq' e).2 ⟨trivial, trivial⟩

private theorem absoluteEquivalences_pullback_flat_innerHorn
    {n : ℕ} {i : Fin (n + 1)} (hi : 0 < i) (hi' : i < Fin.last n)
    {A B : MarkedSSet.{u}} {a : A ⟶ flat.obj (horn n i : SSet.{u})}
    {b : B ⟶ flat.obj (Δ[n] : SSet.{u})} {f : A ⟶ B}
    (sq : IsPullback a f (flat.map (horn n i).ι) b) (hb : leftFibrations b.hom) :
    absoluteCartesianEquivalences f := by
  let k := (horn n i).ι
  have hk := innerAnodyneExtensions.horn_ι hi hi'
  let sa := sq.map forget
  let e := sa.flip.isoPullback
  have hf : SSet.categoricalEquivalences f.hom := by
    change SSet.categoricalEquivalences (forget.map f)
    rw [← sa.flip.isoPullback_hom_fst]
    exact SSet.categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalences.of_isIso e.hom)
      (categoricalEquivalences_pullback_innerAnodyne_leftFibration b.hom hk hb)
  let vA : flat.obj A.obj ⟶ A := (flatHomEquiv _ _).symm (𝟙 _)
  let vB : flat.obj B.obj ⟶ B := (flatHomEquiv _ _).symm (𝟙 _)
  have s : IsPushout vA (flat.map f.hom) f vB := by
    apply isPushout_of_isPushout_hom
    · exact IsPushout.of_id_fst
    intro x hx
    obtain ⟨w, hw⟩ := (mem_flat_marked_iff Δ[n] (x ≫ b.hom)).1 (b.map_mem hx)
    obtain ⟨z, hz⟩ := hk.bijective_app_zero.2 w
    let t : (Δ[1] : SSet.{u}) ⟶ (horn n i : SSet.{u}) := SSet.const z
    have htx : t ≫ k = x ≫ b.hom := by
      change SSet.const z ≫ k = _
      rw [SSet.const_comp, hz, hw]
    let g := sa.lift t x htx
    have ha : g ≫ a.hom = t := sa.lift_fst _ _ _
    have hf' : g ≫ f.hom = x := sa.lift_snd _ _ _
    exact Or.inl ⟨g, (mem_marked_iff_of_isPullback sq g).2
      ⟨ha.symm ▸ (flat.obj (horn n i : SSet.{u})).const_mem z, hf'.symm ▸ hx⟩, hf'⟩
  let W := absoluteCartesianEquivalences.{u} ⊓ cofibrations
  have hflat : W (flat.map f.hom) := by
    have : Mono (flat.map k) := (forget.mono_map_iff_mono _).1 (inferInstanceAs (Mono k))
    have : Mono f := sq.flip.mono_fst_of_mono
    exact ⟨absoluteCartesianEquivalences_flat_map f.hom hf,
      (cofibrations_iff _).2 ((forget.mono_map_iff_mono f).2 inferInstance)⟩
  exact (W.of_isPushout s hflat).1

private theorem edge_two_marked_or_middle
    (e : (Δ[1] : SSet.{u}) ⟶ Δ[2]) :
    e ∈ (markSubcomplex (horn 2 (1 : Fin 3))).marked ∨
      e = stdSimplex.δ (1 : Fin 3) := by
  let v := SSet.yonedaEquiv e
  by_cases h : v ∈ (horn 2 (1 : Fin 3)).obj (Opposite.op ⦋1⦌)
  · left
    exact Or.inl ⟨SSet.yonedaEquiv.symm ⟨v, h⟩, SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl)⟩
  · right
    have h0 : (0 : Fin 3) ∈ Set.range v := by
      by_contra hh
      exact h ((mem_horn_iff_notMem_range _ _).2 ⟨0, by decide, hh⟩)
    have h2 : (2 : Fin 3) ∈ Set.range v := by
      by_contra hh
      exact h ((mem_horn_iff_notMem_range _ _).2 ⟨2, by decide, hh⟩)
    have h0' : v 0 = 0 := by
      obtain ⟨j, hj⟩ := h0
      exact le_antisymm (hj ▸ stdSimplex.monotone_apply v (Fin.zero_le j)) (Fin.zero_le _)
    have h2' : v 1 = 2 := by
      obtain ⟨j, hj⟩ := h2
      exact le_antisymm (Fin.le_last _) (hj ▸ stdSimplex.monotone_apply v (Fin.le_last j))
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro j
    fin_cases j
    · exact h0'
    · exact h2'

private theorem markedAnodyne_pullback_compositionGenerator
    {A B : MarkedSSet.{u}} {f : A ⟶ B} {a : A ⟶ markSubcomplex (horn 2 (1 : Fin 3))}
    {b : B ⟶ sharp.obj (Δ[2] : SSet.{u})}
    (sq : IsPullback a f (markSubcomplexToSharp (horn 2 (1 : Fin 3))) b)
    (hb : leftFibrations b.hom)
    (hB : ∀ e : (Δ[1] : SSet.{u}) ⟶ B.obj, e ∈ B.marked) :
    markedAnodyne f := by
  let K := horn.{u} 2 (1 : Fin 3)
  let s := sq.map forget
  let : IsIso (forget.map (markSubcomplexToSharp K)) := inferInstanceAs (IsIso (𝟙 (Δ[2] : SSet.{u})))
  let : IsIso f.hom := s.isIso_snd_of_isIso
  apply (markedAnodyne_iff_llp_rlp _).2
  intro X Y p hp
  refine ⟨fun {l r} lsq ↦ ?_⟩
  let g : B.obj ⟶ X.obj := inv f.hom ≫ l.hom
  have hg : g ≫ p.hom = r.hom := by
    have h : l.hom ≫ p.hom = f.hom ≫ r.hom := congrArg Hom.hom lsq.w
    rw [Category.assoc, h, IsIso.inv_hom_id_assoc]
  have hmark (e : (Δ[1] : SSet.{u}) ⟶ B.obj) (he : e ∈ B.marked)
      (hs : e ≫ b.hom ∈ (markSubcomplex K).marked) : e ≫ g ∈ X.marked := by
    let eo := s.lift (e ≫ b.hom) e (Category.comp_id _)
    have ha : eo ≫ a.hom = e ≫ b.hom := s.lift_fst _ _ _
    have hf : eo ≫ f.hom = e := s.lift_snd _ _ _
    have heo : eo ∈ A.marked := (mem_marked_iff_of_isPullback sq eo).2
      ⟨ha.symm ▸ hs, hf.symm ▸ he⟩
    have h : e ≫ g = eo ≫ l.hom := by
      rw [← hf]
      change (eo ≫ f.hom) ≫ inv f.hom ≫ l.hom = _
      rw [Category.assoc, IsIso.hom_inv_id_assoc]
    exact h.symm ▸ l.map_mem heo
  have hcomp : HasLiftingProperty (markSubcomplexToSharp K) p :=
    hp _ markedAnodyne_markSubcomplexToSharp_horn_two_one
  have hG (e : (Δ[1] : SSet.{u}) ⟶ B.obj) (he : e ∈ B.marked) : e ≫ g ∈ X.marked := by
    rcases edge_two_marked_or_middle (e ≫ b.hom) with h | h
    · exact hmark e he h
    let eq : CommSq e (stdSimplex.δ (1 : Fin 3)) b.hom (𝟙 _) := ⟨h.trans (Category.comp_id _).symm⟩
    obtain ⟨L⟩ := ((leftAnodyneExtensions_longEdgeTwoSimplex _ hb).sq_hasLift eq).exists_lift
    have hL (t : (Δ[1] : SSet.{u}) ⟶ (Δ[2] : SSet.{u})) : t ≫ L.l ∈ B.marked := by
      exact hB _
    have hres (t : (Δ[1] : SSet.{u}) ⟶ (K : SSet.{u})) : (t ≫ K.ι) ≫ (L.l ≫ g) ∈ X.marked := by
      rw [← Category.assoc]
      apply hmark _ (hL _)
      rw [Category.assoc, L.fac_right, Category.comp_id]
      exact Or.inl ⟨t, rfl⟩
    have htar (t : (Δ[1] : SSet.{u}) ⟶ (Δ[2] : SSet.{u})) :
        t ≫ (L.l ≫ g) ≫ p.hom ∈ Y.marked := by
      rw [Category.assoc L.l, hg, ← Category.assoc]
      exact r.map_mem (hL _)
    have ht := (hasLiftingProperty_markSubcomplexToSharp_iff p K).1 hcomp
      (L.l ≫ g) hres htar (stdSimplex.δ (1 : Fin 3))
    rwa [← Category.assoc, L.fac_left] at ht
  exact CommSq.HasLift.mk' ⟨⟨g, fun {e} he ↦ hG e he⟩,
    hom_ext (IsIso.hom_inv_id_assoc _ _), hom_ext hg⟩

end HigherToposTheory.MarkedSSet

end

section

open CategoryTheory Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

set_option backward.isDefEq.respectTransparency false

namespace HigherToposTheory.MarkedSSet

private theorem rlp_markedAnodyne_sharp_rightFibration
    {E B : SSet.{u}} (p : E ⟶ B) (hp : rightFibrations p) :
    markedAnodyne.rlp (sharp.map p) := by
  obtain ⟨hCart, hEdge⟩ := (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge p).1
    ((isRightFibration_iff_rightFibrations p).2 hp)
  apply (rlp_markedAnodyne_iff _).2
  exact ⟨hCart.innerFibration, fun e ↦ ⟨fun _ ↦ ⟨trivial, hEdge e⟩, fun _ ↦ trivial⟩,
    fun y e _ he ↦ by
      obtain ⟨w, hw₁, hw₂, _⟩ := hCart.2 e y he.symm
      exact ⟨w, trivial, hw₁, hw₂⟩⟩

private theorem opposite_rlp_markedAnodyne_sharp_leftFibration
    {E B : SSet.{u}} (p : E ⟶ B) (hp : leftFibrations p) :
    markedAnodyne.rlp (oppositeFunctor.map (sharp.map p)) := by
  let e : Arrow.mk (oppositeFunctor.map (sharp.map p)) ≅ Arrow.mk (sharp.map (SSet.opFunctor.map p)) :=
    Arrow.isoMk (sharpOppositeIso E) (sharpOppositeIso B) (hom_ext (by
      change 𝟙 _ ≫ SSet.opFunctor.map p = SSet.opFunctor.map p ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]))
  exact (markedAnodyne.rlp.arrow_iso_iff e).2
    (rlp_markedAnodyne_sharp_rightFibration _ ((leftFibrations_iff_op_rightFibrations p).1 hp))

/-- A maximally marked left fibration pulls a marked anodyne map back to a
cofibration that is a Cartesian equivalence over the point. -/
theorem absoluteEquivalence_baseChangeTotal_sharp_leftFibration
    {E S : SSet.{u}} (p : E ⟶ S) (hp : leftFibrations p)
    {A B : MarkedSSet.{u}} {f : A ⟶ B} (hf : markedAnodyne f) :
    overTest (sharp.obj S) (baseChangeTotal (sharp.map p))
      (absoluteCartesianEquivalences ⊓ cofibrations) f := by
  let V := absoluteCartesianEquivalences.{u} ⊓ cofibrations
  let F := baseChangeTotal (sharp.map p)
  have : IsWeaklySaturated.{u} (overTest (sharp.obj S) F V) :=
    isWeaklySaturated_overTest (baseChangeTotal (sharp.map p)) V
  refine weakSaturation_le (G := markedAnodyneGenerators)
    (W := overTest (sharp.obj S) F V) ?_ f hf
  intro X Y j hj
  have hmono : ∀ (b : Y ⟶ sharp.obj S),
      cofibrations (F.map (Over.homMk j : Over.mk (j ≫ b) ⟶ Over.mk b)) := by
    have : Mono j := by
      change (monomorphisms MarkedSSet.{u}) j
      rw [← cofibrations_eq_monomorphisms]
      exact markedAnodyneGenerators_le_cofibrations _ hj
    intro b
    rw [cofibrations_eq_monomorphisms]
    exact (isPullback_baseChangeTotal (sharp.map p) j b).flip.mono_fst_of_mono
  have hop := opposite_rlp_markedAnodyne_sharp_leftFibration p hp
  rcases hj with ((hinner | hlast) | hcomp) | hkan
  · cases hinner with
    | mk n i hi hi' =>
      unfold overTest
      intro b
      let s := isPullback_baseChangeTotal (sharp.map p) (flat.map (horn n i).ι) b
      let t := (IsPullback.of_hasPullback b (sharp.map p)).map forget
      exact ⟨absoluteEquivalences_pullback_flat_innerHorn hi hi' s
        (leftFibrations.of_isPullback t.flip hp), hmono b⟩
  · exact absoluteEquivalence_baseChangeTotal_lastHornGenerator _ hop hlast
  · cases hcomp
    unfold overTest
    intro b
    let s := isPullback_baseChangeTotal (sharp.map p) (markSubcomplexToSharp (horn 2 1)) b
    let t := IsPullback.of_hasPullback b (sharp.map p)
    have h := markedAnodyne_pullback_compositionGenerator s
      (leftFibrations.of_isPullback (t.map forget).flip hp)
      (fun e ↦ (mem_marked_iff_of_isPullback t e).2 ⟨trivial, trivial⟩)
    exact ⟨absoluteCartesianEquivalences_of_markedAnodyne _ h, hmono b⟩
  · cases hkan with
    | mk K =>
      unfold overTest
      intro b
      let s := isPullback_baseChangeTotal (sharp.map p) (flatToSharp.app K) b
      let t := IsPullback.of_hasPullback b (sharp.map p)
      exact ⟨absoluteCartesianEquivalences_of_markedAnodyne _
        (markedAnodyne_pullback_kanGenerator p hp b s t), hmono b⟩

private theorem markedAnodyne_of_pullback_sharp_rightAnodyne
    {A B : SSet.{u}} {f : A ⟶ B} (hf : rightAnodyneExtensions f)
    {C E : MarkedSSet.{u}} {p : E ⟶ sharp.obj B}
    (hp : markedAnodyne.rlp (oppositeFunctor.map p))
    {a : C ⟶ sharp.obj A} {j : C ⟶ E} (sq : IsPullback a j (sharp.map f) p) :
    markedAnodyne j := by
  let b := 𝟙 (sharp.obj B)
  let k := (baseChangeTotal p).map
    (Over.homMk (sharp.map f) : Over.mk (sharp.map f ≫ b) ⟶ Over.mk b)
  have hk : markedAnodyne k := markedAnodyne_baseChangeTotal_sharp_rightAnodyne p hp hf b
  have hs := (isPullback_baseChangeTotal p (sharp.map f) b).paste_vert (IsPullback.of_hasPullback b p)
  have ht : IsPullback (pullback.fst (sharp.map f ≫ b) p) (k ≫ pullback.snd b p) (sharp.map f) p := by
    simpa only [b, Category.comp_id] using hs
  let e : Arrow.mk j ≅ Arrow.mk (k ≫ pullback.snd b p) :=
    Arrow.isoMk (sq.isoIsPullback _ _ ht) (Iso.refl _) (by
      exact (sq.isoIsPullback_hom_snd _ _ ht).trans (Category.comp_id j).symm)
  have : IsIso (pullback.snd b p) := inferInstanceAs (IsIso (pullback.snd (𝟙 _) p))
  exact (markedAnodyne.arrow_iso_iff e).2
    (markedAnodyne.comp_mem _ _ hk (markedAnodyne.of_isIso _))

/-- The pullback of a sharp left anodyne map along a marked Cartesian fibration
is a Cartesian equivalence over the point. -/
theorem absoluteEquivalences_of_pullback_sharp_leftAnodyne
    {A B : SSet.{u}} {f : A ⟶ B} (hf : leftAnodyneExtensions f)
    {C E : MarkedSSet.{u}} {p : E ⟶ sharp.obj B} (hp : markedAnodyne.rlp p)
    {a : C ⟶ sharp.obj A} {j : C ⟶ E} (sq : IsPullback a j (sharp.map f) p) :
    absoluteCartesianEquivalences j := by
  let O := oppositeFunctor.{u}
  let : O.IsEquivalence := oppositeEquivalence.isEquivalence_functor
  let eA := sharpOppositeIso A
  let eB := sharpOppositeIso B
  let p' := O.map p ≫ eB.hom
  have hNat : O.map (sharp.map f) ≫ eB.hom =
      eA.hom ≫ sharp.map (SSet.opFunctor.map f) := hom_ext (by
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.comp_id, Category.id_comp]
    exact oppositeFunctor_map_hom (sharp.map f))
  have h : IsPullback (O.map a ≫ eA.hom) (O.map j) (sharp.map (SSet.opFunctor.map f)) p' :=
    (sq.map O).of_iso (Iso.refl _) eA (Iso.refl _) eB
      (Category.id_comp _).symm (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
      hNat (Category.id_comp _).symm
  let e : Arrow.mk (O.map (O.map p)) ≅ Arrow.mk p :=
    Arrow.isoMk (opOpIso E) (opOpIso (sharp.obj B))
      (oppositeFunctorCompIso.hom.naturality p).symm
  have hp' : markedAnodyne.rlp (O.map p') := by
    rw [O.map_comp]
    exact markedAnodyne.rlp.comp_mem _ _ ((markedAnodyne.rlp.arrow_iso_iff e).2 hp)
      (markedAnodyne.rlp.of_isIso _)
  apply absoluteCartesianEquivalences_of_opposite
  exact absoluteCartesianEquivalences_of_markedAnodyne _
    (markedAnodyne_of_pullback_sharp_rightAnodyne
      ((leftAnodyneExtensions_iff_op_rightAnodyneExtensions f).1 hf) hp' h)

end HigherToposTheory.MarkedSSet

end

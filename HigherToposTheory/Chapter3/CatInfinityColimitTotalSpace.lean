module

public import HigherToposTheory.Chapter3.CatInfinityLimitDetection
public import HigherToposTheory.Chapter3.SmallUniversalCartesianPullback
public import HigherToposTheory.Chapter3.CartesianClassifierSectionLimit
public import HigherToposTheory.Chapter3.LeftCofinalCartesianBaseChange
public import HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
public import HigherToposTheory.Chapter4.CatInfinityMarkedModel
public import HigherToposTheory.Chapter5.IndAmbientCones
public import HigherToposTheory.Chapter5.CocartesianClassifyingFunctors
public import HigherToposTheory.Chapter6.CartesianClassifierUniqueness
public import Mathlib.CategoryTheory.Localization.Predicate
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import all HigherToposTheory.Chapter3.MarkedMappingOverPoint
import all HigherToposTheory.Chapter4.CatInfinityMarkedModel
import all HigherToposTheory.Chapter3.MarkedDerivedUnit

/-!
# Colimits in `Cat∞` as total spaces of classified Cartesian fibrations (HTT Corollary 3.3.4.3)

[HTT Corollary 3.3.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=237)
(April 9, 2017, printed p. 219). Let `p : Kᵒᵖ ⟶ Cat∞` be a diagram classifying a Cartesian
fibration `X ⟶ K`. Then there is a natural isomorphism `colim(p) ≃ X♮` in the homotopy
category `hCat∞`.

In this library a diagram `Kᵒᵖ ⟶ Cat∞` is a map `χ₀ : K↑ ⟶ Cat∞ᵒᵖ` on the universe lift
of `K` (Definition 3.3.2.2, `ClassifiesCartesianFibration`), and a colimit `p̄` of `p` is a map
`χ : (K◁)↑ ⟶ Cat∞ᵒᵖ` that is a limit diagram in `Cat∞ᵒᵖ` (`ClassifierLeftConeIsLimit χ`)
and restricts to `χ₀` on `K↑` (up to homotopy). The value of `χ` at the cone point is the
small quasicategory `classifierLeftConeApex χ`, and `colim(p)` is this quasicategory with its
natural marking, the model object `CatInfinityMarkedModel.markedValue` of `Cat∞`. The
homotopy category `hCat∞` is identified with the homotopy category of `Set⁺_Δ`, i.e. the
localization of marked simplicial sets at the Cartesian equivalences over the point
(`MarkedSSet.absoluteCartesianEquivalences`); in it the non-fibrant object `X♮`
(Warning 3.3.4.4) also lives.

## Main results

- `exists_small_classifiesCartesianFibration`: every functor `χ : S↑ ⟶ Cat∞ᵒᵖ` on a small
  simplicial set classifies a small Cartesian fibration over `S` (the strict pullback of the
  universal fibration is degreewise small, Remark 3.3.2.1); this is the step
  "`p̄` classifies a Cartesian fibration `X̄ ⟶ K◁`" of the printed proof.
- `exists_cospan_classifiedColimitApex`: the printed proof. The value of `χ` at the cone point
  `v` is equivalent to the fiber `X̄_v`, and the inclusions `X̄_v♮ ⊆ X̄♮ ⊇ X♮` are Cartesian
  equivalences by Lemma 3.3.4.1 and Proposition 3.3.4.2; the given `X` is compared with
  `X̄ ×_{K◁} K` since both are classified by `χ₀`.
- `nonempty_iso_classifiedColimitApex` (**HTT Corollary 3.3.4.3**): the resulting isomorphism
  `colim(p) ≅ X♮` in the homotopy category of `Set⁺_Δ`.
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

/-! ### Universe lifts of Cartesian fibrations -/

section UniverseLift

/-- The one-step universe lift reflects inner fibrations. -/
theorem innerFibration_of_uliftFunctor_map {E S : SSet.{u}} (p : E ⟶ S)
    [InnerFibration ((SSet.uliftFunctor.{u + 1, u}).map p)] : InnerFibration p := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let ff := fullyFaithfulSSetULift.{u, u + 1}
  apply (innerFibration_iff p).2
  intro A B i hi
  simp only [innerHornInclusions_eq_iSup, iSup_iff] at hi
  obtain ⟨n, ⟨k, hk0, hkn⟩⟩ := hi
  let e : Arrow.mk (L.map (horn.{u} (n + 2) k).ι) ≅ Arrow.mk (horn.{u + 1} (n + 2) k).ι :=
    Arrow.isoMk (uliftHornIso.{u, u + 1} (n + 2) k) (uliftStdIso.{u, u + 1} ⦋n + 2⦌)
      (uliftHornIso_ι (n + 2) k).symm
  have h := (HasLiftingProperty.iff_of_arrow_iso_left e (L.map p)).2
    (((innerFibration_iff (L.map p)).1 inferInstance) _
      (SSet.horn_ι_mem_innerHornInclusions hk0 hkn))
  refine ⟨fun {f g} sq ↦ ?_⟩
  obtain ⟨l⟩ := (h.sq_hasLift (sq.map L)).exists_lift
  refine CommSq.HasLift.mk' ⟨ff.preimage l.l, ?_, ?_⟩
  · apply ff.map_injective
    rw [Functor.map_comp, ff.map_preimage]
    exact l.fac_left
  · apply ff.map_injective
    rw [Functor.map_comp, ff.map_preimage]
    exact l.fac_right

/-- The one-step universe lift reflects Cartesian fibrations. -/
theorem isCartesianFibration_of_uliftFunctor_map {E S : SSet.{u}} {p : E ⟶ S}
    (hp : IsCartesianFibration ((SSet.uliftFunctor.{u + 1, u}).map p)) :
    IsCartesianFibration p := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let ff := fullyFaithfulSSetULift.{u, u + 1}
  let : InnerFibration (L.map p) := hp.1
  have hδ : stdSimplex.δ (0 : Fin 2) ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).inv =
      (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ L.map (stdSimplex.δ (0 : Fin 2)) := rfl
  refine ⟨innerFibration_of_uliftFunctor_map p, fun f y hy ↦ ?_⟩
  let f' : (Δ[1] : SSet.{u + 1}) ⟶ L.obj S := (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ L.map f
  let y' : (Δ[0] : SSet.{u + 1}) ⟶ L.obj E := (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ L.map y
  have hy' : y' ≫ L.map p = stdSimplex.δ (0 : Fin 2) ≫ f' := by
    simp only [y', f', Category.assoc, ← L.map_comp, hy]
    rw [L.map_comp, ← Category.assoc, ← hδ, Category.assoc]
  obtain ⟨e', he'0, he'p, he'Cart⟩ := hp.2 f' y' hy'
  let e : (Δ[1] : SSet.{u}) ⟶ E := ff.preimage ((uliftStdIso.{u, u + 1} ⦋1⦌).hom ≫ e')
  have he : (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ L.map e = e' :=
    (congrArg ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ ·)
      (ff.map_preimage ((uliftStdIso.{u, u + 1} ⦋1⦌).hom ≫ e'))).trans (Iso.inv_hom_id_assoc _ _)
  refine ⟨e, ?_, ?_, isCartesianEdge_of_uliftFunctor_map (he ▸ he'Cart)⟩
  · apply ff.map_injective
    apply (cancel_epi (uliftStdIso.{u, u + 1} ⦋0⦌).inv).1
    rw [L.map_comp, ← Category.assoc, ← hδ, Category.assoc, he, he'0]
  · apply ff.map_injective
    apply (cancel_epi (uliftStdIso.{u, u + 1} ⦋1⦌).inv).1
    rw [L.map_comp, ← Category.assoc, he, he'p]

/-- Equivalences of Cartesian fibrations descend along the one-step universe lift. -/
theorem CartesianFibrationsEquivalent.of_uliftFunctor_map {X Y S : SSet.{u}}
    {p : X ⟶ S} {q : Y ⟶ S}
    (h : CartesianFibrationsEquivalent ((SSet.uliftFunctor.{u + 1, u}).map p)
      ((SSet.uliftFunctor.{u + 1, u}).map q)) :
    CartesianFibrationsEquivalent p q := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let ff := fullyFaithfulSSetULift.{u, u + 1}
  obtain ⟨F, hF, hFcart, hFcat⟩ := h
  let f : X ⟶ Y := ff.preimage F
  have hf : L.map f = F := ff.map_preimage F
  refine ⟨f, ff.map_injective (by rw [L.map_comp, hf, hF]), fun e he ↦ ?_, ?_⟩
  · apply isCartesianEdge_of_uliftFunctor_map
    have h' := hFcart _ (isCartesianEdge_uliftFunctor_map he)
    rwa [L.map_comp, hf, ← Category.assoc]
  · refine .of_categoricalEquivalences _ ((categoricalEquivalences_uliftFunctor_map_iff f).1 ?_)
    rw [hf]
    exact hFcat.categoricalEquivalences

/-- **Existence of small classified Cartesian fibrations.** Every functor
`χ : S↑ ⟶ Cat∞ᵒᵖ` on the universe lift of a small simplicial set `S` classifies (HTT
Definition 3.3.2.2) a Cartesian fibration `p : E ⟶ S` between small simplicial sets: the
strict pullback of the universal Cartesian fibration along `χ` is degreewise small (HTT
Remark 3.3.2.1, `small_ambientUniversalPullback`), so it is the universe lift of a small
Cartesian fibration. -/
theorem exists_small_classifiesCartesianFibration {S : SSet.{u}}
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ ambientOppositeCatInfinity.{u}) :
    ∃ (E : SSet.{u}) (p : E ⟶ S), ClassifiesCartesianFibration p χ := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let q := ambientUniversalProjection.{u}.hom
  have hS : FunctorToTypes.Small.{u} (L.obj S) := IndAmbient.small_lift.{u, u + 1, u} S
  let : FunctorToTypes.Small.{u} (pullback q χ) := small_ambientUniversalPullback χ hS
  let E : SSet.{u} := FunctorToTypes.shrink.{u} (pullback q χ)
  let eE : L.obj E ≅ pullback q χ := IndAmbient.shrinkLiftIso.{u, u + 1} (pullback q χ)
  let p : E ⟶ S := fullyFaithfulSSetULift.preimage (eE.hom ≫ pullback.snd q χ)
  have hpL : L.map p = eE.hom ≫ pullback.snd q χ := fullyFaithfulSSetULift.map_preimage _
  have hsnd : IsCartesianFibration (pullback.snd q χ) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q χ)
      isCartesianFibration_ambientUniversalProjection
  have hpb : IsPullback eE.hom (L.map p) (pullback.snd q χ) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [hpL, Category.comp_id]⟩
  have hpb' : IsPullback eE.inv (pullback.snd q χ) (L.map p) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [hpL, Iso.inv_hom_id_assoc, Category.comp_id]⟩
  refine ⟨E, p, isCartesianFibration_of_uliftFunctor_map (isCartesianFibration_of_isPullback hpb hsnd),
    eE.hom, hpL.symm, fun e he ↦ isCartesianEdge_of_isPullback hpb' _ ?_,
    .of_isIso _⟩
  rwa [Category.assoc, Iso.hom_inv_id, Category.comp_id]

end UniverseLift

/-! ### Relative and absolute Cartesian equivalences -/

/-- A Cartesian equivalence in `(Set⁺_Δ)/S` is a Cartesian equivalence in `Set⁺_Δ`: push
forward along `S ⟶ Δ⁰` (`MarkedSSet.isCartesianEquivalence_overMap`). -/
theorem MarkedSSet.absoluteCartesianEquivalences_left_of_isCartesianEquivalence {S : SSet.{u}}
    {A B : MarkedSSetOver S} {f : A ⟶ B} (hf : MarkedSSet.IsCartesianEquivalence f) :
    MarkedSSet.absoluteCartesianEquivalences f.left := by
  let g : S ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from S
  have h := MarkedSSet.isCartesianEquivalence_overMap g hf
  let F := Over.map (MarkedSSet.sharp.map g)
  let eA : MarkedSSet.overPointFunctor.obj A.left ≅ F.obj A :=
    Over.isoMk (Iso.refl _) (MarkedSSet.isTerminalSharpPoint.hom_ext _ _)
  let eB : MarkedSSet.overPointFunctor.obj B.left ≅ F.obj B :=
    Over.isoMk (Iso.refl _) (MarkedSSet.isTerminalSharpPoint.hom_ext _ _)
  have comm : MarkedSSet.overPointFunctor.map f.left ≫ eB.hom = eA.hom ≫ F.map f :=
    Over.OverMorphism.ext (by
      change f.left ≫ 𝟙 _ = 𝟙 _ ≫ f.left
      rw [Category.comp_id, Category.id_comp])
  let W := MarkedSSet.cartesianEquivalences (Δ[0] : SSet.{u})
  exact W.of_postcomp _ _ (MarkedSSet.isCartesianEquivalence_of_isIso eB.hom)
    (comm.symm ▸ W.comp_mem _ _ (MarkedSSet.isCartesianEquivalence_of_isIso eA.hom) h)

/-! ### HTT Corollary 3.3.4.3 -/

/-- The value at the cone point of a diagram `χ : (K◁)↑ ⟶ Cat∞ᵒᵖ`: for a colimit diagram
`p̄` in `Cat∞` this is the colimit `colim(p)` of its restriction. -/
noncomputable abbrev classifierLeftConeApex {K : SSet.{u}}
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj (simplicialLeftCone K) ⟶
      ambientOppositeCatInfinity.{u}) : SmallQuasicategory.{u} :=
  ambientOppositeVertex ((uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
    (SSet.uliftFunctor.{u + 1, u}).map (simplicialLeftConePoint.app K) ≫ χ)

/-- **HTT Corollary 3.3.4.3, the printed proof.** Let `q : X ⟶ K` be a Cartesian fibration
classified by `χ₀ : K↑ ⟶ Cat∞ᵒᵖ` (a diagram `p : Kᵒᵖ ⟶ Cat∞`), and let
`χ : (K◁)↑ ⟶ Cat∞ᵒᵖ` be a colimit of `p` in `Cat∞` (a limit diagram in `Cat∞ᵒᵖ` whose
restriction to `K↑` is homotopic to `χ₀`). Then the naturally marked cone-point value
`colim(p)♮` and `X♮` both map by Cartesian equivalences of `Set⁺_Δ` to a common object, namely
`X̄♮` for a Cartesian fibration `X̄ ⟶ K◁` classified by `χ`: the maps are
`colim(p)♮ ≃ X̄_v♮ ⊆ X̄♮` (Lemma 3.3.4.1) and `X♮ ≃ (X̄ ×_{K◁} K)♮ ⊆ X̄♮`
(Proposition 3.3.4.2). -/
theorem exists_cospan_classifiedColimitApex {K X : SSet.{u}} {q : X ⟶ K}
    {χ₀ : (SSet.uliftFunctor.{u + 1, u}).obj K ⟶ ambientOppositeCatInfinity.{u}}
    (hq : ClassifiesCartesianFibration q χ₀)
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj (simplicialLeftCone K) ⟶
      ambientOppositeCatInfinity.{u})
    (hχ : ClassifierLeftConeIsLimit χ)
    (hres : AreHomotopic
      ((SSet.uliftFunctor.{u + 1, u}).map (simplicialLeftConeDiagram.app K) ≫ χ) χ₀) :
    ∃ (Y : MarkedSSet.{u})
      (a : CatInfinityMarkedModel.markedValue (classifierLeftConeApex χ) ⟶ Y)
      (b : MarkedSSet.natural q hq.1 ⟶ Y),
      MarkedSSet.absoluteCartesianEquivalences a ∧ MarkedSSet.absoluteCartesianEquivalences b := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let ι := simplicialLeftConeDiagram.app K
  let v : (Δ[0] : SSet.{u}) ⟶ simplicialLeftCone K := simplicialLeftConePoint.app K
  let W := MarkedSSet.absoluteCartesianEquivalences.{u}
  -- `p̄` classifies a Cartesian fibration `X̄ ⟶ K◁`.
  obtain ⟨Xb, p, hp⟩ := exists_small_classifiesCartesianFibration χ
  have hpC : IsCartesianFibration p := hp.1
  -- The restriction `X̄ ×_{K◁} K ⊆ X̄` is a Cartesian equivalence (Proposition 3.3.4.2).
  let hpbK := IsPullback.of_hasPullback p ι
  have hcK : W (MarkedSSet.naturalBaseChangeMap hpbK hpC) :=
    (classifierLeftConeIsLimit_iff_absoluteCartesianEquivalences_leftConeRestriction
      p hpC χ hp).1 hχ
  -- `X` and `X̄ ×_{K◁} K` are both classified by `χ₀`, hence equivalent over `K`.
  have hq' : ClassifiesCartesianFibration (pullback.snd p ι) χ₀ :=
    (hp.of_isPullback hpbK).of_areHomotopic hres
  have hsnd : IsCartesianFibration (pullback.snd ambientUniversalProjection.{u}.hom χ₀) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ χ₀)
      isCartesianFibration_ambientUniversalProjection
  have hEqL : CartesianFibrationsEquivalent (L.map q) (L.map (pullback.snd p ι)) :=
    CartesianFibrationsEquivalent.trans hq.2
      (CartesianFibrationsEquivalent.symm (isCartesianFibration_uliftFunctor_map hq'.1) hsnd hq'.2)
  obtain ⟨h, hh, hhcart, hhcat⟩ := CartesianFibrationsEquivalent.of_uliftFunctor_map hEqL
  let m := (MarkedSSet.naturalOverHomEquiv hq.1 hq'.1).symm ⟨Over.homMk h hh, hhcart⟩
  have hm : MarkedSSet.IsCartesianEquivalence m :=
    ((cartesianFibrationEquivalence_tfae hq.1 hq'.1 h hh hhcart).out 1 3).1 hhcat
  have hmA : W m.left := MarkedSSet.absoluteCartesianEquivalences_left_of_isCartesianEquivalence hm
  -- The fiber `X̄_v ⊆ X̄` over the cone point is a Cartesian equivalence (Lemma 3.3.4.1).
  have hcof : IsLeftCofinal v :=
    isLeftCofinal_of_leftAnodyne (leftAnodyneExtensions_simplicialJoinInl_point K)
  let hpbv := IsPullback.of_hasPullback p v
  have hcv : W (MarkedSSet.naturalBaseChangeMap hpbv hpC) :=
    MarkedSSet.absoluteCartesianEquivalences_naturalBaseChangeMap_of_isLeftCofinal hpbv hpC hcof
  -- The cone-point value is equivalent to the fiber `X̄_v`.
  obtain ⟨f, hf⟩ := hp.exists_fiber_equivalence_vertex v
  let C := classifierLeftConeApex χ
  let : C.1.Quasicategory := C.2
  have hsv : IsCartesianFibration (pullback.snd p v) := isCartesianFibration_of_isPullback hpbv hpC
  let : InnerFibration (pullback.snd p v) := hsv.1
  let : (pullback p v).Quasicategory := SSet.quasicategory_of_innerFibration (pullback.snd p v)
  have hsnd_v : pullback.snd p v = stdSimplex.isTerminalObj₀.from (pullback p v) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  let a₀ : CatInfinityMarkedModel.markedValue C ⟶ MarkedSSet.natural (pullback.snd p v) hsv :=
    { hom := f
      map_mem := fun {e} he ↦ by
        have h1 := MarkedSSet.comp_mem_naturalOverPoint f he
        change IsCartesianEdge (stdSimplex.isTerminalObj₀.from (pullback p v)) (e ≫ f) at h1
        change IsCartesianEdge (pullback.snd p v) (e ≫ f)
        rwa [hsnd_v] }
  have ha₀ : W a₀ :=
    (MarkedSSet.absoluteCartesianEquivalences_naturalPoint_iff
      (MarkedSSet.isCartesianFibration_toPoint C.1) hsv
      (Over.homMk a₀ (MarkedSSet.isTerminalSharpPoint.hom_ext _ _))).2 hf
  exact ⟨MarkedSSet.natural p hpC, a₀ ≫ MarkedSSet.naturalBaseChangeMap hpbv hpC,
    m.left ≫ MarkedSSet.naturalBaseChangeMap hpbK hpC, W.comp_mem _ _ ha₀ hcv,
    W.comp_mem _ _ hmA hcK⟩

/-- **HTT Corollary 3.3.4.3.** Let `p : Kᵒᵖ ⟶ Cat∞` be a diagram, given as
`χ₀ : K↑ ⟶ Cat∞ᵒᵖ`, classifying a Cartesian fibration `q : X ⟶ K`, and let
`χ : (K◁)↑ ⟶ Cat∞ᵒᵖ` be a colimit of `p` (a limit diagram in `Cat∞ᵒᵖ` restricting to `χ₀`
up to homotopy). Then `colim(p) ≃ X♮` in the homotopy category: the naturally marked
cone-point value `colim(p)♮` and `X♮` are isomorphic in the localization of `Set⁺_Δ` at the
Cartesian equivalences over the point, which is the homotopy category `hCat∞`. The isomorphism
is induced by the inclusions `X̄_v♮ ⊆ X̄♮ ⊇ X♮` of `exists_cospan_classifiedColimitApex`. -/
theorem nonempty_iso_classifiedColimitApex {K X : SSet.{u}} {q : X ⟶ K}
    {χ₀ : (SSet.uliftFunctor.{u + 1, u}).obj K ⟶ ambientOppositeCatInfinity.{u}}
    (hq : ClassifiesCartesianFibration q χ₀)
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj (simplicialLeftCone K) ⟶
      ambientOppositeCatInfinity.{u})
    (hχ : ClassifierLeftConeIsLimit χ)
    (hres : AreHomotopic
      ((SSet.uliftFunctor.{u + 1, u}).map (simplicialLeftConeDiagram.app K) ≫ χ) χ₀) :
    Nonempty ((MorphismProperty.Q MarkedSSet.absoluteCartesianEquivalences.{u}).obj
        (CatInfinityMarkedModel.markedValue (classifierLeftConeApex χ)) ≅
      (MorphismProperty.Q MarkedSSet.absoluteCartesianEquivalences.{u}).obj
        (MarkedSSet.natural q hq.1)) := by
  obtain ⟨Y, a, b, ha, hb⟩ := exists_cospan_classifiedColimitApex hq χ hχ hres
  let W := MarkedSSet.absoluteCartesianEquivalences.{u}
  exact ⟨Localization.isoOfHom W.Q W a ha ≪≫ (Localization.isoOfHom W.Q W b hb).symm⟩

end HigherToposTheory

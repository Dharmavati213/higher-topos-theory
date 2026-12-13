module

public import HigherToposTheory.Chapter1.RealizationProductProbes
public import HigherToposTheory.Chapter1.CompactlyGeneratedWeakHausdorff
import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda

/-!
# The topology of ordinary simplicial realization

The complement of a realized simplicial subcomplex is detected on each
characteristic simplex by its positive faces. The detector commutes with
simplex operators and so descends to the actual ordinary realization.
The final topology gives compact generation, and the closed realized
diagonal detects equality on compact Hausdorff probes. These give the
compactly generated weakly Hausdorff structure used in
[HTT §1.1.4, p. 19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=37).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet Simplicial Convexity
open scoped Topology

universe u

namespace HigherToposTheory

noncomputable section

variable {X : SSet.{u}}

private def outsideOnChart (A : X.Subcomplex) {m : SimplexCategory} (x : X.obj (op m))
    (w : StdSimplex ℝ (Fin (m.len + 1))) : Prop :=
  ∃ (k : ℕ) (θ : ⦋k⦌ ⟶ m), X.map θ.op x ∉ A.obj (op ⦋k⦌) ∧
    ∀ j, 0 < w.weights (θ.toOrderHom j)

private theorem isOpen_outsideOnChart (A : X.Subcomplex) {m : SimplexCategory} (x : X.obj (op m)) :
    IsOpen {w | outsideOnChart A x w} := by
  have he : {w | outsideOnChart A x w} =
      ⋃ (k : ℕ) (θ : ⦋k⦌ ⟶ m) (_ : X.map θ.op x ∉ A.obj (op ⦋k⦌)),
        ⋂ j : Fin (k + 1), (fun w : StdSimplex ℝ (Fin (m.len + 1)) => w.weights (θ.toOrderHom j)) ⁻¹'
          Set.Ioi (0 : ℝ) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, Set.mem_Ioi, outsideOnChart, exists_prop]
  rw [he]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun θ => isOpen_iUnion fun _ =>
    isOpen_iInter_of_finite fun j => isOpen_Ioi.preimage (StdSimplex.continuous_weights_apply ℝ (θ.toOrderHom j))

private theorem outsideOnChart_map (A : X.Subcomplex) {r m : SimplexCategory} (f : r ⟶ m)
    (x : X.obj (op m)) (w : StdSimplex ℝ (Fin (r.len + 1))) :
    outsideOnChart A (X.map f.op x) w ↔ outsideOnChart A x (w.map f.toOrderHom) := by
  classical
  have hweights : (w.map f.toOrderHom).weights.support = w.weights.support.image f.toOrderHom := by
    rw [StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg (fun i => w.nonneg i)]
  constructor
  · rintro ⟨k, θ, hA, hp⟩
    refine ⟨k, θ ≫ f, ?_, fun j => ?_⟩
    · rwa [op_comp, Functor.map_comp_apply]
    · apply lt_of_le_of_ne ((w.map f.toOrderHom).nonneg _) (Finsupp.mem_support_iff.mp ?_).symm
      rw [hweights]
      exact Finset.mem_image.mpr ⟨θ.toOrderHom j, Finsupp.mem_support_iff.mpr (ne_of_gt (hp j)), rfl⟩
  · rintro ⟨k, θ, hA, hp⟩
    let S := (w.map f.toOrderHom).weights.support
    have hex (j : S) : ∃ i, f.toOrderHom i = j.val ∧ 0 < w.weights i := by
      have hj : j.val ∈ (w.map f.toOrderHom).weights.support := j.prop
      rw [hweights] at hj
      obtain ⟨i, hi, hfi⟩ := Finset.mem_image.mp hj
      exact ⟨i, hfi, lt_of_le_of_ne (w.nonneg i) (Finsupp.mem_support_iff.mp hi).symm⟩
    choose pick hpick hpos using hex
    have hmono : Monotone pick := by
      intro i j hij
      by_contra h
      have hh := f.toOrderHom.monotone (le_of_lt (lt_of_not_ge h))
      rw [hpick, hpick] at hh
      exact h (le_of_eq (congrArg pick (Subtype.ext (le_antisymm hij hh))))
    let s : Fin (k + 1) →o S := ⟨fun j => ⟨θ.toOrderHom j, Finsupp.mem_support_iff.mpr (ne_of_gt (hp j))⟩,
      fun _ _ h => θ.toOrderHom.monotone h⟩
    let a : ⦋k⦌ ⟶ r := SimplexCategory.Hom.mk ⟨fun j => pick (s j), hmono.comp s.monotone⟩
    have ha : a ≫ f = θ := by
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext j
      exact hpick (s j)
    refine ⟨k, a, ?_, fun j => hpos (s j)⟩
    rwa [← Functor.map_comp_apply, ← op_comp, ha]

private abbrev OpenTruth := ULift.{u} Prop

private def trueLocus : Set OpenTruth.{u} := {p | p.down}

private abbrev openTruthSpace : TopCat.{u} := TopCat.of OpenTruth.{u}

private theorem isOpen_trueLocus : IsOpen trueLocus.{u} := by
  have h : trueLocus.{u} = ULift.down ⁻¹' ({True} : Set Prop) := by
    ext t
    simp [trueLocus]
  rw [h]
  exact isOpen_singleton_true.preimage continuous_uliftDown

private def chartDetector (A : X.Subcomplex) {m : SimplexCategory} (x : X.obj (op m)) :
    C(StdSimplex ℝ (Fin (m.len + 1)), openTruthSpace.{u}) :=
  ⟨fun w => ULift.up (outsideOnChart A x w),
    continuous_uliftUp.comp (continuous_Prop.mpr (isOpen_outsideOnChart A x))⟩

private def singularOutside (A : X.Subcomplex) : X ⟶ TopCat.toSSet.obj openTruthSpace.{u} where
  app m := ↾fun x => (TopCat.toSSetObjEquiv _ m).symm (chartDetector A x)
  naturality m r f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply (TopCat.toSSetObjEquiv _ r).injective
    apply ContinuousMap.ext
    intro w
    change TopCat.toSSetObjEquiv _ r ((TopCat.toSSetObjEquiv _ r).symm (chartDetector A (X.map f x))) w =
      TopCat.toSSetObjEquiv _ r ((TopCat.toSSet.obj openTruthSpace.{u}).map f
        ((TopCat.toSSetObjEquiv _ m).symm (chartDetector A x))) w
    have h := TopCat.toSSetObjEquiv_naturality_apply (X := openTruthSpace.{u}) f.unop
      ((TopCat.toSSetObjEquiv _ m).symm (chartDetector A x)) w
    change TopCat.toSSetObjEquiv _ r ((TopCat.toSSet.obj openTruthSpace.{u}).map f
      ((TopCat.toSSetObjEquiv _ m).symm (chartDetector A x))) w = _ at h
    rw [Equiv.apply_symm_apply] at h
    rw [Equiv.apply_symm_apply, h]
    exact congrArg ULift.up (propext (outsideOnChart_map A f.unop x w))

private def realizedOutside (A : X.Subcomplex) : |X| ⟶ openTruthSpace.{u} :=
  (sSetTopAdj.homEquiv _ _).symm (singularOutside A)

private theorem realizedOutside_realizationPoint (A : X.Subcomplex) {m : ℕ} (x : X _⦋m⦌)
    (w : StdSimplex ℝ (Fin (m + 1))) :
    realizedOutside A (realizationPoint x w) ∈ trueLocus ↔ outsideOnChart A x w := by
  change (realizedOutside A (realizationPoint x w)).down ↔ _
  rw [realizationPoint_homEquiv_apply, realizedOutside, Equiv.apply_symm_apply]
  change (TopCat.toSSetObjEquiv _ (op ⦋m⦌) ((TopCat.toSSetObjEquiv _ (op ⦋m⦌)).symm
    (chartDetector A x)) w).down ↔ _
  rw [Equiv.apply_symm_apply]
  rfl

private theorem support_nonempty {m : ℕ} (w : StdSimplex ℝ (Fin (m + 1))) : w.weights.support.Nonempty := by
  by_contra h
  have he := Finset.not_nonempty_iff_eq_empty.mp h
  have ht := w.total
  rw [Finsupp.sum, he, Finset.sum_empty] at ht
  exact zero_ne_one ht

private theorem range_of_not_outsideOnChart (A : X.Subcomplex) {m : ℕ} (x : X _⦋m⦌)
    (w : StdSimplex ℝ (Fin (m + 1))) (h : ¬ outsideOnChart A x w) :
    realizationPoint x w ∈ Set.range (toTop.map A.ι) := by
  let S := w.weights.support
  have hS : S.Nonempty := support_nonempty w
  let k := S.card - 1
  let e := S.orderIsoOfFin (show S.card = k + 1 by dsimp [k]; have := Finset.card_pos.mpr hS; omega)
  let θ : ⦋k⦌ ⟶ ⦋m⦌ := SimplexCategory.Hom.mk ⟨fun j => (e j).val, fun _ _ hj => e.monotone hj⟩
  have hpos (j : Fin (k + 1)) : 0 < w.weights (θ.toOrderHom j) :=
    lt_of_le_of_ne (w.nonneg _) (Finsupp.mem_support_iff.mp (e j).prop).symm
  have hA : X.map θ.op x ∈ A.obj (op ⦋k⦌) := by
    by_contra hx
    exact h ⟨k, θ, hx, hpos⟩
  obtain ⟨w', hw⟩ := (StdSimplex.mem_range_map_iff θ.toOrderHom w).mpr (by
    intro j hj
    by_contra hne
    let a : S := ⟨j, Finsupp.mem_support_iff.mpr hne⟩
    exact hj ⟨e.symm a, congrArg Subtype.val (e.apply_symm_apply a)⟩)
  let y : (A : SSet.{u}) _⦋k⦌ := ⟨X.map θ.op x, hA⟩
  refine ⟨realizationPoint y w', ?_⟩
  rw [realizationPoint_naturality]
  change realizationPoint (X.map θ.op x) w' = _
  rw [realizationPoint_map, hw]

/-- The image of a simplicial subcomplex in the actual ordinary realization is closed. -/
theorem isClosed_range_realization_subcomplex (A : X.Subcomplex) : IsClosed (Set.range (toTop.map A.ι)) := by
  have he : Set.range (toTop.map A.ι) = (realizedOutside A ⁻¹' trueLocus)ᶜ := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨m, x, w, rfl⟩ := exists_realizationPoint a
      rw [realizationPoint_naturality, Set.mem_compl_iff, Set.mem_preimage, realizedOutside_realizationPoint]
      rintro ⟨k, θ, hA, _⟩
      exact hA (A.map θ.op x.prop)
    · intro hz
      obtain ⟨m, x, w, rfl⟩ := exists_realizationPoint z
      rw [Set.mem_compl_iff, Set.mem_preimage, realizedOutside_realizationPoint] at hz
      exact range_of_not_outsideOnChart A x w hz
  rw [he]
  exact (isOpen_trueLocus.preimage (realizedOutside A).hom.continuous).isClosed_compl

/-- Ordinary realization is compactly generated because its topology is
final with respect to the compact Hausdorff characteristic simplices. -/
theorem compactlyGenerated_realization (X : SSet.{u}) : UCompactlyGeneratedSpace.{u} |X| := by
  apply uCompactlyGeneratedSpace_of_isClosed
  intro s hs
  apply (TopCat.isClosed_iff_of_isColimit _ (isColimitOfPreserves toTop (denseAtUliftYoneda X)) s).mpr
  intro j
  let : CompactSpace |(Δ[j.left.len] : SSet.{u})| := compactSpace_realization _
  have : T2Space (StdSimplex ℝ (Fin (j.left.len + 1))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  let : T2Space |(Δ[j.left.len] : SSet.{u})| := j.left.toTopHomeo.symm.t2Space
  exact hs (CompHaus.of |(Δ[j.left.len] : SSet.{u})|) (toTop.map j.hom).hom

private def realizationDiagonal (X : SSet.{u}) : X ⟶ X ⊗ X := lift (𝟙 X) (𝟙 X)

private theorem realizationDiagonal_comp (X : SSet.{u}) (z : |X|) :
    prodComparison toTop X X (toTop.map (realizationDiagonal X) z) = (z, z) := by
  change (toTop.map (fst X X) (toTop.map (realizationDiagonal X) z),
    toTop.map (snd X X) (toTop.map (realizationDiagonal X) z)) = _
  rw [← toTop.map_comp_apply, ← toTop.map_comp_apply, realizationDiagonal, lift_fst, lift_snd, toTop.map_id]
  rfl

private theorem isClosed_range_realizationDiagonal (X : SSet.{u}) :
    IsClosed (Set.range (toTop.map (realizationDiagonal X))) := by
  let f := realizationDiagonal X
  have : Mono f := mono_of_mono_fac (lift_fst (𝟙 X) (𝟙 X) : f ≫ fst X X = 𝟙 X)
  let A := Subcomplex.range f
  have h (z : |X|) : toTop.map A.ι (toTop.map (Subcomplex.toRange f) z) = toTop.map f z := by
    rw [← toTop.map_comp_apply, Subcomplex.toRange_ι]
  have he : Set.range (toTop.map f) = Set.range (toTop.map A.ι) := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, h z⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨t, rfl⟩ := (ConcreteCategory.bijective_of_isIso (toTop.map (Subcomplex.toRange f))).2 z
      exact ⟨t, (h t).symm⟩
  exact he.symm ▸ isClosed_range_realization_subcomplex A

/-- The equality locus of two maps from a locally compact probe into an
actual simplicial realization is closed. -/
theorem isClosed_eq_realization_compactProbe {P : TopCat.{u}} [LocallyCompactSpace P]
    (f g : C(P, |X|)) : IsClosed {z | f z = g z} := by
  let p : P ⟶ toTop.obj X ⊗ toTop.obj X := TopCat.ofHom (f.prodMk g)
  obtain ⟨a, ha⟩ := (bijective_prodComparison_probe X X P).2 p
  have h (z : P) : prodComparison toTop X X (a z) = (f z, g z) := ConcreteCategory.congr_hom ha z
  have he : {z | f z = g z} = a ⁻¹' Set.range (toTop.map (realizationDiagonal X)) := by
    ext z
    constructor
    · intro hz
      refine ⟨f z, (bijective_prodComparison_toTop X X).1 ?_⟩
      rw [realizationDiagonal_comp, h, hz]
    · rintro ⟨t, ht⟩
      have heq := h z
      rw [← ht, realizationDiagonal_comp] at heq
      exact (congrArg Prod.fst heq).symm.trans (congrArg Prod.snd heq)
  rw [he]
  exact (isClosed_range_realizationDiagonal X).preimage a.hom.continuous

/-- Every ordinary simplicial realization is weakly Hausdorff. -/
theorem isWeakHausdorff_realization (X : SSet.{u}) : IsWeakHausdorff |X| := by
  let := compactlyGenerated_realization X
  intro K f
  apply UCompactlyGeneratedSpace.isClosed
  intro L g
  let P := TopCat.of (K × L)
  let a : C(P, |X|) := f.comp ⟨Prod.fst, continuous_fst⟩
  let b : C(P, |X|) := g.comp ⟨Prod.snd, continuous_snd⟩
  let E : Set (K × L) := {p | f p.1 = g p.2}
  have hc : IsClosed E := isClosed_eq_realization_compactProbe a b
  have hcompact := hc.isCompact.image (continuous_snd : Continuous (Prod.snd : K × L → L))
  have he : Prod.snd '' E = g ⁻¹' Set.range f := by
    ext z
    constructor
    · rintro ⟨⟨x, y⟩, hxy, rfl⟩
      exact ⟨x, hxy⟩
    · rintro ⟨x, hx⟩
      exact ⟨(x, z), hx, rfl⟩
  rw [← he]
  exact hcompact.isClosed

end

end HigherToposTheory

module

public import HigherToposTheory.Chapter5.CartesianParametrizedOvercategories
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherToposTheory.Chapter2.CartesianFiberSequences
public import HigherToposTheory.Chapter2.ArrowBifibrations
public import HigherToposTheory.Chapter4.FatOvercategory
import all HigherToposTheory.Chapter5.CartesianParametrizedOvercategories
import HigherToposTheory.Chapter3.MarkedFinalFiberExtension
import HigherToposTheory.Chapter3.MarkedStrongHomotopy
import LeanFormalizations.InfinityCosmos.LeibnizCotensor
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import LeanFormalizations.Quasicategories.CoherentCylinder
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Associated functors on relative overcategories

HTT Lemma 5.2.5.5 (April 9, 2017, printed pp. 357–358,
[PDF pp. 375–376](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=375)).

The literal endpoint fibers are identified with the fat overcategories of the
restricted diagrams. For the comparison of functors, the original Cartesian
cylinder and the given diagram give families of Cartesian sections with the
same final evaluation. This evaluation is a trivial Kan fibration, so the
families are coherently homotopic over the final diagram. Extending that
homotopy to its universal fat cone gives a Cartesian cylinder in the actual
relative overcategory. Restricting coherent cones to either endpoint of the
resulting equivalence of diagrams is a trivial Kan fibration. Its two
restrictions give the diagram change and the asserted homotopy of functors.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

namespace AssociatedRelativeOvercategory

noncomputable section

private abbrev I : SSet.{u} := Δ[1]

/-- The projection of the relative overcategory of an interval diagram through its free vertex. -/
abbrev projection {K M : SSet.{u}} (q : M ⟶ (Δ[1] : SSet.{u})) (p : K ⊗ Δ[1] ⟶ M) :
    ParametrizedFatOvercategory.obj q p ⟶ Δ[1] :=
  ParametrizedFatOvercategory.projection q p ≫ q

open ParametrizedFatOvercategory hiding projection

private def targetIso {K S : SSet.{u}} (p : K ⊗ S ⟶ S) (hp : p = snd K S) :
    overObj (𝟙 S) p ≅ Over.mk (𝟙 S) := by
  let A := overObj (𝟙 S) p
  let hp' : p ≫ 𝟙 S = snd K S := (Category.comp_id _).trans hp
  let eqv := homEquiv (𝟙 S) (𝟙 S) p hp'
  let d : Extensions (𝟙 S) (𝟙 S) p hp' :=
    ⟨Over.mkIdTerminal.from _, Over.mkIdTerminal.hom_ext _ _⟩
  let s := eqv.symm d
  refine ⟨projectionOver (𝟙 S) p, s, ?_, Over.mkIdTerminal.hom_ext _ _⟩
  apply (homEquiv A.hom (𝟙 S) p hp').injective
  exact Subtype.ext (Over.mkIdTerminal.hom_ext _ _)

private theorem isPointwiseCartesian_of_interval {K M : SSet.{u}} {q : M ⟶ I.{u}}
    (hq : IsCartesianFibration q) (p : K ⊗ I ⟶ M)
    (h : ∀ k : K _⦋0⦌, IsCartesianEdge q (lift (SSet.const k) (𝟙 I) ≫ p)) :
    IsPointwiseCartesian q p := by
  apply (isPointwiseCartesian_iff q p).mpr
  intro k t
  rcases stdSimplex_one_edge_cases t with hs | rfl
  · let v := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ t)
    have hv : t = SSet.const v := by
      rw [stdSimplex_edge_eq_of_apply_eq t hs]
      have hVertex : stdSimplex.δ (0 : Fin 2) ≫ t = SSet.const v := by
        rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
      rw [hVertex, SSet.comp_const]
    rw [hv, ← Category.assoc, SSet.const_comp, SSet.const_comp]
    exact hq.isCartesianEdge_const _
  · rw [Category.id_comp]
    exact h k

/-- HTT Lemma 5.2.5.5(1). The map to the interval is Cartesian, with Cartesian edges
detected by the actual free-vertex map. -/
theorem isCartesianFibration_projection {K M : SSet.{u}} {q : M ⟶ (Δ[1] : SSet.{u})}
    (hq : IsCartesianFibration q) (p : K ⊗ Δ[1] ⟶ M) (hp : p ≫ q = snd K Δ[1])
    (h : ∀ k : K _⦋0⦌, IsCartesianEdge q (lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ p)) :
    IsCartesianFibration (projection q p) ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ obj q p, IsCartesianEdge (projection q p) e ↔
        IsCartesianEdge q (e ≫ ParametrizedFatOvercategory.projection q p) := by
  let r := 𝟙 I
  let m := map q r p
  let pr := ParametrizedFatOvercategory.projection r (p ≫ q)
  let i := (Over.forget I).mapIso (targetIso (p ≫ q) hp)
  have hipr : i.hom = pr := projectionOver_left _ _
  have hi : IsIso pr := hipr ▸ inferInstanceAs (IsIso i.hom)
  obtain ⟨hm, he⟩ := isCartesianFibration_map hq r p (isPointwiseCartesian_of_interval hq p h)
  let _ : InnerFibration m := hm.innerFibration
  have hprojection : m ≫ pr = ParametrizedFatOvercategory.projection (q ≫ r) p ≫ q :=
    map_projection q r p
  have hbase := hprojection ▸ isCartesianFibration_comp hm (isCartesianFibration_of_isIso pr)
  have hdetect (e : I.{u} ⟶ obj (q ≫ r) p) :
      IsCartesianEdge (ParametrizedFatOvercategory.projection (q ≫ r) p ≫ q) e ↔
        IsCartesianEdge q (e ≫ ParametrizedFatOvercategory.projection (q ≫ r) p) := by
    rw [← hprojection, ← he]
    exact ⟨fun hc ↦ isCartesianEdge_of_isCartesianEdge_comp m pr e
        (isCartesianEdge_of_isIso pr (e ≫ m)) hc,
      fun hc ↦ isCartesianEdge_comp m pr e hc (isCartesianEdge_of_isIso pr (e ≫ m))⟩
  let target (t : M ⟶ I) : Prop := IsCartesianFibration (ParametrizedFatOvercategory.projection t p ≫ q) ∧
    ∀ e : (Δ[1] : SSet.{u}) ⟶ obj t p,
      IsCartesianEdge (ParametrizedFatOvercategory.projection t p ≫ q) e ↔
        IsCartesianEdge q (e ≫ ParametrizedFatOvercategory.projection t p)
  exact Eq.mp (congrArg target (Category.comp_id q)) (show target (q ≫ r) from ⟨hbase, hdetect⟩)

/-! ### The actual endpoint fibers -/

private abbrev vertex (i : Fin 2) : (Δ[0] : SSet.{u}) ⟶ I :=
  SSet.const (stdSimplex.obj₀Equiv.symm i)

private abbrev constantColor (T : SSet.{u}) (i : Fin 2) : T ⟶ I :=
  SSet.const (stdSimplex.obj₀Equiv.symm i)

/-- The prescribed diagram on the literal endpoint pullback. -/
def endpointDiagram {K M : SSet.{u}} {q : M ⟶ (Δ[1] : SSet.{u})}
    (p : K ⊗ Δ[1] ⟶ M) (hp : p ≫ q = snd K Δ[1]) (i : Fin 2) :
    K ⟶ correspondenceFiber q i :=
  pullback.lift ((lift (𝟙 K) (constantColor K i)) ≫ p) (stdSimplex.isTerminalObj₀.from K)
    (by rw [Category.assoc, hp, lift_snd, SSet.comp_const])

@[reassoc (attr := simp)]
theorem endpointDiagram_fst {K M : SSet.{u}} {q : M ⟶ (Δ[1] : SSet.{u})}
    (p : K ⊗ Δ[1] ⟶ M) (hp : p ≫ q = snd K Δ[1]) (i : Fin 2) :
    endpointDiagram p hp i ≫ pullback.fst _ _ =
      lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ p := by
  simp only [endpointDiagram, pullback.lift_fst]

private abbrev fiberProbe (Z : SSet.{u}) (i : Fin 2) : Over I :=
  Over.mk (constantColor Z i)

private abbrev fixedProbe (K : SSet.{u}) : Over I := productOver K I

private def fiberPairsIso (Z K : SSet.{u}) (i : Fin 2) :
    RelativeFatJoin.pairs (fiberProbe Z i) (fixedProbe K) ≅ Z ⊗ K where
  hom := lift (RelativeFatJoin.first _ _) (RelativeFatJoin.second _ _ ≫ fst K I)
  inv := pullback.lift (fst Z K) (lift (snd Z K) (constantColor (Z ⊗ K) i)) (by
    change fst Z K ≫ constantColor Z i = _ ≫ snd K I
    rw [lift_snd, SSet.comp_const])
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      exact lift_fst _ _
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [lift_fst, Category.assoc, lift_snd]
      · simp only [lift_snd, Category.assoc, SSet.comp_const]
        exact (SSet.comp_const _ _).symm.trans
          (pullback.condition (f := (fiberProbe Z i).hom) (g := (fixedProbe K).hom))
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, RelativeFatJoin.first, pullback.lift_fst,
        Category.id_comp]
    · rw [Category.assoc, Category.id_comp]
      let h : (fst Z K) ≫ (fiberProbe Z i).hom =
          lift (snd Z K) (constantColor (Z ⊗ K) i) ≫ (fixedProbe K).hom :=
        (SSet.comp_const _ _).trans (lift_snd _ _).symm
      let inv := pullback.lift (fst Z K) (lift (snd Z K) (constantColor (Z ⊗ K) i)) h
      change inv ≫ (_ ≫ snd Z K) = _
      trans inv ≫ (RelativeFatJoin.second (fiberProbe Z i) (fixedProbe K) ≫ fst K I)
      · exact congrArg (inv ≫ ·) (lift_snd _ _)
      rw [← Category.assoc]
      exact (congrArg (· ≫ fst K I) (pullback.lift_snd ..)).trans (lift_fst _ _)

@[reassoc (attr := simp)]
private theorem fiberPairsIso_hom_fst (Z K : SSet.{u}) (i : Fin 2) :
    (fiberPairsIso Z K i).hom ≫ fst Z K = RelativeFatJoin.first (fiberProbe Z i) (fixedProbe K) :=
  lift_fst _ _

@[reassoc (attr := simp)]
private theorem fiberPairsIso_hom_snd_face (Z K : SSet.{u}) (i : Fin 2) :
    (fiberPairsIso Z K i).hom ≫ snd Z K ≫ lift (𝟙 K) (constantColor K i) =
      RelativeFatJoin.second (fiberProbe Z i) (fixedProbe K) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, Category.comp_id, fiberPairsIso, lift_snd]
  · simp only [Category.assoc, lift_snd, SSet.comp_const]
    exact (SSet.comp_const _ _).symm.trans
      (pullback.condition (f := (fiberProbe Z i).hom) (g := (fixedProbe K).hom))

@[reassoc (attr := simp)]
private theorem fiberPairsIso_inv_first (Z K : SSet.{u}) (i : Fin 2) :
    (fiberPairsIso Z K i).inv ≫ RelativeFatJoin.first (fiberProbe Z i) (fixedProbe K) = fst Z K :=
  pullback.lift_fst ..

@[reassoc (attr := simp)]
private theorem fiberPairsIso_inv_second (Z K : SSet.{u}) (i : Fin 2) :
    (fiberPairsIso Z K i).inv ≫ RelativeFatJoin.second (fiberProbe Z i) (fixedProbe K) =
      snd Z K ≫ lift (𝟙 K) (constantColor K i) := by
  rw [fiberPairsIso, pullback.lift_snd]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, Category.comp_id]
  · rw [lift_snd, Category.assoc, lift_snd, SSet.comp_const]

/-- Include the three pieces of the absolute fat join at the given endpoint. -/
private def endpointJoin (Z K : SSet.{u}) (i : Fin 2) :
    fatJoin Z K ⟶ RelativeFatJoin.carrier (fiberProbe Z i) (fixedProbe K) :=
  fatJoin.desc (RelativeFatJoin.inl (fiberProbe Z i) (fixedProbe K))
    ((fiberPairsIso Z K i).inv ▷ I ≫ RelativeFatJoin.middle _ _)
    (lift (𝟙 K) (constantColor K i) ≫ RelativeFatJoin.inr (fiberProbe Z i) (fixedProbe K))
    (by rw [SSet.ι₀_comp_assoc, RelativeFatJoin.ι₀_middle, fiberPairsIso_inv_first_assoc])
    (by rw [SSet.ι₁_comp_assoc, RelativeFatJoin.ι₁_middle, fiberPairsIso_inv_second_assoc])

@[reassoc (attr := simp)]
private theorem inl_endpointJoin (Z K : SSet.{u}) (i : Fin 2) :
    fatJoinInl Z K ≫ endpointJoin Z K i = RelativeFatJoin.inl (fiberProbe Z i) (fixedProbe K) := by
  simp [endpointJoin]

@[reassoc (attr := simp)]
private theorem cylinder_endpointJoin (Z K : SSet.{u}) (i : Fin 2) :
    fatJoinCylinder Z K ≫ endpointJoin Z K i =
      (fiberPairsIso Z K i).inv ▷ I ≫ RelativeFatJoin.middle _ _ := by
  simp [endpointJoin]

@[reassoc (attr := simp)]
private theorem inr_endpointJoin (Z K : SSet.{u}) (i : Fin 2) :
    fatJoinInr Z K ≫ endpointJoin Z K i =
      lift (𝟙 K) (constantColor K i) ≫ RelativeFatJoin.inr (fiberProbe Z i) (fixedProbe K) := by
  simp [endpointJoin]

private theorem endpointJoin_projection (Z K : SSet.{u}) (i : Fin 2) :
    endpointJoin Z K i ≫ RelativeFatJoin.projection (fiberProbe Z i) (fixedProbe K) = constantColor (fatJoin Z K) i := by
  apply fatJoin.hom_ext
  · simp [SSet.comp_const, constantColor]
  · simp [SSet.comp_const, RelativeFatJoin.cylinderProjection]
  · simp [SSet.comp_const, constantColor]

private def fiberLift {W M : SSet.{u}} (q : M ⟶ I) (i : Fin 2) (f : W ⟶ M)
    (h : f ≫ q = constantColor W i) : W ⟶ correspondenceFiber q i :=
  pullback.lift f (stdSimplex.isTerminalObj₀.from W) (by rwa [SSet.comp_const])

@[reassoc (attr := simp)]
private theorem fiberLift_fst {W M : SSet.{u}} (q : M ⟶ I) (i : Fin 2) (f : W ⟶ M)
    (h : f ≫ q = constantColor W i) :
    fiberLift q i f h ≫ pullback.fst _ _ = f :=
  pullback.lift_fst ..

private theorem fiberHom_ext {W M : SSet.{u}} {q : M ⟶ I} {i : Fin 2}
    {f g : W ⟶ correspondenceFiber q i} (h : f ≫ pullback.fst _ _ = g ≫ pullback.fst _ _) :
    f = g :=
  pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)

private abbrev AbsoluteExtension {K M : SSet.{u}} {q : M ⟶ I} (p : K ⊗ I ⟶ M)
    (hp : p ≫ q = snd K I) (i : Fin 2) (Z : SSet.{u}) :=
  {f : fatJoin Z K ⟶ correspondenceFiber q i //
    fatJoinInr Z K ≫ f = endpointDiagram p hp i}

private theorem endpointExtension_over {K M : SSet.{u}} {q : M ⟶ I} (p : K ⊗ I ⟶ M)
    (hp : p ≫ q = snd K I) (i : Fin 2) (Z : SSet.{u})
    (d : Extensions (constantColor Z i) q p hp) :
    (endpointJoin Z K i ≫ d.val.left) ≫ q = constantColor (fatJoin Z K) i := by
  rw [Category.assoc, show d.val.left ≫ q = _ from Over.w d.val]
  exact endpointJoin_projection Z K i

private def absoluteExtension {K M : SSet.{u}} {q : M ⟶ I} (p : K ⊗ I ⟶ M)
    (hp : p ≫ q = snd K I) (i : Fin 2) (Z : SSet.{u})
    (d : Extensions (constantColor Z i) q p hp) : AbsoluteExtension p hp i Z := by
  let c := fiberLift q i (endpointJoin Z K i ≫ d.val.left) (endpointExtension_over p hp i Z d)
  refine ⟨c, fiberHom_ext ?_⟩
  have hRight := congrArg (fun f ↦ Over.Hom.left f) d.property
  rw [Category.assoc, fiberLift_fst, inr_endpointJoin_assoc, endpointDiagram_fst]
  exact congrArg (fun f ↦ lift (𝟙 K) (constantColor K i) ≫ f) hRight

@[reassoc (attr := simp)]
private theorem absoluteExtension_fst {K M : SSet.{u}} {q : M ⟶ I} (p : K ⊗ I ⟶ M)
    (hp : p ≫ q = snd K I) (i : Fin 2) (Z : SSet.{u})
    (d : Extensions (constantColor Z i) q p hp) :
    (absoluteExtension p hp i Z d).val ≫ pullback.fst _ _ =
      endpointJoin Z K i ≫ d.val.left :=
  fiberLift_fst _ _ _ (endpointExtension_over p hp i Z d)

private def relativeExtension {K M : SSet.{u}} {q : M ⟶ I} (p : K ⊗ I ⟶ M)
    (hp : p ≫ q = snd K I) (i : Fin 2) (Z : SSet.{u})
    (d : AbsoluteExtension p hp i Z) : Extensions (constantColor Z i) q p hp := by
  let f := d.val ≫ pullback.fst _ _
  have h : f ≫ q = constantColor (fatJoin Z K) i := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
  have hRight : fatJoinInr Z K ≫ f = lift (𝟙 K) (constantColor K i) ≫ p := by
    change fatJoinInr Z K ≫ d.val ≫ pullback.fst _ _ = _
    rw [← Category.assoc, d.property, endpointDiagram_fst]
  let left : fiberProbe Z i ⟶ Over.mk q := Over.homMk (fatJoinInl Z K ≫ f) (by
    change (fatJoinInl Z K ≫ f) ≫ q = constantColor Z i
    rw [Category.assoc, h, SSet.comp_const])
  let middle : RelativeFatJoin.cylinderOver (fiberProbe Z i) (fixedProbe K) ⟶ Over.mk q :=
    Over.homMk ((fiberPairsIso Z K i).hom ▷ I ≫ fatJoinCylinder Z K ≫ f) (by
      change (_ ▷ I ≫ fatJoinCylinder Z K ≫ f) ≫ q = _
      rw [Category.assoc, Category.assoc, h, SSet.comp_const, SSet.comp_const]
      rfl)
  let right : fixedProbe K ⟶ Over.mk q := Over.homMk p hp
  have h₀ : SSet.ι₀ ≫ middle.left = RelativeFatJoin.first _ _ ≫ left.left := by
    simp only [middle, left, Over.homMk_left, SSet.ι₀_comp_assoc, ι₀_fatJoinCylinder_assoc,
      fiberPairsIso_hom_fst_assoc]
  have h₁ : SSet.ι₁ ≫ middle.left = RelativeFatJoin.second _ _ ≫ right.left := by
    simp only [middle, right, Over.homMk_left, SSet.ι₁_comp_assoc,
      ι₁_fatJoinCylinder_assoc, hRight, fiberPairsIso_hom_snd_face_assoc]
  exact ⟨RelativeFatJoin.descOver _ _ left middle right h₀ h₁,
    RelativeFatJoin.inrOver_descOver _ _ left middle right h₀ h₁⟩

private theorem relativeExtension_inl {K M : SSet.{u}} {q : M ⟶ I} (p : K ⊗ I ⟶ M)
    (hp : p ≫ q = snd K I) (i : Fin 2) (Z : SSet.{u}) (d : AbsoluteExtension p hp i Z) :
    RelativeFatJoin.inl (fiberProbe Z i) (fixedProbe K) ≫ (relativeExtension p hp i Z d).val.left =
      fatJoinInl Z K ≫ d.val ≫ pullback.fst _ _ := by
  unfold relativeExtension
  exact congrArg Over.Hom.left (RelativeFatJoin.inlOver_descOver ..)

private theorem relativeExtension_middle {K M : SSet.{u}} {q : M ⟶ I} (p : K ⊗ I ⟶ M)
    (hp : p ≫ q = snd K I) (i : Fin 2) (Z : SSet.{u}) (d : AbsoluteExtension p hp i Z) :
    RelativeFatJoin.middle (fiberProbe Z i) (fixedProbe K) ≫ (relativeExtension p hp i Z d).val.left =
      (fiberPairsIso Z K i).hom ▷ I ≫ fatJoinCylinder Z K ≫ d.val ≫ pullback.fst _ _ := by
  unfold relativeExtension
  exact congrArg Over.Hom.left (RelativeFatJoin.middleOver_descOver ..)

private theorem relativeExtension_inr {K M : SSet.{u}} {q : M ⟶ I} (p : K ⊗ I ⟶ M)
    (hp : p ≫ q = snd K I) (i : Fin 2) (Z : SSet.{u}) (d : AbsoluteExtension p hp i Z) :
    RelativeFatJoin.inr (fiberProbe Z i) (fixedProbe K) ≫ (relativeExtension p hp i Z d).val.left = p :=
  congrArg Over.Hom.left (relativeExtension p hp i Z d).property

private def extensionEquiv {K M : SSet.{u}} {q : M ⟶ I} (p : K ⊗ I ⟶ M)
    (hp : p ≫ q = snd K I) (i : Fin 2) (Z : SSet.{u}) :
    Extensions (constantColor Z i) q p hp ≃ AbsoluteExtension p hp i Z where
  toFun := absoluteExtension p hp i Z
  invFun := relativeExtension p hp i Z
  left_inv d := by
    apply Subtype.ext
    apply Over.OverMorphism.ext
    apply RelativeFatJoin.hom_ext
    · rw [relativeExtension_inl, absoluteExtension_fst, inl_endpointJoin_assoc]
    · rw [relativeExtension_middle, absoluteExtension_fst, cylinder_endpointJoin_assoc,
        ← comp_whiskerRight_assoc,
        Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
    · rw [relativeExtension_inr]
      exact (congrArg Over.Hom.left d.property).symm
  right_inv d := by
    apply Subtype.ext
    apply fiberHom_ext
    change (absoluteExtension p hp i Z (relativeExtension p hp i Z d)).val ≫
      pullback.fst _ _ = d.val ≫ pullback.fst _ _
    rw [absoluteExtension_fst]
    apply fatJoin.hom_ext
    · rw [inl_endpointJoin_assoc, relativeExtension_inl]
    · rw [cylinder_endpointJoin_assoc, relativeExtension_middle, ← comp_whiskerRight_assoc,
        Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
    · rw [inr_endpointJoin_assoc, relativeExtension_inr, ← Category.assoc, d.property,
        endpointDiagram_fst]

private def overProbeEquiv {Z X : SSet.{u}} (r : X ⟶ I) (i : Fin 2) :
    (Z ⟶ correspondenceFiber r i) ≃ (fiberProbe Z i ⟶ Over.mk r) where
  toFun f := Over.homMk (f ≫ pullback.fst _ _) (by
    change (f ≫ pullback.fst _ _) ≫ r = constantColor Z i
    rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const])
  invFun f := fiberLift r i f.left (Over.w f)
  left_inv f := fiberHom_ext (fiberLift_fst ..)
  right_inv f := Over.OverMorphism.ext (fiberLift_fst ..)

private def fiberProbeMap {Z W : SSet.{u}} (f : Z ⟶ W) (i : Fin 2) :
    fiberProbe Z i ⟶ fiberProbe W i :=
  Over.homMk f (SSet.comp_const _ _)

private theorem overProbeEquiv_precomp {Z W X : SSet.{u}} (r : X ⟶ I) (i : Fin 2)
    (f : Z ⟶ W) (g : W ⟶ correspondenceFiber r i) :
    overProbeEquiv r i (f ≫ g) = fiberProbeMap f i ≫ overProbeEquiv r i g := by
  apply Over.OverMorphism.ext
  exact Category.assoc _ _ _

private theorem endpointJoin_precomp {Z W K : SSet.{u}} (f : Z ⟶ W) (i : Fin 2) :
    endpointJoin Z K i ≫ (mapProbe (K := K) (fiberProbeMap f i)).left =
      fatJoin.map f (𝟙 K) ≫ endpointJoin W K i := by
  let pairZ := fiberPairsIso Z K i
  let pairW := fiberPairsIso W K i
  have hPairs : pairZ.inv ≫ probePairsMap (K := K) (fiberProbeMap f i) =
      (f ⊗ₘ 𝟙 K) ≫ pairW.inv := by
    apply pullback.hom_ext
    · rw [Category.assoc, probePairsMap_first, fiberPairsIso_inv_first_assoc,
        Category.assoc, fiberPairsIso_inv_first]
      exact (tensorHom_fst f (𝟙 K)).symm
    · rw [Category.assoc, probePairsMap_second, fiberPairsIso_inv_second,
        Category.assoc, fiberPairsIso_inv_second, tensorHom_snd_assoc, Category.id_comp]
  have hL : RelativeFatJoin.inl (fiberProbe Z i) (fixedProbe K) ≫
      (mapProbe (K := K) (fiberProbeMap f i)).left =
        f ≫ RelativeFatJoin.inl (fiberProbe W i) (fixedProbe K) := by
    exact congrArg Over.Hom.left (RelativeFatJoin.inlOver_descOver ..)
  have hC : RelativeFatJoin.middle (fiberProbe Z i) (fixedProbe K) ≫
      (mapProbe (K := K) (fiberProbeMap f i)).left =
        probePairsMap (K := K) (fiberProbeMap f i) ▷ I ≫
          RelativeFatJoin.middle (fiberProbe W i) (fixedProbe K) := by
    exact congrArg Over.Hom.left (RelativeFatJoin.middleOver_descOver ..)
  have hR : RelativeFatJoin.inr (fiberProbe Z i) (fixedProbe K) ≫
      (mapProbe (K := K) (fiberProbeMap f i)).left =
        RelativeFatJoin.inr (fiberProbe W i) (fixedProbe K) := by
    exact congrArg Over.Hom.left (RelativeFatJoin.inrOver_descOver ..)
  apply fatJoin.hom_ext
  · rw [inl_endpointJoin_assoc, hL, fatJoin.inl_map_assoc, inl_endpointJoin]
  · rw [cylinder_endpointJoin_assoc, hC, ← comp_whiskerRight_assoc, fatJoin.cylinder_map_assoc,
      cylinder_endpointJoin, ← comp_whiskerRight_assoc]
    exact congrArg (fun a ↦ a ▷ I ≫ RelativeFatJoin.middle _ _) hPairs
  · rw [inr_endpointJoin_assoc, hR, fatJoin.inr_map_assoc, Category.id_comp, inr_endpointJoin]

private def endpointHomEquiv {K M : SSet.{u}} {q : M ⟶ I} (p : K ⊗ I ⟶ M)
    (hp : p ≫ q = snd K I) (i : Fin 2) (Z : SSet.{u}) :
    (Z ⟶ correspondenceFiber (projection q p) i) ≃
      (Z ⟶ fatOvercategory (endpointDiagram p hp i)) :=
  (overProbeEquiv (projection q p) i).trans <|
    (homEquiv (constantColor Z i) q p hp).trans <|
      (extensionEquiv p hp i Z).trans (fatOvercategoryHomEquiv _ Z).symm

private theorem endpointHomEquiv_precomp {K M : SSet.{u}} {q : M ⟶ I} (p : K ⊗ I ⟶ M)
    (hp : p ≫ q = snd K I) (i : Fin 2) {Z W : SSet.{u}} (f : Z ⟶ W)
    (g : W ⟶ correspondenceFiber (projection q p) i) :
    endpointHomEquiv p hp i Z (f ≫ g) = f ≫ endpointHomEquiv p hp i W g := by
  apply (fatOvercategoryHomEquiv _ Z).injective
  apply Subtype.ext
  apply fiberHom_ext
  change _ ≫ pullback.fst _ _ = _
  rw [fatOvercategoryHomEquiv_naturality]
  dsimp only [endpointHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
    extensionEquiv, Equiv.coe_fn_mk]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, overProbeEquiv_precomp]
  rw [Category.assoc]
  rw [absoluteExtension_fst, absoluteExtension_fst]
  rw [homEquiv_precomp, Over.comp_left, ← Category.assoc, endpointJoin_precomp, Category.assoc]

/-- The strict endpoint of the relative overcategory is the fat overcategory of the
restriction of the original diagram to that endpoint. -/
def endpointIso {K M : SSet.{u}} {q : M ⟶ (Δ[1] : SSet.{u})} (p : K ⊗ Δ[1] ⟶ M)
    (hp : p ≫ q = snd K Δ[1]) (i : Fin 2) :
    correspondenceFiber (projection q p) i ≅ fatOvercategory (endpointDiagram p hp i) where
  hom := endpointHomEquiv p hp i _ (𝟙 _)
  inv := (endpointHomEquiv p hp i _).symm (𝟙 _)
  hom_inv_id := by
    apply (endpointHomEquiv p hp i _).injective
    rw [endpointHomEquiv_precomp, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← endpointHomEquiv_precomp, Category.comp_id, Equiv.apply_symm_apply]

/-- The endpoint isomorphism identifies the two projections to the original endpoint fiber. -/
theorem endpointIso_projection {K M : SSet.{u}} {q : M ⟶ (Δ[1] : SSet.{u})}
    (p : K ⊗ Δ[1] ⟶ M) (hp : p ≫ q = snd K Δ[1]) (i : Fin 2) :
    (endpointIso p hp i).hom ≫ fatOvercategoryProjection (endpointDiagram p hp i) ≫
        pullback.fst q (SSet.const (stdSimplex.obj₀Equiv.symm i)) =
      pullback.fst (projection q p) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
        ParametrizedFatOvercategory.projection q p := by
  rw [← Category.assoc, fatOvercategoryProjection_homEquiv]
  unfold endpointIso endpointHomEquiv
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, extensionEquiv, Equiv.coe_fn_mk,
    Category.assoc, absoluteExtension_fst, inl_endpointJoin_assoc]
  let f := overProbeEquiv (projection q p) i (𝟙 _)
  have h := congrArg Over.Hom.left (homEquiv_inl _ q p hp f)
  simp only [Over.comp_left, projectionOver_left, RelativeFatJoin.inlOver_left] at h
  exact h.trans (congrArg (· ≫ ParametrizedFatOvercategory.projection q p)
    (Category.id_comp (pullback.fst (projection q p) (vertex i))))

/-! ### Cartesian sections of the actual interval fibration -/

open MarkedSSet
open MorphismProperty MonoidalClosed Opposite

private abbrev sharpInterval : MarkedSSetOver (I : SSet.{u}) :=
  MarkedSSetOver.mk (sharp.obj I) (𝟙 I)

private abbrev markedEndpoint (i : Fin 2) : MarkedSSetOver (I : SSet.{u}) :=
  MarkedSSetOver.mk (flat.obj (Δ[0] : SSet.{u})) (vertex i)

private def markedEndpointInclusion (i : Fin 2) :
    markedEndpoint i ⟶ (sharpInterval : MarkedSSetOver (I : SSet.{u})) :=
  Over.homMk ((flatHomEquiv _ _).symm (vertex i)) (by
    apply MarkedSSet.hom_ext
    exact Category.comp_id _)

private abbrev markedTotal {M : SSet.{u}} {q : M ⟶ I} (hq : IsCartesianFibration q) :=
  MarkedSSetOver.mk (natural q hq) q

private abbrev Sections {M : SSet.{u}} {q : M ⟶ I} (hq : IsCartesianFibration q) : SSet.{u} :=
  flatMapOver sharpInterval (markedTotal hq)

private abbrev SectionsAt {M : SSet.{u}} {q : M ⟶ I} (hq : IsCartesianFibration q)
    (i : Fin 2) : SSet.{u} := flatMapOver (markedEndpoint i) (markedTotal hq)

private def sectionFamily {M T : SSet.{u}} {q : M ⟶ I} (hq : IsCartesianFibration q)
    (f : T ⟶ Sections hq) : T ⊗ I ⟶ M :=
  (flatMapOverEquiv T sharpInterval (markedTotal hq) f).val.hom

private theorem sectionFamily_over {M T : SSet.{u}} {q : M ⟶ I} (hq : IsCartesianFibration q)
    (f : T ⟶ Sections hq) : sectionFamily hq f ≫ q = snd T I := by
  have h := congrArg MarkedSSet.Hom.hom (flatMapOverEquiv T sharpInterval (markedTotal hq) f).property
  change sectionFamily hq f ≫ q = snd T I ≫ 𝟙 I at h
  exact h.trans (Category.comp_id _)

private theorem sectionFamily_cartesian {M T : SSet.{u}} {q : M ⟶ I}
    (hq : IsCartesianFibration q) (f : T ⟶ Sections hq) (x : T _⦋0⦌) :
    IsCartesianEdge q (lift (SSet.const x) (𝟙 I) ≫ sectionFamily hq f) := by
  apply (flatMapOverEquiv T sharpInterval (markedTotal hq) f).val.map_mem
  exact ⟨⟨x, (lift_fst _ _).symm⟩, trivial⟩

private def markedIntervalFamily {M T : SSet.{u}} {q : M ⟶ I}
    (hq : IsCartesianFibration q) (f : T ⊗ I ⟶ M)
    (hf : ∀ (x : T _⦋0⦌), IsCartesianEdge q (lift (SSet.const x) (𝟙 I) ≫ f)) :
    flat.obj T ⊗ sharp.obj I ⟶ natural q hq where
  hom := f
  map_mem {e} he := by
    obtain ⟨x, hx⟩ := he.1
    let t := (e : I ⟶ T ⊗ I) ≫ snd T I
    have he' : (e : I ⟶ T ⊗ I) = lift (SSet.const x) t := by
      apply CartesianMonoidalCategory.hom_ext
      · exact hx.symm.trans (lift_fst _ _).symm
      · exact (lift_snd _ _).symm
    change IsCartesianEdge q ((e : I ⟶ T ⊗ I) ≫ f)
    rw [he']
    rcases stdSimplex_one_edge_cases t with hs | ht
    · let v := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ t)
      have hv : t = SSet.const v := by
        rw [stdSimplex_edge_eq_of_apply_eq t hs]
        have hVertex : stdSimplex.δ (0 : Fin 2) ≫ t = SSet.const v := by
          rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
        rw [hVertex, SSet.comp_const]
      rw [hv]
      let w : (T ⊗ I) _⦋0⦌ := (x, v)
      have hc : lift (SSet.const x : I ⟶ T) (SSet.const v : I ⟶ I) = SSet.const w := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [lift_fst, SSet.const_comp]
          rfl
        · rw [lift_snd, SSet.const_comp]
          rfl
      have hComp := (congrArg (fun a : I ⟶ T ⊗ I ↦ a ≫ f) hc).trans
        (SSet.const_comp w f)
      exact hComp.symm ▸ hq.isCartesianEdge_const _
    · rw [ht]
      exact hf x

private def sectionsOfFamily {M T : SSet.{u}} {q : M ⟶ I}
    (hq : IsCartesianFibration q) (f : T ⊗ I ⟶ M) (hOver : f ≫ q = snd T I)
    (hf : ∀ (x : T _⦋0⦌), IsCartesianEdge q (lift (SSet.const x) (𝟙 I) ≫ f)) :
    T ⟶ Sections hq :=
  (flatMapOverEquiv T sharpInterval (markedTotal hq)).symm ⟨markedIntervalFamily hq f hf, by
    apply MarkedSSet.hom_ext
    exact hOver.trans (Category.comp_id _).symm⟩

private theorem family_sectionsOfFamily {M T : SSet.{u}} {q : M ⟶ I}
    (hq : IsCartesianFibration q) (f : T ⊗ I ⟶ M) (hOver : f ≫ q = snd T I)
    (hf : ∀ (x : T _⦋0⦌), IsCartesianEdge q (lift (SSet.const x) (𝟙 I) ≫ f)) :
    sectionFamily hq (sectionsOfFamily hq f hOver hf) = f := by
  rw [sectionFamily, sectionsOfFamily, Equiv.apply_symm_apply]
  rfl

private theorem family_precomp {M T U : SSet.{u}} {q : M ⟶ I}
    (hq : IsCartesianFibration q) (f : T ⟶ U) (g : U ⟶ Sections hq) :
    sectionFamily hq (f ≫ g) = f ▷ I ≫ sectionFamily hq g := by
  exact congrArg MarkedSSet.Hom.hom
    (flatMapOverEquiv_comp_parameter sharpInterval (markedTotal hq) f g)

private abbrev pointInsertion (T : SSet.{u}) : T ⟶ T ⊗ (Δ[0] : SSet.{u}) :=
  lift (𝟙 T) (stdSimplex.isTerminalObj₀.from T)

private theorem pointInsertion_inv (T : SSet.{u}) :
    fst T (Δ[0] : SSet.{u}) ≫ pointInsertion T = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private abbrev intervalFace (T : SSet.{u}) (i : Fin 2) : T ⟶ T ⊗ I :=
  lift (𝟙 T) (constantColor T i)

@[reassoc (attr := simp)]
private theorem face_natural {Z W : SSet.{u}} (f : Z ⟶ W) (i : Fin 2) :
    intervalFace Z i ≫ f ▷ I = f ≫ intervalFace W i := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [SSet.comp_const, constantColor]

private theorem pointInsertion_vertex (T : SSet.{u}) (i : Fin 2) :
    pointInsertion T ≫ T ◁ vertex i = intervalFace T i := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, whiskerLeft_fst, lift_fst]
  · simp only [Category.assoc, whiskerLeft_snd, lift_snd, SSet.comp_const]

private def sectionAtFamily {M T : SSet.{u}} {q : M ⟶ I} (hq : IsCartesianFibration q)
    (i : Fin 2) (f : T ⟶ SectionsAt hq i) : T ⊗ (Δ[0] : SSet.{u}) ⟶ M :=
  (flatMapOverEquiv T (markedEndpoint i) (markedTotal hq) f).val.hom

private theorem sectionAtFamily_over {M T : SSet.{u}} {q : M ⟶ I} (hq : IsCartesianFibration q)
    (i : Fin 2) (f : T ⟶ SectionsAt hq i) :
    sectionAtFamily hq i f ≫ q = constantColor (T ⊗ Δ[0]) i := by
  have h := congrArg MarkedSSet.Hom.hom
    (flatMapOverEquiv T (markedEndpoint i) (markedTotal hq) f).property
  change sectionAtFamily hq i f ≫ q = snd T Δ[0] ≫ vertex i at h
  exact h.trans (SSet.comp_const _ _)

private def actualEndpointEquiv {M T : SSet.{u}} {q : M ⟶ I}
    (hq : IsCartesianFibration q) (i : Fin 2) :
    (T ⟶ SectionsAt hq i) ≃ (T ⟶ correspondenceFiber q i) where
  toFun f := fiberLift q i (pointInsertion T ≫ sectionAtFamily hq i f) (by
    rw [Category.assoc, sectionAtFamily_over, SSet.comp_const])
  invFun g := (flatMapOverEquiv T (markedEndpoint i) (markedTotal hq)).symm
    ⟨⟨fst T _ ≫ g ≫ pullback.fst _ _, fun {e} h ↦ by
      obtain ⟨x, hx⟩ := h.1
      let edge : I ⟶ T ⊗ (Δ[0] : SSet.{u}) := e
      have hx' : edge ≫ fst T (Δ[0] : SSet.{u}) = SSet.const x := hx.symm
      change IsCartesianEdge q (edge ≫ fst T (Δ[0] : SSet.{u}) ≫ g ≫ pullback.fst _ _)
      rw [← Category.assoc, hx', SSet.const_comp]
      exact hq.isCartesianEdge_const _⟩, by
      apply MarkedSSet.hom_ext
      change (fst T _ ≫ g ≫ pullback.fst _ _) ≫ q = snd T Δ[0] ≫ vertex i
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc,
        ← Category.assoc]
      exact congrArg (· ≫ vertex i) (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  left_inv f := by
    apply (flatMapOverEquiv T (markedEndpoint i) (markedTotal hq)).injective
    apply Subtype.ext
    apply MarkedSSet.hom_ext
    rw [Equiv.apply_symm_apply]
    change fst T _ ≫ fiberLift q i (pointInsertion T ≫ sectionAtFamily hq i f) _ ≫
      pullback.fst _ _ = sectionAtFamily hq i f
    rw [fiberLift_fst, ← Category.assoc, pointInsertion_inv, Category.id_comp]
  right_inv g := by
    apply fiberHom_ext
    rw [fiberLift_fst, sectionAtFamily, Equiv.apply_symm_apply]
    change pointInsertion T ≫ fst T _ ≫ g ≫ pullback.fst _ _ = _
    rw [lift_fst_assoc, Category.id_comp]

private theorem actualEndpointEquiv_fst {M T : SSet.{u}} {q : M ⟶ I} (hq : IsCartesianFibration q)
    (i : Fin 2) (f : T ⟶ SectionsAt hq i) :
    actualEndpointEquiv hq i f ≫ pullback.fst _ _ = pointInsertion T ≫ sectionAtFamily hq i f := by
  exact fiberLift_fst q i (pointInsertion T ≫ sectionAtFamily hq i f) (by
    rw [Category.assoc, sectionAtFamily_over, SSet.comp_const])

private theorem actualEndpointEquiv_precomp {M T U : SSet.{u}} {q : M ⟶ I}
    (hq : IsCartesianFibration q) (i : Fin 2) (f : T ⟶ U) (g : U ⟶ SectionsAt hq i) :
    actualEndpointEquiv hq i (f ≫ g) = f ≫ actualEndpointEquiv hq i g := by
  apply fiberHom_ext
  rw [actualEndpointEquiv_fst, Category.assoc, actualEndpointEquiv_fst]
  have h := congrArg MarkedSSet.Hom.hom
    (flatMapOverEquiv_comp_parameter (markedEndpoint i) (markedTotal hq) f g)
  change sectionAtFamily hq i (f ≫ g) = f ▷ (Δ[0] : SSet.{u}) ≫ sectionAtFamily hq i g at h
  rw [h, ← Category.assoc, ← Category.assoc]
  congr 1

private def actualEndpointIso {M : SSet.{u}} {q : M ⟶ I} (hq : IsCartesianFibration q) (i : Fin 2) :
    SectionsAt hq i ≅ correspondenceFiber q i where
  hom := actualEndpointEquiv hq i (𝟙 _)
  inv := (actualEndpointEquiv hq i).symm (𝟙 _)
  hom_inv_id := by
    apply (actualEndpointEquiv hq i).injective
    rw [actualEndpointEquiv_precomp, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← actualEndpointEquiv_precomp, Category.comp_id, Equiv.apply_symm_apply]

private def sectionEvaluation {M : SSet.{u}} {q : M ⟶ I}
    (hq : IsCartesianFibration q) (i : Fin 2) : Sections hq ⟶ correspondenceFiber q i :=
  flatMapOverPrecomp (markedEndpointInclusion i) (markedTotal hq) ≫ (actualEndpointIso hq i).hom

private theorem sectionEvaluation_fst {M T : SSet.{u}} {q : M ⟶ I}
    (hq : IsCartesianFibration q) (i : Fin 2) (f : T ⟶ Sections hq) :
    f ≫ sectionEvaluation hq i ≫ pullback.fst _ _ = intervalFace T i ≫ sectionFamily hq f := by
  simp only [sectionEvaluation, ← Category.assoc]
  change ((f ≫ _) ≫ actualEndpointEquiv hq i (𝟙 _)) ≫ pullback.fst _ _ = _
  rw [← actualEndpointEquiv_precomp, Category.comp_id]
  rw [actualEndpointEquiv_fst, sectionAtFamily, flatMapOverEquiv_comp_precomp]
  change pointInsertion T ≫ T ◁ vertex i ≫ sectionFamily hq f = _
  rw [← Category.assoc]
  exact congrArg (· ≫ sectionFamily hq f) (pointInsertion_vertex T i)

private theorem sectionEvaluation_final_rlp {M : SSet.{u}} {q : M ⟶ I}
    (hq : IsCartesianFibration q) : (monomorphisms SSet.{u}).rlp (sectionEvaluation hq 1) := by
  apply ((monomorphisms SSet.{u}).rlp).comp_mem
  · rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    exact trivialKanFibrations_flatMapOverPrecomp_natural _ (markedAnodyne_markedFinalVertex 1) hq
  · intro A B j _
    infer_instance

/-- A Cartesian interval correspondence with strict initial fiber has an associated
right functor on its specified target. Final evaluation of Cartesian sections
provides the associated cylinder over that target. -/
theorem exists_associatedRight_of_cartesian {C D : SSet.{u}} (M : IntervalCorrespondence C D)
    [IsIso M.source] (hq : IsCartesianFibration M.projection) :
    ∃ G : D ⟶ C, M.IsAssociatedRight G := by
  have he : trivialKanFibrations (sectionEvaluation hq 1) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact sectionEvaluation_final_rlp hq
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations he
  let t := M.target ≫ s
  let G := t ≫ sectionEvaluation hq 0 ≫ inv M.source
  refine ⟨G, ⟨⟨sectionFamily hq t, sectionFamily_over hq t, ?_, ?_⟩, ?_⟩⟩
  · change intervalFace D 0 ≫ sectionFamily hq t = G ≫ M.sourceInclusion
    rw [← sectionEvaluation_fst]
    dsimp only [G]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  · change intervalFace D 1 ≫ sectionFamily hq t = M.targetInclusion
    rw [← sectionEvaluation_fst]
    dsimp only [t]
    simpa only [Category.assoc, Category.id_comp, IntervalCorrespondence.targetInclusion] using
      congrArg (fun f ↦ M.target ≫ f ≫ pullback.fst _ _) hs
  · exact sectionFamily_cartesian hq t

/-! ### Relative fat cones constructed from parametrized absolute fat cones -/

private abbrev productProbe (T : SSet.{u}) : Over I := productOver T I

private abbrev familyPairs (T K : SSet.{u}) := RelativeFatJoin.pairs (productProbe T) (fixedProbe K)

private def coneCylinder (T K : SSet.{u}) :
    RelativeFatJoin.cylinder (productProbe T) (fixedProbe K) ⟶ (fatJoin T K) ⊗ I :=
  let A := familyPairs T K
  let first := RelativeFatJoin.first (productProbe T) (fixedProbe K)
  let second := RelativeFatJoin.second (productProbe T) (fixedProbe K)
  let v := lift (first ≫ fst T I) (second ≫ fst K I)
  lift ((v ▷ I) ≫ fatJoinCylinder T K) (fst A I ≫ first ≫ snd T I)

@[reassoc (attr := simp)]
private theorem coneCylinder_fst (T K : SSet.{u}) :
    coneCylinder T K ≫ fst (fatJoin T K) I =
      (lift (RelativeFatJoin.first (productProbe T) (fixedProbe K) ≫ fst T I)
        (RelativeFatJoin.second (productProbe T) (fixedProbe K) ≫ fst K I) ▷ I) ≫
      fatJoinCylinder T K := by
  exact lift_fst _ _

@[reassoc (attr := simp)]
private theorem coneCylinder_snd (T K : SSet.{u}) :
    coneCylinder T K ≫ snd (fatJoin T K) I =
      RelativeFatJoin.cylinderProjection (productProbe T) (fixedProbe K) := by
  exact lift_snd _ _

private def familyJoin (T K : SSet.{u}) :
    RelativeFatJoin.carrier (productProbe T) (fixedProbe K) ⟶ (fatJoin T K) ⊗ I :=
  RelativeFatJoin.desc (fatJoinInl T K ▷ I) (coneCylinder T K) (fatJoinInr T K ▷ I)
    (by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, coneCylinder_fst, SSet.ι₀_comp_assoc,
          ι₀_fatJoinCylinder, lift_fst_assoc, Category.assoc (RelativeFatJoin.first _ _) _ _]
        exact (congrArg (RelativeFatJoin.first (productProbe T) (fixedProbe K) ≫ ·)
          (whiskerRight_fst (fatJoinInl T K) I)).symm
      · rw [Category.assoc, coneCylinder_snd, Category.assoc, whiskerRight_snd]
        simp only [RelativeFatJoin.cylinderProjection, SSet.ι₀_fst_assoc]
        rfl)
    (by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, coneCylinder_fst, SSet.ι₁_comp_assoc,
          ι₁_fatJoinCylinder, lift_snd_assoc, Category.assoc (RelativeFatJoin.second _ _) _ _]
        exact (congrArg (RelativeFatJoin.second (productProbe T) (fixedProbe K) ≫ ·)
          (whiskerRight_fst (fatJoinInr T K) I)).symm
      · rw [Category.assoc, coneCylinder_snd, Category.assoc, whiskerRight_snd]
        simp only [RelativeFatJoin.cylinderProjection, SSet.ι₁_fst_assoc]
        exact pullback.condition)

@[reassoc (attr := simp)]
private theorem inl_familyJoin (T K : SSet.{u}) :
    RelativeFatJoin.inl (productProbe T) (fixedProbe K) ≫ familyJoin T K = fatJoinInl T K ▷ I := by
  simp [familyJoin]

@[reassoc (attr := simp)]
private theorem middle_familyJoin (T K : SSet.{u}) :
    RelativeFatJoin.middle (productProbe T) (fixedProbe K) ≫ familyJoin T K = coneCylinder T K := by
  simp [familyJoin]

@[reassoc (attr := simp)]
private theorem inr_familyJoin (T K : SSet.{u}) :
    RelativeFatJoin.inr (productProbe T) (fixedProbe K) ≫ familyJoin T K = fatJoinInr T K ▷ I := by
  simp [familyJoin]

private theorem familyJoin_over (T K : SSet.{u}) :
    familyJoin T K ≫ snd (fatJoin T K) I = RelativeFatJoin.projection (productProbe T) (fixedProbe K) := by
  apply RelativeFatJoin.hom_ext
  · simp only [inl_familyJoin_assoc, whiskerRight_snd, RelativeFatJoin.inl_projection]
    rfl
  · simp only [middle_familyJoin_assoc, coneCylinder_snd, RelativeFatJoin.middle_projection]
  · simp only [inr_familyJoin_assoc, whiskerRight_snd, RelativeFatJoin.inr_projection]
    rfl

private def faceOver (T : SSet.{u}) (i : Fin 2) : fiberProbe T i ⟶ productProbe T :=
  Over.homMk (intervalFace T i) (lift_snd _ _)

private theorem endpointJoin_familyJoin (T K : SSet.{u}) (i : Fin 2) :
    endpointJoin T K i ≫ (mapProbe (K := K) (faceOver T i)).left ≫ familyJoin T K =
      intervalFace (fatJoin T K) i := by
  let j := mapProbe (K := K) (faceOver T i)
  have hL : RelativeFatJoin.inl (fiberProbe T i) (fixedProbe K) ≫ j.left =
      intervalFace T i ≫ RelativeFatJoin.inl (productProbe T) (fixedProbe K) := by
    exact congrArg Over.Hom.left (RelativeFatJoin.inlOver_descOver ..)
  have hR : RelativeFatJoin.inr (fiberProbe T i) (fixedProbe K) ≫ j.left =
      RelativeFatJoin.inr (productProbe T) (fixedProbe K) := by
    exact congrArg Over.Hom.left (RelativeFatJoin.inrOver_descOver ..)
  let pair := probePairsMap (K := K) (faceOver T i)
  have hC : RelativeFatJoin.middle (fiberProbe T i) (fixedProbe K) ≫ j.left =
      pair ▷ I ≫ RelativeFatJoin.middle (productProbe T) (fixedProbe K) := by
    exact congrArg Over.Hom.left (RelativeFatJoin.middleOver_descOver ..)
  change endpointJoin T K i ≫ j.left ≫ familyJoin T K = _
  apply fatJoin.hom_ext
  · rw [inl_endpointJoin_assoc, ← Category.assoc (RelativeFatJoin.inl _ _) j.left,
      hL, Category.assoc, inl_familyJoin]
    exact face_natural (fatJoinInl T K) i
  · rw [cylinder_endpointJoin_assoc, ← Category.assoc (RelativeFatJoin.middle _ _) j.left, hC,
      Category.assoc, middle_familyJoin]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, coneCylinder_fst, lift_fst, Category.comp_id]
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
      suffices h : (fiberPairsIso T K i).inv ≫ pair ≫
        lift (RelativeFatJoin.first (productProbe T) (fixedProbe K) ≫ fst T I)
          (RelativeFatJoin.second (productProbe T) (fixedProbe K) ≫ fst K I) = 𝟙 (T ⊗ K) by
        rw [Category.assoc, h, id_whiskerRight, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, pair, probePairsMap_first_assoc,
          fiberPairsIso_inv_first_assoc, faceOver, Over.homMk_left, intervalFace, Category.id_comp]
        exact Category.comp_id _
      · simp only [Category.assoc, lift_snd, pair, probePairsMap_second_assoc,
          fiberPairsIso_inv_second_assoc, lift_fst, Category.id_comp, Category.comp_id]
    · simp only [Category.assoc, coneCylinder_snd, RelativeFatJoin.cylinderProjection,
        whiskerRight_fst_assoc, pair, probePairsMap_first_assoc, fiberPairsIso_inv_first_assoc,
        faceOver, Over.homMk_left]
      change _ ≫ _ ≫ intervalFace T i ≫ snd T I = _
      rw [lift_snd, SSet.comp_const, SSet.comp_const]
      rfl
  · rw [inr_endpointJoin_assoc, ← Category.assoc (RelativeFatJoin.inr _ _) j.left, hR,
      inr_familyJoin]
    exact face_natural (fatJoinInr T K) i

private def familyExtension {K T M : SSet.{u}} {q : M ⟶ I} (p : K ⊗ I ⟶ M)
    (hp : p ≫ q = snd K I) (F : (fatJoin T K) ⊗ I ⟶ M)
    (hOver : F ≫ q = snd (fatJoin T K) I) (hFixed : fatJoinInr T K ▷ I ≫ F = p) :
    Extensions (snd T I) q p hp :=
  ⟨Over.homMk (familyJoin T K ≫ F) (by
    change (familyJoin T K ≫ F) ≫ q = _
    rw [Category.assoc, hOver]
    exact familyJoin_over T K), Over.OverMorphism.ext (inr_familyJoin_assoc .. |>.trans hFixed)⟩

private abbrev relativeConeOver {K T M : SSet.{u}} {q : M ⟶ I} (p : K ⊗ I ⟶ M)
    (hp : p ≫ q = snd K I) (F : (fatJoin T K) ⊗ I ⟶ M)
    (hOver : F ≫ q = snd (fatJoin T K) I) (hFixed : fatJoinInr T K ▷ I ≫ F = p) :
    productProbe T ⟶ overObj q p :=
  (homEquiv (snd T I) q p hp).symm (familyExtension p hp F hOver hFixed)

private abbrev relativeCone {K T M : SSet.{u}} {q : M ⟶ I} (p : K ⊗ I ⟶ M)
    (hp : p ≫ q = snd K I) (F : (fatJoin T K) ⊗ I ⟶ M)
    (hOver : F ≫ q = snd (fatJoin T K) I) (hFixed : fatJoinInr T K ▷ I ≫ F = p) :
    T ⊗ I ⟶ obj q p :=
  (relativeConeOver p hp F hOver hFixed).left

private theorem relativeCone_over {K T M : SSet.{u}} {q : M ⟶ I} (p : K ⊗ I ⟶ M)
    (hp : p ≫ q = snd K I) (F : (fatJoin T K) ⊗ I ⟶ M)
    (hOver : F ≫ q = snd (fatJoin T K) I) (hFixed : fatJoinInr T K ▷ I ≫ F = p) :
    relativeCone p hp F hOver hFixed ≫ projection q p = snd T I :=
  Over.w _

private theorem relativeCone_projection {K T M : SSet.{u}} {q : M ⟶ I} (p : K ⊗ I ⟶ M)
    (hp : p ≫ q = snd K I) (F : (fatJoin T K) ⊗ I ⟶ M)
    (hOver : F ≫ q = snd (fatJoin T K) I) (hFixed : fatJoinInr T K ▷ I ≫ F = p) :
    relativeCone p hp F hOver hFixed ≫ ParametrizedFatOvercategory.projection q p =
      fatJoinInl T K ▷ I ≫ F := by
  have h := congrArg Over.Hom.left (homEquiv_inl (snd T I) q p hp
    (relativeConeOver p hp F hOver hFixed))
  simp only [relativeConeOver, Equiv.apply_symm_apply, Over.comp_left, RelativeFatJoin.inlOver_left,
    familyExtension, Over.homMk_left, inl_familyJoin_assoc, projectionOver_left] at h
  exact h.symm

private def relativeConeAt {K T M : SSet.{u}} {q : M ⟶ I} (p : K ⊗ I ⟶ M)
    (hp : p ≫ q = snd K I) (F : (fatJoin T K) ⊗ I ⟶ M)
    (hOver : F ≫ q = snd (fatJoin T K) I) (hFixed : fatJoinInr T K ▷ I ≫ F = p) (i : Fin 2) :
    T ⟶ correspondenceFiber (projection q p) i :=
  fiberLift (projection q p) i (intervalFace T i ≫ relativeCone p hp F hOver hFixed) (by
    rw [Category.assoc, relativeCone_over]
    exact lift_snd ..)

private theorem relativeConeAt_fst {K T M : SSet.{u}} {q : M ⟶ I} (p : K ⊗ I ⟶ M)
    (hp : p ≫ q = snd K I) (F : (fatJoin T K) ⊗ I ⟶ M)
    (hOver : F ≫ q = snd (fatJoin T K) I) (hFixed : fatJoinInr T K ▷ I ≫ F = p) (i : Fin 2) :
    relativeConeAt p hp F hOver hFixed i ≫ pullback.fst _ _ =
      intervalFace T i ≫ relativeCone p hp F hOver hFixed :=
  fiberLift_fst ..

private theorem relativeConeAt_eq {K T M : SSet.{u}} {q : M ⟶ I} (p : K ⊗ I ⟶ M)
    (hp : p ≫ q = snd K I) (F : (fatJoin T K) ⊗ I ⟶ M)
    (hOver : F ≫ q = snd (fatJoin T K) I) (hFixed : fatJoinInr T K ▷ I ≫ F = p) (i : Fin 2)
    (f : T ⟶ fatOvercategory (endpointDiagram p hp i))
    (hf : intervalFace (fatJoin T K) i ≫ F =
      (fatOvercategoryHomEquiv (endpointDiagram p hp i) T f).val ≫ pullback.fst _ _) :
    relativeConeAt p hp F hOver hFixed i ≫ (endpointIso p hp i).hom = f := by
  change relativeConeAt p hp F hOver hFixed i ≫ endpointHomEquiv p hp i _ (𝟙 _) = f
  rw [← endpointHomEquiv_precomp, Category.comp_id]
  apply (fatOvercategoryHomEquiv _ T).injective
  apply Subtype.ext
  apply fiberHom_ext
  simp only [endpointHomEquiv, Equiv.trans_apply, extensionEquiv, Equiv.coe_fn_mk,
    Equiv.apply_symm_apply, absoluteExtension_fst]
  have hOverObj :
      (overProbeEquiv (projection q p) i) (relativeConeAt p hp F hOver hFixed i) =
        faceOver T i ≫ relativeConeOver p hp F hOver hFixed := by
    apply Over.OverMorphism.ext
    change relativeConeAt p hp F hOver hFixed i ≫ pullback.fst _ _ = _
    exact relativeConeAt_fst p hp F hOver hFixed i
  rw [hOverObj, homEquiv_precomp, relativeConeOver, Equiv.apply_symm_apply, Over.comp_left]
  change endpointJoin T K i ≫ (mapProbe (K := K) (faceOver T i)).left ≫ familyJoin T K ≫ F = _
  rw [← Category.assoc _ _ F, ← Category.assoc _ _ F, endpointJoin_familyJoin]
  exact hf

/-! ### Changing a diagram through a coherent equivalence -/

private instance mono_fatJoinRight (T K : SSet.{u}) : Mono (fatJoinInr T K) := by
  let _ : Mono (simplicialJoinInr T K) := LeanFormalizations.Quasicategories.mono_inr T K
  exact mono_of_mono_fac (fatJoinInr_comparison T K)

private theorem rlp_fatOvercategoryPostcomp {K X Y : SSet.{u}} (p : K ⟶ X) (q : X ⟶ Y)
    (hq : (monomorphisms SSet.{u}).rlp q) :
    (monomorphisms SSet.{u}).rlp (fatOvercategoryChange p (𝟙 K) q (Category.id_comp _)) := by
  intro A B j hj
  let _ : Mono j := hj
  constructor
  intro f g sq
  let a := fatJoin.map j (𝟙 K)
  have hsq : CommSq (fatOvercategoryHomEquiv p A f).val a q
      (fatOvercategoryHomEquiv (p ≫ q) B g).val := by
    constructor
    have h := congrArg (fun t ↦ (fatOvercategoryHomEquiv (p ≫ q) A t).val) sq.w
    rw [fatOvercategoryHomEquiv_change, fatOvercategoryHomEquiv_naturality,
      fatJoin.map_id, Category.id_comp] at h
    exact h
  have hl := hq a (mono_fatJoin_map j (𝟙 K))
  let _ : hsq.HasLift := hl.sq_hasLift hsq
  have hfixed : fatJoinInr B K ≫ hsq.lift = p := by
    have hInr : fatJoinInr A K ≫ a = fatJoinInr B K := by
      simpa only [a, Category.id_comp] using fatJoin.inr_map j (𝟙 K)
    calc
      fatJoinInr B K ≫ hsq.lift = fatJoinInr A K ≫ a ≫ hsq.lift :=
        (congrArg (· ≫ hsq.lift) hInr.symm).trans (Category.assoc _ _ _)
      _ = p := (congrArg (fatJoinInr A K ≫ ·) hsq.fac_left).trans
        (fatOvercategoryHomEquiv p A f).property
  let result : B ⟶ fatOvercategory p := (fatOvercategoryHomEquiv p B).symm ⟨hsq.lift, hfixed⟩
  have hresult : (fatOvercategoryHomEquiv p B result).val = hsq.lift := by
    dsimp only [result]
    rw [Equiv.apply_symm_apply]
  refine ⟨⟨result, ?_, ?_⟩⟩
  · apply (fatOvercategoryHomEquiv p A).injective
    apply Subtype.ext
    rw [fatOvercategoryHomEquiv_naturality, hresult]
    exact hsq.fac_left
  · apply (fatOvercategoryHomEquiv (p ≫ q) B).injective
    apply Subtype.ext
    rw [fatOvercategoryHomEquiv_change, hresult,
      fatJoin.map_id, Category.id_comp]
    exact hsq.fac_right

private abbrev J : SSet.{u} := coherentIso

private abbrev coherentFace (T : SSet.{u}) (v : (coherentIso : SSet.{u}) _⦋0⦌) :
    T ⟶ T ⊗ J := lift (𝟙 T) (SSet.const v)

@[reassoc (attr := simp)]
private theorem coherentFace_natural {T U : SSet.{u}} (f : T ⟶ U) (v : J.{u} _⦋0⦌) :
    coherentFace T v ≫ f ▷ J = f ≫ coherentFace U v := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [SSet.comp_const]

private def coherentEvaluation (C : SSet.{u}) (v : J.{u} _⦋0⦌) :
    (ihom J).obj C ⟶ C := evalAtVertex v C

private theorem coherentEvaluation_rlp (C : SSet.{u}) [C.Quasicategory] (v : J.{u} _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (coherentEvaluation C v) := by
  let j : (Δ[0] : SSet.{u}) ⟶ J := SSet.const v
  have hj : categoricalAnodyneExtensions j := by
    refine ⟨stdSimplex.isTerminalObj₀.mono_from _, ?_⟩
    apply categoricalEquivalences.of_postcomp j (terminal.from J)
      (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from)
    let _ : IsIso (j ≫ terminal.from J) :=
      isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
    exact categoricalEquivalences.of_isIso _
  let y := stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  have hIso : IsIso (evalAtVertex y C) := by
    refine ⟨⟨curry (snd _ _), ?_, ?_⟩⟩
    · apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, whiskerLeft_snd]
      have hEval : evalAtVertex y C = lift (SSet.const y) (𝟙 _) ≫ uncurry (𝟙 _) := by
        conv_lhs => rw [← Category.id_comp (evalAtVertex y C)]
        exact comp_evalAtVertex y (𝟙 _)
      rw [hEval, ← Category.assoc]
      apply congrArg (· ≫ uncurry (𝟙 _))
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    · rw [comp_evalAtVertex, uncurry_curry, lift_snd]
  have hEq : (pre j).app C ≫ evalAtVertex y C = coherentEvaluation C v := by
    exact pre_eval j y
  rw [← hEq]
  exact ((monomorphisms SSet.{u}).rlp).comp_mem _ _ hj.rlp_pre (by
    intro A B i _
    infer_instance)

private theorem curry_evaluation {T C : SSet.{u}} (H : T ⊗ J ⟶ C) (v : J.{u} _⦋0⦌) :
    curry ((β_ J T).hom ≫ H) ≫ coherentEvaluation C v = coherentFace T v ≫ H := by
  rw [coherentEvaluation, comp_evalAtVertex, uncurry_curry, ← Category.assoc]
  congr 1

private theorem exists_coherentConeExtension {T K X Y : SSet.{u}} {q : X ⟶ Y}
    (hq : (monomorphisms SSet.{u}).rlp q) (b : fatJoin T K ⟶ Y) (u₀ : fatJoin T K ⟶ X)
    (H : K ⊗ J ⟶ X) (hu : u₀ ≫ q = b)
    (hH : H ≫ q = fst K J ≫ fatJoinInr T K ≫ b)
    (h₀ : coherentFace K coherentIso.x₀ ≫ H = fatJoinInr T K ≫ u₀) :
    ∃ P : fatJoin T K ⊗ J ⟶ X, coherentFace (fatJoin T K) coherentIso.x₀ ≫ P = u₀ ∧
      fatJoinInr T K ▷ J ≫ P = H ∧ P ≫ q = fst (fatJoin T K) J ≫ b := by
  let i := fatJoinInr T K
  let j : (Δ[0] : SSet.{u}) ⟶ J := SSet.const coherentIso.x₀
  let _ : Mono j := stdSimplex.isTerminalObj₀.mono_from _
  let Q := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  have h₁ : pointInsertion K ≫ K ◁ j = coherentFace K coherentIso.x₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, whiskerLeft_snd, lift_snd, SSet.comp_const, j]
  have h₂ : pointInsertion (fatJoin T K) ≫ (fatJoin T K) ◁ j =
      coherentFace (fatJoin T K) coherentIso.x₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, whiskerLeft_snd, lift_snd, SSet.comp_const, j]
  have hagree : i ▷ (Δ[0] : SSet.{u}) ≫ fst (fatJoin T K) Δ[0] ≫ u₀ = K ◁ j ≫ H := by
    have _ : IsIso (pointInsertion K) := ⟨fst K _, lift_fst _ _, pointInsertion_inv K⟩
    apply (cancel_epi (pointInsertion K)).1
    rw [← Category.assoc _ (K ◁ j), h₁, h₀, whiskerRight_fst_assoc, ← Category.assoc,
      lift_fst, Category.id_comp]
  let a := Q.isPushout.desc (fst (fatJoin T K) Δ[0] ≫ u₀) H hagree
  have sq : CommSq a Q.ι q (fst (fatJoin T K) J ≫ b) := ⟨by
    apply Q.hom_ext
    · rw [← Category.assoc, Q.isPushout.inl_desc, Category.assoc, hu,
        ← Category.assoc, Q.inl_ι]
      exact (whiskerLeft_fst_assoc (fatJoin T K) j b).symm
    · rw [← Category.assoc, Q.isPushout.inr_desc, ← Category.assoc, Q.inr_ι, hH]
      exact (whiskerRight_fst_assoc i J b).symm⟩
  let _ : Mono Q.ι := SSet.mono_pushoutProduct Q
  let _ := hq Q.ι (monomorphisms.infer_property _)
  have hleft : (fatJoin T K) ◁ j ≫ sq.lift = fst (fatJoin T K) Δ[0] ≫ u₀ := by
    change ((curriedTensor SSet).obj (fatJoin T K)).map j ≫ sq.lift = _
    rw [← Q.inl_ι, Category.assoc, sq.fac_left, Q.isPushout.inl_desc]
  have hright : i ▷ J ≫ sq.lift = H := by
    change ((curriedTensor SSet).map i).app J ≫ sq.lift = _
    rw [← Q.inr_ι, Category.assoc, sq.fac_left, Q.isPushout.inr_desc]
  refine ⟨sq.lift, ?_, hright, sq.fac_right⟩
  rw [← h₂, Category.assoc, hleft, lift_fst_assoc, Category.id_comp]

private theorem coherentFamily_curry_precomp {T U C : SSet.{u}} (f : T ⟶ U)
    (P : U ⊗ J ⟶ C) :
    f ≫ curry ((β_ J U).hom ≫ P) = curry ((β_ J T).hom ≫ f ▷ J ≫ P) := by
  rw [← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc]

/-- The absolute fat overcategory of a coherent family of diagrams, with its actual endpoint
restriction given by postcomposing the represented cone. -/
abbrev coherentDiagram {K C : SSet.{u}} (κ : K ⊗ (coherentIso : SSet.{u}) ⟶ C) :
    K ⟶ (ihom (coherentIso : SSet.{u})).obj C :=
  curry ((β_ coherentIso K).hom ≫ κ)

/-- Restriction of coherent cones to the specified diagram at one endpoint. -/
def coherentSliceRestriction {K C : SSet.{u}}
    (κ : K ⊗ (coherentIso : SSet.{u}) ⟶ C) (v : (coherentIso : SSet.{u}) _⦋0⦌)
    {d : K ⟶ C} (h : lift (𝟙 K) (SSet.const v) ≫ κ = d) :
    fatOvercategory (coherentDiagram κ) ⟶ fatOvercategory d :=
  fatOvercategoryChange (coherentDiagram κ) (𝟙 K) (evalAtVertex v C)
    (by rw [Category.id_comp]; exact (curry_evaluation κ v).trans h)

/-- Restriction evaluates the map represented by each coherent cone at the given endpoint. -/
theorem coherentSliceRestriction_homEquiv {K T C : SSet.{u}}
    (κ : K ⊗ (coherentIso : SSet.{u}) ⟶ C) (v : (coherentIso : SSet.{u}) _⦋0⦌)
    {d : K ⟶ C} (h : lift (𝟙 K) (SSet.const v) ≫ κ = d)
    (x : T ⟶ fatOvercategory (coherentDiagram κ)) :
    (fatOvercategoryHomEquiv d T (x ≫ coherentSliceRestriction κ v h)).val =
      (fatOvercategoryHomEquiv (coherentDiagram κ) T x).val ≫ evalAtVertex v C := by
  rw [coherentSliceRestriction, fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp]

private theorem coherentSliceRestriction_rlp {K C : SSet.{u}} [C.Quasicategory]
    (κ : K ⊗ J ⟶ C) (v : J.{u} _⦋0⦌) {d : K ⟶ C}
    (h : coherentFace K v ≫ κ = d) :
    (monomorphisms SSet.{u}).rlp (coherentSliceRestriction κ v h) := by
  let a := coherentDiagram κ
  let r := coherentEvaluation C v
  have hr (d' : K ⟶ C) (e : a ≫ r = d') :
      (monomorphisms SSet.{u}).rlp
        (fatOvercategoryChange a (𝟙 K) r ((Category.id_comp _).trans e)) := by
    subst d'
    exact rlp_fatOvercategoryPostcomp a r (coherentEvaluation_rlp C v)
  exact hr d ((curry_evaluation κ v).trans h)

private theorem coherentSliceRestriction_value {K T C : SSet.{u}}
    (κ : K ⊗ J ⟶ C) (P : fatJoin T K ⊗ J ⟶ C) (hP : fatJoinInr T K ▷ J ≫ P = κ)
    (v : J.{u} _⦋0⦌) {d : K ⟶ C} (h : coherentFace K v ≫ κ = d) :
    let cone := (fatOvercategoryHomEquiv (coherentDiagram κ) T).symm
      ⟨coherentDiagram P, by
        change fatJoinInr T K ≫ curry ((β_ J (fatJoin T K)).hom ≫ P) = _
        rw [coherentFamily_curry_precomp, hP]⟩
    (fatOvercategoryHomEquiv d T (cone ≫ coherentSliceRestriction κ v h)).val =
      coherentFace (fatJoin T K) v ≫ P := by
  dsimp only
  rw [coherentSliceRestriction_homEquiv, Equiv.apply_symm_apply]
  exact curry_evaluation P v

/-- The associated functor on the actual endpoint overcategories, with its coherent comparison
to the composite of the map induced by G and change along the given diagram. -/
structure AssociatedSliceFunctorResult {K M : SSet.{u}} {q : M ⟶ (Δ[1] : SSet.{u})}
    (p : K ⊗ Δ[1] ⟶ M) (hp : p ≫ q = snd K Δ[1])
    (G : correspondenceFiber q 1 ⟶ correspondenceFiber q 0)
    (α : correspondenceFiber q 1 ⊗ Δ[1] ⟶ M) where
  diagramHomotopy : K ⊗ coherentIso ⟶ correspondenceFiber q 0
  diagramSource : lift (𝟙 K) (SSet.const coherentIso.x₀) ≫ diagramHomotopy =
    endpointDiagram p hp 1 ≫ G
  diagramTarget : lift (𝟙 K) (SSet.const coherentIso.x₁) ≫ diagramHomotopy =
    endpointDiagram p hp 0
  diagramCylinder : (K ⊗ coherentIso) ⊗ Δ[1] ⟶ M
  diagramCylinderOver : diagramCylinder ≫ q = snd _ _
  diagramCylinderInitial : (lift (𝟙 K) (SSet.const coherentIso.x₀) ▷ Δ[1]) ≫ diagramCylinder =
    (endpointDiagram p hp 1 ▷ Δ[1]) ≫ α
  diagramCylinderFinal : (lift (𝟙 K) (SSet.const coherentIso.x₁) ▷ Δ[1]) ≫ diagramCylinder = p
  diagramCylinderSource : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
    diagramCylinder = diagramHomotopy ≫ pullback.fst _ _
  diagramCylinderTarget : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
    diagramCylinder = fst K coherentIso ≫ endpointDiagram p hp 1 ≫ pullback.fst _ _
  diagramCylinderCartesian : ∀ x : (K ⊗ coherentIso) _⦋0⦌,
    IsCartesianEdge q (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ diagramCylinder)
  changeSection : fatOvercategory (endpointDiagram p hp 1 ≫ G) ⟶
    fatOvercategory (coherentDiagram diagramHomotopy)
  changeSection_spec :
    changeSection ≫ coherentSliceRestriction diagramHomotopy coherentIso.x₀ diagramSource = 𝟙 _
  change : fatOvercategory (endpointDiagram p hp 1 ≫ G) ⟶ fatOvercategory (endpointDiagram p hp 0)
  change_spec : changeSection ≫
    coherentSliceRestriction diagramHomotopy coherentIso.x₁ diagramTarget = change
  changeEquivalence : SSet.categoricalEquivalences change
  functor : fatOvercategory (endpointDiagram p hp 1) ⟶ fatOvercategory (endpointDiagram p hp 0)
  cylinder : fatOvercategory (endpointDiagram p hp 1) ⊗ Δ[1] ⟶ obj q p
  cylinderOver : cylinder ≫ projection q p = snd _ _
  cylinderSource : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ cylinder =
    functor ≫ (endpointIso p hp 0).inv ≫ pullback.fst _ _
  cylinderTarget : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ cylinder =
    (endpointIso p hp 1).inv ≫ pullback.fst _ _
  cylinderCartesian : ∀ x : (fatOvercategory (endpointDiagram p hp 1)) _⦋0⦌,
    IsCartesianEdge (projection q p) (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ cylinder)
  functorHomotopy : fatOvercategory (endpointDiagram p hp 1) ⊗ coherentIso ⟶
    fatOvercategory (endpointDiagram p hp 0)
  functorHomotopySource : lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ functorHomotopy =
    fatOvercategoryChange (endpointDiagram p hp 1) (𝟙 K) G (Category.id_comp _) ≫ change
  functorHomotopyTarget : lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ functorHomotopy = functor

/-- HTT Lemma 5.2.5.5(2). The original Cartesian cylinder exhibiting G determines the
associated functor of the relative overcategory up to coherent homotopy. The two endpoint
slices and the composite functor in the comparison use the original diagram. -/
theorem exists_associatedSliceFunctor {K M : SSet.{u}} {q : M ⟶ (Δ[1] : SSet.{u})}
    (hq : IsCartesianFibration q) (p : K ⊗ Δ[1] ⟶ M) (hp : p ≫ q = snd K Δ[1])
    (hCart : ∀ k : K _⦋0⦌, IsCartesianEdge q (lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ p))
    (G : correspondenceFiber q 1 ⟶ correspondenceFiber q 0)
    (α : correspondenceFiber q 1 ⊗ Δ[1] ⟶ M) (hα : α ≫ q = snd _ _)
    (hα₀ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ α =
      G ≫ pullback.fst _ _)
    (hα₁ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ α =
      pullback.fst _ _)
    (hαCart : ∀ x : (correspondenceFiber q 1) _⦋0⦌,
      IsCartesianEdge q (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ α)) :
    Nonempty (AssociatedSliceFunctorResult p hp G α) := by
  let C := correspondenceFiber q 0
  let D := correspondenceFiber q 1
  let _ : InnerFibration q := hq.innerFibration
  let _ : C.Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  let d₀ := endpointDiagram p hp 0
  let d₁ := endpointDiagram p hp 1
  let T := fatOvercategory d₁
  let g := sectionsOfFamily hq p hp hCart
  let a := sectionsOfFamily hq α hα hαCart
  let t := sectionEvaluation hq 1
  let s := sectionEvaluation hq 0
  have ht := sectionEvaluation_final_rlp hq
  have hag : a ≫ t = 𝟙 D := by
    apply fiberHom_ext
    rw [Category.assoc, sectionEvaluation_fst, family_sectionsOfFamily, Category.id_comp]
    exact hα₁
  have has : a ≫ s = G := by
    apply fiberHom_ext
    rw [Category.assoc, sectionEvaluation_fst, family_sectionsOfFamily]
    exact hα₀
  have hgt : g ≫ t = d₁ := by
    apply fiberHom_ext
    rw [Category.assoc, sectionEvaluation_fst, family_sectionsOfFamily, endpointDiagram_fst]
  have hgs : g ≫ s = d₀ := by
    apply fiberHom_ext
    rw [Category.assoc, sectionEvaluation_fst, family_sectionsOfFamily, endpointDiagram_fst]
  obtain ⟨H, hH₀, hH₁, hHt⟩ := SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms ht
    (show (d₁ ≫ a) ≫ t = d₁ by rw [Category.assoc, hag, Category.comp_id]) hgt
  let κ := H ≫ s
  have hκ₀ : coherentFace K coherentIso.x₀ ≫ κ = d₁ ≫ G := by
    change _ ≫ H ≫ s = _
    rw [← Category.assoc, hH₀, Category.assoc, has]
  have hκ₁ : coherentFace K coherentIso.x₁ ≫ κ = d₀ := by
    change _ ≫ H ≫ s = _
    rw [← Category.assoc, hH₁, hgs]
  let b := (fatOvercategoryHomEquiv d₁ T (𝟙 _)).val
  have hb : fatJoinInr T K ≫ b = d₁ := (fatOvercategoryHomEquiv d₁ T (𝟙 _)).property
  obtain ⟨P, hP₀, hPfixed, hPt⟩ := exists_coherentConeExtension ht b (b ≫ a) H
    (by rw [Category.assoc, hag, Category.comp_id])
    (by rw [hHt, hb]) (by rw [hH₀, ← Category.assoc, hb])
  let l := coherentFace (fatJoin T K) coherentIso.x₁ ≫ P
  have hlt : l ≫ t = b := by
    change (coherentFace (fatJoin T K) coherentIso.x₁ ≫ P) ≫ t = b
    rw [Category.assoc, hPt, lift_fst_assoc, Category.id_comp]
  have hlg : fatJoinInr T K ≫ l = g := by
    change fatJoinInr T K ≫ coherentFace (fatJoin T K) coherentIso.x₁ ≫ P = g
    rw [← coherentFace_natural_assoc, hPfixed, hH₁]
  let F := sectionFamily hq l
  have hFover := sectionFamily_over hq l
  have hFfixed : fatJoinInr T K ▷ I ≫ F = p := by
    change fatJoinInr T K ▷ I ≫ sectionFamily hq l = p
    rw [← family_precomp, hlg, family_sectionsOfFamily]
  let Y := P ≫ s
  have hY : fatJoinInr T K ▷ J ≫ Y = κ := by
    change _ ≫ P ≫ s = _
    rw [← Category.assoc, hPfixed]
  let L := fatOvercategory (d₁ ≫ G)
  let W := fatOvercategory (coherentDiagram κ)
  let u₀ : W ⟶ L := coherentSliceRestriction κ coherentIso.x₀ hκ₀
  let u₁ : W ⟶ fatOvercategory d₀ := coherentSliceRestriction κ coherentIso.x₁ hκ₁
  have hu₀ := coherentSliceRestriction_rlp κ coherentIso.x₀ hκ₀
  have hu₁ := coherentSliceRestriction_rlp κ coherentIso.x₁ hκ₁
  obtain ⟨sec, _, hsec, _, _, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms hu₀
  let E := sec ≫ u₁
  have hEqE : SSet.categoricalEquivalences E := by
    apply SSet.categoricalEquivalences.comp_mem
    · apply SSet.categoricalEquivalences.of_postcomp sec u₀
        (SSet.categoricalEquivalence_of_rlp_monomorphisms hu₀)
      rw [hsec]
      exact SSet.categoricalEquivalences.id_mem _
    · exact SSet.categoricalEquivalence_of_rlp_monomorphisms hu₁
  have hc : fatJoinInr T K ≫ coherentDiagram Y = coherentDiagram κ := by
    change fatJoinInr T K ≫ curry ((β_ J (fatJoin T K)).hom ≫ Y) = _
    rw [coherentFamily_curry_precomp, hY]
  let c : T ⟶ W := (fatOvercategoryHomEquiv (coherentDiagram κ) T).symm ⟨coherentDiagram Y, hc⟩
  let G' : T ⟶ L := fatOvercategoryChange d₁ (𝟙 K) G (Category.id_comp _)
  have hc₀ : c ≫ u₀ = G' := by
    apply (fatOvercategoryHomEquiv _ T).injective
    apply Subtype.ext
    change (fatOvercategoryHomEquiv _ T (c ≫ u₀)).val =
      (fatOvercategoryHomEquiv _ T (fatOvercategoryChange d₁ (𝟙 K) G (Category.id_comp _))).val
    have hG : (fatOvercategoryHomEquiv (d₁ ≫ G) T G').val = b ≫ G := by
      conv_lhs => rw [← Category.id_comp G']
      change (fatOvercategoryHomEquiv (d₁ ≫ G) T
        (𝟙 T ≫ fatOvercategoryChange d₁ (𝟙 K) G (Category.id_comp _))).val = _
      rw [fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp]
    rw [hG]
    have h := coherentSliceRestriction_value κ Y hY coherentIso.x₀ hκ₀
    change (fatOvercategoryHomEquiv (d₁ ≫ G) T (c ≫ u₀)).val =
      coherentFace (fatJoin T K) coherentIso.x₀ ≫ Y at h
    rw [h]
    change _ ≫ P ≫ s = _
    rw [← Category.assoc, hP₀, Category.assoc, has]
  let U := relativeCone p hp F hFover hFfixed
  let F' := c ≫ u₁
  have hU₀ : relativeConeAt p hp F hFover hFfixed 0 ≫ (endpointIso p hp 0).hom = F' := by
    apply relativeConeAt_eq
    have h := coherentSliceRestriction_value κ Y hY coherentIso.x₁ hκ₁
    change (fatOvercategoryHomEquiv d₀ T F').val = l ≫ s at h
    rw [h, Category.assoc, sectionEvaluation_fst]
  have hU₁ : relativeConeAt p hp F hFover hFfixed 1 ≫ (endpointIso p hp 1).hom = 𝟙 T := by
    apply relativeConeAt_eq
    change _ ≫ sectionFamily hq l = b ≫ pullback.fst _ _
    rw [← sectionEvaluation_fst, ← Category.assoc, hlt]
  have hSource : intervalFace T 0 ≫ U = F' ≫ (endpointIso p hp 0).inv ≫ pullback.fst _ _ := by
    rw [← relativeConeAt_fst, ← hU₀, Category.assoc, Iso.hom_inv_id_assoc]
  have hTarget : intervalFace T 1 ≫ U = (endpointIso p hp 1).inv ≫ pullback.fst _ _ := by
    rw [← relativeConeAt_fst, ← Category.id_comp ((endpointIso p hp 1).inv ≫ _),
      ← hU₁, Category.assoc, Iso.hom_inv_id_assoc]
  have hUcart (x : T _⦋0⦌) :
      IsCartesianEdge (projection q p) (lift (SSet.const x) (𝟙 I) ≫ U) := by
    apply ((isCartesianFibration_projection hq p hp hCart).2 _).2
    rw [Category.assoc, relativeCone_projection]
    change IsCartesianEdge q (lift (SSet.const x) (𝟙 I) ≫ fatJoinInl T K ▷ I ≫ sectionFamily hq l)
    rw [← family_precomp]
    exact sectionFamily_cartesian hq (fatJoinInl T K ≫ l) x
  obtain ⟨Q, hQ₀, hQ₁, _⟩ := SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms hu₀
    (show (G' ≫ sec) ≫ u₀ = G' by rw [Category.assoc, hsec, Category.comp_id]) hc₀
  exact ⟨{
    diagramHomotopy := κ
    diagramSource := hκ₀
    diagramTarget := hκ₁
    diagramCylinder := sectionFamily hq H
    diagramCylinderOver := sectionFamily_over hq H
    diagramCylinderInitial := by
      rw [← family_precomp, hH₀, family_precomp, family_sectionsOfFamily]
    diagramCylinderFinal := by
      rw [← family_precomp, hH₁, family_sectionsOfFamily]
    diagramCylinderSource := (sectionEvaluation_fst hq 0 H).symm
    diagramCylinderTarget := by
      rw [← sectionEvaluation_fst, ← Category.assoc, hHt, Category.assoc]
    diagramCylinderCartesian := sectionFamily_cartesian hq H
    changeSection := sec
    changeSection_spec := hsec
    change := E
    change_spec := rfl
    changeEquivalence := hEqE
    functor := F'
    cylinder := U
    cylinderOver := relativeCone_over p hp F hFover hFfixed
    cylinderSource := hSource
    cylinderTarget := hTarget
    cylinderCartesian := hUcart
    functorHomotopy := Q ≫ u₁
    functorHomotopySource := by rw [← Category.assoc, hQ₀, Category.assoc]
    functorHomotopyTarget := by rw [← Category.assoc, hQ₁] }⟩

end

end AssociatedRelativeOvercategory

end HigherToposTheory

module

public import HigherToposTheory.Chapter2.LocallyCartesianFibrations
public import HigherToposTheory.Chapter1.GeometricEnrichedComparison

import HigherToposTheory.Chapter2.LocallyCartesianCriterion
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.CategoricalIntervals
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.OneSidedFibrationFiberwiseEquivalence

/-!
# Equivalences on the fibers of locally Cartesian fibrations

[HTT Corollary 2.4.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=150),
April 2017, printed p. 132.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory
local notation "toPoint" => SSet.stdSimplex.isTerminalObj₀.from

private theorem essSurj_of_categoricalEquivalence_vertexFibers {C D E : SSet.{u}}
    (p : C ⟶ D) (q : D ⟶ E) [InnerFibration q] [InnerFibration (p ≫ q)]
    (h : ∀ s : E _⦋0⦌, SimplicialMap.IsCategoricalEquivalence
      (kanPullbackMapOver (q := q) p rfl (SSet.const s : (Δ[0] : SSet.{u}) ⟶ E))) :
    (mapHomotopyCategory p).EssSurj := by
  constructor
  intro y
  let z := HomotopyCategory.objEquiv y
  let v : (Δ[0] : SSet.{u}) ⟶ E := SSet.const (q.app (op ⦋0⦌) z)
  let f := kanPullbackMapOver (q := q) p rfl v
  let t := strictFiberVertex q z rfl
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (pullback (p ≫ q) v).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  let : (pullback q v).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  have hEss := (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse f).1
    (h (q.app (op ⦋0⦌) z)).categoricalEquivalences |>.1
  obtain ⟨x, ⟨e⟩⟩ := hEss.mem_essImage (HomotopyCategory.mk t)
  let j := mapHomotopyCategory (pullback.fst q v)
  refine ⟨(mapHomotopyCategory (pullback.fst (p ≫ q) v)).obj x, ⟨?_⟩⟩
  have w : f ≫ pullback.fst q v = pullback.fst (p ≫ q) v ≫ p := pullback.lift_fst _ _ _
  have w' : (mapHomotopyCategory p).obj ((mapHomotopyCategory (pullback.fst (p ≫ q) v)).obj x) =
      j.obj ((mapHomotopyCategory f).obj x) := by
    have hComp : mapHomotopyCategory (pullback.fst (p ≫ q) v) ⋙ mapHomotopyCategory p =
        mapHomotopyCategory f ⋙ j := by
      change (hoFunctor.map (pullback.fst (p ≫ q) v) ≫ hoFunctor.map p).toFunctor =
        (hoFunctor.map f ≫ hoFunctor.map (pullback.fst q v)).toFunctor
      rw [← Functor.map_comp, ← Functor.map_comp, w]
    exact congrArg (fun F ↦ F.obj x) hComp
  have ht : j.obj (HomotopyCategory.mk t) = y := by
    change HomotopyCategory.mk ((pullback.fst q v).app (op ⦋0⦌) t) = y
    rw [strictFiberVertex_fst]
    exact HomotopyCategory.objEquiv.symm_apply_apply y
  exact eqToIso w' ≪≫ j.mapIso e ≪≫ eqToIso ht

private theorem hasSimplicialHomotopyInverse_of_kan_vertexFibers {X Y Z : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] [Z.KanComplex] {p : X ⟶ Z} {q : Y ⟶ Z}
    [Fibration p] [Fibration q] (f : X ⟶ Y) (w : f ≫ q = p)
    (h : ∀ v : (Δ[0] : SSet.{u}) ⟶ Z,
      HasSimplicialHomotopyInverse (kanPullbackMapOver f w v)) :
    HasSimplicialHomotopyInverse f := by
  let i : Over.mk p ⟶ Over.mk q := Over.homMk f w
  have hpKan : fibrations SSet.{u} p := by rwa [← HomotopicalAlgebra.fibration_iff]
  have hqKan : fibrations SSet.{u} q := by rwa [← HomotopicalAlgebra.fibration_iff]
  have hp : leftFibrations p := (kanFibrations_eq_left_inf_right.le _ hpKan).1
  have hq : leftFibrations q := (kanFibrations_eq_left_inf_right.le _ hqKan).1
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have hIso (v : (Δ[0] : SSet.{u}) ⟶ Z) :
      IsIso (toKanHomotopyCategory.map ((Over.pullback v).map i).left) := by
    let : Fibration (pullback.snd p v) := kanFibration_pullback_snd p v
    let : Fibration (pullback.snd q v) := kanFibration_pullback_snd q v
    let : (pullback p v).KanComplex := isFibrant_of_fibration (pullback.snd p v)
    let : (pullback q v).KanComplex := isFibrant_of_fibration (pullback.snd q v)
    change IsIso (toKanHomotopyCategory.map (kanPullbackMapOver f w v))
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 (h v)
  let v := 𝟙 Z
  let g := ((Over.pullback v).map i).left
  have hG := kanIso_pullback_of_leftFibrations_of_vertexFibers i hp hq hIso v
  let F := toKanHomotopyCategory
  have hg : g ≫ pullback.fst q v = pullback.fst p v ≫ f := pullback.lift_fst _ _ _
  have : IsIso (F.map (pullback.fst p v)) := inferInstance
  have : IsIso (F.map (pullback.fst q v)) := inferInstance
  have : IsIso (F.map (pullback.fst p v) ≫ F.map f) := by
    rw [← Functor.map_comp, ← hg, Functor.map_comp]
    exact IsIso.comp_isIso
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan f).1
    (IsIso.of_isIso_comp_left (F.map (pullback.fst p v)) (F.map f))

private theorem strictConePostcomp_comp {K C D E : SSet.{u}} (d : K ⟶ C)
    (z : (Δ[0] : SSet.{u}) ⟶ C) (p : C ⟶ D) (q : D ⟶ E) {d' : K ⟶ D} {d'' : K ⟶ E}
    (hd' : 𝟙 K ≫ d ≫ p = d') (hd'' : 𝟙 K ≫ d' ≫ q = d'')
    (h : 𝟙 K ≫ d ≫ (p ≫ q) = d'') :
    simplicialOvercategoryFiberChange d (𝟙 K) p hd' z ≫
        simplicialOvercategoryFiberChange d' (𝟙 K) q hd'' (z ≫ p) ≫
        (simplicialOvercategoryFiberCongr rfl (Category.assoc z p q)).hom =
      simplicialOvercategoryFiberChange d (𝟙 K) (p ≫ q) h z := by
  apply simplicialOvercategoryFiber_hom_ext
  let m := simplicialOvercategoryFiberChange d (𝟙 K) p hd' z
  let n := simplicialOvercategoryFiberChange d' (𝟙 K) q hd'' (z ≫ p)
  let a := (simplicialOvercategoryFiberCongr (r := d'') rfl (Category.assoc z p q)).hom
  have w : m ≫ n ≫ a = (m ≫ n) ≫ a := (Category.assoc m n a).symm
  rw [w, simplicialOvercategoryFiberHomEquiv_congr_hom, simplicialOvercategoryFiberHomEquiv_change_id]
  have hl := simplicialOvercategoryFiberHomEquiv_change_id d p hd' z (𝟙 _)
  have hr := simplicialOvercategoryFiberHomEquiv_change_id d (p ≫ q) h z (𝟙 _)
  rw [Category.id_comp] at hl hr
  rw [hl, hr, Category.assoc]

private theorem strictConePostcomp_restrict {K L C D : SSet.{u}} (i : K ⟶ L) (d : L ⟶ C)
    (z : (Δ[0] : SSet.{u}) ⟶ C) (p : C ⟶ D) {d' : L ⟶ D}
    (hd' : 𝟙 L ≫ d ≫ p = d') :
    restrictionFiberSquareTop i d z ≫
        simplicialOvercategoryFiberChange (i ≫ d) (𝟙 K) p
          (show 𝟙 K ≫ (i ≫ d) ≫ p = i ≫ d' by rw [Category.id_comp, Category.assoc, ← hd',
            Category.id_comp]) z =
      simplicialOvercategoryFiberChange d (𝟙 L) p hd' z ≫
        restrictionFiberSquareTop i d' (z ≫ p) := by
  apply simplicialOvercategoryFiber_hom_ext
  rw [simplicialOvercategoryFiberHomEquiv_change_id, simplicialOvercategoryFiberHomEquiv_restrict,
    simplicialOvercategoryFiberHomEquiv_restrict_self]
  have hp := simplicialOvercategoryFiberHomEquiv_change_id d p hd' z (𝟙 _)
  rw [Category.id_comp] at hp
  rw [hp, Category.assoc]

open CartesianMonoidalCategory in
/-- Postcomposition on the source-repeating degenerate base vertex. -/
private theorem edgeDegenerateVertex_postcomp {D E : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ D)
    (z : (Δ[0] : SSet.{u}) ⟶ D) (he : stdSimplex.δ (1 : Fin 2) ≫ e = z)
    (q : D ⟶ E) :
    edgeDegenerateVertex e z he ≫ restrictionFiberSquareLeft q e z =
      edgeDegenerateVertex (e ≫ q) (z ≫ q) (by rw [← Category.assoc, he]) := by
  apply simplicialOvercategoryFiber_hom_ext
  rw [simplicialOvercategoryFiberHomEquiv_change_id,
    simplicialOvercategoryFiberHomEquiv_edgeDegenerateVertex,
    simplicialOvercategoryFiberHomEquiv_edgeDegenerateVertex, Category.assoc]

open LeanFormalizations.Quasicategories in
private theorem categoricalEquivalence_of_rightMappingFiberComparisons {C D E : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (p : C ⟶ D) (q : D ⟶ E) [InnerFibration q] [InnerFibration (p ≫ q)]
    (h : ∀ s : E _⦋0⦌, SimplicialMap.IsCategoricalEquivalence
      (kanPullbackMapOver (q := q) p rfl (SSet.const s : (Δ[0] : SSet.{u}) ⟶ E)))
    (hMapping : ∀ (x y : C _⦋0⦌)
      (v : (Δ[0] : SSet.{u}) ⟶ LeanFormalizations.Quasicategories.rightMappingSpace
        ((p ≫ q).app (op ⦋0⦌) x) ((p ≫ q).app (op ⦋0⦌) y)),
      HasSimplicialHomotopyInverse (kanPullbackMapOver
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap p x y)
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp p q x y).symm v)) :
    SimplicialMap.IsCategoricalEquivalence p := by
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences p
  refine (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse p).2
    ⟨essSurj_of_categoricalEquivalence_vertexFibers p q h, fun x y ↦ ?_⟩
  let : Fibration (LeanFormalizations.Quasicategories.rightMappingSpaceMap (p ≫ q) x y) :=
    LeanFormalizations.Quasicategories.fibration_rightMappingSpaceMap (p ≫ q) x y
  let : Fibration (LeanFormalizations.Quasicategories.rightMappingSpaceMap q
      (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)) :=
    LeanFormalizations.Quasicategories.fibration_rightMappingSpaceMap q _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace (p.app (op ⦋0⦌) x)
      (p.app (op ⦋0⦌) y)).KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace (q.app (op ⦋0⦌) (p.app (op ⦋0⦌) x))
      (q.app (op ⦋0⦌) (p.app (op ⦋0⦌) y))).KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  exact hasSimplicialHomotopyInverse_of_kan_vertexFibers
    (LeanFormalizations.Quasicategories.rightMappingSpaceMap p x y)
    (LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp p q x y).symm (hMapping x y)

private noncomputable def cartesianFiberSequencePostcomp {C D E : SSet.{u}} (p : C ⟶ D) (q : D ⟶ E)
    (e : (Δ[1] : SSet.{u}) ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C)
    (hx : stdSimplex.δ (1 : Fin 2) ≫ e ≫ (p ≫ q) = x ≫ (p ≫ q)) :
    cartesianFiberSequenceSpace (p ≫ q) e x hx ⟶
      cartesianFiberSequenceSpace q (e ≫ p) (x ≫ p) (by simpa only [Category.assoc] using hx) := by
  let L := restrictionFiberSquareLeft (p ≫ q) e x
  let s := edgeDegenerateVertex (e ≫ p ≫ q) (x ≫ p ≫ q) hx
  let F := pullback.fst L s
  let T := pullback.snd L s
  let i := restrictionFiberSquareLeft p e x
  let γ := (simplicialOvercategoryFiberCongr (Category.assoc e p q).symm
    (Category.assoc x p q).symm).hom
  have hPost : i ≫ restrictionFiberSquareLeft q (e ≫ p) (x ≫ p) = L ≫ γ := by
    apply simplicialOvercategoryFiber_hom_ext
    conv_lhs => rw [simplicialOvercategoryFiberHomEquiv_change_id]
    conv_rhs => rw [simplicialOvercategoryFiberHomEquiv_congr_hom]
    have h₁ := simplicialOvercategoryFiberHomEquiv_change_id e p (Category.id_comp _) x (𝟙 _)
    have h₂ := simplicialOvercategoryFiberHomEquiv_change_id e (p ≫ q) (Category.id_comp _) x (𝟙 _)
    rw [Category.id_comp] at h₁ h₂
    rw [h₁, h₂, Category.assoc]
  have hPoint : s ≫ γ = edgeDegenerateVertex ((e ≫ p) ≫ q) ((x ≫ p) ≫ q)
      (by simpa only [Category.assoc] using hx) := by
    apply simplicialOvercategoryFiber_hom_ext
    rw [simplicialOvercategoryFiberHomEquiv_congr_hom]
    dsimp only [s]
    rw [simplicialOvercategoryFiberHomEquiv_edgeDegenerateVertex,
      simplicialOvercategoryFiberHomEquiv_edgeDegenerateVertex, Category.assoc]
  have hPullback : F ≫ L = T ≫ s := pullback.condition
  exact pullback.lift (F ≫ i) T (calc
    _ = F ≫ L ≫ γ := by simp only [Category.assoc, hPost]
    _ = T ≫ s ≫ γ := by simpa only [Category.assoc] using congrArg (· ≫ γ) hPullback
    _ = _ := congrArg (T ≫ ·) hPoint)

private theorem cartesianFiberSequencePostcomp_fst {C D E : SSet.{u}} (p : C ⟶ D) (q : D ⟶ E)
    (e : (Δ[1] : SSet.{u}) ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C)
    (hx : stdSimplex.δ (1 : Fin 2) ≫ e ≫ (p ≫ q) = x ≫ (p ≫ q)) :
    cartesianFiberSequencePostcomp p q e x hx ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ restrictionFiberSquareLeft p e x := pullback.lift_fst _ _ _

private theorem cartesianFiberSequencePostcomp_restrict_fst {K C D E : SSet.{u}}
    (p : C ⟶ D) (q : D ⟶ E) (e : (Δ[1] : SSet.{u}) ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C)
    (hx : stdSimplex.δ (1 : Fin 2) ≫ e ≫ (p ≫ q) = x ≫ (p ≫ q)) (k : K ⟶ Δ[1]) :
    cartesianFiberSequencePostcomp p q e x hx ≫
        cartesianFiberSequenceRestriction q (e ≫ p) (x ≫ p)
          (by simpa only [Category.assoc] using hx) k ≫ pullback.fst _ _ =
      cartesianFiberSequenceRestriction (p ≫ q) e x hx k ≫ pullback.fst _ _ ≫
        simplicialOvercategoryFiberChange (k ≫ e) (𝟙 _) p
          (r := k ≫ e ≫ p) (by simp only [Category.id_comp, Category.assoc]) x := by
  rw [cartesianFiberSequenceRestriction_fst, cartesianFiberSequenceRestriction_fst_assoc,
    ← Category.assoc (cartesianFiberSequencePostcomp p q e x hx), cartesianFiberSequencePostcomp_fst]
  simp only [Category.assoc]
  exact congrArg (pullback.fst _ _ ≫ ·)
    (strictConePostcomp_restrict k e x p (Category.id_comp (e ≫ p))).symm

private noncomputable def cartesianFiberSequencePointIso {C E : SSet.{u}} (q : C ⟶ E)
    (e : (Δ[1] : SSet.{u}) ⟶ C) {x x' : (Δ[0] : SSet.{u}) ⟶ C} (h : x = x')
    (hx : stdSimplex.δ (1 : Fin 2) ≫ e ≫ q = x ≫ q)
    (hx' : stdSimplex.δ (1 : Fin 2) ≫ e ≫ q = x' ≫ q) :
    cartesianFiberSequenceSpace q e x hx ≅ cartesianFiberSequenceSpace q e x' hx' :=
  eqToIso (by subst x'; rfl)

@[reassoc]
private theorem cartesianFiberSequencePointIso_restrict_fst {K C E : SSet.{u}} (q : C ⟶ E)
    (e : (Δ[1] : SSet.{u}) ⟶ C) {x x' : (Δ[0] : SSet.{u}) ⟶ C} (h : x = x')
    (hx : stdSimplex.δ (1 : Fin 2) ≫ e ≫ q = x ≫ q)
    (hx' : stdSimplex.δ (1 : Fin 2) ≫ e ≫ q = x' ≫ q) (k : K ⟶ Δ[1]) :
    (cartesianFiberSequencePointIso q e h hx hx').hom ≫
        cartesianFiberSequenceRestriction q e x' hx' k ≫ pullback.fst _ _ =
      cartesianFiberSequenceRestriction q e x hx k ≫ pullback.fst _ _ ≫
        (simplicialOvercategoryFiberCongr rfl h).hom := by
  subst x'
  simp [cartesianFiberSequencePointIso, simplicialOvercategoryFiberCongr]

private theorem cartesianFiberSequenceFst_via_restriction {C E : SSet.{u}}
    (q : C ⟶ E) (e : (Δ[1] : SSet.{u}) ⟶ C) {x y : C _⦋0⦌}
    (hx : (e ≫ q).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = q.app (op ⦋0⦌) x)
    (hy : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y) :
    cartesianFiberSequenceFst q e hx hy ≫ pullback.fst _ _ =
      cartesianFiberSequenceRestriction q e (SSet.const x) (cartesianFiberSequence_source_eq hx)
          (stdSimplex.δ (0 : Fin 2)) ≫ pullback.fst _ _ ≫
        (simplicialOvercategoryFiberCongr (cartesianFiberSequence_target_eq hy) rfl).hom := by
  rw [cartesianFiberSequenceFst_fst, cartesianFiberSequenceRestriction_fst_assoc]
  apply congrArg (pullback.fst _ _ ≫ ·)
  symm
  apply simplicialOvercategoryFiber_hom_ext
  rw [simplicialOvercategoryFiberHomEquiv_congr_hom, simplicialOvercategoryFiberHomEquiv_restrict_self,
    simplicialOvercategoryFiberHomEquiv_restrict_self]

private theorem cartesianFiberSequencePostcomp_target {C D E : SSet.{u}}
    (p : C ⟶ D) (q : D ⟶ E) (e : (Δ[1] : SSet.{u}) ⟶ C) {x y : C _⦋0⦌}
    (hx : (e ≫ (p ≫ q)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = (p ≫ q).app (op ⦋0⦌) x)
    (hy : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y)
    (hx' : ((e ≫ p) ≫ q).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      q.app (op ⦋0⦌) (p.app (op ⦋0⦌) x))
    (hy' : (e ≫ p).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = p.app (op ⦋0⦌) y) :
    cartesianFiberSequencePostcomp p q e (SSet.const x) (cartesianFiberSequence_source_eq hx) ≫
        (cartesianFiberSequencePointIso q (e ≫ p) (SSet.const_comp x p) _
          (cartesianFiberSequence_source_eq hx')).hom ≫
        cartesianFiberSequenceFst q (e ≫ p) hx' hy' ≫ pullback.fst _ _ =
      cartesianFiberSequenceFst (p ≫ q) e hx hy ≫ pullback.fst _ _ ≫ rightMappingSpaceMap p x y := by
  let k := stdSimplex.δ.{u} (0 : Fin 2)
  have h := cartesianFiberSequencePostcomp_restrict_fst p q e (SSet.const x)
    (cartesianFiberSequence_source_eq hx) k
  rw [cartesianFiberSequenceFst_via_restriction, reassoc_of% (cartesianFiberSequenceFst_via_restriction (p ≫ q) e hx hy)]
  rw [cartesianFiberSequencePointIso_restrict_fst_assoc]
  simp only [← Category.assoc] at h ⊢
  rw [h]
  simp only [Category.assoc]
  have composeCongr {K X : SSet.{u}} {r r' : K ⟶ X} {z z' : (Δ[0] : SSet.{u}) ⟶ X}
      (hr : r = r') (hz : z = z') :
      (simplicialOvercategoryFiberCongr (r := r) rfl hz).hom ≫
        (simplicialOvercategoryFiberCongr hr (z := z') rfl).hom =
      (simplicialOvercategoryFiberCongr hr hz).hom := by
    subst r' z'
    simp [simplicialOvercategoryFiberCongr]
  rw [composeCongr]
  rw [simplicialOvercategoryFiberChange_congr_rightMappingSpaceMap p _
    (cartesianFiberSequence_target_eq hy) (cartesianFiberSequence_target_eq hy')]

private theorem mono_rightMappingSpaceMap_of_mono {C D : SSet.{u}} (p : C ⟶ D) [Mono p]
    (x y : C _⦋0⦌) : Mono (rightMappingSpaceMap p x y) := by
  constructor
  intro T f g h
  apply (rightMappingSpaceHomEquiv T x y).injective
  apply Subtype.ext
  apply (cancel_mono p).1
  have h' := congrArg (fun u ↦ (rightMappingSpaceHomEquiv T _ _ u).val) h
  simpa only [rightMappingSpaceMap_homEquiv] using h'

private theorem rightMappingSpaceMapOfEq_comp_coneInclusion {A B C D : SSet.{u}}
    (m : A ⟶ B) (a : A ⟶ C) (b : B ⟶ D) (p : C ⟶ D) (w : m ≫ b = a ≫ p)
    {u v : A _⦋0⦌} {u' v' : B _⦋0⦌} (hu : m.app (op ⦋0⦌) u = u')
    (hv : m.app (op ⦋0⦌) v = v')
    {z d : (Δ[0] : SSet.{u}) ⟶ C} {d' : (Δ[0] : SSet.{u}) ⟶ D}
    (ha : SSet.const (a.app (op ⦋0⦌) u) = z) (ha' : SSet.const (a.app (op ⦋0⦌) v) = d)
    (hb : SSet.const (b.app (op ⦋0⦌) u') = z ≫ p) (hb' : SSet.const (b.app (op ⦋0⦌) v') = d')
    (hd' : 𝟙 _ ≫ d ≫ p = d') :
    rightMappingSpaceMapOfEq m hu hv ≫ rightMappingSpaceMap b u' v' ≫
        (simplicialOvercategoryFiberCongr hb' hb).hom =
      rightMappingSpaceMap a u v ≫ (simplicialOvercategoryFiberCongr ha' ha).hom ≫
        simplicialOvercategoryFiberChange d (𝟙 _) p hd' z := by
  apply simplicialOvercategoryFiber_hom_ext
  let T := rightMappingSpace u v
  let M := rightMappingSpaceMapOfEq m hu hv
  let A' := rightMappingSpaceMap a u v
  let B' := rightMappingSpaceMap b u' v'
  let γA := (simplicialOvercategoryFiberCongr ha' ha).hom
  let γB := (simplicialOvercategoryFiberCongr hb' hb).hom
  let P := simplicialOvercategoryFiberChange d (𝟙 _) p hd' z
  have hM := rightMappingSpaceMapOfEq_homEquiv m hu hv (𝟙 T)
  rw [Category.id_comp] at hM
  have hA := rightMappingSpaceMap_homEquiv a u v (𝟙 T)
  rw [Category.id_comp] at hA
  change (simplicialOvercategoryFiberHomEquiv d' (z ≫ p) T (M ≫ B' ≫ γB)).val =
    (simplicialOvercategoryFiberHomEquiv d' (z ≫ p) T (A' ≫ γA ≫ P)).val
  rw [← Category.assoc M, ← Category.assoc A', simplicialOvercategoryFiberHomEquiv_congr_hom,
    simplicialOvercategoryFiberHomEquiv_change_id, simplicialOvercategoryFiberHomEquiv_congr_hom,
    ← rightMappingSpaceHomEquiv_val, ← rightMappingSpaceHomEquiv_val, rightMappingSpaceMap_homEquiv,
    hM, hA, Category.assoc, Category.assoc, w]

private theorem cartesianFiberSequencePostcomp_source {A B C D E : SSet.{u}}
    (p : C ⟶ D) (q : D ⟶ E) (e : (Δ[1] : SSet.{u}) ⟶ C) {x : C _⦋0⦌}
    (hx : (e ≫ (p ≫ q)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = (p ≫ q).app (op ⦋0⦌) x)
    (hx' : ((e ≫ p) ≫ q).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      q.app (op ⦋0⦌) (p.app (op ⦋0⦌) x))
    {a : A ⟶ C} {b : B ⟶ D} {m : A ⟶ B} (hm : m ≫ b = a ≫ p) [Mono b]
    {s : (Δ[0] : SSet.{u}) ⟶ E}
    (ha : IsPullback a (toPoint A) (p ≫ q) s) (hb : IsPullback b (toPoint B) q s)
    (hs : stdSimplex.δ (1 : Fin 2) ≫ e ≫ (p ≫ q) = s)
    (u v : A _⦋0⦌) (u' v' : B _⦋0⦌) (hu : m.app (op ⦋0⦌) u = u')
    (hv : m.app (op ⦋0⦌) v = v')
    (hau : SSet.const (a.app (op ⦋0⦌) u) = SSet.const x)
    (hav : SSet.const (a.app (op ⦋0⦌) v) = stdSimplex.δ (1 : Fin 2) ≫ e)
    (hbu : SSet.const (b.app (op ⦋0⦌) u') = SSet.const (p.app (op ⦋0⦌) x))
    (hbv : SSet.const (b.app (op ⦋0⦌) v') = stdSimplex.δ (1 : Fin 2) ≫ e ≫ p) :
    cartesianFiberSequencePostcomp p q e (SSet.const x) (cartesianFiberSequence_source_eq hx) ≫
        (cartesianFiberSequencePointIso q (e ≫ p) (SSet.const_comp x p) _
          (cartesianFiberSequence_source_eq hx')).hom ≫
        cartesianFiberSequenceSndOf q (e ≫ p) hx' hb
          (by simpa only [Category.assoc] using hs) u' v' hbu hbv =
      cartesianFiberSequenceSndOf (p ≫ q) e hx ha hs u v hau hav ≫ rightMappingSpaceMapOfEq m hu hv := by
  let k := stdSimplex.δ.{u} (1 : Fin 2)
  let c := cartesianFiberSequencePostcomp p q e (SSet.const x) (cartesianFiberSequence_source_eq hx)
  have hEdge : stdSimplex.δ (1 : Fin 2) ≫ (e ≫ p) ≫ q = (SSet.const x ≫ p) ≫ q := by
    simpa only [Category.assoc] using cartesianFiberSequence_source_eq hx
  let d := (cartesianFiberSequencePointIso q (e ≫ p) (SSet.const_comp x p) hEdge
    (cartesianFiberSequence_source_eq hx')).hom
  let j := rightMappingSpaceMap b u' v' ≫ (simplicialOvercategoryFiberCongr hbv hbu).hom
  let : Mono (rightMappingSpaceMap b u' v') := mono_rightMappingSpaceMap_of_mono b u' v'
  let : Mono j := inferInstanceAs (Mono (_ ≫ _))
  apply (cancel_mono j).1
  have hB := cartesianFiberSequenceSndOf_comp q (e ≫ p) hx' hb
    (by simpa only [Category.assoc] using hs) u' v' hbu hbv
  have hA := cartesianFiberSequenceSndOf_comp (p ≫ q) e hx ha hs u v hau hav
  have hNaturality := rightMappingSpaceMapOfEq_comp_coneInclusion m a b p hm hu hv hau hav
    (hbu.trans (SSet.const_comp x p).symm) hbv
    (by simp only [Category.id_comp, Category.assoc])
  have hPost := cartesianFiberSequencePostcomp_restrict_fst p q e (SSet.const x)
    (cartesianFiberSequence_source_eq hx) k
  have hPoint := cartesianFiberSequencePointIso_restrict_fst q (e ≫ p) (SSet.const_comp x p)
    hEdge (cartesianFiberSequence_source_eq hx') k
  change (c ≫ d ≫ cartesianFiberSequenceSndOf q (e ≫ p) hx' hb _ u' v' hbu hbv) ≫ j = _
  dsimp only [j]
  simp only [Category.assoc]
  rw [hB]
  rw [← cartesianFiberSequenceRestriction_fst q (e ≫ p) (SSet.const (p.app (op ⦋0⦌) x))
    (cartesianFiberSequence_source_eq hx') k]
  dsimp only [d, c]
  rw [hPoint, reassoc_of% hPost]
  have hCongr {K X : SSet.{u}} {r r' : K ⟶ X} {z z' z'' : (Δ[0] : SSet.{u}) ⟶ X}
      (hr : r = r') (hz : z = z') (hz' : z' = z'') :
      (simplicialOvercategoryFiberCongr hr hz).hom ≫
        (simplicialOvercategoryFiberCongr (r := r') rfl hz').hom =
      (simplicialOvercategoryFiberCongr hr (hz.trans hz')).hom := by
    subst r' z' z''
    simp [simplicialOvercategoryFiberCongr]
  have hNat := congrArg (· ≫ (simplicialOvercategoryFiberCongr (r := k ≫ e ≫ p) rfl
    (SSet.const_comp x p)).hom) hNaturality
  simp only [Category.assoc] at hNat
  rw [hCongr] at hNat
  rw [cartesianFiberSequenceRestriction_fst_assoc, ← reassoc_of% hA]
  simpa only [Category.assoc] using congrArg (cartesianFiberSequenceSndOf (p ≫ q) e hx ha hs u v hau hav ≫ ·)
    hNat.symm

private theorem hasSimplicialHomotopyInverse_of_span_comparison
    {F F' A A' B B' : SSet.{u}} [A.KanComplex] [A'.KanComplex]
    [B.KanComplex] [B'.KanComplex]
    {a : F ⟶ A} {a' : F' ⟶ A'} {b : F ⟶ B} {b' : F' ⟶ B'}
    (ha : trivialKanFibrations a) (ha' : trivialKanFibrations a')
    (hb : trivialKanFibrations b) (hb' : trivialKanFibrations b')
    {f : F ⟶ F'} {g : A ⟶ A'} {h : B ⟶ B'}
    (hA : f ≫ a' = a ≫ g) (hB : f ≫ b' = b ≫ h)
    (hh : HasSimplicialHomotopyInverse h) : HasSimplicialHomotopyInverse g := by
  let : Fibration a := fibration_of_trivialKanFibrations ha
  let : Fibration a' := fibration_of_trivialKanFibrations ha'
  let : F.KanComplex := isFibrant_of_fibration a
  let : F'.KanComplex := isFibrant_of_fibration a'
  let K := toKanHomotopyCategory
  have isIso_map_of_trivial {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] {k : X ⟶ Y}
      (hk : trivialKanFibrations k) : IsIso (K.map k) := by
    apply (isIso_toKanHomotopyCategory_map_iff_of_kan k).2
    apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    rw [SSet.rlp_monomorphisms]
    exact hk
  have : IsIso (K.map a) := isIso_map_of_trivial ha
  have : IsIso (K.map a') := isIso_map_of_trivial ha'
  have : IsIso (K.map b) := isIso_map_of_trivial hb
  have : IsIso (K.map b') := isIso_map_of_trivial hb'
  have : IsIso (K.map h) := (isIso_toKanHomotopyCategory_map_iff_of_kan h).2 hh
  have hCompB : IsIso (K.map f ≫ K.map b') := by
    rw [← Functor.map_comp, hB, Functor.map_comp]
    infer_instance
  have : IsIso (K.map f) := IsIso.of_isIso_comp_right (K.map f) (K.map b')
  have hCompA : IsIso (K.map a ≫ K.map g) := by
    rw [← Functor.map_comp, ← hA, Functor.map_comp]
    infer_instance
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan g).1
    (IsIso.of_isIso_comp_left (K.map a) (K.map g))

private theorem isCartesianEdge_pullbackLift {X S : SSet.{u}} (p : X ⟶ S)
    {e : (Δ[1] : SSet.{u}) ⟶ X} {β : (Δ[1] : SSet.{u}) ⟶ S} (hβ : e ≫ p = β)
    (he : IsLocallyCartesianEdge p e) :
    IsCartesianEdge (pullback.snd p β)
      (pullback.lift e (𝟙 (Δ[1] : SSet.{u})) (by rw [hβ, Category.id_comp])) := by
  let η := pullback.lift e (𝟙 (Δ[1] : SSet.{u})) (by rw [hβ, Category.id_comp])
  apply isCartesianEdge_of_isLocallyCartesianEdge_of_comp_eq_id _ η (pullback.lift_snd _ _ _)
  apply (isLocallyCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p β) η).2
  rwa [show η ≫ pullback.fst p β = e from pullback.lift_fst _ _ _]

private theorem isPullback_fiberOverEdge {X S : SSet.{u}} (p : X ⟶ S)
    (β : (Δ[1] : SSet.{u}) ⟶ S) (i : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
    (z : (Δ[0] : SSet.{u}) ⟶ S) (hz : i ≫ β = z) :
    IsPullback
      (pullback.lift (pullback.fst p z) (pullback.snd p z ≫ i)
        (by rw [Category.assoc, hz, pullback.condition]))
      (pullback.snd p z) (pullback.snd p β) i := by
  let a := pullback.lift (pullback.fst p z) (pullback.snd p z ≫ i)
    (by rw [Category.assoc, hz, pullback.condition])
  have ha : a ≫ pullback.fst p β = pullback.fst p z := pullback.lift_fst _ _ _
  exact IsPullback.of_right
    (by
      rw [ha, hz]
      exact IsPullback.of_hasPullback p z)
    (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback p β)

end HigherToposTheory

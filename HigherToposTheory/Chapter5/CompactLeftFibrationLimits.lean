module

public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter5.CardinalFilteredColimitLimits
import HigherToposTheory.Chapter5.CovariantTowerHomotopyLimits
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter5.FilteredFibrationalPullbacks
import HigherToposTheory.Chapter5.FilteredCofinalPoset.StageCompatibleMap
import HigherToposTheory.Chapter4.StrictFilteredRightCones
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter2.CovariantQuillenBaseChange
import all HigherToposTheory.Chapter3.RelativeNerveQuillen
import all HigherToposTheory.Chapter4.ClassifiedLeftFibrationColimits
import all HigherToposTheory.Chapter5.CompactLeftFibrationBaseChange
import all HigherToposTheory.Chapter5.CompactObjectsInProducts
import LeanFormalizations.Quasicategories.FilteredColimitMonoLifting
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.KanTowerHomotopyEquivalence
import LeanFormalizations.Quasicategories.OneSidedFibrationsKanBase
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Limits of κ-compact left fibrations

Closure properties of `IsKappaCompactLeftFibration` toward
[HTT Lemma 5.3.4.8(3)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=415)
(April 2017, printed p. 397):

- `IsKappaCompactLeftFibration.id`: the identity (terminal) left fibration `C ⟶ C` is κ-compact.
- `IsKappaCompactLeftFibration.pi`: a κ-small product of κ-compact left fibrations in `Over C`
  is κ-compact.
- `IsKappaCompactLeftFibration.pullback_of_leftFibrations`: the strict pullback of κ-compact left
  fibrations in `Over C` along a left fibration is κ-compact.
- `IsKappaCompactLeftFibration.limit_tower`: for an uncountable regular cardinal κ, the strict
  inverse limit of a tower of κ-compact left fibrations in `Over C` with left-fibration transition
  maps is κ-compact.
-/

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Cardinal CategoryTheory.Join CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory

noncomputable section

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

private abbrev towerStep (n : ℕ) : (op (n + 1) : ℕᵒᵖ) ⟶ op n :=
  (homOfLE (Nat.le_add_right n 1)).op

private theorem leftFibrations_of_kanFibration {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p] :
    leftFibrations p := by
  intro A B i hi
  cases hi with
  | intro j _ =>
    exact ((SSet.modelCategoryQuillen.fibration_iff p).1 inferInstance) _
      (SSet.modelCategoryQuillen.horn_ι_mem_J _ j)

private theorem fibrations_comp_iso {A : Type*} [Category A] [ModelCategory A]
    {X Y Z : A} {f : X ⟶ Y} (hf : fibrations A f) (e : Y ≅ Z) :
    fibrations A (f ≫ e.hom) :=
  (fibrations A).comp_mem f e.hom hf ((fibration_iff e.hom).1 inferInstance)

private theorem isQuillenAdjunction_map_fibration
    {C D : Type*} [Category C] [Category D] [ModelCategory C] [ModelCategory D]
    {L : C ⥤ D} {R : D ⥤ C} {adj : L ⊣ R} (hQ : IsQuillenAdjunction adj)
    {X Y : D} (p : X ⟶ Y) (hp : fibrations D p) : fibrations C (R.map p) := by
  rw [← trivialCofibrations_rlp] at hp ⊢
  intro A B i hi
  exact (adj.hasLiftingProperty_iff i p).1 (hp _ (hQ.map_trivialCofibration i hi))

/-! ### Cofinal reindexing for the geometric compactness test -/

set_option backward.isDefEq.respectTransparency false in
private theorem compactLeftFibrationTestCone_reindex {J K C : SSet.{u}} (f : J ⟶ K)
    (P : Over C) (c : simplicialRightCone K ⟶ C) :
    compactLeftFibrationTestCone P (simplicialRightConeFunctor.map f ≫ c) =
      simplicialRightConeFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map f) ≫
        compactLeftFibrationTestCone P c := by
  let L := SSet.uliftFunctor.{u + 1, u}
  have h : L.map (simplicialRightConeFunctor.map f) ≫ (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).hom =
      (uliftJoinStdIso.{u, u + 1} J ⦋0⦌).hom ≫ simplicialRightConeFunctor.map (L.map f) := by
    change L.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫ _ = _ ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (L.map f ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))
    simp only [uliftJoinStdIso, Iso.trans_hom, Functor.mapIso_hom]
    have hj := uliftJoinIso_naturality.{u, u + 1} f (𝟙 (Δ[0] : SSet.{u}))
    rw [← Category.assoc,
      show L.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫ (uliftJoinIso K Δ[0]).hom = _ from hj,
      Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    apply congrArg ((uliftJoinIso.{u, u + 1} J Δ[0]).hom ≫ ·)
    apply congrArg LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    change (L.map f ≫ 𝟙 _ ×ₘ L.map (𝟙 (Δ[0] : SSet.{u})) ≫ (uliftStdIso ⦋0⦌).hom) =
      (𝟙 _ ≫ L.map f ×ₘ (uliftStdIso ⦋0⦌).hom ≫ 𝟙 _)
    rw [Category.comp_id, Category.id_comp, Category.comp_id,
      show L.map (𝟙 (Δ[0] : SSet.{u})) = 𝟙 _ from L.map_id _, Category.id_comp]
  let e := uliftJoinStdIso.{u, u + 1} J ⦋0⦌
  let e' := uliftJoinStdIso.{u, u + 1} K ⦋0⦌
  have hinv : e.inv ≫ L.map (simplicialRightConeFunctor.map f) =
      simplicialRightConeFunctor.map (L.map f) ≫ e'.inv := by
    apply (cancel_mono e'.hom).1
    rw [Category.assoc, h, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [compactLeftFibrationTestCone, Functor.map_comp, Category.assoc]
  exact congrArg (· ≫ L.map c ≫ smallLeftFibrationDiagram P.hom) hinv

private theorem restrictionGeometric_reindex_iff {J K C : SSet.{u}} {f : J ⟶ K} (hf : IsCofinal f)
    (P : Over C) (hP : leftFibrations P.hom) (c : simplicialRightCone K ⟶ C) :
    restrictionGeometric (simplicialRightConeDiagram.app J)
        ((Over.pullback (simplicialRightConeFunctor.map f ≫ c)).obj P) ↔
      restrictionGeometric (simplicialRightConeDiagram.app K) ((Over.pullback c).obj P) := by
  have hf' : IsCofinal ((SSet.uliftFunctor.{u + 1, u}).map f) :=
    (isCofinal_cofinalLift_iff f).2 hf
  have h1 := compactTestCone_iff_geometric_of_classification P hP
    (simplicialRightConeFunctor.map f ≫ c) _ (smallLeftFibration_classification P.hom hP)
  have h2 := compactTestCone_iff_geometric_of_classification P hP c _
    (smallLeftFibration_classification P.hom hP)
  have h3 : IsColimitDiagram (compactLeftFibrationTestCone P (simplicialRightConeFunctor.map f ≫ c)) ↔
      IsColimitDiagram (compactLeftFibrationTestCone P c) := by
    rw [compactLeftFibrationTestCone_reindex f P c]
    exact hf'.isColimitDiagram_reindex_iff (compactLeftFibrationTestCone P c)
  exact h1.symm.trans (h3.trans h2)

/-! ### Pullback helpers -/

private theorem leftFibrations_overPullback_of_leftFibrations {S : SSet.{u}}
    {A B Z : Over S} (f : A ⟶ Z) (g : B ⟶ Z)
    (hB : leftFibrations B.hom) (hf : leftFibrations f.left) :
    leftFibrations (pullback f g).hom := by
  have hpb : IsPullback (pullback.fst f g).left (pullback.snd f g).left f.left g.left :=
    (IsPullback.of_hasPullback f g).map (Over.forget S)
  have hsnd : leftFibrations (pullback.snd f g).left :=
    leftFibrations.of_isPullback hpb hf
  rw [← Over.w (pullback.snd f g)]
  exact leftFibrations.comp_mem _ _ hsnd hB

private theorem overPullback_map_leftFibrations {S T : SSet.{u}} (b : T ⟶ S)
    {X Y : Over S} (f : X ⟶ Y) (hf : leftFibrations f.left) :
    leftFibrations ((Over.pullback b).map f).left :=
  leftFibrations.of_isPullback (overPullbackMap_isPullback b f).flip hf

private theorem kanComplex_of_projectiveFibration {C : Type u} [SmallCategory C]
    {F G : C ⥤ SSet.{u}} (p : F ⟶ G) (hG : ∀ c, (G.obj c).KanComplex)
    (hp : projectiveFibrations C SSet.{u} p) (c : C) :
    (F.obj c).KanComplex := by
  let : (G.obj c).KanComplex := hG c
  let : Fibration (p.app c) := (projectiveFibrations_iff p).1 hp c
  exact isFibrant_of_fibration (p.app c)

private theorem relativeNerve_map_leftFibrations {C : Type u} [SmallCategory C]
    {F G : C ⥤ SSet.{u}} (p : F ⟶ G) (hp : projectiveFibrations C SSet.{u} p) :
    leftFibrations (relativeNerveFunctor.map p).left := by
  obtain ⟨M, _, _, hC, hW, hF, _, _⟩ := exists_covariantModelCategory (nerve C)
  let : ModelCategory (Over (nerve C)) := M
  let : ModelCategory (C ⥤ SSet.{u}) := projectiveKanQuillenModelCategory C
  have hQ := RelativeNerve.isQuillenAdjunction_relativeNerve (C := C) hC hW
  have hpFib : fibrations (C ⥤ SSet.{u}) p := by
    rw [projectiveKanQuillenModelCategory_fibrations C]
    exact hp
  have hcov : covariantHFibrations (nerve C) (relativeNerveFunctor.map p) :=
    hF ▸ isQuillenAdjunction_map_fibration hQ p hpFib
  exact (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_of_covariantHFibrations hcov)

private theorem exists_relativeNerveKanCospan {J : Type u} [SmallCategory J]
    {Q₁ Q₂ Q₀ : Over (nerve J)} (f : Q₁ ⟶ Q₀) (g : Q₂ ⟶ Q₀) :
    ∃ (F₁ F₂ F₀ : J ⥤ SSet.{u}) (α : F₁ ⟶ F₀) (β : F₂ ⟶ F₀)
      (m₁ : Q₁ ⟶ relativeNerveFunctor.obj F₁)
      (m₂ : Q₂ ⟶ relativeNerveFunctor.obj F₂)
      (m₀ : Q₀ ⟶ relativeNerveFunctor.obj F₀),
      (∀ j, (F₁.obj j).KanComplex) ∧ (∀ j, (F₂.obj j).KanComplex) ∧ (∀ j, (F₀.obj j).KanComplex) ∧
      projectiveFibrations J SSet.{u} α ∧
      m₁ ≫ relativeNerveFunctor.map α = f ≫ m₀ ∧
      m₂ ≫ relativeNerveFunctor.map β = g ≫ m₀ ∧
      covariantHEquivalences (nerve J) m₁ ∧
      covariantHEquivalences (nerve J) m₂ ∧
      covariantHEquivalences (nerve J) m₀ := by
  let A := RelativeNerve.adjunction (C := J)
  let L := RelativeNerve.leftAdjointFunctor (C := J)
  let R := relativeNerveFunctor (C := J)
  let : ModelCategory (J ⥤ SSet.{u}) := projectiveKanQuillenModelCategory J
  let D := J ⥤ SSet.{u}
  let r₀ := factorizationData (trivialCofibrations D) (fibrations D) (terminal.from (L.obj Q₀))
  let : Fibration r₀.p := (fibration_iff _).2 r₀.hp
  let : IsFibrant (⊤_ D) :=
    (isFibrant_iff_of_isTerminal (𝟙 (⊤_ D)) terminalIsTerminal).2 inferInstance
  let : IsFibrant r₀.Z := isFibrant_of_fibration r₀.p
  have hF₀ : ∀ j, (r₀.Z.obj j).KanComplex := RelativeNerve.kanComplex_obj_of_projectiveFibrant r₀.Z
  let r₁ := factorizationData (trivialCofibrations D) (fibrations D) (L.map f ≫ r₀.i)
  have hα : projectiveFibrations J SSet.{u} r₁.p := by
    rw [← projectiveKanQuillenModelCategory_fibrations J]
    exact r₁.hp
  have hF₁ : ∀ j, (r₁.Z.obj j).KanComplex := kanComplex_of_projectiveFibration r₁.p hF₀ hα
  let r₂ := factorizationData (trivialCofibrations D) (fibrations D) (L.map g ≫ r₀.i)
  have hβ : projectiveFibrations J SSet.{u} r₂.p := by
    rw [← projectiveKanQuillenModelCategory_fibrations J]
    exact r₂.hp
  have hF₂ : ∀ j, (r₂.Z.obj j).KanComplex := kanComplex_of_projectiveFibration r₂.p hF₀ hβ
  let m₀ : Q₀ ⟶ R.obj r₀.Z := A.homEquiv Q₀ r₀.Z r₀.i
  let m₁ : Q₁ ⟶ R.obj r₁.Z := A.homEquiv Q₁ r₁.Z r₁.i
  let m₂ : Q₂ ⟶ R.obj r₂.Z := A.homEquiv Q₂ r₂.Z r₂.i
  have hm_of_tc {Q : Over (nerve J)} {F : D} (hF : ∀ j, (F.obj j).KanComplex)
      (i : L.obj Q ⟶ F) (hi : trivialCofibrations D i) :
      covariantHEquivalences (nerve J) (A.homEquiv Q F i) := by
    apply (RelativeNerve.covariantHEquivalences_iff_geometric_mate hF _).2
    rw [Equiv.symm_apply_apply]
    have hf := (weakEquivalence_iff i).1 ((mem_trivialCofibrations_iff i).1 hi).2
    rw [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at hf
    exact hf
  have hcomm₁ : m₁ ≫ R.map r₁.p = f ≫ m₀ := by
    change A.homEquiv Q₁ r₁.Z r₁.i ≫ R.map r₁.p = f ≫ A.homEquiv Q₀ r₀.Z r₀.i
    rw [← A.homEquiv_naturality_right, ← A.homEquiv_naturality_left, r₁.fac]
  have hcomm₂ : m₂ ≫ R.map r₂.p = g ≫ m₀ := by
    change A.homEquiv Q₂ r₂.Z r₂.i ≫ R.map r₂.p = g ≫ A.homEquiv Q₀ r₀.Z r₀.i
    rw [← A.homEquiv_naturality_right, ← A.homEquiv_naturality_left, r₂.fac]
  exact ⟨r₁.Z, r₂.Z, r₀.Z, r₁.p, r₂.p, m₁, m₂, m₀, hF₁, hF₂, hF₀, hα, hcomm₁, hcomm₂,
    hm_of_tc hF₁ r₁.i r₁.hi, hm_of_tc hF₂ r₂.i r₂.hi, hm_of_tc hF₀ r₀.i r₀.hi⟩

set_option backward.isDefEq.respectTransparency false in
private theorem covariantHEquivalences_pullbackMap_of_leftFibrations {S : SSet.{u}}
    {A B Z A' B' Z' : Over S}
    {f : A ⟶ Z} {g : B ⟶ Z} {f' : A' ⟶ Z'} {g' : B' ⟶ Z'}
    (a : A ⟶ A') (b : B ⟶ B') (z : Z ⟶ Z')
    (ha : a ≫ f' = f ≫ z) (hb : b ≫ g' = g ≫ z)
    (hA : leftFibrations A.hom) (hB : leftFibrations B.hom) (hZ : leftFibrations Z.hom)
    (hA' : leftFibrations A'.hom) (hB' : leftFibrations B'.hom) (hZ' : leftFibrations Z'.hom)
    (hf : leftFibrations f.left) (hf' : leftFibrations f'.left)
    (hWa : covariantHEquivalences S a) (hWb : covariantHEquivalences S b)
    (hWz : covariantHEquivalences S z) :
    covariantHEquivalences S (pullback.map f g f' g' a b z ha.symm hb.symm) := by
  have hP := leftFibrations_overPullback_of_leftFibrations f g hB hf
  have hP' := leftFibrations_overPullback_of_leftFibrations f' g' hB' hf'
  apply (covariantHEquivalences_iff_geometric_vertexFibres _ hP hP').2
  intro s
  let V := kanFiber s
  let : (Over.pullback s).IsRightAdjoint := (Over.mapPullbackAdj s).isRightAdjoint
  let : (Over.forget (Δ[0] : SSet.{u})).IsEquivalence :=
    (Over.equivalenceOfIsTerminal stdSimplex.isTerminalObj₀).isEquivalence_functor
  have kA : (V.obj A).KanComplex := kanComplex_kanFiber s A hA
  have kB : (V.obj B).KanComplex := kanComplex_kanFiber s B hB
  have kZ : (V.obj Z).KanComplex := kanComplex_kanFiber s Z hZ
  have kA' : (V.obj A').KanComplex := kanComplex_kanFiber s A' hA'
  have kB' : (V.obj B').KanComplex := kanComplex_kanFiber s B' hB'
  have kZ' : (V.obj Z').KanComplex := kanComplex_kanFiber s Z' hZ'
  have kf : Fibration (V.map f) := by
    let : (V.obj Z).KanComplex := kZ
    exact fibration_of_leftFibrations_of_kanComplex (V.map f) (overPullback_map_leftFibrations s f hf)
  have kf' : Fibration (V.map f') := by
    let : (V.obj Z').KanComplex := kZ'
    exact fibration_of_leftFibrations_of_kanComplex (V.map f')
      (overPullback_map_leftFibrations s f' hf')
  have hVeq {X Y : Over S} (m : X ⟶ Y) (hX : leftFibrations X.hom) (hY : leftFibrations Y.hom)
      (hm : covariantHEquivalences S m) : HasSimplicialHomotopyInverse (V.map m) := by
    let : (V.obj X).KanComplex := kanComplex_kanFiber s X hX
    let : (V.obj Y).KanComplex := kanComplex_kanFiber s Y hY
    have hg := (covariantHEquivalences_iff_geometric_vertexFibres m hX hY).1 hm s
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hg)
  have hha : V.map a ≫ V.map f' = V.map f ≫ V.map z := by rw [← V.map_comp, ha, V.map_comp]
  have hhb : V.map b ≫ V.map g' = V.map g ≫ V.map z := by rw [← V.map_comp, hb, V.map_comp]
  have hpb := simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans (V.map b) (V.map a) (V.map z)
      hhb hha (hVeq b hB hB' hWb) (hVeq a hA hA' hWa) (hVeq z hZ hZ' hWz))
  let e := PreservesPullback.iso V f g
  let e' := PreservesPullback.iso V f' g'
  have hcomp : V.map (pullback.map f g f' g' a b z ha.symm hb.symm) ≫ e'.hom =
      e.hom ≫ pullback.map (V.map f) (V.map g) (V.map f') (V.map g')
        (V.map a) (V.map b) (V.map z) hha.symm hhb.symm := by
    apply pullback.hom_ext
    · rw [Category.assoc, PreservesPullback.iso_hom_fst, ← V.map_comp, pullback.lift_fst,
        V.map_comp, Category.assoc, pullback.lift_fst, PreservesPullback.iso_hom_fst_assoc]
    · rw [Category.assoc, PreservesPullback.iso_hom_snd, ← V.map_comp, pullback.lift_snd,
        V.map_comp, Category.assoc, pullback.lift_snd, PreservesPullback.iso_hom_snd_assoc]
  change simplicialGeometricWeakEquivalences
    (V.map (pullback.map f g f' g' a b z ha.symm hb.symm))
  apply (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ e'.hom).1
  rw [hcomp, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
  exact hpb

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_colimit_desc_rightConePullback {J : Type u} [SmallCategory J]
    [CategoryTheory.IsFiltered J] {F₁ F₂ F₀ : OrdinaryRightCone J ⥤ SSet.{u}}
    (α : F₁ ⟶ F₀) (β : F₂ ⟶ F₀)
    (hF₁ : ∀ j, (F₁.obj j).KanComplex) (hF₂ : ∀ j, (F₂.obj j).KanComplex)
    (hF₀ : ∀ j, (F₀.obj j).KanComplex)
    (hα : projectiveFibrations (OrdinaryRightCone J) SSet.{u} α)
    (h₁ : simplicialGeometricWeakEquivalences (colimit.desc _ (coconeOfRightCone F₁)))
    (h₂ : simplicialGeometricWeakEquivalences (colimit.desc _ (coconeOfRightCone F₂)))
    (h₀ : simplicialGeometricWeakEquivalences (colimit.desc _ (coconeOfRightCone F₀))) :
    simplicialGeometricWeakEquivalences (colimit.desc _ (coconeOfRightCone (pullback α β))) := by
  let V := (Functor.whiskeringLeft J (OrdinaryRightCone J) SSet.{u}).obj (OrdinaryRightCone.incl J)
  let E := (evaluation (OrdinaryRightCone J) SSet.{u}).obj (OrdinaryRightCone.apex J)
  let C : (J ⥤ SSet.{u}) ⥤ SSet.{u} := colim
  let : PreservesLimitsOfShape WalkingCospan C := by
    refine preservesLimitsOfShape_of_evaluation C WalkingCospan fun n ↦ ?_
    let Ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj n
    exact preservesLimitsOfShape_of_natIso (preservesColimitNatIso (J := J) Ev).symm
  let eV := PreservesPullback.iso V α β
  let eC := PreservesPullback.iso C (V.map α) (V.map β)
  let eE := PreservesPullback.iso E α β
  let : (colimit (OrdinaryRightCone.incl J ⋙ F₁)).KanComplex :=
    kanComplex_colimit_of_filtered (OrdinaryRightCone.incl J ⋙ F₁) (fun j ↦ hF₁ (Join.left j))
  let : (colimit (OrdinaryRightCone.incl J ⋙ F₂)).KanComplex :=
    kanComplex_colimit_of_filtered (OrdinaryRightCone.incl J ⋙ F₂) (fun j ↦ hF₂ (Join.left j))
  let : (colimit (OrdinaryRightCone.incl J ⋙ F₀)).KanComplex :=
    kanComplex_colimit_of_filtered (OrdinaryRightCone.incl J ⋙ F₀) (fun j ↦ hF₀ (Join.left j))
  let : (coconeOfRightCone F₁).pt.KanComplex := hF₁ (OrdinaryRightCone.apex J)
  let : (coconeOfRightCone F₂).pt.KanComplex := hF₂ (OrdinaryRightCone.apex J)
  let : (coconeOfRightCone F₀).pt.KanComplex := hF₀ (OrdinaryRightCone.apex J)
  let : Fibration (colimMap (V.map α)) :=
    SSet.fibration_colimMap_of_filtered (V.map α) (fun j ↦ (projectiveFibrations_iff α).1 hα _)
  let : Fibration (E.map α) := (projectiveFibrations_iff α).1 hα (OrdinaryRightCone.apex J)
  have toHom {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (m : X ⟶ Y)
      (hm : simplicialGeometricWeakEquivalences m) : HasSimplicialHomotopyInverse m :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan m).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map m).1 hm)
  have hnat {G H : OrdinaryRightCone J ⥤ SSet.{u}} (φ : G ⟶ H) :
      colimit.desc (OrdinaryRightCone.incl J ⋙ G) (coconeOfRightCone G) ≫ E.map φ =
        colimMap (V.map φ) ≫ colimit.desc (OrdinaryRightCone.incl J ⋙ H) (coconeOfRightCone H) := by
    apply colimit.hom_ext
    intro j
    have hL : colimit.ι (OrdinaryRightCone.incl J ⋙ G) j ≫
        colimit.desc (OrdinaryRightCone.incl J ⋙ G) (coconeOfRightCone G) =
        (coconeOfRightCone G).ι.app j := colimit.ι_desc _ _
    have hR : colimit.ι (OrdinaryRightCone.incl J ⋙ H) j ≫
        colimit.desc (OrdinaryRightCone.incl J ⋙ H) (coconeOfRightCone H) =
        (coconeOfRightCone H).ι.app j := colimit.ι_desc _ _
    rw [← Category.assoc, hL, ← Category.assoc, ι_colimMap, Category.assoc]
    change (coconeOfRightCone G).ι.app j ≫ φ.app (OrdinaryRightCone.apex J) =
      φ.app (Join.left j) ≫ colimit.ι (OrdinaryRightCone.incl J ⋙ H) j ≫
        colimit.desc (OrdinaryRightCone.incl J ⋙ H) (coconeOfRightCone H)
    rw [hR]
    exact φ.naturality ((OrdinaryRightCone.apexIsTerminal J).from (Join.left j))
  have hmap := simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
      (colimit.desc _ (coconeOfRightCone F₂))
      (colimit.desc _ (coconeOfRightCone F₁))
      (colimit.desc _ (coconeOfRightCone F₀))
      (hnat β) (hnat α) (toHom _ h₂) (toHom _ h₁) (toHom _ h₀))
  have hcomp : colimit.desc _ (coconeOfRightCone (pullback α β)) ≫ eE.hom =
      (C.map eV.hom ≫ eC.hom) ≫
        pullback.map (colimMap (V.map α)) (colimMap (V.map β)) (E.map α) (E.map β)
          (colimit.desc _ (coconeOfRightCone F₁))
          (colimit.desc _ (coconeOfRightCone F₂))
          (colimit.desc _ (coconeOfRightCone F₀))
          (hnat α).symm (hnat β).symm := by
    apply colimit.hom_ext
    intro j
    apply pullback.hom_ext
    · rw [← Category.assoc, ← Category.assoc, colimit.ι_desc, Category.assoc,
        PreservesPullback.iso_hom_fst]
      have heCfst : eC.hom ≫ pullback.fst (colimMap (V.map α)) (colimMap (V.map β)) =
          C.map (pullback.fst (V.map α) (V.map β)) := PreservesPullback.iso_hom_fst C (V.map α) (V.map β)
      rw [Category.assoc, Category.assoc, Category.assoc, pullback.lift_fst,
        ← Category.assoc (C.map eV.hom), ← Category.assoc (colimit.ι _ j),
        colimit.ι_map_assoc, Category.assoc, Category.assoc, ← Category.assoc eC.hom,
        heCfst, colim_map, ι_colimMap_assoc]
      have hev : eV.hom.app j ≫ (pullback.fst (V.map α) (V.map β)).app j =
          (pullback.fst α β).app (Join.left j) :=
        NatTrans.congr_app (PreservesPullback.iso_hom_fst V α β) j
      have hdesc : colimit.ι (OrdinaryRightCone.incl J ⋙ F₁) j ≫
          colimit.desc (OrdinaryRightCone.incl J ⋙ F₁) (coconeOfRightCone F₁) =
          (coconeOfRightCone F₁).ι.app j := colimit.ι_desc _ _
      change (pullback α β).map ((OrdinaryRightCone.apexIsTerminal J).from (Join.left j)) ≫
          (pullback.fst α β).app (OrdinaryRightCone.apex J) =
        eV.hom.app j ≫ (pullback.fst (V.map α) (V.map β)).app j ≫
          colimit.ι (OrdinaryRightCone.incl J ⋙ F₁) j ≫
            colimit.desc (OrdinaryRightCone.incl J ⋙ F₁) (coconeOfRightCone F₁)
      rw [← Category.assoc, hev, hdesc]
      exact (pullback.fst α β).naturality ((OrdinaryRightCone.apexIsTerminal J).from (Join.left j))
    · rw [← Category.assoc, ← Category.assoc, colimit.ι_desc, Category.assoc,
        PreservesPullback.iso_hom_snd]
      have heCsnd : eC.hom ≫ pullback.snd (colimMap (V.map α)) (colimMap (V.map β)) =
          C.map (pullback.snd (V.map α) (V.map β)) := PreservesPullback.iso_hom_snd C (V.map α) (V.map β)
      rw [Category.assoc, Category.assoc, Category.assoc, pullback.lift_snd,
        ← Category.assoc (C.map eV.hom), ← Category.assoc (colimit.ι _ j),
        colimit.ι_map_assoc, Category.assoc, Category.assoc, ← Category.assoc eC.hom,
        heCsnd, colim_map, ι_colimMap_assoc]
      have hev : eV.hom.app j ≫ (pullback.snd (V.map α) (V.map β)).app j =
          (pullback.snd α β).app (Join.left j) :=
        NatTrans.congr_app (PreservesPullback.iso_hom_snd V α β) j
      have hdesc : colimit.ι (OrdinaryRightCone.incl J ⋙ F₂) j ≫
          colimit.desc (OrdinaryRightCone.incl J ⋙ F₂) (coconeOfRightCone F₂) =
          (coconeOfRightCone F₂).ι.app j := colimit.ι_desc _ _
      change (pullback α β).map ((OrdinaryRightCone.apexIsTerminal J).from (Join.left j)) ≫
          (pullback.snd α β).app (OrdinaryRightCone.apex J) =
        eV.hom.app j ≫ (pullback.snd (V.map α) (V.map β)).app j ≫
          colimit.ι (OrdinaryRightCone.incl J ⋙ F₂) j ≫
            colimit.desc (OrdinaryRightCone.incl J ⋙ F₂) (coconeOfRightCone F₂)
      rw [← Category.assoc, hev, hdesc]
      exact (pullback.snd α β).naturality ((OrdinaryRightCone.apexIsTerminal J).from (Join.left j))
  apply (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ eE.hom).1
  rw [hcomp, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
  exact hmap

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_restrict_pullbackInSlice_nerve {J : Type u} [SmallCategory J]
    [CategoryTheory.IsFiltered J]
    {Q₁ Q₂ Q₀ : Over (nerve (OrdinaryRightCone J))} (f : Q₁ ⟶ Q₀) (g : Q₂ ⟶ Q₀)
    (hQ₁ : leftFibrations Q₁.hom) (hQ₂ : leftFibrations Q₂.hom) (hQ₀ : leftFibrations Q₀.hom)
    (hf : leftFibrations f.left)
    (hg₁ : restrictionGeometric (nerveMap (OrdinaryRightCone.incl J)) Q₁)
    (hg₂ : restrictionGeometric (nerveMap (OrdinaryRightCone.incl J)) Q₂)
    (hg₀ : restrictionGeometric (nerveMap (OrdinaryRightCone.incl J)) Q₀) :
    restrictionGeometric (nerveMap (OrdinaryRightCone.incl J)) (pullback f g) := by
  let a := nerveMap (OrdinaryRightCone.incl J)
  let R := relativeNerveFunctor (C := OrdinaryRightCone J)
  obtain ⟨F₁, F₂, F₀, α, β, m₁, m₂, m₀, hF₁, hF₂, hF₀, hα, hcomm₁, hcomm₂, hm₁, hm₂, hm₀⟩ :=
    exists_relativeNerveKanCospan f g
  have hR₁ : leftFibrations (R.obj F₁).hom := leftFibrations_relativeNerveProjection F₁ hF₁
  have hR₂ : leftFibrations (R.obj F₂).hom := leftFibrations_relativeNerveProjection F₂ hF₂
  have hR₀ : leftFibrations (R.obj F₀).hom := leftFibrations_relativeNerveProjection F₀ hF₀
  have hRα : leftFibrations (R.map α).left := relativeNerve_map_leftFibrations α hα
  have hc₁ : simplicialGeometricWeakEquivalences (colimit.desc _ (coconeOfRightCone F₁)) :=
    (geometric_restrict_relativeNerve_iff_colimit_desc F₁ hF₁).1
      ((geometric_restriction_iff_of_covariantHEquivalences a m₁ hQ₁ hR₁ hm₁).1 hg₁)
  have hc₂ : simplicialGeometricWeakEquivalences (colimit.desc _ (coconeOfRightCone F₂)) :=
    (geometric_restrict_relativeNerve_iff_colimit_desc F₂ hF₂).1
      ((geometric_restriction_iff_of_covariantHEquivalences a m₂ hQ₂ hR₂ hm₂).1 hg₂)
  have hc₀ : simplicialGeometricWeakEquivalences (colimit.desc _ (coconeOfRightCone F₀)) :=
    (geometric_restrict_relativeNerve_iff_colimit_desc F₀ hF₀).1
      ((geometric_restriction_iff_of_covariantHEquivalences a m₀ hQ₀ hR₀ hm₀).1 hg₀)
  have hpbW := covariantHEquivalences_pullbackMap_of_leftFibrations m₁ m₂ m₀ hcomm₁ hcomm₂
    hQ₁ hQ₂ hQ₀ hR₁ hR₂ hR₀ hf hRα hm₁ hm₂ hm₀
  have hpbL := leftFibrations_overPullback_of_leftFibrations f g hQ₂ hf
  have hpbRL := leftFibrations_overPullback_of_leftFibrations (R.map α) (R.map β) hR₂ hRα
  apply (geometric_restriction_iff_of_covariantHEquivalences a
    (pullback.map f g (R.map α) (R.map β) m₁ m₂ m₀ hcomm₁.symm hcomm₂.symm) hpbL hpbRL hpbW).2
  let : R.IsRightAdjoint := (RelativeNerve.adjunction (C := OrdinaryRightCone J)).isRightAdjoint
  let e : R.obj (pullback α β) ≅ pullback (R.map α) (R.map β) :=
    PreservesPullback.iso R α β
  have hFpb (j : OrdinaryRightCone J) : ((pullback α β).obj j).KanComplex := by
    let ev := (evaluation (OrdinaryRightCone J) SSet.{u}).obj j
    let ej : (pullback α β).obj j ≅ pullback (α.app j) (β.app j) :=
      PreservesPullback.iso ev α β
    let : (F₁.obj j).KanComplex := hF₁ j
    let : (F₂.obj j).KanComplex := hF₂ j
    let : (F₀.obj j).KanComplex := hF₀ j
    let : Fibration (α.app j) := (projectiveFibrations_iff α).1 hα j
    let : Fibration (pullback.snd (α.app j) (β.app j)) := kanFibration_pullback_snd _ _
    let : (pullback (α.app j) (β.app j)).KanComplex :=
      isFibrant_of_fibration (pullback.snd (α.app j) (β.app j))
    exact (isFibrant_iff_of_isTerminal (ej.hom ≫ terminal.from _) terminalIsTerminal).2
      inferInstance
  have hRLpb : leftFibrations (R.obj (pullback α β)).hom :=
    leftFibrations_relativeNerveProjection (pullback α β) hFpb
  exact ((LeftFibrationCovariantZigzag.of_iso e.symm hRLpb).geometric_restriction_iff a).2
    ((geometric_restrict_relativeNerve_iff_colimit_desc (pullback α β) hFpb).2
      (geometric_colimit_desc_rightConePullback α β hF₁ hF₂ hF₀ hα hc₁ hc₂ hc₀))

/-! ### Tower helpers -/

private theorem exists_ambient_uncountable_bound {κ : Cardinal.{v}}
    (hκ : Cardinal.aleph0.{v} < κ) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ Cardinal.aleph0.{u} < τ ∧
      Cardinal.lift.{v} τ ≤ Cardinal.lift.{u} κ := by
  refine ⟨Order.succ Cardinal.aleph0.{u}, Cardinal.isRegular_succ le_rfl,
    Order.lt_succ Cardinal.aleph0.{u}, ?_⟩
  rw [Cardinal.lift_succ, Cardinal.lift_aleph0]
  have hlift : Cardinal.lift.{u} Cardinal.aleph0.{v} < Cardinal.lift.{u} κ :=
    Cardinal.lift_lt.2 hκ
  rw [Cardinal.lift_aleph0] at hlift
  exact Order.succ_le_of_lt hlift

private theorem hasCardinalLT_arrow_natOp {τ : Cardinal.{u}} (hτ : Cardinal.aleph0.{u} < τ) :
    HasCardinalLT (Arrow ℕᵒᵖ) τ := by
  have hle : Cardinal.mk (Arrow ℕᵒᵖ) ≤ Cardinal.aleph0.{0} := by
    have hinj : Function.Injective (fun a : Arrow ℕᵒᵖ ↦ (a.left.unop, a.right.unop)) := by
      intro a b h
      cases a with | mk la ra fa =>
      cases b with | mk lb rb fb =>
      dsimp only at h
      have h1 : la = lb := Opposite.unop_injective (Prod.mk.inj h).1
      have h2 : ra = rb := Opposite.unop_injective (Prod.mk.inj h).2
      subst h1; subst h2
      congr 1
      exact Subsingleton.elim _ _
    calc Cardinal.mk (Arrow ℕᵒᵖ)
        ≤ Cardinal.mk (ℕ × ℕ) := Cardinal.mk_le_of_injective hinj
      _ = Cardinal.aleph0.{0} := by simp
  rw [HasCardinalLT]
  simpa only [Cardinal.lift_id'.{0, u}] using
    (calc Cardinal.lift.{u, 0} (Cardinal.mk (Arrow ℕᵒᵖ))
        ≤ Cardinal.lift.{u, 0} Cardinal.aleph0.{0} := Cardinal.lift_le.2 hle
      _ = Cardinal.aleph0.{u} := Cardinal.lift_aleph0
      _ < τ := hτ)

private theorem kanComplex_limit_of_kanTower (F : ℕᵒᵖ ⥤ SSet.{u})
    (hF₀ : (F.obj (op 0)).KanComplex)
    (hF : ∀ n : ℕ, Fibration (F.map (towerStep n))) :
    (limit F).KanComplex := by
  let : IsConnected ℕᵒᵖ := IsCofiltered.isConnected _
  let P : SSet.{u} := Δ[0]
  let t : F ⟶ (Functor.const ℕᵒᵖ).obj P :=
    { app := fun _ ↦ stdSimplex.isTerminalObj₀.from _
      naturality := fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _ }
  let F' : ℕᵒᵖ ⥤ Over P :=
    { obj := fun n ↦ Over.mk (t.app n)
      map := fun f ↦ Over.homMk (F.map f) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      map_id := fun _ ↦ Over.OverMorphism.ext (F.map_id _)
      map_comp := fun _ _ ↦ Over.OverMorphism.ext (F.map_comp _ _) }
  have h₀ : leftFibrations (F'.obj (op 0)).hom := by
    let : Fibration (F'.obj (op 0)).hom :=
      (isFibrant_iff_of_isTerminal (stdSimplex.isTerminalObj₀.from (F.obj (op 0)))
        stdSimplex.isTerminalObj₀).1 hF₀
    exact leftFibrations_of_kanFibration (F'.obj (op 0)).hom
  have hstep (n : ℕ) : leftFibrations (F'.map (towerStep n)).left := by
    let : Fibration (F'.map (towerStep n)).left := hF n
    exact leftFibrations_of_kanFibration (F'.map (towerStep n)).left
  have hlimL : leftFibrations (limit F').hom := leftFibrations_limit_of_tower F' h₀ hstep
  let : P.KanComplex := kanComplex_standardPoint
  let : Fibration (limit F').hom := fibration_of_leftFibrations_of_kanComplex (limit F').hom hlimL
  let : (limit F').left.KanComplex := isFibrant_of_fibration (limit F').hom
  let e : (limit F').left ≅ limit F := preservesLimitIso (Over.forget P) F'
  exact (isFibrant_iff_of_isTerminal (e.inv ≫ terminal.from _) terminalIsTerminal).2
    inferInstance

private theorem exists_projectiveFibrantTowerComparison {J : Type u} [SmallCategory J]
    (Q : ℕᵒᵖ ⥤ Over (nerve J)) :
    ∃ (G : ℕᵒᵖ ⥤ (J ⥤ SSet.{u})) (m : Q ⟶ G ⋙ relativeNerveFunctor (C := J)),
      (∀ n j, ((G.obj (op n)).obj j).KanComplex) ∧
      (∀ n, projectiveFibrations J SSet.{u} (G.map (towerStep n))) ∧
      IsCovariantFibrantTower (G ⋙ relativeNerveFunctor (C := J)) ∧
      (∀ n, covariantHEquivalences (nerve J) (m.app (op n))) := by
  let A := RelativeNerve.adjunction (C := J)
  let L := RelativeNerve.leftAdjointFunctor (C := J)
  let R := relativeNerveFunctor (C := J)
  let D := J ⥤ SSet.{u}
  let : ModelCategory D := projectiveKanQuillenModelCategory J
  let start := factorizationData (trivialCofibrations D) (fibrations D)
    (terminal.from (L.obj (Q.obj (op 0))))
  let Stage (n : ℕ) :=
    Σ G : D, { i : L.obj (Q.obj (op n)) ⟶ G // trivialCofibrations D i }
  let stageMap {n : ℕ} (Z : Stage n) : L.obj (Q.obj (op n)) ⟶ Z.1 := Z.2.val
  let advance (n : ℕ) (Z : Stage n) :=
    factorizationData (trivialCofibrations D) (fibrations D)
      (L.map (Q.map (towerStep n)) ≫ stageMap Z)
  let Z : ∀ n, Stage n := Nat.rec
    ⟨start.Z, ⟨start.i, start.hi⟩⟩
    (fun n prev ↦ ⟨(advance n prev).Z, ⟨(advance n prev).i, (advance n prev).hi⟩⟩)
  let arrow (n : ℕ) : (Z (n + 1)).1 ⟶ (Z n).1 := (advance n (Z n)).p
  let G : ℕᵒᵖ ⥤ D := Functor.ofOpSequence (X := fun n ↦ (Z n).1) arrow
  have hGmap (n : ℕ) : G.map (towerStep n) = arrow n :=
    Functor.ofOpSequence_map_homOfLE_succ (X := fun n ↦ (Z n).1) arrow n
  have hpfib (n : ℕ) : projectiveFibrations J SSet.{u} (G.map (towerStep n)) := by
    rw [hGmap, ← projectiveKanQuillenModelCategory_fibrations J]
    exact (advance n (Z n)).hp
  have hKan0 : ∀ j, ((G.obj (op 0)).obj j).KanComplex := by
    let : Fibration start.p := (fibration_iff _).2 start.hp
    let : IsFibrant (⊤_ D) :=
      (isFibrant_iff_of_isTerminal (𝟙 (⊤_ D)) terminalIsTerminal).2 inferInstance
    let : IsFibrant start.Z := isFibrant_of_fibration start.p
    exact RelativeNerve.kanComplex_obj_of_projectiveFibrant start.Z
  have hKan : ∀ n j, ((G.obj (op n)).obj j).KanComplex := by
    intro n
    induction n with
    | zero => exact hKan0
    | succ n ih => exact kanComplex_of_projectiveFibration (G.map (towerStep n)) ih (hpfib n)
  let i : Q ⋙ L ⟶ G := NatTrans.ofOpSequence (fun n ↦ stageMap (Z n)) (by
    intro n
    rw [hGmap]
    exact (advance n (Z n)).fac.symm)
  let m : Q ⟶ G ⋙ R :=
    { app := fun n ↦ A.homEquiv (Q.obj n) (G.obj n) (i.app n)
      naturality := fun {n k} f ↦ by
        change Q.map f ≫ A.homEquiv (Q.obj k) (G.obj k) (i.app k) =
          A.homEquiv (Q.obj n) (G.obj n) (i.app n) ≫ R.map (G.map f)
        rw [← A.homEquiv_naturality_left, ← A.homEquiv_naturality_right]
        exact congrArg (A.homEquiv (Q.obj n) (G.obj k)) (i.naturality f) }
  have hcovTower : IsCovariantFibrantTower (G ⋙ R) := by
    obtain ⟨M, _, _, hC, hW, hF, _, _⟩ := exists_covariantModelCategory (nerve J)
    let : ModelCategory (Over (nerve J)) := M
    have hQ := RelativeNerve.isQuillenAdjunction_relativeNerve (C := J) hC hW
    refine ⟨?_, fun n ↦ ?_⟩
    · have ht : fibrations D (terminal.from (G.obj (op 0))) := by
        have : terminal.from (G.obj (op 0)) = start.p := terminal.hom_ext _ _
        rw [this]
        exact start.hp
      have hRf := isQuillenAdjunction_map_fibration hQ _ ht
      let : R.IsRightAdjoint := A.isRightAdjoint
      have hterm : IsTerminal (R.obj (⊤_ D)) := terminalIsTerminal.isTerminalObj R (⊤_ D)
      let e : R.obj (⊤_ D) ≅ Over.mk (𝟙 (nerve J)) :=
        hterm.uniqueUpToIso Over.mkIdTerminal
      have heq : Over.mkIdTerminal.from ((G ⋙ R).obj (op 0)) =
          R.map (terminal.from (G.obj (op 0))) ≫ e.hom :=
        Over.mkIdTerminal.hom_ext _ _
      rw [← hF, heq]
      exact fibrations_comp_iso hRf e
    · have hp : fibrations D (G.map (towerStep n)) := by
        rw [projectiveKanQuillenModelCategory_fibrations J]
        exact hpfib n
      exact hF ▸ isQuillenAdjunction_map_fibration hQ _ hp
  have hmCov (n : ℕ) : covariantHEquivalences (nerve J) (m.app (op n)) := by
    apply (RelativeNerve.covariantHEquivalences_iff_geometric_mate (hKan n) _).2
    change ∀ c, simplicialGeometricWeakEquivalences
      (((A.homEquiv (Q.obj (op n)) (G.obj (op n))).symm
        (A.homEquiv (Q.obj (op n)) (G.obj (op n)) (i.app (op n)))).app c)
    rw [Equiv.symm_apply_apply]
    have hi : trivialCofibrations D (i.app (op n)) := (Z n).2.property
    have hf := (weakEquivalence_iff _).1 ((mem_trivialCofibrations_iff _).1 hi).2
    rw [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at hf
    exact hf
  exact ⟨G, m, hKan, hpfib, hcovTower, hmCov⟩

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_colimit_desc_rightConeTower {J : Type u} [SmallCategory J]
    {τ : Cardinal.{u}} [Fact τ.IsRegular] [IsCardinalFiltered J τ]
    (hτ : Cardinal.aleph0.{u} < τ)
    (G : ℕᵒᵖ ⥤ (OrdinaryRightCone J ⥤ SSet.{u}))
    (hKan : ∀ n j, ((G.obj (op n)).obj j).KanComplex)
    (hpfib : ∀ n, projectiveFibrations (OrdinaryRightCone J) SSet.{u} (G.map (towerStep n)))
    (hc : ∀ n, simplicialGeometricWeakEquivalences
      (colimit.desc _ (coconeOfRightCone (G.obj (op n))))) :
    simplicialGeometricWeakEquivalences (colimit.desc _ (coconeOfRightCone (limit G))) := by
  let : CategoryTheory.IsFiltered J := isFiltered_of_isCardinalFiltered J τ
  let V := (Functor.whiskeringLeft J (OrdinaryRightCone J) SSet.{u}).obj (OrdinaryRightCone.incl J)
  let E := (evaluation (OrdinaryRightCone J) SSet.{u}).obj (OrdinaryRightCone.apex J)
  let C : (J ⥤ SSet.{u}) ⥤ SSet.{u} := colim
  let : PreservesLimitsOfShape ℕᵒᵖ C :=
    cardinalFilteredSimplicialColim_preservesLimitsOfShape (hasCardinalLT_arrow_natOp hτ)
  let eV : V.obj (limit G) ≅ limit (G ⋙ V) := preservesLimitIso V G
  let eC : C.obj (limit (G ⋙ V)) ≅ limit ((G ⋙ V) ⋙ C) := preservesLimitIso C (G ⋙ V)
  let eE : E.obj (limit G) ≅ limit (G ⋙ E) := preservesLimitIso E G
  let α : (G ⋙ V) ⋙ C ⟶ G ⋙ E :=
    { app := fun n ↦ colimit.desc (OrdinaryRightCone.incl J ⋙ G.obj n)
        (coconeOfRightCone (G.obj n))
      naturality := fun {n k} f ↦ by
        apply colimit.hom_ext
        intro j
        have hL : colimit.ι (OrdinaryRightCone.incl J ⋙ G.obj k) j ≫
            colimit.desc (OrdinaryRightCone.incl J ⋙ G.obj k) (coconeOfRightCone (G.obj k)) =
            (coconeOfRightCone (G.obj k)).ι.app j := colimit.ι_desc _ _
        have hR : colimit.ι (OrdinaryRightCone.incl J ⋙ G.obj n) j ≫
            colimit.desc (OrdinaryRightCone.incl J ⋙ G.obj n) (coconeOfRightCone (G.obj n)) =
            (coconeOfRightCone (G.obj n)).ι.app j := colimit.ι_desc _ _
        change (colimit.ι (OrdinaryRightCone.incl J ⋙ G.obj n) j ≫ colimMap (V.map (G.map f))) ≫
            colimit.desc (OrdinaryRightCone.incl J ⋙ G.obj k) (coconeOfRightCone (G.obj k)) =
          (colimit.ι (OrdinaryRightCone.incl J ⋙ G.obj n) j ≫
            colimit.desc (OrdinaryRightCone.incl J ⋙ G.obj n) (coconeOfRightCone (G.obj n))) ≫
            (G.map f).app (OrdinaryRightCone.apex J)
        rw [ι_colimMap, Category.assoc, hR]
        change (G.map f).app (Join.left j) ≫
            colimit.ι (OrdinaryRightCone.incl J ⋙ G.obj k) j ≫
              colimit.desc (OrdinaryRightCone.incl J ⋙ G.obj k) (coconeOfRightCone (G.obj k)) = _
        rw [hL]
        exact ((G.map f).naturality ((OrdinaryRightCone.apexIsTerminal J).from (Join.left j))).symm }
  have hKanL (n : ℕ) : (((G ⋙ V) ⋙ C).obj (op n)).KanComplex :=
    kanComplex_colimit_of_filtered (V.obj (G.obj (op n))) (fun j ↦ hKan n (Join.left j))
  have hKanR (n : ℕ) : ((G ⋙ E).obj (op n)).KanComplex := hKan n (OrdinaryRightCone.apex J)
  have hFibL (n : ℕ) : Fibration (((G ⋙ V) ⋙ C).map (towerStep n)) :=
    SSet.fibration_colimMap_of_filtered (V.map (G.map (towerStep n)))
      (fun j ↦ (projectiveFibrations_iff _).1 (hpfib n) (Join.left j))
  have hFibR (n : ℕ) : Fibration ((G ⋙ E).map (towerStep n)) :=
    (projectiveFibrations_iff _).1 (hpfib n) (OrdinaryRightCone.apex J)
  have hStage (n : ℕ) : HasSimplicialHomotopyInverse (α.app (op n)) := by
    let : (((G ⋙ V) ⋙ C).obj (op n)).KanComplex := hKanL n
    let : ((G ⋙ E).obj (op n)).KanComplex := hKanR n
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 (hc n))
  have hlim := simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_limMap_of_kanTowers α hKanL hKanR hFibL hFibR hStage)
  have hcomp : colimit.desc _ (coconeOfRightCone (limit G)) ≫ eE.hom =
      (C.map eV.hom ≫ eC.hom) ≫ limMap α := by
    apply colimit.hom_ext
    intro j
    apply limit.hom_ext
    intro n
    rw [← Category.assoc, ← Category.assoc, colimit.ι_desc, Category.assoc]
    rw [Category.assoc, Category.assoc, Category.assoc,
      limMap_π, ← Category.assoc (C.map eV.hom), ← Category.assoc (colimit.ι _ j),
      colimit.ι_map_assoc]
    have hEπ : eE.hom ≫ limit.π (G ⋙ E) n = E.map (limit.π G n) := preservesLimitIso_hom_π E G n
    have hCπ : eC.hom ≫ limit.π ((G ⋙ V) ⋙ C) n = C.map (limit.π (G ⋙ V) n) :=
      preservesLimitIso_hom_π C (G ⋙ V) n
    have hVπ : eV.hom ≫ limit.π (G ⋙ V) n = V.map (limit.π G n) := preservesLimitIso_hom_π V G n
    rw [hEπ, Category.assoc, Category.assoc, ← Category.assoc eC.hom, hCπ,
      colim_map, ι_colimMap_assoc]
    have hVj : eV.hom.app j ≫ (limit.π (G ⋙ V) n).app j = (limit.π G n).app (Join.left j) :=
      NatTrans.congr_app hVπ j
    have hdesc : colimit.ι (OrdinaryRightCone.incl J ⋙ G.obj n) j ≫
        colimit.desc (OrdinaryRightCone.incl J ⋙ G.obj n) (coconeOfRightCone (G.obj n)) =
        (coconeOfRightCone (G.obj n)).ι.app j := colimit.ι_desc _ _
    change (limit G).map ((OrdinaryRightCone.apexIsTerminal J).from (Join.left j)) ≫
        (limit.π G n).app (OrdinaryRightCone.apex J) =
      eV.hom.app j ≫ (limit.π (G ⋙ V) n).app j ≫
        colimit.ι (OrdinaryRightCone.incl J ⋙ G.obj n) j ≫
          colimit.desc (OrdinaryRightCone.incl J ⋙ G.obj n) (coconeOfRightCone (G.obj n))
    rw [← Category.assoc, hVj, hdesc]
    exact (limit.π G n).naturality ((OrdinaryRightCone.apexIsTerminal J).from (Join.left j))
  apply (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ eE.hom).1
  rw [hcomp, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
  exact hlim

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_restrict_towerInSlice_nerve {J : Type u} [SmallCategory J]
    {τ : Cardinal.{u}} [Fact τ.IsRegular] [IsCardinalFiltered J τ]
    (hτ : Cardinal.aleph0.{u} < τ)
    (Q : ℕᵒᵖ ⥤ Over (nerve (OrdinaryRightCone J)))
    (hQ₀ : leftFibrations (Q.obj (op 0)).hom)
    (hQstep : ∀ n : ℕ, leftFibrations (Q.map (towerStep n)).left)
    (hQg : ∀ n : ℕ, restrictionGeometric (nerveMap (OrdinaryRightCone.incl J)) (Q.obj (op n))) :
    restrictionGeometric (nerveMap (OrdinaryRightCone.incl J)) (limit Q) := by
  let : CategoryTheory.IsFiltered J := isFiltered_of_isCardinalFiltered J τ
  let a := nerveMap (OrdinaryRightCone.incl J)
  let R := relativeNerveFunctor (C := OrdinaryRightCone J)
  obtain ⟨G, m, hKan, hpfib, hcovTower, hmCov⟩ := exists_projectiveFibrantTowerComparison Q
  have hQn : ∀ n, leftFibrations (Q.obj (op n)).hom := by
    intro n
    induction n with
    | zero => exact hQ₀
    | succ n ih =>
      rw [← Over.w (Q.map (towerStep n))]
      exact leftFibrations.comp_mem _ _ (hQstep n) ih
  have hRn (n : ℕ) : leftFibrations ((G ⋙ R).obj (op n)).hom :=
    leftFibrations_relativeNerveProjection (G.obj (op n)) (hKan n)
  have hc (n : ℕ) : simplicialGeometricWeakEquivalences
      (colimit.desc _ (coconeOfRightCone (G.obj (op n)))) :=
    (geometric_restrict_relativeNerve_iff_colimit_desc (G.obj (op n)) (hKan n)).1
      ((geometric_restriction_iff_of_covariantHEquivalences a
        (m.app (op n)) (hQn n) (hRn n) (hmCov n)).1 (hQg n))
  have hlimCov : covariantHEquivalences (nerve (OrdinaryRightCone J)) (limMap m) :=
    covariantHEquivalences_limMap_of_leftFibrationTower m hQ₀ hQstep hcovTower hmCov
  have hlimQL : leftFibrations (limit Q).hom := leftFibrations_limit_of_tower Q hQ₀ hQstep
  have hlimRL : leftFibrations (limit (G ⋙ R)).hom :=
    leftFibrations_limit_of_tower (G ⋙ R) (hRn 0)
      (fun n ↦ relativeNerve_map_leftFibrations _ (hpfib n))
  apply (geometric_restriction_iff_of_covariantHEquivalences a (limMap m)
    hlimQL hlimRL hlimCov).2
  let : R.IsRightAdjoint := (RelativeNerve.adjunction (C := OrdinaryRightCone J)).isRightAdjoint
  let e : R.obj (limit G) ≅ limit (G ⋙ R) := preservesLimitIso R G
  have hKanLim (j : OrdinaryRightCone J) : ((limit G).obj j).KanComplex := by
    let ev := (evaluation (OrdinaryRightCone J) SSet.{u}).obj j
    let ej : (limit G).obj j ≅ limit (G ⋙ ev) := preservesLimitIso ev G
    have hK : (limit (G ⋙ ev)).KanComplex :=
      kanComplex_limit_of_kanTower (G ⋙ ev) (hKan 0 j)
        (fun n ↦ (projectiveFibrations_iff _).1 (hpfib n) j)
    let : (limit (G ⋙ ev)).KanComplex := hK
    exact (isFibrant_iff_of_isTerminal (ej.hom ≫ terminal.from _) terminalIsTerminal).2
      inferInstance
  have hRlimL : leftFibrations (R.obj (limit G)).hom :=
    leftFibrations_relativeNerveProjection (limit G) hKanLim
  exact ((LeftFibrationCovariantZigzag.of_iso e.symm hRlimL).geometric_restriction_iff a).2
    ((geometric_restrict_relativeNerve_iff_colimit_desc (limit G) hKanLim).2
      (geometric_colimit_desc_rightConeTower hτ G hKan hpfib hc))

@[expose] public section

/-! ### Terminal (identity) left fibration -/

/-- The identity left fibration `C ⟶ C` is κ-compact whenever `C` admits small
κ-filtered colimits. -/
theorem IsKappaCompactLeftFibration.id {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) :
    IsKappaCompactLeftFibration.{u, v, w} κ (Over.mk (𝟙 C)) := by
  have hid : leftFibrations (𝟙 C) := leftFibrations.of_isIso (𝟙 C)
  refine (isKappaCompactLeftFibration_iff_geometric hid).2 ⟨hC, fun {K} _ hK c _ ↦ ?_⟩
  let f : pullback (pullback.snd (𝟙 C) c) (simplicialRightConeDiagram.app K) ⟶
      pullback (𝟙 C) c :=
    pullback.fst (pullback.snd (𝟙 C) c) (simplicialRightConeDiagram.app K)
  have hIsIso₁ : IsIso (pullback.snd (𝟙 C) c) := inferInstance
  have hIsIso₂ : IsIso (pullback.snd (pullback.snd (𝟙 C) c) (simplicialRightConeDiagram.app K)) :=
    inferInstance
  have hcomp : f ≫ pullback.snd (𝟙 C) c =
      pullback.snd (pullback.snd (𝟙 C) c) (simplicialRightConeDiagram.app K) ≫
        simplicialRightConeDiagram.app K := pullback.condition
  have hwc : simplicialGeometricWeakEquivalences (simplicialRightConeDiagram.app K) :=
    simplicialGeometricWeakEquivalences_of_isWeaklyContractible
      (simplicialRightConeDiagram.app K) hK.isWeaklyContractible
      (isWeaklyContractible_simplicialRightCone K)
  apply (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso f
    (pullback.snd (𝟙 C) c)).1
  rw [hcomp, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
  exact hwc

/-! ### κ-small products of κ-compact left fibrations -/

set_option backward.isDefEq.respectTransparency false in
/-- A κ-small product in `Over C` of κ-compact left fibrations is κ-compact. -/
theorem IsKappaCompactLeftFibration.pi {I : Type u} {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) (hI : HasCardinalLT I κ)
    (P : I → Over C) (hP : ∀ i, IsKappaCompactLeftFibration.{u, v, w} κ (P i)) :
    IsKappaCompactLeftFibration.{u, v, w} κ (∏ᶜ P) := by
  have hPl (i : I) : leftFibrations (P i).hom := (hP i).2.1
  have hProd : leftFibrations (∏ᶜ P).hom := leftFibrations_productInSlice P hPl
  refine (isKappaCompactLeftFibration_iff_geometric hProd).2 ⟨hC, fun {K} _ hK c hc ↦ ?_⟩
  obtain ⟨τ, hτ, hIτ, hτκ⟩ := exists_ambient_product_bound hC.isRegular hI
  have hKτ : IsKappaFiltered K τ := by
    have hLift : IsKappaFiltered K (Cardinal.lift.{u} κ) := (isKappaFiltered_lift_iff K κ).2 hK
    exact (isKappaFiltered_lift_iff K τ).1 (hLift.of_le hτ.lift hτκ)
  let : Fact τ.IsRegular := ⟨hτ⟩
  obtain ⟨J, _, i, b, hi⟩ := exists_cofinal_filteredPoset hKτ
  let : IsCardinalFiltered J τ := isCardinalFiltered_of_poset_condition b
  let d := simplicialRightConeFunctor.map i ≫ c
  let Q := fun j ↦ (Over.pullback d).obj (P j)
  have hQl (j : I) : leftFibrations (Q j).hom := leftFibrations_pullbackObject d (P j) (hPl j)
  have hQg (j : I) : restrictionGeometric (simplicialRightConeDiagram.app (nerve J)) (Q j) :=
    (restrictionGeometric_reindex_iff hi (P j) (hPl j) c).2
      (((isKappaCompactLeftFibration_iff_geometric (hPl j)).1 (hP j)).2 hK c hc)
  have hpg := geometric_restrict_productInSlice_ordinaryCone hIτ Q hQl hQg
  let : (Over.pullback d).IsRightAdjoint := (Over.mapPullbackAdj d).isRightAdjoint
  let e : (Over.pullback d).obj (∏ᶜ P) ≅ ∏ᶜ Q := PreservesProduct.iso (Over.pullback d) P
  have hz := LeftFibrationCovariantZigzag.of_iso e (leftFibrations_productInSlice Q hQl)
  have hd : restrictionGeometric (simplicialRightConeDiagram.app (nerve J))
      ((Over.pullback d).obj (∏ᶜ P)) :=
    (hz.geometric_restriction_iff (simplicialRightConeDiagram.app (nerve J))).2 hpg
  exact (restrictionGeometric_reindex_iff hi (∏ᶜ P) hProd c).1 hd

/-! ### Pullbacks of κ-compact left fibrations along a left fibration -/

set_option backward.isDefEq.respectTransparency false in
/-- The pullback in `Over C` of κ-compact left fibrations along a left fibration is κ-compact. -/
theorem IsKappaCompactLeftFibration.pullback_of_leftFibrations {C : SSet.{u}} {κ : Cardinal.{v}}
    {P₁ P₂ P₀ : Over C} (f : P₁ ⟶ P₀) (g : P₂ ⟶ P₀)
    (hP₁ : IsKappaCompactLeftFibration.{u, v, w} κ P₁)
    (hP₂ : IsKappaCompactLeftFibration.{u, v, w} κ P₂)
    (hP₀ : IsKappaCompactLeftFibration.{u, v, w} κ P₀)
    (hf : leftFibrations f.left) :
    IsKappaCompactLeftFibration.{u, v, w} κ (pullback f g) := by
  have hC := hP₀.1
  have hP₁l := hP₁.2.1
  have hP₂l := hP₂.2.1
  have hP₀l := hP₀.2.1
  have hPbl := leftFibrations_overPullback_of_leftFibrations f g hP₂l hf
  refine (isKappaCompactLeftFibration_iff_geometric hPbl).2 ⟨hC, fun {K} _ hK c hc ↦ ?_⟩
  let τ : Cardinal.{u} := Cardinal.aleph0.{u}
  have hτ : τ.IsRegular := Cardinal.isRegular_aleph0
  have hτκ : Cardinal.lift.{v} τ ≤ Cardinal.lift.{u} κ := by
    simpa only [τ, Cardinal.lift_aleph0] using hC.isRegular.lift.aleph0_le
  have hKτ : IsKappaFiltered K τ := by
    have hLift : IsKappaFiltered K (Cardinal.lift.{u} κ) := (isKappaFiltered_lift_iff K κ).2 hK
    exact (isKappaFiltered_lift_iff K τ).1 (hLift.of_le hτ.lift hτκ)
  let : Fact τ.IsRegular := ⟨hτ⟩
  obtain ⟨J, _, i, b, hi⟩ := exists_cofinal_filteredPoset hKτ
  let : IsCardinalFiltered J τ := isCardinalFiltered_of_poset_condition b
  let : CategoryTheory.IsFiltered J := isFiltered_of_isCardinalFiltered J τ
  let d := simplicialRightConeFunctor.map i ≫ c
  let eJ := OrdinaryRightCone.nerveIso J
  let a := nerveMap (OrdinaryRightCone.incl J)
  have ha : a ≫ eJ.hom = simplicialRightConeDiagram.app (nerve J) :=
    OrdinaryRightCone.nerveIso_hom_base J
  let F := Over.pullback d ⋙ Over.map eJ.inv
  let : (Over.pullback d).IsRightAdjoint := (Over.mapPullbackAdj d).isRightAdjoint
  let : (Over.map eJ.inv).IsEquivalence := (Over.mapIso eJ.symm).isEquivalence_functor
  have hQl {P : Over C} (hP : leftFibrations P.hom) : leftFibrations (F.obj P).hom :=
    leftFibrations.comp_mem _ _ (leftFibrations_pullbackObject d P hP)
      (leftFibrations.of_isIso eJ.inv)
  have hQg {P : Over C} (hP : IsKappaCompactLeftFibration.{u, v, w} κ P) :
      restrictionGeometric a (F.obj P) := by
    have h1 := (restrictionGeometric_reindex_iff hi P hP.2.1 c).2
      (((isKappaCompactLeftFibration_iff_geometric hP.2.1).1 hP).2 hK c hc)
    exact (restrictionGeometric_overMapIso eJ a ((Over.pullback d).obj P)).2 (ha ▸ h1)
  have hFf : leftFibrations (F.map f).left := overPullback_map_leftFibrations d f hf
  have hnerve := geometric_restrict_pullbackInSlice_nerve (F.map f) (F.map g)
    (hQl hP₁l) (hQl hP₂l) (hQl hP₀l) hFf (hQg hP₁) (hQg hP₂) (hQg hP₀)
  let ePb : F.obj (pullback f g) ≅ pullback (F.map f) (F.map g) :=
    PreservesPullback.iso F f g
  have hz := LeftFibrationCovariantZigzag.of_iso ePb
    (leftFibrations_overPullback_of_leftFibrations (F.map f) (F.map g) (hQl hP₂l) hFf)
  have hd : restrictionGeometric (simplicialRightConeDiagram.app (nerve J))
      ((Over.pullback d).obj (pullback f g)) := by
    have h1 := (hz.geometric_restriction_iff a).2 hnerve
    simpa only [ha] using (restrictionGeometric_overMapIso eJ a
      ((Over.pullback d).obj (pullback f g))).1 h1
  exact (restrictionGeometric_reindex_iff hi (pullback f g) hPbl c).1 hd

/-! ### Inverse towers of κ-compact left fibrations for uncountable regular κ -/

set_option backward.isDefEq.respectTransparency false in
/-- For an uncountable regular cardinal κ, the strict inverse limit in `Over C` of a tower
of κ-compact left fibrations with left-fibration transition maps is κ-compact. -/
theorem IsKappaCompactLeftFibration.limit_tower {C : SSet.{u}} {κ : Cardinal.{v}}
    (hκ : Cardinal.aleph0.{v} < κ) (F : ℕᵒᵖ ⥤ Over C)
    (hF : ∀ n : ℕ, IsKappaCompactLeftFibration.{u, v, w} κ (F.obj (op n)))
    (hstep : ∀ n : ℕ, leftFibrations (F.map (homOfLE (Nat.le_add_right n 1)).op).left) :
    IsKappaCompactLeftFibration.{u, v, w} κ (limit F) := by
  have hC := (hF 0).1
  have hF₀l : leftFibrations (F.obj (op 0)).hom := (hF 0).2.1
  have hlimL : leftFibrations (limit F).hom := leftFibrations_limit_of_tower F hF₀l hstep
  refine (isKappaCompactLeftFibration_iff_geometric hlimL).2 ⟨hC, fun {K} _ hK c hc ↦ ?_⟩
  obtain ⟨τ, hτ, hτ_unc, hτκ⟩ := exists_ambient_uncountable_bound.{u, v} hκ
  have hKτ : IsKappaFiltered K τ := by
    have hLift : IsKappaFiltered K (Cardinal.lift.{u} κ) := (isKappaFiltered_lift_iff K κ).2 hK
    exact (isKappaFiltered_lift_iff K τ).1 (hLift.of_le hτ.lift hτκ)
  let : Fact τ.IsRegular := ⟨hτ⟩
  obtain ⟨J, _, i, b, hi⟩ := exists_cofinal_filteredPoset hKτ
  let : IsCardinalFiltered J τ := isCardinalFiltered_of_poset_condition b
  let d := simplicialRightConeFunctor.map i ≫ c
  let eJ := OrdinaryRightCone.nerveIso J
  let a := nerveMap (OrdinaryRightCone.incl J)
  have ha : a ≫ eJ.hom = simplicialRightConeDiagram.app (nerve J) :=
    OrdinaryRightCone.nerveIso_hom_base J
  let T := Over.pullback d ⋙ Over.map eJ.inv
  let : (Over.pullback d).IsRightAdjoint := (Over.mapPullbackAdj d).isRightAdjoint
  let : (Over.map eJ.inv).IsEquivalence := (Over.mapIso eJ.symm).isEquivalence_functor
  let Q : ℕᵒᵖ ⥤ Over (nerve (OrdinaryRightCone J)) := F ⋙ T
  have hQ₀ : leftFibrations (Q.obj (op 0)).hom :=
    leftFibrations.comp_mem _ _ (leftFibrations_pullbackObject d (F.obj (op 0)) hF₀l)
      (leftFibrations.of_isIso eJ.inv)
  have hQstep (n : ℕ) : leftFibrations (Q.map (towerStep n)).left :=
    overPullback_map_leftFibrations d (F.map (towerStep n)) (hstep n)
  have hQg (n : ℕ) : restrictionGeometric a (Q.obj (op n)) := by
    have h1 := (restrictionGeometric_reindex_iff hi (F.obj (op n)) (hF n).2.1 c).2
      (((isKappaCompactLeftFibration_iff_geometric (hF n).2.1).1 (hF n)).2 hK c hc)
    exact (restrictionGeometric_overMapIso eJ a ((Over.pullback d).obj (F.obj (op n)))).2
      (ha ▸ h1)
  have hnerve := geometric_restrict_towerInSlice_nerve hτ_unc Q hQ₀ hQstep hQg
  let eLim : T.obj (limit F) ≅ limit Q := preservesLimitIso T F
  have hz := LeftFibrationCovariantZigzag.of_iso eLim (leftFibrations_limit_of_tower Q hQ₀ hQstep)
  have hd : restrictionGeometric (simplicialRightConeDiagram.app (nerve J))
      ((Over.pullback d).obj (limit F)) := by
    have h1 := (hz.geometric_restriction_iff a).2 hnerve
    simpa only [ha] using (restrictionGeometric_overMapIso eJ a
      ((Over.pullback d).obj (limit F))).1 h1
  exact (restrictionGeometric_reindex_iff hi (limit F) hlimL c).1 hd

end

end

end HigherToposTheory

module

public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter4.OrdinaryNerveCocones
public import HigherToposTheory.Chapter4.Idempotents
public import HigherToposTheory.Chapter5.AdjunctionUnit
import all HigherToposTheory.Chapter4.OrdinaryNerveCocones
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter4.FullInclusionKanExtensionFunctor
import HigherToposTheory.Chapter2.FinalVertexSubcategory
import HigherToposTheory.Chapter4.FixedTargetSliceComparison
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import LeanFormalizations.Quasicategories.CategoricalEquivalences
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import all HigherToposTheory.Chapter5.FactorizationSystemUniverseLift
import LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration
import HigherToposTheory.Chapter4.NecklaceCubes
import all HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import HigherToposTheory.Chapter5.Presheaves
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.Category.TopCat.Opens
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.FilteredDiagramSimplices
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# The shape of an irreducible space

[HTT Lemma 7.3.6.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=802)
uses the actual open-poset maps of the projection to a point. Restriction to the
nonempty opens of a covering sieve proves descent for inverse image. Evaluation
on the whole point then identifies sheaves there with spaces, so the composite
defining the shape is the identity of the native category of spaces.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace
open CartesianMonoidalCategory LeanFormalizations.Quasicategories MorphismProperty
open scoped Simplicial CategoryTheory.Join CategoryTheory.Prod

namespace HigherToposTheory

noncomputable section

universe u

namespace IrreducibleSpaceShape

variable (X : Type u) [TopologicalSpace X]

/-- The ordinary index of the native presheaves on a space. -/
abbrev OpenIndex := nerve (ULift.{u+1} (Opens X))

/-- Space-valued presheaves on the original opposite poset of opens. -/
abbrev OpenPresheaves := (ihom (OpenIndex X).op).obj spaces.{u}

/-- The open sieves covering a fixed open. The inequalities are inclusions of opens. -/
structure CoveringOpenSieve (U : Opens X) where
  members : Set (Opens X)
  le_open : ∀ {V}, V ∈ members → V ≤ U
  downward : ∀ {V W}, V ≤ W → W ∈ members → V ∈ members
  covers : ∀ x ∈ (U : Set X), ∃ V ∈ members, x ∈ (V : Set X)

namespace CoveringOpenSieve

variable {X} {U : Opens X} (S : CoveringOpenSieve X U)

/-- The original inclusion of covering opens in the poset of all opens. -/
def includeOpens : ULift.{u+1} S.members ⥤ ULift.{u+1} (Opens X) :=
  (show Monotone (fun V : ULift.{u+1} S.members ↦ (ULift.up V.down.val : ULift.{u+1} (Opens X))) from
    fun _ _ h ↦ h).functor

/-- The ordinary cone formed by the original maps of covering opens into the covered open. -/
def openCocone : Cocone S.includeOpens where
  pt := ⟨U⟩
  ι :=
    { app V := homOfLE (S.le_open V.down.property)
      naturality _ _ _ := Subsingleton.elim _ _ }

/-- The literal joined cone in the nerve of the original poset of opens. -/
abbrev openCone := nerveCoconeDiagram S.openCocone

end CoveringOpenSieve

/-- Interpret a contravariant presheaf as a diagram in the opposite category of spaces. -/
def oppositeDiagram (F : (OpenIndex X).op ⟶ spaces.{u}) : OpenIndex X ⟶ spaces.{u}.op :=
  (SSet.opFunctorCompOpFunctorIso.app (OpenIndex X)).inv ≫ SSet.opFunctor.map F

/-- Covering-sieve descent in the actual open-poset nerve, expressed in the opposite of spaces. -/
@[expose] def IsOpenSheaf (F : (OpenIndex X).op ⟶ spaces.{u}) : Prop :=
  ∀ (U : Opens X) (S : CoveringOpenSieve X U),
    IsColimitDiagram (S.openCone ≫ oppositeDiagram X F)

/-- The full subcategory of native space-valued sheaves on the original opens. -/
def OpenSheaves : (OpenPresheaves X).Subcomplex :=
  fullSubcategory (OpenPresheaves X)
    (fun x ↦ IsOpenSheaf X ((functionSpaceVertexEquiv _ _).symm (SSet.HomotopyCategory.objEquiv x)))

/-- The original one-point space. -/
abbrev Point : Type u := PUnit

/-- The original inverse-image map on opens for the projection of the space to the point. -/
def pointPreimage : ULift.{u+1} (Opens (Point.{u})) ⥤ ULift.{u+1} (Opens X) :=
  (show Monotone (fun V : ULift.{u+1} (Opens Point.{u}) ↦
    (ULift.up (Opens.comap (ContinuousMap.const X (PUnit.unit : Point.{u})) V.down) :
      ULift.{u+1} (Opens X))) from fun _ _ h ↦ Set.preimage_mono h).functor

/-- The image of an open under the support map to the point. -/
def supportOpen (U : Opens X) : Opens Point.{u} := by
  classical
  exact if (U : Set X).Nonempty then ⊤ else ⊥

theorem supportOpen_monotone : Monotone (supportOpen X) := by
  classical
  intro U V hUV
  unfold supportOpen
  split
  · rename_i hU
    have hV : (V : Set X).Nonempty := hU.mono hUV
    simp [hV]
  · exact bot_le

/-- The map of open posets sending the empty open to the empty open and each nonempty open to
the whole point. -/
def supportOpens : ULift.{u+1} (Opens X) ⥤ ULift.{u+1} (Opens Point.{u}) :=
  (show Monotone (fun U : ULift.{u+1} (Opens X) ↦
    (ULift.up (supportOpen X U.down) : ULift.{u+1} (Opens Point.{u}))) from
    fun _ _ h ↦ supportOpen_monotone X h).functor

/-- Precomposition with inverse image on opens is the original presheaf global-sections map. -/
def presheafGlobalSections : OpenPresheaves X ⟶ OpenPresheaves (Point.{u}) :=
  (pre (SSet.opFunctor.map (nerveMap (pointPreimage X)))).app spaces.{u}

/-- The actual inverse-image candidate formed by precomposing with support of opens. -/
def presheafFromPoint : OpenPresheaves (Point.{u}) ⟶ OpenPresheaves X :=
  (pre (SSet.opFunctor.map (nerveMap (supportOpens X)))).app spaces.{u}

private theorem join_map_iso {I A B : SSet.{u}} (e : A ≅ B) :
    IsIso (simplicialJoinBifunctor.map (𝟙 I ×ₘ e.hom)) := by
  let i : (I, A) ≅ (I, B) :=
    { hom := 𝟙 I ×ₘ e.hom
      inv := 𝟙 I ×ₘ e.inv
      hom_inv_id := by rw [prod_comp, Category.id_comp, Iso.hom_inv_id, prod_id]
      inv_hom_id := by rw [prod_comp, Category.id_comp, Iso.inv_hom_id, prod_id] }
  exact (simplicialJoinBifunctor.mapIso i).isIso_hom

set_option backward.isDefEq.respectTransparency false in
private theorem coconeDiagram_restrict {I J C : Type u} [SmallCategory I]
    [SmallCategory J] [SmallCategory C] [Quiver.IsThin C] {d : J ⥤ C} (c : Cocone d) (f : I ⥤ J) :
    simplicialJoinBifunctor.map (nerveMap f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      nerveCoconeDiagram c = nerveCoconeDiagram (c.whisker f) := by
  let P := ULift.{u} (Fin 1)
  let e := SSet.stdSimplex.isoNerve.{u} 0
  let n := simplicialJoinBifunctor.map (𝟙 (nerve I) ×ₘ e.inv)
  let : IsIso n := join_map_iso e.symm
  apply (cancel_epi n).1
  have h : n ≫ simplicialJoinBifunctor.map (nerveMap f ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
      simplicialJoinBifunctor.map (nerveMap f ×ₘ 𝟙 (nerve P)) ≫
        simplicialJoinBifunctor.map (𝟙 (nerve J) ×ₘ e.inv) := by
    simp only [n, ← Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]
  have hj : simplicialJoinBifunctor.map (nerveMap f ×ₘ 𝟙 (nerve P)) ≫
      (nerveJoinIso J P).inv = (nerveJoinIso I P).inv ≫ nerveMap (Join.mapPair f (𝟭 P)) := by
    apply (cancel_epi (nerveJoinIso I P).hom).1
    have hv := nerveJoinIso_naturality f (𝟭 P)
    rw [show nerveMap (𝟭 P) = 𝟙 (nerve P) from rfl] at hv
    calc
      (nerveJoinIso I P).hom ≫
          (simplicialJoinBifunctor.map (nerveMap f ×ₘ 𝟙 (nerve P)) ≫ (nerveJoinIso J P).inv) =
        (nerveMap (Join.mapPair f (𝟭 P)) ≫ (nerveJoinIso J P).hom) ≫ (nerveJoinIso J P).inv := by
          rw [← Category.assoc]
          exact congrArg (· ≫ (nerveJoinIso J P).inv) hv.symm
      _ = (nerveJoinIso I P).hom ≫
          ((nerveJoinIso I P).inv ≫ nerveMap (Join.mapPair f (𝟭 P))) := by simp
  rw [← Category.assoc, h, Category.assoc, nerveCoconeDiagram_on_join]
  change _ = simplicialJoinBifunctor.map (𝟙 (nerve I) ×ₘ (SSet.stdSimplex.isoNerve.{u} 0).inv) ≫
    nerveCoconeDiagram (c.whisker f)
  rw [nerveCoconeDiagram_on_join]
  change (_ ≫ (_ ≫ _)) = _
  rw [← Category.assoc, hj, Category.assoc]
  have eq : Join.mapPair f (𝟭 P) ⋙ coconeJoinExtension ((Functor.const P).obj c) =
      coconeJoinExtension ((Functor.const P).obj (c.whisker f)) :=
    CategoryTheory.Functor.ext (fun a ↦ by cases a <;> rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
  exact congrArg (fun d ↦ (nerveJoinIso I P).inv ≫ nerveMap d) eq

private theorem nerveMap_const {I C : Type u} [SmallCategory I] [SmallCategory C] (c : C) :
    nerveMap ((Functor.const I).obj c) = (SSet.const (nerveVertex c) : nerve I ⟶ nerve C) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem coconeDiagram_map_constant {I C D : Type u} [SmallCategory I]
    [SmallCategory C] [SmallCategory D] [Quiver.IsThin D] {d : I ⥤ C}
    (c : Cocone d) (f : C ⥤ D) (h : ∀ i, f.obj (d.obj i) = f.obj c.pt) :
    nerveCoconeDiagram c ≫ nerveMap f = SSet.const (nerveVertex (f.obj c.pt)) := by
  let P := ULift.{u} (Fin 1)
  let e := SSet.stdSimplex.isoNerve.{u} 0
  let n := simplicialJoinBifunctor.map (𝟙 (nerve I) ×ₘ e.inv)
  let : IsIso n := join_map_iso e.symm
  apply (cancel_epi n).1
  rw [← Category.assoc, nerveCoconeDiagram_on_join, Category.assoc, SSet.comp_const,
    ← show nerveMap (coconeJoinExtension ((Functor.const P).obj c) ⋙ f) =
      nerveMap (coconeJoinExtension ((Functor.const P).obj c)) ≫ nerveMap f by rfl]
  have eq : coconeJoinExtension ((Functor.const P).obj c) ⋙ f =
      (Functor.const (I ⋆ P)).obj (f.obj c.pt) := by
    exact CategoryTheory.Functor.ext (fun a ↦ by
      cases a with
      | left a => exact h a
      | right a => rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
  rw [eq, nerveMap_const, SSet.comp_const]

private def degreewiseEmptyIsInitial {K : SSet.{u}}
    (h : ∀ d : SimplexCategoryᵒᵖ, IsEmpty (K.obj d)) : Limits.IsInitial K :=
  Limits.IsInitial.ofUniqueHom
    (fun _ ↦ { app := fun d ↦ TypeCat.ofHom fun x ↦ (h d).false x |>.elim
               naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (h _).false x |>.elim })
    (fun _ _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (h _).false x |>.elim)

private def nerveIsInitial {A : Type u} [SmallCategory A] [IsEmpty A] :
    Limits.IsInitial (nerve A) :=
  degreewiseEmptyIsInitial fun _ ↦ ⟨fun x ↦ isEmptyElim (x.obj 0)⟩

private theorem push_oppositeDiagram {Y : Type u} [TopologicalSpace Y]
    (g : ULift.{u+1} (Opens X) ⥤ ULift.{u+1} (Opens Y))
    (F : (OpenIndex Y).op ⟶ spaces.{u}) :
    oppositeDiagram X (SSet.opFunctor.map (nerveMap g) ≫ F) = nerveMap g ≫ oppositeDiagram Y F := by
  dsimp only [oppositeDiagram]
  rw [Functor.map_comp, ← Category.assoc]
  change ((SSet.opFunctorCompOpFunctorIso.app (OpenIndex X)).inv ≫
    (SSet.opFunctor ⋙ SSet.opFunctor).map (nerveMap g)) ≫ _ = _
  have hg := SSet.opFunctorCompOpFunctorIso.inv.naturality (nerveMap g)
  exact ((congrArg (· ≫ SSet.opFunctor.map F) hg).symm).trans (Category.assoc _ _ _)

private theorem supportOpen_of_nonempty (U : Opens X) (hU : (U : Set X).Nonempty) :
    supportOpen X U = ⊤ := by
  classical
  simp [supportOpen, hU]

private theorem supportOpen_bot : supportOpen X ⊥ = ⊥ := by
  classical
  simp [supportOpen]

private theorem top_or_bot (U : Opens Point.{u}) : U = ⊤ ∨ U = ⊥ := by
  by_cases h : PUnit.unit ∈ U
  · left
    ext x
    cases x
    exact iff_true_intro h
  · right
    ext x
    cases x
    exact iff_false_intro h

theorem pointPreimage_obj_bot : (pointPreimage X).obj ⟨⊥⟩ = ⟨⊥⟩ := by
  apply ULift.ext
  ext x
  rfl

theorem pointPreimage_obj_top : (pointPreimage X).obj ⟨⊤⟩ = ⟨⊤⟩ := by
  apply ULift.ext
  ext x
  rfl

theorem supportOpens_obj_nonempty (U : Opens X) (hU : (U : Set X).Nonempty) :
    (supportOpens X).obj ⟨U⟩ = ⟨⊤⟩ :=
  congrArg ULift.up (supportOpen_of_nonempty X U hU)

theorem supportOpens_obj_bot : (supportOpens X).obj ⟨⊥⟩ = ⟨⊥⟩ :=
  congrArg ULift.up (supportOpen_bot X)

private abbrev NonemptyCover {U : Opens X} (S : CoveringOpenSieve X U) :=
  ULift.{u+1} {V : S.members // (V.val : Set X).Nonempty}

private def nonemptyCoverInclusion {U : Opens X} (S : CoveringOpenSieve X U) :
    NonemptyCover X S ⥤ ULift.{u+1} S.members :=
  (show Monotone (fun V : NonemptyCover X S ↦
    (ULift.up V.down.val : ULift.{u+1} S.members)) from fun _ _ h ↦ h).functor

private theorem nonemptyCover_nonempty {U : Opens X} (S : CoveringOpenSieve X U)
    (hU : (U : Set X).Nonempty) : Nonempty (NonemptyCover X S) := by
  obtain ⟨x, hx⟩ := hU
  obtain ⟨V, hVS, hxV⟩ := S.covers x hx
  exact ⟨⟨⟨⟨V, hVS⟩, x, hxV⟩⟩⟩

private def nonemptyCoverInter [PreirreducibleSpace X] {U : Opens X}
    (S : CoveringOpenSieve X U) (V W : NonemptyCover X S) : NonemptyCover X S :=
  ⟨⟨⟨V.down.val.val ⊓ W.down.val.val, S.downward inf_le_left V.down.val.property⟩,
    nonempty_preirreducible_inter V.down.val.val.isOpen W.down.val.val.isOpen
      V.down.property W.down.property⟩⟩

private theorem isCofiltered_nonemptyCover [PreirreducibleSpace X] {U : Opens X}
    (S : CoveringOpenSieve X U) (hU : (U : Set X).Nonempty) :
    IsCofiltered (NonemptyCover X S) where
  nonempty := nonemptyCover_nonempty X S hU
  cone_objs V W := ⟨nonemptyCoverInter X S V W, homOfLE (show V.down.val.val ⊓ W.down.val.val ≤ V.down.val.val from inf_le_left),
    homOfLE (show V.down.val.val ⊓ W.down.val.val ≤ W.down.val.val from inf_le_right), trivial⟩
  cone_maps V _W _f _g := ⟨V, 𝟙 _, Subsingleton.elim _ _⟩

private theorem isCofinal_nonemptyCover [PreirreducibleSpace X] {U : Opens X}
    (S : CoveringOpenSieve X U) (hU : (U : Set X).Nonempty) :
    IsCofinal (nerveMap (nonemptyCoverInclusion X S)) := by
  let j := nonemptyCoverInclusion X S
  apply (isCofinal_nerveMap_iff j).2
  intro V
  have hV : Nonempty (StructuredArrow V j) := by
    by_cases hv : (V.down.val : Set X).Nonempty
    · exact ⟨StructuredArrow.mk (Y := ⟨⟨V.down, hv⟩⟩) (homOfLE le_rfl)⟩
    · obtain ⟨W⟩ := nonemptyCover_nonempty X S hU
      have eq : V.down.val = ⊥ := Opens.ext (Set.not_nonempty_iff_eq_empty.mp hv)
      exact ⟨StructuredArrow.mk (Y := W) (homOfLE (show V.down.val ≤ W.down.val.val from eq ▸ bot_le))⟩
  let : IsCofiltered (StructuredArrow V j) :=
    { nonempty := hV
      cone_objs := fun a b ↦ by
        let c := nonemptyCoverInter X S a.right b.right
        let m : StructuredArrow V j := StructuredArrow.mk (Y := c)
          (homOfLE (show V.down.val ≤ a.right.down.val.val ⊓ b.right.down.val.val from
            le_inf (show V ≤ j.obj a.right from leOfHom a.hom)
              (show V ≤ j.obj b.right from leOfHom b.hom)))
        have h₁ : m.right ≤ a.right :=
          show a.right.down.val.val ⊓ b.right.down.val.val ≤ a.right.down.val.val from inf_le_left
        have h₂ : m.right ≤ b.right :=
          show a.right.down.val.val ⊓ b.right.down.val.val ≤ b.right.down.val.val from inf_le_right
        exact ⟨m, StructuredArrow.homMk (homOfLE h₁) (Subsingleton.elim _ _),
          StructuredArrow.homMk (homOfLE h₂) (Subsingleton.elim _ _), trivial⟩
      cone_maps := fun a b f g ↦ ⟨a, 𝟙 _, StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩ }
  exact (isWeaklyContractible_nerve_op_iff _).1 isWeaklyContractible_nerve_of_isFiltered

private theorem isWeaklyContractible_nonemptyCover [PreirreducibleSpace X] {U : Opens X}
    (S : CoveringOpenSieve X U) (hU : (U : Set X).Nonempty) :
    IsWeaklyContractible (nerve (NonemptyCover X S)) := by
  let : IsCofiltered (NonemptyCover X S) := isCofiltered_nonemptyCover X S hU
  exact (isWeaklyContractible_nerve_op_iff _).1 isWeaklyContractible_nerve_of_isFiltered

local instance : spaces.{u}.op.Quasicategory := quasicategory_op

private def emptyCover : CoveringOpenSieve X ⊥ where
  members := ∅
  le_open h := False.elim h
  downward _ h := False.elim h
  covers _ h := False.elim h

private theorem isColimit_openCone_iff_of_empty {U : Opens X} (S : CoveringOpenSieve X U)
    [IsEmpty (ULift.{u+1} S.members)] (F : OpenIndex X ⟶ spaces.{u}.op) :
    IsColimitDiagram (S.openCone ≫ F) ↔
      IsInitial spaces.{u}.op (F.app (op ⦋0⦌) (nerveVertex (⟨U⟩ : ULift.{u+1} (Opens X)))) := by
  rw [isColimitDiagram_iff_isInitial_of_isInitial nerveIsInitial,
    ← Category.assoc, nerveCoconeDiagram_inr, SSet.yonedaEquiv_comp]
  have h := (SSet.yonedaEquiv (X := OpenIndex X) (n := ⦋0⦌)).apply_symm_apply
    (nerveVertex (⟨U⟩ : ULift.{u+1} (Opens X)))
  exact Iff.of_eq (congrArg (fun v ↦ IsInitial spaces.{u}.op (F.app (op ⦋0⦌) v)) h)

private theorem isInitial_at_bot {F : (OpenIndex X).op ⟶ spaces.{u}} (hF : IsOpenSheaf X F) :
    IsInitial spaces.{u}.op ((oppositeDiagram X F).app (op ⦋0⦌)
      (nerveVertex (⟨⊥⟩ : ULift.{u+1} (Opens X)))) := by
  let : IsEmpty (ULift.{u+1} (emptyCover X).members) :=
    ⟨fun V ↦ V.down.property⟩
  exact (isColimit_openCone_iff_of_empty X _ _).1 (hF ⊥ (emptyCover X))

private theorem isColimit_openCone_of_terminal_member {U : Opens X} (S : CoveringOpenSieve X U)
    (hU : U ∈ S.members) (F : OpenIndex X ⟶ spaces.{u}.op) :
    IsColimitDiagram (S.openCone ≫ F) := by
  let J := ULift.{u+1} (Fin 1)
  let t : J ⥤ ULift.{u+1} S.members := (Functor.const J).obj ⟨U, hU⟩
  have ht (V : ULift.{u+1} S.members) : IsWeaklyContractible (nerve (StructuredArrow V t)) := by
    let a : StructuredArrow V t :=
      StructuredArrow.mk (Y := ⟨0⟩) (homOfLE (show V.down.val ≤ U from S.le_open V.down.property))
    have ha : Limits.IsTerminal a := by
      refine Limits.IsTerminal.ofUniqueHom (fun v ↦ StructuredArrow.homMk (homOfLE (show v.right ≤ a.right from ?_))
        (Subsingleton.elim _ _)) ?_
      · exact (Subsingleton.elim v.right a.right).le
      · intro v f
        apply StructuredArrow.hom_ext
        exact Subsingleton.elim _ _
    exact isWeaklyContractible_nerve_of_isTerminal ha
  apply (isColimitDiagram_restrict_iff ((isCofinal_nerveMap_iff t).2 ht) _).2
  change IsColimitDiagram (_ ≫ nerveCoconeDiagram S.openCocone ≫ F)
  rw [← Category.assoc, coconeDiagram_restrict]
  have h : nerveCoconeDiagram (S.openCocone.whisker t) =
      SSet.const (nerveVertex (⟨U⟩ : ULift.{u+1} (Opens X))) := by
    have hh := coconeDiagram_map_constant (S.openCocone.whisker t) (𝟭 _) (fun _ ↦ rfl)
    rw [show nerveMap (𝟭 (ULift.{u+1} (Opens X))) = 𝟙 _ from rfl, Category.comp_id] at hh
    exact hh
  rw [h, SSet.const_comp]
  exact isColimitDiagram_const_of_isWeaklyContractible (K := nerve J)
    (isWeaklyContractible_nerve_of_isTerminal (c := (⟨0⟩ : J)) <| by
      refine Limits.IsTerminal.ofUniqueHom (fun v ↦ homOfLE (Subsingleton.elim v _).le) ?_
      exact fun _ _ ↦ Subsingleton.elim _ _) _

private theorem eq_bot_of_empty_cover {U : Opens X} (S : CoveringOpenSieve X U)
    [IsEmpty (ULift.{u+1} S.members)] : U = ⊥ := by
  ext x
  constructor
  · intro hx
    obtain ⟨V, hV, _⟩ := S.covers x hx
    exact isEmptyElim (⟨⟨V, hV⟩⟩ : ULift.{u+1} S.members)
  · exact False.elim

private theorem globalSections_isOpenSheaf {F : (OpenIndex X).op ⟶ spaces.{u}}
    (hF : IsOpenSheaf X F) :
    IsOpenSheaf Point.{u} (SSet.opFunctor.map (nerveMap (pointPreimage X)) ≫ F) := by
  intro U S
  cases isEmpty_or_nonempty (ULift.{u+1} S.members) with
  | inl h =>
    let : IsEmpty (ULift.{u+1} S.members) := h
    have hU := eq_bot_of_empty_cover _ S
    subst U
    apply (isColimit_openCone_iff_of_empty _ S _).2
    rw [push_oppositeDiagram]
    change IsInitial _ ((oppositeDiagram X F).app _ (nerveVertex ((pointPreimage X).obj ⟨⊥⟩)))
    rw [pointPreimage_obj_bot]
    exact isInitial_at_bot X hF
  | inr h =>
    apply isColimit_openCone_of_terminal_member
    rcases top_or_bot U with hU | hU
    · subst U
      obtain ⟨V, hV, hx⟩ := S.covers PUnit.unit (by trivial)
      rcases top_or_bot V with rfl | rfl
      · exact hV
      · exact False.elim hx
    · subst U
      obtain ⟨V⟩ := h
      have hv : V.down.val = ⊥ := le_bot_iff.mp (S.le_open V.down.property)
      exact Eq.mp (congrArg (fun W : Opens _ ↦ W ∈ S.members) hv) V.down.property

private theorem fromPoint_isOpenSheaf [PreirreducibleSpace X] {F : (OpenIndex Point.{u}).op ⟶ spaces.{u}}
    (hF : IsOpenSheaf Point.{u} F) :
    IsOpenSheaf X (SSet.opFunctor.map (nerveMap (supportOpens X)) ≫ F) := by
  intro U S
  by_cases hU : (U : Set X).Nonempty
  · rw [push_oppositeDiagram]
    let j := nonemptyCoverInclusion X S
    apply (isColimitDiagram_restrict_iff (isCofinal_nonemptyCover X S hU) _).2
    rw [← Category.assoc, coconeDiagram_restrict, ← Category.assoc,
      coconeDiagram_map_constant _ _ (fun i ↦
        (supportOpens_obj_nonempty X i.down.val.val i.down.property).trans
          (supportOpens_obj_nonempty X U hU).symm), SSet.const_comp]
    exact isColimitDiagram_const_of_isWeaklyContractible (isWeaklyContractible_nonemptyCover X S hU) _
  · have eq : U = ⊥ := Opens.ext (Set.not_nonempty_iff_eq_empty.mp hU)
    subst U
    cases isEmpty_or_nonempty (ULift.{u+1} S.members) with
    | inl h =>
      let : IsEmpty (ULift.{u+1} S.members) := h
      apply (isColimit_openCone_iff_of_empty X S _).2
      rw [push_oppositeDiagram]
      change IsInitial _ ((oppositeDiagram Point.{u} F).app _ (nerveVertex ((supportOpens X).obj ⟨⊥⟩)))
      rw [supportOpens_obj_bot]
      exact isInitial_at_bot _ hF
    | inr h =>
      obtain ⟨V⟩ := h
      have hv : V.down.val = ⊥ := le_bot_iff.mp (S.le_open V.down.property)
      apply isColimit_openCone_of_terminal_member X S
      exact Eq.mp (congrArg (fun W : Opens _ ↦ W ∈ S.members) hv) V.down.property

private theorem range_presheafPrecomp_le {Y : Type u} [TopologicalSpace Y]
    (f : (OpenIndex Y).op ⟶ (OpenIndex X).op)
    (h : ∀ F : (OpenIndex X).op ⟶ spaces.{u}, IsOpenSheaf X F → IsOpenSheaf Y (f ≫ F)) :
    Subcomplex.range ((OpenSheaves X).ι ≫ (pre f).app spaces.{u}) ≤ OpenSheaves Y := by
  apply range_le_fullSubcategory_of_vertices
  intro z
  let e := functionSpaceVertexEquiv (OpenIndex X).op spaces.{u}
  let F := e.symm z.val
  have hz : IsOpenSheaf X F := (mem_fullSubcategory_obj_zero _ z.val).1 z.property
  change IsOpenSheaf Y ((functionSpaceVertexEquiv _ _).symm
    (((pre f).app spaces.{u}).app (op ⦋0⦌) z.val))
  rw [← e.apply_symm_apply z.val, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
  exact h F hz

/-- Global sections on the indicated sheaf categories are obtained from the literal
inverse image of opens along the projection to the point. -/
def globalSections : (OpenSheaves X : SSet.{u+1}) ⟶ OpenSheaves Point.{u} :=
  Subcomplex.lift ((OpenSheaves X).ι ≫ presheafGlobalSections X)
    (range_presheafPrecomp_le X _ fun _ ↦ globalSections_isOpenSheaf X)

/-- The inverse-image map takes a sheaf at the point to the presheaf obtained by
applying it to the actual support of each open. -/
def fromPoint [PreirreducibleSpace X] : (OpenSheaves Point.{u} : SSet.{u+1}) ⟶ OpenSheaves X :=
  Subcomplex.lift ((OpenSheaves Point.{u}).ι ≫ presheafFromPoint X)
    (range_presheafPrecomp_le Point.{u} _ fun _ ↦ fromPoint_isOpenSheaf X)

@[reassoc]
theorem globalSections_ι :
    globalSections X ≫ (OpenSheaves Point.{u}).ι = (OpenSheaves X).ι ≫ presheafGlobalSections X :=
  Subcomplex.lift_ι _ _

@[reassoc]
theorem fromPoint_ι [PreirreducibleSpace X] :
    fromPoint X ≫ (OpenSheaves X).ι = (OpenSheaves Point.{u}).ι ≫ presheafFromPoint X :=
  Subcomplex.lift_ι _ _

instance : (OpenSheaves X : SSet.{u+1}).Quasicategory := by
  let : (OpenPresheaves X).Quasicategory := HigherToposTheory.quasicategory_ihom _ _
  exact PointwiseKanExtension.quasicategory_fullSubcategory _

theorem pointPreimage_comp_supportOpens [Nonempty X] : pointPreimage X ⋙ supportOpens X = 𝟭 _ := by
  apply CategoryTheory.Functor.ext (h_obj := fun U ↦ ?_) (h_map := fun _ _ _ ↦ Subsingleton.elim _ _)
  rcases U with ⟨U⟩
  change (supportOpens X).obj ((pointPreimage X).obj ⟨U⟩) = ⟨U⟩
  rcases top_or_bot U with rfl | rfl
  · rw [pointPreimage_obj_top, supportOpens_obj_nonempty]
    exact ⟨Classical.arbitrary X, by trivial⟩
  · rw [pointPreimage_obj_bot, supportOpens_obj_bot]

theorem presheafFromPoint_comp_globalSections [Nonempty X] :
    presheafFromPoint X ≫ presheafGlobalSections X = 𝟙 _ := by
  unfold presheafFromPoint presheafGlobalSections
  rw [← NatTrans.comp_app, ← pre_map, ← Functor.map_comp]
  change (pre (SSet.opFunctor.map (nerveMap (pointPreimage X ⋙ supportOpens X)))).app _ = _
  rw [pointPreimage_comp_supportOpens,
    show nerveMap (𝟭 (ULift.{u+1} (Opens Point.{u}))) = 𝟙 _ from rfl,
    SSet.opFunctor.map_id, pre_id, NatTrans.id_app]

/-- The actual composite on sheaves at the point is the identity. -/
theorem fromPoint_comp_globalSections [IrreducibleSpace X] :
    fromPoint X ≫ globalSections X = 𝟙 _ := by
  apply (cancel_mono (OpenSheaves Point.{u}).ι).1
  rw [Category.assoc, globalSections_ι, fromPoint_ι_assoc, presheafFromPoint_comp_globalSections,
    Category.comp_id, Category.id_comp]

/-- A given open maps into the inverse image of its support. -/
def supportUnit : 𝟭 (ULift.{u+1} (Opens X)) ⟶ supportOpens X ⋙ pointPreimage X where
  app U := homOfLE (show U ≤ (pointPreimage X).obj ((supportOpens X).obj U) from by
    rcases U with ⟨U⟩
    by_cases h : (U : Set X).Nonempty
    · rw [supportOpens_obj_nonempty X U h, pointPreimage_obj_top]
      exact le_top
    · have eq : U = ⊥ := Opens.ext (Set.not_nonempty_iff_eq_empty.mp h)
      subst U
      exact bot_le)
  naturality _ _ _ := Subsingleton.elim _ _

/-! ## The projection adjunction -/

section PrecompositionCylinder

variable {A B T D : SSet.{u}}

private abbrev shuffle (T E : SSet.{u}) : T ⊗ (E ⊗ Δ[1]) ⟶ (T ⊗ Δ[1]) ⊗ E :=
  (T ◁ (β_ E (Δ[1] : SSet.{u})).hom) ≫ (α_ T (Δ[1] : SSet.{u}) E).inv

private def preCylinder (h : A ⊗ Δ[1] ⟶ B) (D : SSet.{u}) :
    (ihom B).obj D ⊗ Δ[1] ⟶ (ihom A).obj D :=
  curry (shuffle A _ ≫ (h ▷ _) ≫ (ihom.ev B).app D)

private theorem preCylinder_pre (h : A ⊗ Δ[1] ⟶ B) (k : T ⟶ A) (D : SSet.{u}) :
    preCylinder h D ≫ (pre k).app D = preCylinder ((k ▷ (Δ[1] : SSet.{u})) ≫ h) D := by
  apply uncurry_injective
  rw [uncurry_pre_app, preCylinder, preCylinder, uncurry_curry, uncurry_curry]
  have h₁ : (k ▷ ((ihom B).obj D ⊗ (Δ[1] : SSet.{u}))) ≫ shuffle A ((ihom B).obj D) =
      shuffle T ((ihom B).obj D) ≫ ((k ▷ (Δ[1] : SSet.{u})) ▷ (ihom B).obj D) := rfl
  rw [← Category.assoc, ← Category.assoc, h₁, Category.assoc, Category.assoc,
    ← comp_whiskerRight_assoc]

private theorem pre_preCylinder (h : A ⊗ Δ[1] ⟶ B) (k : B ⟶ T) (D : SSet.{u}) :
    ((pre k).app D ▷ (Δ[1] : SSet.{u})) ≫ preCylinder h D = preCylinder (h ≫ k) D := by
  apply uncurry_injective
  rw [preCylinder, preCylinder, uncurry_natural_left, uncurry_curry, uncurry_curry]
  let E := (ihom T).obj D
  let W := (ihom B).obj D
  let p : E ⟶ W := (pre k).app D
  have he : (B ◁ p) ≫ (ihom.ev B).app D = (k ▷ E) ≫ (ihom.ev T).app D := by
    exact id_tensor_pre_app_comp_ev k D
  have h₁ : (A ◁ (p ▷ (Δ[1] : SSet.{u}))) ≫ shuffle A W = shuffle A E ≫ ((A ⊗ Δ[1]) ◁ p) :=
    rfl
  have h₂ : ((A ⊗ Δ[1]) ◁ p) ≫ (h ▷ W) = (h ▷ E) ≫ (B ◁ p) := rfl
  change (A ◁ (p ▷ (Δ[1] : SSet.{u}))) ≫ shuffle A W ≫ (h ▷ W) ≫ _ =
    shuffle A E ≫ ((h ≫ k) ▷ E) ≫ _
  rw [← Category.assoc, h₁, Category.assoc, ← Category.assoc ((A ⊗ Δ[1]) ◁ p), h₂]
  simp only [Category.assoc, he, comp_whiskerRight]

private theorem preCylinder_fst (f : A ⟶ B) (D : SSet.{u}) :
    preCylinder (fst A (Δ[1] : SSet.{u}) ≫ f) D =
      fst ((ihom B).obj D) (Δ[1] : SSet.{u}) ≫ (pre f).app D := by
  apply uncurry_injective
  rw [preCylinder, uncurry_curry, uncurry_natural_left, uncurry_pre, comp_whiskerRight]
  have h : shuffle A ((ihom B).obj D) ≫ (fst A (Δ[1] : SSet.{u}) ▷ (ihom B).obj D) =
      A ◁ fst ((ihom B).obj D) (Δ[1] : SSet.{u}) := rfl
  rw [← Category.assoc, ← Category.assoc, h, Category.assoc]

private theorem preCylinder_endpoint (h : A ⊗ Δ[1] ⟶ B) (D : SSet.{u})
    (t : A ⟶ A ⊗ Δ[1]) (s : (ihom B).obj D ⟶ (ihom B).obj D ⊗ Δ[1])
    (hs : (A ◁ s) ≫ shuffle A ((ihom B).obj D) = t ▷ (ihom B).obj D) :
    s ≫ preCylinder h D = (pre (t ≫ h)).app D := by
  apply uncurry_injective
  rw [preCylinder, uncurry_natural_left, uncurry_curry, ← Category.assoc, hs,
    uncurry_pre, comp_whiskerRight_assoc]

end PrecompositionCylinder

section OpenCylinder

private abbrev OpenCat (Y : Type u) [TopologicalSpace Y] := ULift.{u+1} (Opens Y)

private abbrev Apoint := OpenCat (Point.{u})

private abbrev supportCounit := NatTrans.op (supportUnit X)

private theorem supportCounit_pre_obj [Nonempty X] (U : Apointᵒᵖ)
    (t : ULift.{u+1} (Fin 2)) :
    (natTransCylinderFunctor (supportCounit X)).obj ((pointPreimage X).op.obj U, t) =
      (pointPreimage X).op.obj U := by
  have ht : t.down = 0 ∨ t.down = 1 := by omega
  rcases ht with ht | ht
  · have ht' : t = ULift.up 0 := ULift.ext ht
    rw [ht', natTransCylinderFunctor_obj_zero]
    change op ((pointPreimage X).obj (((pointPreimage X) ⋙ (supportOpens X)).obj U.unop)) = _
    rw [pointPreimage_comp_supportOpens]
    rfl
  · have ht' : t = ULift.up 1 := ULift.ext ht
    rw [ht', natTransCylinderFunctor_obj_one]
    rfl

private theorem supportCounit_post_obj [Nonempty X] (U : (OpenCat X)ᵒᵖ)
    (t : ULift.{u+1} (Fin 2)) :
    (supportOpens X).op.obj ((natTransCylinderFunctor (supportCounit X)).obj (U, t)) =
      (supportOpens X).op.obj U := by
  have ht : t.down = 0 ∨ t.down = 1 := by omega
  rcases ht with ht | ht
  · have ht' : t = ULift.up 0 := ULift.ext ht
    rw [ht', natTransCylinderFunctor_obj_zero]
    change op (((pointPreimage X) ⋙ (supportOpens X)).obj ((supportOpens X).obj U.unop)) = _
    rw [pointPreimage_comp_supportOpens]
    rfl
  · have ht' : t = ULift.up 1 := ULift.ext ht
    rw [ht', natTransCylinderFunctor_obj_one]
    rfl

@[reassoc]
private theorem nerveSupportCounit_pre [Nonempty X] :
    (nerveMap (pointPreimage X).op ▷ (Δ[1] : SSet.{u+1})) ≫
      nerveNatTransCylinder (supportCounit X) =
    fst _ (Δ[1] : SSet.{u+1}) ≫ nerveMap (pointPreimage X).op := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  apply CategoryTheory.Functor.ext (h_obj := fun i ↦ ?_) (h_map := fun _ _ _ ↦ Subsingleton.elim _ _)
  exact supportCounit_pre_obj X (z.1.obj i) (((SSet.stdSimplex.isoNerve 1).hom.app d z.2).obj i)

@[reassoc]
private theorem nerveSupportCounit_post [Nonempty X] :
    nerveNatTransCylinder (supportCounit X) ≫ nerveMap (supportOpens X).op =
    fst _ (Δ[1] : SSet.{u+1}) ≫ nerveMap (supportOpens X).op := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  apply CategoryTheory.Functor.ext (h_obj := fun i ↦ ?_) (h_map := fun _ _ _ ↦ Subsingleton.elim _ _)
  exact supportCounit_post_obj X (z.1.obj i) (((SSet.stdSimplex.isoNerve 1).hom.app d z.2).obj i)

private theorem nerveOpIso_inv_naturality {C D : Type u} [SmallCategory C] [SmallCategory D]
    (f : C ⥤ D) : SSet.opFunctor.map (nerveMap f) ≫ (nerveOpIso D).inv =
      (nerveOpIso C).inv ≫ nerveMap f.op := by
  apply (cancel_epi (nerveOpIso C).hom).1
  rw [← Category.assoc, ← nerveMap_op_comp_nerveOpIso_hom, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, Iso.hom_inv_id_assoc]

private abbrev J := SSet.opFunctor.map (nerveMap (pointPreimage X))

private abbrev I := SSet.opFunctor.map (nerveMap (supportOpens X))

private def openCounitCylinder : (OpenIndex X).op ⊗ Δ[1] ⟶ (OpenIndex X).op :=
  ((nerveOpIso (OpenCat X)).inv ▷ (Δ[1] : SSet.{u+1})) ≫
    nerveNatTransCylinder (supportCounit X) ≫ (nerveOpIso (OpenCat X)).hom

private theorem openCounitCylinder_start :
    SSet.ι₀ ≫ openCounitCylinder X = I X ≫ J X := by
  have hs :
      (SSet.ι₀ : (OpenIndex X).op ⟶ (OpenIndex X).op ⊗ Δ[1]) ≫
        ((nerveOpIso (OpenCat X)).inv ▷ (Δ[1] : SSet.{u+1})) =
      (nerveOpIso (OpenCat X)).inv ≫ SSet.ι₀ := rfl
  rw [openCounitCylinder, ← Category.assoc, hs, Category.assoc,
    ← Category.assoc SSet.ι₀, ι₀_nerveNatTransCylinder]
  rw [nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]
  exact SSet.opFunctor.map_comp (nerveMap (supportOpens X)) (nerveMap (pointPreimage X))

private theorem openCounitCylinder_end :
    SSet.ι₁ ≫ openCounitCylinder X = 𝟙 _ := by
  have hs :
      (SSet.ι₁ : (OpenIndex X).op ⟶ (OpenIndex X).op ⊗ Δ[1]) ≫
        ((nerveOpIso (OpenCat X)).inv ▷ (Δ[1] : SSet.{u+1})) =
      (nerveOpIso (OpenCat X)).inv ≫ SSet.ι₁ := rfl
  rw [openCounitCylinder, ← Category.assoc, hs, Category.assoc,
    ← Category.assoc SSet.ι₁, ι₁_nerveNatTransCylinder]
  change (nerveOpIso (OpenCat X)).inv ≫ 𝟙 _ ≫ (nerveOpIso (OpenCat X)).hom = 𝟙 _
  rw [Category.id_comp]
  exact (nerveOpIso (OpenCat X)).inv_hom_id

private theorem openCounitCylinder_pre [Nonempty X] :
    (J X ▷ (Δ[1] : SSet.{u+1})) ≫ openCounitCylinder X =
      fst (OpenIndex Point.{u}).op (Δ[1] : SSet.{u+1}) ≫ J X := by
  rw [openCounitCylinder, ← Category.assoc, ← comp_whiskerRight,
    nerveOpIso_inv_naturality, comp_whiskerRight, Category.assoc,
    nerveSupportCounit_pre_assoc, whiskerRight_fst_assoc, nerveMap_op_comp_nerveOpIso_hom,
    Iso.inv_hom_id_assoc]

private theorem openCounitCylinder_post [Nonempty X] :
    openCounitCylinder X ≫ I X = fst (OpenIndex X).op (Δ[1] : SSet.{u+1}) ≫ I X := by
  rw [openCounitCylinder, Category.assoc, Category.assoc,
    ← nerveMap_op_comp_nerveOpIso_hom, ← Category.assoc (nerveNatTransCylinder _),
    nerveSupportCounit_post, Category.assoc, whiskerRight_fst_assoc,
    nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]

end OpenCylinder

private def presheafCounitCylinder : OpenPresheaves X ⊗ Δ[1] ⟶ OpenPresheaves X :=
  preCylinder (openCounitCylinder X) spaces.{u}

private theorem presheafCounitCylinder_start :
    SSet.ι₀ ≫ presheafCounitCylinder X = presheafGlobalSections X ≫ presheafFromPoint X := by
  rw [presheafCounitCylinder, preCylinder_endpoint _ _ SSet.ι₀ _ rfl, openCounitCylinder_start,
    pre_map, NatTrans.comp_app]
  rfl

private theorem presheafCounitCylinder_end :
    SSet.ι₁ ≫ presheafCounitCylinder X = 𝟙 _ := by
  rw [presheafCounitCylinder, preCylinder_endpoint _ _ SSet.ι₁ _ rfl, openCounitCylinder_end,
    pre_id, NatTrans.id_app]

private theorem presheafCounitCylinder_pre [Nonempty X] :
    ((presheafFromPoint X) ▷ (Δ[1] : SSet.{u+1})) ≫ presheafCounitCylinder X =
      fst (OpenPresheaves (Point.{u})) (Δ[1] : SSet.{u+1}) ≫ presheafFromPoint X := by
  rw [presheafCounitCylinder, presheafFromPoint, pre_preCylinder, openCounitCylinder_post,
    preCylinder_fst]

private theorem presheafCounitCylinder_post [Nonempty X] :
    presheafCounitCylinder X ≫ presheafGlobalSections X =
      fst (OpenPresheaves X) (Δ[1] : SSet.{u+1}) ≫ presheafGlobalSections X := by
  rw [presheafCounitCylinder, presheafGlobalSections, preCylinder_pre, openCounitCylinder_pre,
    preCylinder_fst]

private theorem intervalCases {K : SSet.{u}} (z : (K ⊗ Δ[1]) _⦋0⦌) :
    z = SSet.ι₀.app (op ⦋0⦌) z.1 ∨ z = SSet.ι₁.app (op ⦋0⦌) z.1 := by
  have casesFin (t : Fin 2) : t = 0 ∨ t = 1 := by fin_cases t <;> decide
  rcases casesFin (SSet.stdSimplex.obj₀Equiv z.2) with h | h
  · left
    change (z.1, z.2) = (z.1, SSet.stdSimplex.obj₀Equiv.symm 0)
    exact Prod.ext rfl ((SSet.stdSimplex.obj₀Equiv.symm_apply_apply z.2).symm.trans
      (congrArg SSet.stdSimplex.obj₀Equiv.symm h))
  · right
    change (z.1, z.2) = (z.1, SSet.stdSimplex.obj₀Equiv.symm 1)
    exact Prod.ext rfl ((SSet.stdSimplex.obj₀Equiv.symm_apply_apply z.2).symm.trans
      (congrArg SSet.stdSimplex.obj₀Equiv.symm h))

private def sheafCounitCylinder [PreirreducibleSpace X] :
    (OpenSheaves X : SSet.{u+1}) ⊗ Δ[1] ⟶ OpenSheaves X :=
  Subcomplex.lift (((OpenSheaves X).ι ▷ (Δ[1] : SSet.{u+1})) ≫ presheafCounitCylinder X) (by
    apply range_le_fullSubcategory_of_vertices
    intro z
    have h₀ : SSet.ι₀ ≫ ((OpenSheaves X).ι ▷ (Δ[1] : SSet.{u+1})) =
        (OpenSheaves X).ι ≫ SSet.ι₀ := rfl
    have h₁ : SSet.ι₁ ≫ ((OpenSheaves X).ι ▷ (Δ[1] : SSet.{u+1})) =
        (OpenSheaves X).ι ≫ SSet.ι₁ := rfl
    rcases intervalCases z with hz | hz
    · have h : SSet.ι₀ ≫ ((OpenSheaves X).ι ▷ (Δ[1] : SSet.{u+1})) ≫ presheafCounitCylinder X =
        globalSections X ≫ fromPoint X ≫ (OpenSheaves X).ι := by
        rw [← Category.assoc, h₀, Category.assoc, presheafCounitCylinder_start,
          fromPoint_ι, globalSections_ι_assoc]
      rw [hz]
      have hz' := congrArg (fun (f : (OpenSheaves X : SSet.{u+1}) ⟶ OpenPresheaves X) ↦
        f.app (op ⦋0⦌) z.1) h
      change (((OpenSheaves X).ι ▷ (Δ[1] : SSet.{u+1})) ≫ presheafCounitCylinder X).app
        (op ⦋0⦌) (SSet.ι₀.app (op ⦋0⦌) z.1) =
          ((globalSections X ≫ fromPoint X).app (op ⦋0⦌) z.1).val at hz'
      rw [hz']
      exact (mem_fullSubcategory_obj_zero _ _).1 ((globalSections X ≫ fromPoint X).app (op ⦋0⦌) z.1).property
    · have h : SSet.ι₁ ≫ ((OpenSheaves X).ι ▷ (Δ[1] : SSet.{u+1})) ≫ presheafCounitCylinder X =
        (OpenSheaves X).ι := by
        rw [← Category.assoc, h₁, Category.assoc, presheafCounitCylinder_end, Category.comp_id]
      rw [hz]
      have hz' := congrArg (fun (f : (OpenSheaves X : SSet.{u+1}) ⟶ OpenPresheaves X) ↦
        f.app (op ⦋0⦌) z.1) h
      change (((OpenSheaves X).ι ▷ (Δ[1] : SSet.{u+1})) ≫ presheafCounitCylinder X).app
        (op ⦋0⦌) (SSet.ι₁.app (op ⦋0⦌) z.1) = z.1.val at hz'
      rw [hz']
      exact (mem_fullSubcategory_obj_zero _ _).1 z.1.property)

@[reassoc]
private theorem sheafCounitCylinder_ι [PreirreducibleSpace X] :
    sheafCounitCylinder X ≫ (OpenSheaves X).ι =
      ((OpenSheaves X).ι ▷ (Δ[1] : SSet.{u+1})) ≫ presheafCounitCylinder X :=
  Subcomplex.lift_ι _ _

private theorem sheafCounitCylinder_start [PreirreducibleSpace X] :
    SSet.ι₀ ≫ sheafCounitCylinder X = globalSections X ≫ fromPoint X := by
  apply (cancel_mono (OpenSheaves X).ι).1
  have h :
      (SSet.ι₀ : (OpenSheaves X : SSet.{u+1}) ⟶ _ ) ≫ ((OpenSheaves X).ι ▷ (Δ[1] : SSet.{u+1})) =
      (OpenSheaves X).ι ≫ SSet.ι₀ := rfl
  rw [Category.assoc, sheafCounitCylinder_ι, ← Category.assoc, h, Category.assoc,
    presheafCounitCylinder_start, Category.assoc, fromPoint_ι, globalSections_ι_assoc]

private theorem sheafCounitCylinder_end [PreirreducibleSpace X] :
    SSet.ι₁ ≫ sheafCounitCylinder X = 𝟙 _ := by
  apply (cancel_mono (OpenSheaves X).ι).1
  have h :
      (SSet.ι₁ : (OpenSheaves X : SSet.{u+1}) ⟶ _ ) ≫ ((OpenSheaves X).ι ▷ (Δ[1] : SSet.{u+1})) =
      (OpenSheaves X).ι ≫ SSet.ι₁ := rfl
  rw [Category.assoc, sheafCounitCylinder_ι, ← Category.assoc, h, Category.assoc,
    presheafCounitCylinder_end, Category.comp_id, Category.id_comp]

private theorem sheafCounitCylinder_pre [IrreducibleSpace X] :
    (fromPoint X ▷ (Δ[1] : SSet.{u+1})) ≫ sheafCounitCylinder X =
      fst (OpenSheaves Point.{u} : SSet.{u+1}) (Δ[1] : SSet.{u+1}) ≫ fromPoint X := by
  apply (cancel_mono (OpenSheaves X).ι).1
  rw [Category.assoc, sheafCounitCylinder_ι, ← Category.assoc, ← comp_whiskerRight,
    fromPoint_ι, comp_whiskerRight, Category.assoc, presheafCounitCylinder_pre,
    whiskerRight_fst_assoc, Category.assoc, fromPoint_ι]

private theorem sheafCounitCylinder_post [IrreducibleSpace X] :
    sheafCounitCylinder X ≫ globalSections X =
      fst (OpenSheaves X : SSet.{u+1}) (Δ[1] : SSet.{u+1}) ≫ globalSections X := by
  apply (cancel_mono (OpenSheaves Point.{u}).ι).1
  rw [Category.assoc, globalSections_ι, sheafCounitCylinder_ι_assoc, presheafCounitCylinder_post,
    whiskerRight_fst_assoc, Category.assoc, globalSections_ι]

section SplitAdjunction

private theorem hMap_congr {A B : SSet.{u}} {f g : A ⟶ B} (h : f = g)
    {a b : A _⦋0⦌} {x y : B _⦋0⦌}
    (hx : f.app (op ⦋0⦌) a = x) (hy : f.app (op ⦋0⦌) b = y)
    (hx' : g.app (op ⦋0⦌) a = x) (hy' : g.app (op ⦋0⦌) b = y) :
    hMap f hx hy = hMap g hx' hy' := by
  subst g
  rfl

private theorem hPoint_congr {B : SSet.{u}} {e d : (Δ[1] : SSet.{u}) ⟶ B} (h : e = d)
    {x y : B _⦋0⦌} (hx : e.app (op ⦋0⦌) (intervalVertex 0) = x)
    (hy : e.app (op ⦋0⦌) (intervalVertex 1) = y)
    (hx' : d.app (op ⦋0⦌) (intervalVertex 0) = x)
    (hy' : d.app (op ⦋0⦌) (intervalVertex 1) = y) : hEdgePoint e hx hy = hEdgePoint d hx' hy' := by
  subst d
  rfl

private theorem preWhisker_constant_unit {A B : SSet.{u}} (q : B ⟶ A) {a b : B _⦋0⦌}
    {x x' y : A _⦋0⦌} (hx : q.app (op ⦋0⦌) a = x') (hy : q.app (op ⦋0⦌) b = y)
    (e : Edge x x') (h : x' = x) (he : SSet.yonedaEquiv.symm e.edge = SSet.const x) :
    hMap q hx hy ≫ preWhisker (b := y) (homotopyEnrichmentEdge e) =
      hMap q (hx.trans h) hy := by
  revert hx
  subst x'
  intro hx
  have hp : homotopyEnrichmentEdge e = eId SimplicialGeometricHomotopyCategory
      (SimplicialMap.homotopyEnrichmentVertex A x) :=
    (hPoint_congr he _ _ (const_vertex_app x _) (const_vertex_app x _)).trans (hEdgePoint_const x)
  rw [hp, preWhisker_eId, Category.comp_id]

private def strictIdentityUnit {A B : SSet.{u}} {s : A ⟶ B} {q : B ⟶ A} (h : s ≫ q = 𝟙 A) :
    AdjunctionUnitTransformation s q :=
  simplicialHomotopyOfCylinder (fst A Δ[1]) (SSet.ι₀_fst _) (h.symm ▸ SSet.ι₁_fst A)

set_option backward.isDefEq.respectTransparency false in
private theorem splitAdjunctionUnit_isUnit {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {s : A ⟶ B} {q : B ⟶ A} (h : s ≫ q = 𝟙 A)
    (W : B ⊗ Δ[1] ⟶ B)
    (h₀ : SSet.ι₀ ≫ W = q ≫ s) (h₁ : SSet.ι₁ ≫ W = 𝟙 B)
    (hs : (s ▷ (Δ[1] : SSet.{u})) ≫ W = fst A Δ[1] ≫ s)
    (hq : W ≫ q = fst B Δ[1] ≫ q) :
    (strictIdentityUnit h).IsUnit := by
  apply (AdjunctionUnitTransformation.isUnit_iff_isIso_geometricHomMap _).2
  intro x y
  let sx := s.app (op ⦋0⦌) x
  let qy := q.app (op ⦋0⦌) y
  let sqy := s.app (op ⦋0⦌) qy
  have hxs : q.app (op ⦋0⦌) sx = x :=
    congrArg (fun (f : A ⟶ A) ↦ f.app (op ⦋0⦌) x) h
  have hy0 : W.app (op ⦋0⦌) (y, intervalVertex 0) = sqy :=
    congrArg (fun (f : B ⟶ B) ↦ f.app (op ⦋0⦌) y) h₀
  have hy1 : W.app (op ⦋0⦌) (y, intervalVertex 1) = y :=
    congrArg (fun (f : B ⟶ B) ↦ f.app (op ⦋0⦌) y) h₁
  have hx0 : W.app (op ⦋0⦌) (sx, intervalVertex 0) = sx :=
    (congrArg (fun (f : B ⟶ B) ↦ f.app (op ⦋0⦌) sx) h₀).trans
      (congrArg (fun a ↦ s.app (op ⦋0⦌) a) hxs)
  have hx1 : W.app (op ⦋0⦌) (sx, intervalVertex 1) = sx :=
    congrArg (fun (f : B ⟶ B) ↦ f.app (op ⦋0⦌) sx) h₁
  let e := cylinderAtVertex y ≫ W
  have he0 : e.app (op ⦋0⦌) (intervalVertex 0) = sqy := by
    change W.app (op ⦋0⦌) ((cylinderAtVertex y).app (op ⦋0⦌) (intervalVertex 0)) = _
    rw [cylinderAtVertex_app]
    exact hy0
  have he1 : e.app (op ⦋0⦌) (intervalVertex 1) = y := by
    change W.app (op ⦋0⦌) ((cylinderAtVertex y).app (op ⦋0⦌) (intervalVertex 1)) = _
    rw [cylinderAtVertex_app]
    exact hy1
  have hs_const : cylinderAtVertex sx ≫ W = SSet.const sx := by
    have hc : cylinderAtVertex sx = cylinderAtVertex x ≫ (s ▷ (Δ[1] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [cylinderAtVertex, sx, SSet.const_comp]
    rw [hc, Category.assoc, hs, ← Category.assoc]
    exact SSet.const_comp _ _
  have hq_const : e ≫ q = SSet.const qy := by
    dsimp only [e]
    rw [Category.assoc, hq, ← Category.assoc]
    exact SSet.const_comp _ _
  let p := hEdgePoint e he0 he1
  let m := hMap q (a := sx) (b := y) hxs rfl
  let n := hMap s (a := x) (b := qy) rfl rfl ≫ postWhisker (a := sx) p
  have hm : (strictIdentityUnit h).geometricHomMap x y = m := by
    have hc : SSet.yonedaEquiv.symm ((strictIdentityUnit h).component x).edge = SSet.const x := by
      rw [AdjunctionUnitTransformation.component_yoneda]
      exact CartesianMonoidalCategory.lift_fst _ _
    rw [AdjunctionUnitTransformation.geometricHomMap_eq]
    exact preWhisker_constant_unit q rfl rfl _ hxs hc
  rw [hm]
  refine ⟨n, ?_, ?_⟩
  · have hn := cylinder_hNaturality W sx y sx sqy y e hs_const rfl hx0 hx1 hy0 hy1 he0 he1
    change hMap (SSet.ι₀ ≫ W) hx0 hy0 ≫ postWhisker (a := sx) p =
      hMap (SSet.ι₁ ≫ W) hx1 hy1 at hn
    rw [hMap_congr h₀ hx0 hy0 (congrArg (fun a ↦ s.app (op ⦋0⦌) a) hxs) rfl,
      hMap_congr h₁ hx1 hy1 rfl rfl, hMap_id] at hn
    change hMap q hxs rfl ≫ hMap s rfl rfl ≫ postWhisker (a := sx) p = 𝟙 _
    rw [← Category.assoc, hMap_comp q s (q ≫ s) rfl hxs rfl rfl rfl _ _]
    exact hn
  · have hr : q.app (op ⦋0⦌) sqy = qy :=
      congrArg (fun (f : A ⟶ A) ↦ f.app (op ⦋0⦌) qy) h
    change (hMap s rfl rfl ≫ postWhisker (a := sx) p) ≫ hMap q hxs rfl = 𝟙 _
    rw [Category.assoc, hMap_post q hxs hr rfl,
      hEdgePoint_comp _ _ _ hq_const he0 he1 hr rfl (const_vertex_app qy _) (const_vertex_app qy _),
      hEdgePoint_const, postWhisker_eId, Category.comp_id,
      hMap_comp s q (𝟙 A) h rfl rfl hxs hr rfl rfl, hMap_id]

end SplitAdjunction

/-- The unit of the projection adjunction is the identity on sheaves at the point. -/
def projectionUnit [IrreducibleSpace X] :
    AdjunctionUnitTransformation (fromPoint X) (globalSections X) :=
  strictIdentityUnit (fromPoint_comp_globalSections X)

/-- HTT Lemma 7.3.6.11. The original global-sections map on an irreducible space has
the original support-precomposition left adjoint with identity unit. -/
theorem projectionUnit_isUnit [IrreducibleSpace X] : (projectionUnit X).IsUnit :=
  splitAdjunctionUnit_isUnit (fromPoint_comp_globalSections X) (sheafCounitCylinder X)
    (sheafCounitCylinder_start X) (sheafCounitCylinder_end X)
    (sheafCounitCylinder_pre X) (sheafCounitCylinder_post X)

/-- The original global-sections map has the left adjoint given by support on opens. -/
theorem fromPoint_isLeftAdjoint [IrreducibleSpace X] :
    IsQuasicategoryLeftAdjoint (fromPoint X) (globalSections X) :=
  (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2
    ⟨projectionUnit X, projectionUnit_isUnit X⟩

/-- This adjunction's identity unit, on the original category of sheaves at the point. -/
theorem projectionUnit_h [IrreducibleSpace X] :
    (projectionUnit X).h = fst (OpenSheaves Point.{u} : SSet.{u+1}) (Δ[1] : SSet.{u+1}) := by
  unfold projectionUnit strictIdentityUnit
  rfl

/-! ## Evaluation of sheaves at the point -/

section FinalArrows

variable (C : SSet.{u}) [C.Quasicategory]

private abbrev FinalVertices := fullSubcategory C (stronglyFinal C)

private abbrev FinalArrows :=
  pullback (arrowEndpoint C 1) (FinalVertices C).ι

private abbrev finalArrowSource : FinalArrows C ⟶ C :=
  pullback.fst (arrowEndpoint C 1) (FinalVertices C).ι ≫ arrowEndpoint C 0

private theorem finalArrowSource_isofibration
    (ht : ∃ x : C _⦋0⦌, IsFinal C x) : quasicategoryIsofibrations (finalArrowSource C) := by
  let F := FinalVertices C
  let p := arrowEndpoint C 1
  let t := F.ι
  let π := pullback.fst p t
  let σ := pullback.snd p t
  let α := lift (finalArrowSource C) σ
  let β := 𝟙 C ⊗ₘ t
  have e₀ : arrowEndpoints C ≫ fst C C = arrowEndpoint C 0 := lift_fst _ _
  have e₁ : arrowEndpoints C ≫ snd C C = p := lift_snd _ _
  have eq : π ≫ arrowEndpoints C = α ≫ β := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, β, tensorHom_fst, Category.comp_id, e₀, α, lift_fst, finalArrowSource, π, p, t]
      rfl
    · simp only [Category.assoc, β, tensorHom_snd, e₁, α, lift_snd_assoc]
      exact pullback.condition
  let l (s : PullbackCone (arrowEndpoints C) β) : s.pt ⟶ FinalArrows C :=
    pullback.lift s.fst (s.snd ≫ snd C F) (by
      have h := congrArg (fun m ↦ m ≫ snd C C) s.condition
      simpa only [Category.assoc, e₁, β, tensorHom_snd] using h)
  have lπ (s : PullbackCone (arrowEndpoints C) β) : l s ≫ π = s.fst :=
    pullback.lift_fst _ _ _
  have lα (s : PullbackCone (arrowEndpoints C) β) : l s ≫ α = s.snd := by
    apply CartesianMonoidalCategory.hom_ext
    · have h := congrArg (fun m ↦ m ≫ fst C C) s.condition
      simp only [Category.assoc, e₀, β, tensorHom_fst, Category.comp_id] at h
      dsimp only [α, finalArrowSource]
      rw [Category.assoc, lift_fst, ← Category.assoc, lπ]
      exact h
    · dsimp only [α, σ, l]
      rw [Category.assoc, lift_snd, pullback.lift_snd]
  have square : IsPullback π α (arrowEndpoints C) β :=
    IsPullback.of_isLimit' ⟨eq⟩ (PullbackCone.IsLimit.mk eq l lπ lα (fun s m hm ha ↦ by
      apply pullback.hom_ext
      · exact hm.trans (lπ s).symm
      · change m ≫ σ = l s ≫ σ
        rw [← show α ≫ snd C F = σ from lift_snd _ _, ← Category.assoc, ← Category.assoc, ha, lα]))
  have hα := quasicategoryIsofibrations.of_isPullback square (quasicategoryIsofibrations_arrowEndpoints C)
  obtain ⟨x, hx⟩ := ht
  have hF := (fullSubcategory_stronglyFinal_contractibleKan
    (C := C) ⟨SSet.HomotopyCategory.mk x, (stronglyFinal_iff_isFinal _).2 hx⟩).2
  have hFst : trivialKanFibrations (fst C F) := by
    have hp : IsPullback (snd C F) (fst C F) (terminal.from (F : SSet.{u})) (terminal.from C) :=
      IsPullback.of_isLimit' ⟨terminal.hom_ext _ _⟩ (PullbackCone.IsLimit.mk (terminal.hom_ext _ _)
        (fun s ↦ lift s.snd s.fst) (fun _ ↦ lift_snd _ _) (fun _ ↦ lift_fst _ _)
        (fun _ m h₁ h₂ ↦ CartesianMonoidalCategory.hom_ext m _
          (h₂.trans (lift_fst _ _).symm) (h₁.trans (lift_snd _ _).symm)))
    exact trivialKanFibrations.of_isPullback hp hF
  have hαcomp : α ≫ fst C F = finalArrowSource C := lift_fst _ _
  rw [← hαcomp]
  have hcf : SSet.categoricalFibrations (fst C F) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms,
      ← SSet.categoricalFibrations_inf_categoricalEquivalences] at hFst
    exact hFst.1
  exact quasicategoryIsofibrations.comp_mem _ _ hα (SSet.categoricalFibrations_le_quasicategoryIsofibrations _ hcf)

private theorem finalArrowSource_equivalence {x : C _⦋0⦌} (hx : IsFinal C x) :
    categoricalEquivalences (finalArrowSource C) := by
  let F := FinalVertices C
  let v : F.obj (op ⦋0⦌) :=
    ⟨x, (mem_fullSubcategory_obj_zero _ x).2 ((stronglyFinal_iff_isFinal _).2 hx)⟩
  let i : (Δ[0] : SSet.{u}) ⟶ F := SSet.const v
  let t : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  have hit : i ≫ F.ι = t := SSet.const_comp _ _
  let p := arrowEndpoint C 1
  have hp : quasicategoryIsofibrations p := by
    change quasicategoryIsofibrations (arrowEndpoints C ≫ snd C C)
    have hpb : IsPullback (fst C C) (snd C C) (terminal.from C) (terminal.from C) :=
      IsPullback.of_isLimit' ⟨terminal.hom_ext _ _⟩
        (PullbackCone.IsLimit.mk (terminal.hom_ext _ _)
          (fun s ↦ lift s.fst s.snd) (fun _ ↦ lift_fst _ _) (fun _ ↦ lift_snd _ _)
          (fun _ m h₁ h₂ ↦ CartesianMonoidalCategory.hom_ext m _
            (h₁.trans (lift_fst _ _).symm) (h₂.trans (lift_snd _ _).symm)))
    exact quasicategoryIsofibrations.comp_mem _ _ (quasicategoryIsofibrations_arrowEndpoints C)
      (quasicategoryIsofibrations.of_isPullback hpb (SSet.quasicategoryIsofibrations_terminal_from C))
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  let : (F : SSet.{u}).Quasicategory := PointwiseKanExtension.quasicategory_fullSubcategory _
  have hFin := (fullSubcategory_stronglyFinal_contractibleKan
    (C := C) ⟨SSet.HomotopyCategory.mk x, (stronglyFinal_iff_isFinal _).2 hx⟩).2
  have hi : categoricalEquivalences i := by
    have hproj : SSet.categoricalEquivalences (terminal.from (F : SSet.{u})) := by
      rw [trivialKanFibrations_eq_rlp_monomorphisms] at hFin
      exact categoricalEquivalence_of_rlp_monomorphisms hFin
    have ht : IsIso (i ≫ terminal.from (F : SSet.{u})) :=
      isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ terminalIsTerminal _
    exact SSet.categoricalEquivalences.of_postcomp _ _ hproj (categoricalEquivalences.of_isIso _)
  let k : fixedTargetArrowFiber t ⟶ FinalArrows C :=
    pullback.lift (pullback.fst p t) (pullback.snd p t ≫ i) (by rw [Category.assoc, hit, pullback.condition])
  have hk : categoricalEquivalences k :=
    HigherToposTheory.categoricalEquivalences_of_pullbackMap
      (IsPullback.of_hasPullback p t).flip (IsPullback.of_hasPullback p F.ι).flip hp hp
      (r := i) (p := 𝟙 C) (q := 𝟙 _) (m := k)
      (by rw [hit, Category.comp_id]) (by simp)
      hi (categoricalEquivalences.of_isIso _) (categoricalEquivalences.of_isIso _)
      (pullback.lift_snd _ _ _) (by rw [pullback.lift_fst, Category.comp_id])
  apply categoricalEquivalences.of_precomp k _ hk
  have hcomp : k ≫ finalArrowSource C = pullback.fst p t ≫ arrowEndpoint C 0 := by
    rw [finalArrowSource, ← Category.assoc, pullback.lift_fst]
  rw [hcomp]
  apply categoricalEquivalences.of_precomp (overcategoryToFixedTargetArrowFiber t) _
    (categoricalEquivalences_overcategoryToFixedTargetArrowFiber t)
  rw [overcategoryToFixedTargetArrowFiber_source]
  have ht := (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection x).1 hx
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at ht
  exact categoricalEquivalence_of_rlp_monomorphisms ht

private theorem finalArrowSource_trivial {x : C _⦋0⦌} (hx : IsFinal C x) :
    trivialKanFibrations (finalArrowSource C) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms, ← SSet.categoricalFibrations_inf_categoricalEquivalences]
  exact ⟨SSet.categoricalFibrations_of_quasicategoryIsofibrations
    (finalArrowSource_isofibration C ⟨x, hx⟩), finalArrowSource_equivalence C hx⟩

end FinalArrows

section PointShape

/-- The vertex of an actual open of the point in its opposite nerve. -/
abbrev pointOpenVertex (U : Opens (Point.{u})) : (OpenIndex Point.{u}).op _⦋0⦌ :=
  SSet.opObjEquiv.symm (nerveVertex (⟨U⟩ : ULift.{u+1} (Opens Point.{u})))

private theorem point_sheaf_iff {F : (OpenIndex Point.{u}).op ⟶ spaces.{u}} :
    IsOpenSheaf Point.{u} F ↔ IsFinal spaces.{u} (F.app (op ⦋0⦌) (pointOpenVertex.{u} ⊥)) := by
  have h : IsFinal spaces.{u} (F.app (op ⦋0⦌) (pointOpenVertex.{u} ⊥)) ↔
      IsInitial spaces.{u}.op ((oppositeDiagram Point.{u} F).app (op ⦋0⦌)
        (nerveVertex (⟨⊥⟩ : ULift.{u+1} (Opens Point.{u})))) :=
    isFinal_iff_isInitial_op _
  rw [h]
  refine ⟨isInitial_at_bot _, fun hF U S ↦ ?_⟩
  cases isEmpty_or_nonempty (ULift.{u+1} S.members) with
  | inl h =>
    let : IsEmpty (ULift.{u+1} S.members) := h
    have hU := eq_bot_of_empty_cover _ S
    subst U
    exact (isColimit_openCone_iff_of_empty _ S _).2 hF
  | inr h =>
    apply isColimit_openCone_of_terminal_member
    rcases top_or_bot U with hU | hU
    · subst U
      obtain ⟨V, hV, hx⟩ := S.covers PUnit.unit (by trivial)
      rcases top_or_bot V with rfl | rfl
      · exact hV
      · exact False.elim hx
    · subst U
      obtain ⟨V⟩ := h
      have hv : V.down.val = ⊥ := le_bot_iff.mp (S.le_open V.down.property)
      exact Eq.mp (congrArg (fun W : Opens _ ↦ W ∈ S.members) hv) V.down.property

private def pointOrderIso : ULift.{u+1} (Fin 2) ≃o ULift.{u+1} (Opens (Point.{u})) := by
  classical
  exact {
  toFun i := ⟨if i.down = 0 then ⊥ else ⊤⟩
  invFun U := ⟨if PUnit.unit ∈ U.down then 1 else 0⟩
  left_inv i := by
    have cs (t : Fin 2) : t = 0 ∨ t = 1 := by fin_cases t <;> decide
    apply ULift.ext
    rcases cs i.down with hi | hi
    · simp [hi]
    · simp [hi]
  right_inv U := by
    have ht (U : Opens (Point.{u})) : U = ⊤ ∨ U = ⊥ := top_or_bot U
    apply ULift.ext
    rcases ht U.down with h | h <;> simp [h]
  map_rel_iff' := by
    intro i j
    have cs (t : Fin 2) : t = 0 ∨ t = 1 := by fin_cases t <;> decide
    change (if i.down = 0 then (⊥ : Opens (Point.{u})) else ⊤) ≤
      (if j.down = 0 then (⊥ : Opens (Point.{u})) else ⊤) ↔ i.down ≤ j.down
    have hb : ¬ (⊤ : Opens (Point.{u})) ≤ ⊥ := fun h ↦ (h (show PUnit.unit ∈ (⊤ : Opens Point.{u}) from trivial))
    rcases cs i.down with hi | hi <;> rcases cs j.down with hj | hj <;> simp [hi, hj, hb] }

private def pointOpenIntervalIso : (Δ[1] : SSet.{u+1}) ≅ (OpenIndex Point.{u}).op :=
  (SSet.stdSimplex.opIso ⦋1⦌).symm ≪≫
    SSet.opFunctor.mapIso ((SSet.stdSimplex.isoNerve.{u+1} 1) ≪≫ NecklaceCubes.nerveIsoOfOrderIso pointOrderIso)

private theorem pointOpenIntervalIso_end :
    pointOpenIntervalIso.{u}.hom.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) =
      pointOpenVertex.{u} ⊥ := by
  apply SSet.opObjEquiv.injective
  apply nerveEquiv.injective
  rfl

private theorem pointOpenIntervalIso_start :
    pointOpenIntervalIso.{u}.hom.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) =
      pointOpenVertex.{u} ⊤ := by
  apply SSet.opObjEquiv.injective
  apply nerveEquiv.injective
  rfl

private theorem terminalSpace_exists : ∃ x : spaces.{u} _⦋0⦌, IsFinal spaces.{u} x := by
  let K : SSet.{u+1} := ((⊥ : (Δ[0] : SSet.{u+1}).Subcomplex) : SSet.{u+1})
  let : FunctorToTypes.Small.{u} K := fun d ↦ by
    let : IsEmpty (K.obj d) := ⟨fun p ↦ p.property⟩
    infer_instance
  let e : Limits.IsInitial K := Subcomplex.isInitialBot
  obtain ⟨q, _, _, hq⟩ := exists_limitDiagram_spaces (e.to spaces.{u})
  have hi : Limits.IsInitial K.op :=
    degreewiseEmptyIsInitial fun _ ↦ ⟨fun x ↦ (SSet.opObjEquiv x).property⟩
  let p := oppositeLimitConeDiagram q
  have hp : IsColimitDiagram p := (isLimitDiagram_iff_isColimitDiagram_opposite q).1 hq
  let z := SSet.yonedaEquiv (HigherToposTheory.simplicialJoinInr K.op (Δ[0] : SSet.{u+1}) ≫ p)
  have hz : IsInitial spaces.{u}.op z := (isColimitDiagram_iff_isInitial_of_isInitial hi p).1 hp
  refine ⟨SSet.opObjEquiv z, (isFinal_iff_isInitial_op _).2 ?_⟩
  rwa [Equiv.symm_apply_apply]

private def pointArrowIso : OpenPresheaves (Point.{u}) ≅ (ihom (Δ[1] : SSet.{u+1})).obj spaces.{u} where
  hom := (pre pointOpenIntervalIso.{u}.hom).app _
  inv := (pre pointOpenIntervalIso.{u}.inv).app _
  hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id, NatTrans.id_app]
  inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id, NatTrans.id_app]

private theorem arrowEndpoint_functionSpaceVertex {D : SSet.{u}} (i : Fin 2) (g : Δ[1] ⟶ D) :
    (arrowEndpoint D i).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ g) =
      g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) := by
  rw [functionSpaceVertexEquiv_eq_yoneda_curry_fst, ← SSet.yonedaEquiv_comp,
    curry_arrowEndpoint, ← Category.assoc, leftCylinderEndpoint, lift_fst,
    SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

private theorem pointArrowIso_endpoint (F : (OpenIndex Point.{u}).op ⟶ spaces.{u}) (i : Fin 2) :
    (arrowEndpoint spaces.{u} i).app (op ⦋0⦌)
        (pointArrowIso.{u}.hom.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ F)) =
      F.app (op ⦋0⦌) (pointOpenIntervalIso.{u}.hom.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i)) := by
  change (arrowEndpoint spaces.{u} i).app (op ⦋0⦌)
        (((pre pointOpenIntervalIso.{u}.hom).app _).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ F)) = _
  rw [functionSpaceVertexEquiv_pre, arrowEndpoint_functionSpaceVertex]
  rfl

private theorem pointSheaf_iff_arrowFinal (z : (OpenPresheaves (Point.{u})) _⦋0⦌) :
    IsOpenSheaf Point.{u} ((functionSpaceVertexEquiv _ _).symm z) ↔
    IsFinal spaces.{u} ((arrowEndpoint spaces.{u} 1).app (op ⦋0⦌)
      (pointArrowIso.{u}.hom.app (op ⦋0⦌) z)) := by
  rw [point_sheaf_iff]
  let F := (functionSpaceVertexEquiv (OpenIndex Point.{u}).op spaces.{u}).symm z
  have hz : functionSpaceVertexEquiv _ _ F = z := Equiv.apply_symm_apply _ _
  rw [← hz, Equiv.symm_apply_apply, pointArrowIso_endpoint, pointOpenIntervalIso_end]

private abbrev pointSheafArrow :
    (OpenSheaves (Point.{u}) : SSet.{u+1}) ⟶ (ihom (Δ[1] : SSet.{u+1})).obj spaces.{u} :=
  (OpenSheaves (Point.{u})).ι ≫ pointArrowIso.{u}.hom

private def pointSheafFinalVertex : (OpenSheaves (Point.{u}) : SSet.{u+1}) ⟶ FinalVertices spaces.{u} :=
  Subcomplex.lift (pointSheafArrow.{u} ≫ arrowEndpoint spaces.{u} 1) (by
    apply range_le_fullSubcategory_of_vertices
    intro z
    apply (stronglyFinal_iff_isFinal _).2
    exact (pointSheaf_iff_arrowFinal z.val).1 ((mem_fullSubcategory_obj_zero _ _).1 z.property))

private theorem pointSheafFinalVertex_ι : pointSheafFinalVertex.{u} ≫ (FinalVertices spaces.{u}).ι =
    pointSheafArrow.{u} ≫ arrowEndpoint spaces.{u} 1 :=
  Subcomplex.lift_ι _ _

set_option backward.isDefEq.respectTransparency false in
private theorem pointSheaf_isPullback : IsPullback pointSheafArrow.{u} pointSheafFinalVertex.{u}
    (arrowEndpoint spaces.{u} 1) (FinalVertices spaces.{u}).ι := by
  let K := (OpenSheaves (Point.{u}) : SSet.{u+1})
  let E := pointArrowIso.{u}
  let C := spaces.{u}
  let F := FinalVertices C
  let p := arrowEndpoint C 1
  let t := F.ι
  let l (s : PullbackCone p t) : s.pt ⟶ K :=
    Subcomplex.lift (s.fst ≫ E.inv) (by
      apply range_le_fullSubcategory_of_vertices
      intro z
      apply (pointSheaf_iff_arrowFinal _).2
      have h : (s.fst ≫ E.inv) ≫ E.hom ≫ p = s.snd ≫ t := by
        rw [Category.assoc, E.inv_hom_id_assoc, s.condition]
      have hz := congrArg (fun (f : s.pt ⟶ C) ↦ f.app (op ⦋0⦌) z) h
      change (p.app (op ⦋0⦌) (E.hom.app (op ⦋0⦌) ((s.fst ≫ E.inv).app (op ⦋0⦌) z))) =
        (s.snd.app (op ⦋0⦌) z).val at hz
      change IsFinal C (p.app (op ⦋0⦌) (E.hom.app (op ⦋0⦌) ((s.fst ≫ E.inv).app (op ⦋0⦌) z)))
      rw [hz]
      exact (stronglyFinal_iff_isFinal _).1
        ((mem_fullSubcategory_obj_zero _ _).1 (s.snd.app (op ⦋0⦌) z).property))
  have lι (s : PullbackCone p t) : l s ≫ (OpenSheaves (Point.{u})).ι = s.fst ≫ E.inv :=
    Subcomplex.lift_ι _ _
  have lfst (s : PullbackCone p t) : l s ≫ pointSheafArrow.{u} = s.fst := by
    change l s ≫ (OpenSheaves (Point.{u})).ι ≫ E.hom = _
    rw [← Category.assoc, lι, Category.assoc, E.inv_hom_id, Category.comp_id]
  have lsnd (s : PullbackCone p t) : l s ≫ pointSheafFinalVertex.{u} = s.snd := by
    apply (cancel_mono t).1
    change (l s ≫ pointSheafFinalVertex.{u}) ≫ (FinalVertices C).ι = _
    rw [Category.assoc, pointSheafFinalVertex_ι, ← Category.assoc, lfst, s.condition]
  exact IsPullback.of_isLimit' ⟨pointSheafFinalVertex_ι.symm⟩
    (PullbackCone.IsLimit.mk pointSheafFinalVertex_ι.symm l lfst lsnd (fun s m hm _ ↦ by
      apply (cancel_mono (OpenSheaves (Point.{u})).ι).1
      apply (cancel_mono E.hom).1
      simpa only [Category.assoc] using hm.trans (lfst s).symm))

/-- Evaluate a sheaf on the original whole open of the point. -/
def evaluatePoint : (OpenSheaves (Point.{u}) : SSet.{u+1}) ⟶ spaces.{u} :=
  pointSheafArrow.{u} ≫ arrowEndpoint spaces.{u} 0

/-- The value of evaluation is the value on the original whole open of the point. -/
theorem evaluatePoint_app (z : (OpenSheaves (Point.{u}) : SSet.{u+1}) _⦋0⦌) :
    evaluatePoint.{u}.app (op ⦋0⦌) z =
      ((functionSpaceVertexEquiv _ _).symm z.val).app (op ⦋0⦌) (pointOpenVertex.{u} ⊤) := by
  let F := (functionSpaceVertexEquiv (OpenIndex Point.{u}).op spaces.{u}).symm z.val
  have hz : functionSpaceVertexEquiv _ _ F = z.val := Equiv.apply_symm_apply _ _
  unfold evaluatePoint
  change (arrowEndpoint spaces.{u} 0).app (op ⦋0⦌)
    (pointArrowIso.{u}.hom.app (op ⦋0⦌) z.val) = _
  rw [← hz, Equiv.symm_apply_apply, pointArrowIso_endpoint, pointOpenIntervalIso_start]

theorem evaluatePoint_trivialKanFibrations : trivialKanFibrations evaluatePoint.{u} := by
  let i := pointSheaf_isPullback.{u}.isoPullback
  have h : evaluatePoint.{u} = i.hom ≫ finalArrowSource spaces.{u} := by
    rw [finalArrowSource, ← Category.assoc, IsPullback.isoPullback_hom_fst]
    rfl
  rw [h]
  obtain ⟨_, hx⟩ := terminalSpace_exists.{u}
  exact trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso _)
    (finalArrowSource_trivial spaces.{u} hx)

private theorem exists_pointSheafSection :
    ∃ s : spaces.{u} ⟶ (OpenSheaves (Point.{u}) : SSet.{u+1}), s ≫ evaluatePoint.{u} = 𝟙 _ := by
  have hp := evaluatePoint_trivialKanFibrations.{u}
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hp
  obtain ⟨s, _, hs, _, _, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms hp
  exact ⟨s, hs⟩

/-- Regard a space as a sheaf on the point, by a section of the actual evaluation
equivalence. Evaluation of this section is strictly the given space. -/
def spaceAsPointSheaf : spaces.{u} ⟶ (OpenSheaves (Point.{u}) : SSet.{u+1}) :=
  Classical.choose exists_pointSheafSection.{u}

theorem spaceAsPointSheaf_evaluatePoint : spaceAsPointSheaf.{u} ≫ evaluatePoint.{u} = 𝟙 _ :=
  Classical.choose_spec exists_pointSheafSection.{u}

/-- Global sections of a sheaf are its value on the original whole open of X. -/
def globalSectionsToSpaces : (OpenSheaves X : SSet.{u+1}) ⟶ spaces.{u} :=
  globalSections X ≫ evaluatePoint.{u}

theorem globalSectionsToSpaces_app (z : (OpenSheaves X : SSet.{u+1}) _⦋0⦌) :
    (globalSectionsToSpaces X).app (op ⦋0⦌) z =
      ((functionSpaceVertexEquiv _ _).symm z.val).app (op ⦋0⦌)
        (SSet.opObjEquiv.symm (nerveVertex (⟨⊤⟩ : ULift.{u+1} (Opens X)))) := by
  change evaluatePoint.{u}.app (op ⦋0⦌) ((globalSections X).app (op ⦋0⦌) z) = _
  rw [evaluatePoint_app]
  let F := (functionSpaceVertexEquiv (OpenIndex X).op spaces.{u}).symm z.val
  have hz : functionSpaceVertexEquiv _ _ F = z.val := Equiv.apply_symm_apply _ _
  have hg := congrArg (fun (f : (OpenSheaves X : SSet.{u+1}) ⟶ OpenPresheaves (Point.{u})) ↦
    f.app (op ⦋0⦌) z) (globalSections_ι X)
  change ((globalSections X).app (op ⦋0⦌) z).val =
    ((pre (J X)).app spaces.{u}).app (op ⦋0⦌) z.val at hg
  rw [← hz, functionSpaceVertexEquiv_pre] at hg
  rw [hg, Equiv.symm_apply_apply]
  change F.app (op ⦋0⦌)
      (SSet.opObjEquiv.symm (nerveVertex ((pointPreimage X).obj ⟨⊤⟩))) = _
  rw [pointPreimage_obj_top]

/-- The inverse image of a space along the original projection to a point. -/
def spacePullback [PreirreducibleSpace X] : spaces.{u} ⟶ (OpenSheaves X : SSet.{u+1}) :=
  spaceAsPointSheaf.{u} ≫ fromPoint X

/-- The actual inverse image is left adjoint to evaluation of global sections. -/
theorem spacePullback_isLeftAdjoint [IrreducibleSpace X] :
    IsQuasicategoryLeftAdjoint (spacePullback X) (globalSectionsToSpaces X) :=
  isQuasicategoryLeftAdjoint_comp _ _ _ _
    (isQuasicategoryLeftAdjoint_section_trivial evaluatePoint_trivialKanFibrations
      spaceAsPointSheaf spaceAsPointSheaf_evaluatePoint)
    (fromPoint_isLeftAdjoint X)

/-- The underlying functor of the shape from HTT Definition 7.1.6.3, using the
projection adjunction on the original sheaf category. -/
@[expose] def shapeFunctor [IrreducibleSpace X] : spaces.{u} ⟶ spaces.{u} :=
  spacePullback X ≫ globalSectionsToSpaces X

/-- HTT Lemma 7.3.6.11. The original sheaf shape is the identity functor of spaces.
This proves trivial shape as in Definition 7.1.6.11 in the full subcategory of
accessible left exact endofunctors defining pro-spaces. -/
theorem shapeFunctor_eq_id [IrreducibleSpace X] : shapeFunctor X = 𝟙 spaces.{u} := by
  rw [shapeFunctor, spacePullback, globalSectionsToSpaces, Category.assoc,
    ← Category.assoc (fromPoint X), fromPoint_comp_globalSections, Category.id_comp,
    spaceAsPointSheaf_evaluatePoint]

end PointShape

end IrreducibleSpaceShape

end

end HigherToposTheory

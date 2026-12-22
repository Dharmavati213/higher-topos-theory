module

public import HigherToposTheory.Chapter3.MarkedStraighteningProductCorollaries
public import HigherToposTheory.Chapter3.CartesianStrongInverse
public import HigherToposTheory.Chapter3.MarkedAnodyneReplacement
public import HigherToposTheory.Chapter3.CartesianEquivalenceClosure
import HigherToposTheory.Chapter3.MarkedMappingFunctoriality
import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne
import HigherToposTheory.Chapter4.CategoricalEquivalenceApplications
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import all HigherToposTheory.Chapter3.MarkedStraighteningProductCorollaries
import all HigherToposTheory.Chapter3.MarkedPointStraighteningQuillen

/-!
# Marked straightening preserves Cartesian equivalences (HTT Corollary 3.2.1.16)

[HTT Corollary 3.2.1.16, April 9, 2017, printed p. 178](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=196):
for a simplicial set `S`, a small simplicial category `B` (the category written `C^op` in the
source) and a simplicial functor `φ : C[S] ⟶ B`, the straightening functor `St⁺_φ` carries
Cartesian equivalences in `(Set⁺_Δ)/S` to objectwise Cartesian equivalences in `(Set⁺_Δ)^B`.

The proof follows the source. Marked-anodyne replacement (with Proposition 3.2.1.11) reduces to
Cartesian equivalences between naturally marked Cartesian fibrations. Those have strong homotopy
inverses (Proposition 3.1.3.5). Corollary 3.2.1.15 shows that `St⁺_φ` carries strongly homotopic
maps to maps that are simultaneously Cartesian equivalences or not, and the class of absolute
Cartesian equivalences has the two-out-of-six property.
-/

public section

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory MorphismProperty
open scoped Simplicial

namespace HigherToposTheory

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Two-out-of-six -/

/-- Categorical equivalences of simplicial sets have the two-out-of-six property in the form used
for homotopy inverses: if `a ≫ b` and `b ≫ a` are categorical equivalences, so is `a`. -/
theorem categoricalEquivalences_of_comp_of_comp {X Y : SSet.{u}} (a : X ⟶ Y) (b : Y ⟶ X)
    (hab : SSet.categoricalEquivalences (a ≫ b)) (hba : SSet.categoricalEquivalences (b ≫ a)) :
    SSet.categoricalEquivalences a := by
  intro Q _
  have h1 := hab Q
  have h2 := hba Q
  rw [MonoidalClosed.pre_map, NatTrans.comp_app, Functor.map_comp] at h1 h2
  refine ⟨fun x y hxy ↦ h2.1 ?_, fun z ↦ ?_⟩
  · change ((hoFunctor ⋙ isomorphismClasses).map ((MonoidalClosed.pre b).app Q))
        (((hoFunctor ⋙ isomorphismClasses).map ((MonoidalClosed.pre a).app Q)) x) =
      ((hoFunctor ⋙ isomorphismClasses).map ((MonoidalClosed.pre b).app Q))
        (((hoFunctor ⋙ isomorphismClasses).map ((MonoidalClosed.pre a).app Q)) y)
    rw [hxy]
  · obtain ⟨w, hw⟩ := h1.2 z
    exact ⟨_, hw⟩

/-- Cartesian equivalences over the point have the two-out-of-six property in the form used for
homotopy inverses. -/
theorem MarkedSSet.absoluteCartesianEquivalences_of_comp_of_comp {P Q : MarkedSSet.{u}}
    (a : P ⟶ Q) (b : Q ⟶ P) (hab : MarkedSSet.absoluteCartesianEquivalences (a ≫ b))
    (hba : MarkedSSet.absoluteCartesianEquivalences (b ≫ a)) :
    MarkedSSet.absoluteCartesianEquivalences a := by
  change MarkedSSet.IsCartesianEquivalence (MarkedSSet.overPointFunctor.map a)
  change MarkedSSet.IsCartesianEquivalence (MarkedSSet.overPointFunctor.map (a ≫ b)) at hab
  change MarkedSSet.IsCartesianEquivalence (MarkedSSet.overPointFunctor.map (b ≫ a)) at hba
  rw [Functor.map_comp] at hab hba
  intro Z p hp
  have hcomp {X Y W : MarkedSSetOver (Δ[0] : SSet.{u})} (f : X ⟶ Y) (g : Y ⟶ W)
      (T : MarkedSSetOver (Δ[0] : SSet.{u})) :
      MarkedSSet.flatMapOverPrecomp (f ≫ g) T =
        MarkedSSet.flatMapOverPrecomp g T ≫ MarkedSSet.flatMapOverPrecomp f T :=
    congrArg MarkedSSet.Hom.hom (MarkedSSet.markedMapOverPrecomp_comp f g T)
  have h1 := hab p hp
  have h2 := hba p hp
  rw [hcomp] at h1 h2
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences] at h1 h2 ⊢
  exact categoricalEquivalences_of_comp_of_comp _ _ h2 h1

/-! ### Strongly homotopic maps -/

section Homotopy

variable {S : SSet.{u}} {B : SmallSimplicialCategory.{u}} (φ : coherentRealization.obj S ⟶ B)


private theorem component_map_comp {X Y Z : MarkedSSetOver S} (f : X ⟶ Y) (g : Y ⟶ Z) (x : B) :
    MarkedSimplicialPresheafDiagram.component ((coherentMarkedStraighteningFunctor φ).map (f ≫ g)) x =
      MarkedSimplicialPresheafDiagram.component ((coherentMarkedStraighteningFunctor φ).map f) x ≫
        MarkedSimplicialPresheafDiagram.component ((coherentMarkedStraighteningFunctor φ).map g) x := by
  rw [Functor.map_comp, MarkedSimplicialPresheafDiagram.component_comp]

private theorem W_component_of_isIso {X Y : MarkedSSetOver S} (f : X ⟶ Y) [IsIso f] (x : B) :
    MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component ((coherentMarkedStraighteningFunctor φ).map f) x) :=
  MarkedSSet.absoluteCartesianEquivalences.of_isIso
    ((MarkedSimplicialPresheafDiagram.eval x).map ((coherentMarkedStraighteningFunctor φ).map f))

private theorem W_component_markedDiagramTensorMap_id (F : MarkedSimplicialPresheafDiagram B)
    {K L : MarkedSSet.{u}} (g : K ⟶ L) (hg : MarkedSSet.absoluteCartesianEquivalences g) (x : B) :
    MarkedSSet.absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component (markedDiagramTensorMap (𝟙 F) g) x) := by
  unfold markedDiagramTensorMap
  rw [MarkedSimplicialPresheafDiagram.restrict_map_component,
    MarkedSimplicialPresheafDiagram.exteriorProductMap_component,
    MarkedSimplicialPresheafDiagram.component_id]
  have hK : MarkedSimplicialPresheafDiagram.component (markedPointConstantDiagramMap g)
      ((pointSliceFunctor B).obj x).2 = g := by
    apply MarkedSSet.hom_ext
    rw [MarkedSimplicialPresheafDiagram.component_hom]
    exact pointConstantMap_component g _
  rw [hK, id_tensorHom]
  exact MarkedSSet.absoluteCartesianEquivalences_whiskerLeft _ hg

/-- The projection `M × K ⟶ M`. -/
private def productFst (M : MarkedSSetOver S) (K : MarkedSSet.{u}) :
    markedSSetOverProduct M K ⟶ M :=
  Over.homMk (fst M.left K) (by
    apply MarkedSSet.hom_ext
    rfl)

private def productFstInv (M : MarkedSSetOver S) :
    M ⟶ markedSSetOverProduct M (MarkedSSet.flat.obj (Δ[0] : SSet.{u})) :=
  Over.homMk (lift (𝟙 M.left) (MarkedSSet.isTerminalFlatStdSimplexZero.from M.left)) (by
    apply MarkedSSet.hom_ext
    change (lift (𝟙 M.left) (MarkedSSet.isTerminalFlatStdSimplexZero.from M.left)).hom ≫
      (fst M.left.obj (Δ[0] : SSet.{u}) ≫ M.hom.hom) = M.hom.hom
    rw [MarkedSSet.lift_hom, lift_fst_assoc]
    rfl)

private instance (M : MarkedSSetOver S) :
    IsIso (productFst M (MarkedSSet.flat.obj (Δ[0] : SSet.{u}))) :=
  ⟨⟨productFstInv M, by
      apply Over.OverMorphism.ext
      change fst M.left _ ≫ lift (𝟙 M.left) (MarkedSSet.isTerminalFlatStdSimplexZero.from M.left) = 𝟙 _
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact MarkedSSet.isTerminalFlatStdSimplexZero.hom_ext _ _,
    by
      apply Over.OverMorphism.ext
      change lift (𝟙 M.left) (MarkedSSet.isTerminalFlatStdSimplexZero.from M.left) ≫ fst M.left _ = 𝟙 _
      simp⟩⟩

private theorem productFst_eq (M : MarkedSSetOver S) {K : MarkedSSet.{u}}
    (t : K ⟶ MarkedSSet.flat.obj (Δ[0] : SSet.{u})) :
    productFst M K = markedSSetOverProductMap (𝟙 M) t ≫ productFst M _ := by
  apply Over.OverMorphism.ext
  change fst M.left K = (𝟙 M.left ⊗ₘ t) ≫ fst M.left _
  rw [tensorHom_fst, Category.comp_id]

/-- Straightening the projection `M × J♭ ⟶ M` off the walking coherent isomorphism gives an
objectwise Cartesian equivalence (Corollary 3.2.1.15). -/
private theorem W_component_productFst_coherentIso (M : MarkedSSetOver S) (x : B) :
    MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
      ((coherentMarkedStraighteningFunctor φ).map
        (productFst M (MarkedSSet.flat.obj SSet.coherentIso.{u}))) x) := by
  let t := MarkedSSet.flat.map (stdSimplex.isTerminalObj₀.from SSet.coherentIso.{u})
  have ht : MarkedSSet.absoluteCartesianEquivalences t := by
    apply MarkedSSet.absoluteCartesianEquivalences_flat_map
    rw [← SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences]
    have h : stdSimplex.isTerminalObj₀.from SSet.coherentIso.{u} =
        terminal.from _ ≫ (terminalIsoIsTerminal stdSimplex.isTerminalObj₀).hom :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [h]
    exact (SimplicialMap.IsCategoricalEquivalence.of_rlp_monomorphisms
      (fun _ _ j hj ↦ SSet.coherentIso.rlp_terminal_from j hj)).comp
      (SimplicialMap.IsCategoricalEquivalence.of_isIso _)
  have hnat := congrArg (fun a ↦ MarkedSimplicialPresheafDiagram.component a x)
    (markedStraighteningProductPointComparison_natural_right φ M t)
  simp only [MarkedSimplicialPresheafDiagram.component_comp] at hnat
  have hmap : MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
      ((coherentMarkedStraighteningFunctor φ).map (markedSSetOverProductMap (𝟙 M) t)) x) := by
    refine MarkedSSet.absoluteCartesianEquivalences.of_postcomp _ _
      (markedStraighteningProductPointComparison_cartesianEquivalence φ M _ x) ?_
    rw [hnat]
    exact MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _
      (markedStraighteningProductPointComparison_cartesianEquivalence φ M _ x)
      (W_component_markedDiagramTensorMap_id _ t ht x)
  rw [productFst_eq M t, component_map_comp]
  exact MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _ hmap (W_component_of_isIso φ _ x)

/-- **Homotopy invariance.** If `f` and `g` are strongly homotopic (the notion of homotopy of HTT
Proposition 3.1.3.5), then `St⁺_φ(f)` is an objectwise Cartesian equivalence exactly when
`St⁺_φ(g)` is. -/
theorem coherentMarkedStraightening_cartesianEquivalence_iff_of_stronglyHomotopic
    {X Y : MarkedSSetOver S} {f g : X ⟶ Y} (h : MarkedSSet.StronglyHomotopic f g) (x : B) :
    MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component ((coherentMarkedStraighteningFunctor φ).map f) x) ↔
      MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor φ).map g) x) := by
  obtain ⟨k, hk₀, hk₁⟩ := (MarkedSSet.stronglyHomotopic_iff_coherentIso f g).1 h
  have hpar (v : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso.{u}) (e : X ⟶ Y)
      (he : v ≫ k = MarkedSSet.flatMapOverVertexEquiv X Y e) :
      MarkedSSet.flat.map v ▷ X.left ≫ (MarkedSSet.flatMapOverEquiv SSet.coherentIso.{u} X Y k).1 =
        snd _ _ ≫ e.left := by
    have h' := MarkedSSet.flatMapOverEquiv_comp_parameter X Y v k
    rw [he, MarkedSSet.flatMapOverEquiv_vertex] at h'
    exact h'.symm
  have hHo := (MarkedSSet.flatMapOverEquiv SSet.coherentIso.{u} X Y k).2
  generalize (MarkedSSet.flatMapOverEquiv SSet.coherentIso.{u} X Y k).1 = H at hpar hHo
  let P := markedSSetOverProduct X (MarkedSSet.flat.obj SSet.coherentIso.{u})
  let Hmap : P ⟶ Y := Over.homMk ((β_ X.left (MarkedSSet.flat.obj SSet.coherentIso.{u})).hom ≫ H) (by
    apply MarkedSSet.hom_ext
    change ((β_ X.left (MarkedSSet.flat.obj SSet.coherentIso.{u})).hom ≫ H).hom ≫ Y.hom.hom = fst X.left.obj (MarkedSSet.flat.obj SSet.coherentIso.{u}).obj ≫ X.hom.hom
    have h2 := congrArg MarkedSSet.Hom.hom hHo
    simp only [MarkedSSet.comp_hom] at h2 ⊢
    rw [Category.assoc, h2]
    rfl)
  let ι (v : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso.{u}) : X ⟶ P :=
    Over.homMk (lift (𝟙 X.left)
      (MarkedSSet.isTerminalFlatStdSimplexZero.from X.left ≫ MarkedSSet.flat.map v)) (by
      apply MarkedSSet.hom_ext
      change (lift (𝟙 X.left) (MarkedSSet.isTerminalFlatStdSimplexZero.from X.left ≫
        MarkedSSet.flat.map v)).hom ≫ (fst X.left.obj (MarkedSSet.flat.obj SSet.coherentIso.{u}).obj ≫ X.hom.hom) = X.hom.hom
      rw [MarkedSSet.lift_hom, lift_fst_assoc]
      rfl)
  have hιπ (v : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso.{u}) : ι v ≫ productFst X (MarkedSSet.flat.obj SSet.coherentIso.{u}) = 𝟙 X := by
    apply Over.OverMorphism.ext
    change lift _ _ ≫ fst _ _ = 𝟙 _
    exact lift_fst _ _
  have hιH (v : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso.{u}) (e : X ⟶ Y)
      (he : v ≫ k = MarkedSSet.flatMapOverVertexEquiv X Y e) : ι v ≫ Hmap = e := by
    apply Over.OverMorphism.ext
    change lift (𝟙 X.left) (MarkedSSet.isTerminalFlatStdSimplexZero.from X.left ≫
      MarkedSSet.flat.map v) ≫ (β_ X.left (MarkedSSet.flat.obj SSet.coherentIso.{u})).hom ≫ H = e.left
    have hl : lift (𝟙 X.left) (MarkedSSet.isTerminalFlatStdSimplexZero.from X.left ≫
        MarkedSSet.flat.map v) ≫ (β_ X.left (MarkedSSet.flat.obj SSet.coherentIso.{u})).hom =
        lift (MarkedSSet.isTerminalFlatStdSimplexZero.from X.left) (𝟙 X.left) ≫
          MarkedSSet.flat.map v ▷ X.left := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, CartesianMonoidalCategory.braiding_hom_snd, lift_fst,
          whiskerRight_snd, lift_snd]
    rw [reassoc_of% hl, hpar v e he, lift_snd_assoc, Category.id_comp]
  have hι (v : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso.{u}) :
      MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor φ).map (ι v)) x) := by
    refine MarkedSSet.absoluteCartesianEquivalences.of_postcomp _ _ (W_component_productFst_coherentIso φ X x) ?_
    rw [← component_map_comp, hιπ, CategoryTheory.Functor.map_id,
      MarkedSimplicialPresheafDiagram.component_id]
    exact MarkedSSet.absoluteCartesianEquivalences.id_mem _
  have hf : (coherentMarkedStraighteningFunctor φ).map f =
      (coherentMarkedStraighteningFunctor φ).map (ι (SSet.const SSet.coherentIso.x₀)) ≫
        (coherentMarkedStraighteningFunctor φ).map Hmap := by
    rw [← Functor.map_comp, hιH _ f hk₀]
  have hg : (coherentMarkedStraighteningFunctor φ).map g =
      (coherentMarkedStraighteningFunctor φ).map (ι (SSet.const SSet.coherentIso.x₁)) ≫
        (coherentMarkedStraighteningFunctor φ).map Hmap := by
    rw [← Functor.map_comp, hιH _ g hk₁]
  rw [hf, hg, MarkedSimplicialPresheafDiagram.component_comp,
    MarkedSimplicialPresheafDiagram.component_comp]
  constructor
  · intro h'
    exact MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _ (hι _) (MarkedSSet.absoluteCartesianEquivalences.of_precomp _ _ (hι _) h')
  · intro h'
    exact MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _ (hι _) (MarkedSSet.absoluteCartesianEquivalences.of_precomp _ _ (hι _) h')

/-- Maps with a strong homotopy inverse straighten to objectwise Cartesian equivalences. -/
theorem coherentMarkedStraightening_cartesianEquivalence_of_strongInverse
    {X Y : MarkedSSetOver S} (f : X ⟶ Y) (r : Y ⟶ X)
    (h₁ : MarkedSSet.StronglyHomotopic (f ≫ r) (𝟙 X))
    (h₂ : MarkedSSet.StronglyHomotopic (r ≫ f) (𝟙 Y)) (x : B) :
    MarkedSSet.absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component ((coherentMarkedStraighteningFunctor φ).map f) x) := by
  have hid (Z : MarkedSSetOver S) : MarkedSSet.absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor φ).map (𝟙 Z)) x) := by
    rw [CategoryTheory.Functor.map_id, MarkedSimplicialPresheafDiagram.component_id]
    exact MarkedSSet.absoluteCartesianEquivalences.id_mem _
  have a := (coherentMarkedStraightening_cartesianEquivalence_iff_of_stronglyHomotopic φ h₁ x).2
    (hid X)
  have b := (coherentMarkedStraightening_cartesianEquivalence_iff_of_stronglyHomotopic φ h₂ x).2
    (hid Y)
  rw [component_map_comp] at a b
  exact MarkedSSet.absoluteCartesianEquivalences_of_comp_of_comp _ _ a b

private def naturalMarkingIso (Y : MarkedSSetOver S) (hp : IsCartesianFibration Y.hom.hom)
    (h : Y.left = MarkedSSet.natural Y.hom.hom hp) :
    Y ≅ MarkedSSetOver.mk (MarkedSSet.natural Y.hom.hom hp) Y.hom.hom :=
  Over.isoMk (eqToIso h) (by
    apply MarkedSSet.hom_ext
    have key : ∀ (A : MarkedSSet.{u}) (h' : Y.left = A),
        (eqToHom h').hom = eqToHom (congrArg MarkedSSet.obj h') := by
      intro A h'
      subst h'
      rfl
    rw [MarkedSSet.comp_hom, eqToIso.hom, key, eqToHom_refl, Category.id_comp]
    rfl)

end Homotopy

/-! ### HTT Corollary 3.2.1.16 -/

/-- **HTT Corollary 3.2.1.16.** For a simplicial set `S`, a small simplicial category `B` and a
simplicial functor `φ : C[S] ⟶ B`, the marked straightening functor `St⁺_φ` carries Cartesian
equivalences in `(Set⁺_Δ)/S` to objectwise Cartesian equivalences of marked diagrams on `B`. -/
theorem coherentMarkedStraightening_map_cartesianEquivalence {S : SSet.{u}}
    {B : SmallSimplicialCategory.{u}} (φ : coherentRealization.obj S ⟶ B)
    {M N : MarkedSSetOver S} (f : M ⟶ N) (hf : MarkedSSet.IsCartesianEquivalence f) (x : B) :
    MarkedSSet.absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component ((coherentMarkedStraighteningFunctor φ).map f) x) := by
  let R := MarkedSSet.markedAnodyneReplacement S
  let η := MarkedSSet.markedAnodyneReplacementUnit S
  have hη (X : MarkedSSetOver S) : MarkedSSet.absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor φ).map (η.app X)) x) :=
    (MarkedSimplicialPresheafDiagram.projectiveTrivialCofibrations_component
      (coherentMarkedStraightening_map_projectiveTrivialCofibration φ _
        (MarkedSSet.markedAnodyneReplacementUnit_markedAnodyne X)) x).1
  have hηC (X : MarkedSSetOver S) : MarkedSSet.IsCartesianEquivalence (η.app X) :=
    MarkedSSet.isCartesianEquivalence_of_markedAnodyne _
      (MarkedSSet.markedAnodyneReplacementUnit_markedAnodyne X)
  have hsq : f ≫ η.app N = η.app M ≫ R.map f := η.naturality f
  -- Reduce to the map of marked-anodyne replacements.
  suffices hR : MarkedSSet.absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor φ).map (R.map f)) x) by
    have hc := congrArg (fun a ↦ MarkedSimplicialPresheafDiagram.component
      ((coherentMarkedStraighteningFunctor φ).map a) x) hsq
    simp only [component_map_comp] at hc
    refine MarkedSSet.absoluteCartesianEquivalences.of_postcomp _ _ (hη N) ?_
    rw [hc]
    exact MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _ (hη M) hR
  have hRf : MarkedSSet.IsCartesianEquivalence (R.map f) := by
    refine (MarkedSSet.cartesianEquivalences S).of_precomp (η.app M) (R.map f) (hηC M) ?_
    change MarkedSSet.IsCartesianEquivalence (η.app M ≫ R.map f)
    rw [← hsq]
    exact (MarkedSSet.cartesianEquivalences S).comp_mem _ _ hf (hηC N)
  -- Both replacements are naturally marked Cartesian fibrations.
  obtain ⟨hp, hpe⟩ := MarkedSSet.markedAnodyneReplacement_exists_eq_natural M
  obtain ⟨hq, hqe⟩ := MarkedSSet.markedAnodyneReplacement_exists_eq_natural N
  let eM := naturalMarkingIso (R.obj M) hp hpe
  let eN := naturalMarkingIso (R.obj N) hq hqe
  let f' := eM.inv ≫ R.map f ≫ eN.hom
  have hf' : MarkedSSet.IsCartesianEquivalence f' :=
    (MarkedSSet.cartesianEquivalences S).comp_mem _ _
      (MarkedSSet.isCartesianEquivalence_of_isIso _)
      ((MarkedSSet.cartesianEquivalences S).comp_mem _ _ hRf
        (MarkedSSet.isCartesianEquivalence_of_isIso _))
  obtain ⟨r, h₁, h₂⟩ := MarkedSSet.exists_strongInverse_of_isCartesianEquivalence hp hq hf'
  have hmain := coherentMarkedStraightening_cartesianEquivalence_of_strongInverse φ f' r h₁ h₂ x
  have hfac : R.map f = eM.hom ≫ f' ≫ eN.inv := by
    simp only [f', Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  rw [hfac, component_map_comp, component_map_comp]
  exact MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _ (W_component_of_isIso φ _ x)
    (MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _ hmain (W_component_of_isIso φ _ x))

end

end HigherToposTheory

module

public import HigherToposTheory.Chapter5.SpacesFunctionCotensor
public import HigherToposTheory.Chapter6.SphereHomotopyGroupsInfinityTopos
public import HigherToposTheory.Chapter7.InfinityToposPoints
public import HigherToposTheory.Chapter7.LocalSurjectivityOnSections
public import HigherToposTheory.Chapter7.PullbackSquareFibres
import all HigherToposTheory.Chapter6.ArrowSquares
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.LocalizationPrecomposition
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SphereHomotopyGroupsDiagonal

/-!
# Homotopy groups in the ∞-topos of spaces
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint HasSimplicialHomotopyInverse
  exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.SliceClassification
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Uniqueness of pullbacks -/

/-- **Uniqueness of pullbacks, with the projection.** Let `s` and `s'` be pullback squares of an
∞-category over the same cospan `a ⟶ c ⟵ b`, with corners `x` and `x'`. There is an equivalence
`x ⟶ x'` which is compatible with the projections to `b`. -/
theorem IsPullbackSquare.exists_isIso_comp_top {C : SSet.{u}} [C.Quasicategory]
    {s s' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs : IsPullbackSquare s) (hs' : IsPullbackSquare s')
    {x x' a b c : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {xa' : Edge x' a} {xb' : Edge x' b}
    {ac : Edge a c} {bc : Edge b c} (h : IsSquareWithSides s xa xb ac bc)
    (h' : IsSquareWithSides s' xa' xb' ac bc) :
    ∃ e : HomotopyCategory.mk x ⟶ HomotopyCategory.mk x', IsIso e ∧ e ≫ homMk xb' = homMk xb := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  obtain ⟨v, w, F, hF, ⟨rfl, -, -⟩, ⟨-, -, h₂⟩, h₃, h₄⟩ := exists_edge_of_sides h
  obtain ⟨v', w', F', hF', ⟨rfl, -, -⟩, ⟨rfl, -, h₂'⟩, h₃', h₄'⟩ := exists_edge_of_sides h'
  obtain rfl := eq_of_evaluatedEdge (h₂.symm.trans h₂')
  obtain rfl := Edge.ext h₃
  obtain rfl := Edge.ext h₃'
  have hbase : SSet.yonedaEquiv.symm F'.edge ≫ arrowEndpoint C 1 =
      SSet.yonedaEquiv.symm F.edge ≫ arrowEndpoint C 1 := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    exact congrArg _ (h₄'.symm.trans h₄)
  obtain ⟨τ, hτ₀, hτ₁, hτ⟩ := exists_triangle_of_isCartesianEdge (arrowEndpoint C 1) (hF'.1 hs')
    (e := SSet.yonedaEquiv.symm F.edge)
    (by rw [F.δ_zero_yonedaEquiv_symm, F'.δ_zero_yonedaEquiv_symm]) hbase
  obtain ⟨D, hD⟩ : ∃ D : Edge v v', SSet.yonedaEquiv.symm D.edge = stdSimplex.δ 2 ≫ τ := by
    refine ⟨Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ τ)) ?_ ?_, Equiv.symm_apply_apply _ _⟩
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_one_δ_two,
        Category.assoc, hτ₁, F.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_zero_δ_two,
        Category.assoc, hτ₀, F'.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]
  have hcomp : homMk D ≫ homMk F' = homMk F := by
    refine HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv τ) ?_ ?_ ?_)
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← hD, Equiv.apply_symm_apply]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, hτ₀, Equiv.apply_symm_apply]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, hτ₁, Equiv.apply_symm_apply]
  have hDc : IsCartesianHom (arrowEndpoint C 1) (homMk D) := by
    rw [← ((isCartesianHom_homMk_iff F').2 (hF'.1 hs')).comp_iff, hcomp,
      isCartesianHom_homMk_iff]
    exact hF.1 hs
  have hDt : IsEquivalenceEdge (stdSimplex.δ 2 ≫ τ ≫ arrowEndpoint C 1) := by
    rw [hτ, ← Category.assoc, stdSimplex_δ_two_comp_σ_zero, Category.assoc]
    exact isEquivalenceEdge_comp_const (stdSimplex.σ 0) _
  have hDi : IsIso (homMk D) := hDc.isIso (isIso_homMk_of_edge_eq _ (D.map (arrowEndpoint C 1))
    (by rw [← Category.assoc, ← hD]
        exact (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))) hDt)
  exact ⟨(mapHomotopyCategory (arrowEndpoint C 0)).map (homMk D), Functor.map_isIso _ _,
    ((mapHomotopyCategory (arrowEndpoint C 0)).map_comp _ _).symm.trans
      (congrArg (mapHomotopyCategory (arrowEndpoint C 0)).map hcomp)⟩

/-! ### Components and discrete spaces -/

/-- A morphism of spaces along which maps to discrete spaces extend uniquely is bijective on path
components. -/
private theorem bijective_spacesπ₀_of_comp {x y : spaces.{u} _⦋0⦌}
    (f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y)
    (hf : ∀ z : spaces.{u} _⦋0⦌, IsTruncatedObject 0 z → Function.Bijective
      fun s : HomotopyCategory.mk y ⟶ HomotopyCategory.mk z ↦ f ≫ s) :
    Function.Bijective (spacesπ₀.map f) := by
  let A := ULift.{u} Prop
  let T := spaces.ofKan (discreteKan A)
  have hT := hf T (isTruncatedObject_ofKan_discreteKan A)
  have hx := bijective_spacesπ₀_map (x := x) (y := T) (A := A) rfl
  have hy := bijective_spacesπ₀_map (x := y) (y := T) (A := A) rfl
  let e := π₀DiscreteKanEquiv A
  constructor
  · intro c c' h
    obtain ⟨φ, hφ⟩ := hx.2 fun d ↦ e.symm ⟨d = c⟩
    obtain ⟨ψ, rfl⟩ := hT.2 φ
    have key (d) : spacesπ₀.map ψ (spacesπ₀.map f d) = e.symm ⟨d = c⟩ :=
      (Functor.map_comp_apply spacesπ₀ f ψ d).symm.trans (congrFun hφ d)
    have h₁ := (key c).symm.trans ((congrArg (spacesπ₀.map ψ) h).trans (key c'))
    exact (of_eq_true ((congrArg ULift.down (e.symm.injective h₁)).symm.trans
      (eq_self c))).symm
  · intro c
    obtain ⟨φ, hφ⟩ := hy.2 fun d ↦ e.symm ⟨d ∈ Set.range (spacesπ₀.map f)⟩
    obtain ⟨ψ, hψ⟩ := hy.2 fun _ ↦ e.symm ⟨True⟩
    have h : φ = ψ := hT.1 (hx.1 (funext fun d ↦
      (Functor.map_comp_apply spacesπ₀ f φ d).trans (Eq.trans ((congrFun hφ _).trans
        ((congrArg (fun p : Prop ↦ e.symm ⟨p⟩) (eq_true ⟨d, rfl⟩)).trans (congrFun hψ _).symm))
          (Functor.map_comp_apply spacesπ₀ f ψ d).symm)))
    have h₁ := (congrFun hφ c).symm.trans ((congrArg (fun θ ↦ spacesπ₀.map θ c) h).trans
      (congrFun hψ c))
    exact of_eq_true (congrArg ULift.down (e.symm.injective h₁))

/-! ### Fibres and 0-truncations -/

/-- The space underlying an object of a slice of `spaces`. -/
private abbrev total {c : spaces.{u} _⦋0⦌}
    (v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌) :
    spaces.{u} _⦋0⦌ :=
  (simplicialOvercategoryProjection (SSet.const c)).app (op ⦋0⦌) v

variable {X : KanCat.{u}} {x : X.obj _⦋0⦌}

/-- The strict fibre of a Kan fibration is the pullback in the ∞-category of spaces, compatibly
with the maps to the total space. -/
private theorem exists_strictFibre_comparison {M Q : KanCat.{u}} (p : M ⟶ X)
    [HomotopicalAlgebra.Fibration p.hom]
    (P : SlicePullback (SSet.const (spaces.ofKan onePointSpace.{u})) (SSet.const (spaces.ofKan X))
      (SSet.yonedaEquiv.symm (spacesEdgeOfHom (pointHom x)).edge))
    (q : Q ⟶ onePointSpace.{u}) (r : Q ⟶ M)
    (hQ : IsPullback q.hom r.hom (pointHom x).hom p.hom) :
    ∃ e : HomotopyCategory.mk (spaces.ofKan Q) ⟶ HomotopyCategory.mk
        (total (P.functor.app (op ⦋0⦌) (overcategoryVertex (spacesEdgeOfHom p)))),
      IsIso e ∧ e ≫ homMk ((P.edge (overcategoryVertex (spacesEdgeOfHom p))).ofEq rfl
        (simplicialOvercategoryProjection_overcategoryVertex _)) = homMk (spacesEdgeOfHom r) := by
  let := X.property
  let := M.property
  let := Q.property
  let := onePointSpace.{u}.property
  let v := overcategoryVertex (spacesEdgeOfHom p)
  have h : IsSquareWithSides (P.objectSquare v) (overVertexEdgeStruct _ (P.functor.app _ v))
      ((P.edge v).ofEq rfl (simplicialOvercategoryProjection_overcategoryVertex _))
      (spacesEdgeOfHom (pointHom x)) (spacesEdgeOfHom p) :=
    ⟨P.yonedaEquiv_symm_overVertexEdgeStruct_functor v, (P.objectSquare_zero v).symm,
      (P.objectSquare_one v).symm, by
        rw [← P.yonedaEquiv_symm_overVertexEdgeStruct v, overVertexEdgeStruct_overcategoryVertex]⟩
  exact (isPullbackSquare_strictKanSquareNerve_of_fibration_bottom _ _ _ _ hQ).exists_isIso_comp_top
    (P.isPullbackSquare_objectSquare v)
    (isSquareWithSides_strictKanSquareNerve q r (pointHom x) p hQ.w) h

/-- **Fibres of a 0-truncation.** Let `τ : v ⟶ t` be a `0`-truncation in the slice over a space.
Its pullback along any map is a `0`-truncation; in particular it is bijective on components, if the
target of the pullback is the point. -/
private theorem bijective_spacesπ₀_functor_map {c : spaces.{u} _⦋0⦌}
    {η : Edge (spaces.ofKan onePointSpace.{u}) c}
    (P : SlicePullback (SSet.const (spaces.ofKan onePointSpace.{u})) (SSet.const c)
      (SSet.yonedaEquiv.symm η.edge))
    {v t : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    (τ : Edge v t) (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm τ.edge)) :
    IsTruncatedObject 0 (P.functor.app (op ⦋0⦌) t) ∧
      IsTruncatedObject 0 (total (P.functor.app (op ⦋0⦌) t)) ∧
      Function.Bijective
        (spacesπ₀.map (homMk ((τ.map P.functor).map (simplicialOvercategoryProjection _)))) := by
  have hS := isInfinityTopos_spaces.{u}
  let : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let o := spaces.ofKan onePointSpace.{u}
  let : (simplicialOvercategory (SSet.const o : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have ht : IsTruncatedObject 0 (P.functor.app (op ⦋0⦌) t) := by
    have ht := ((isLocalizationMorphism_zero_iff_bijective τ).1 hτ).1
    rw [← overcategoryVertex_overVertexEdgeStruct c t,
      ← isTruncatedMorphism_iff_isTruncatedObject_overcategory] at ht
    rw [← overcategoryVertex_overVertexEdgeStruct o (P.functor.app (op ⦋0⦌) t),
      ← isTruncatedMorphism_iff_isTruncatedObject_overcategory]
    exact isTruncatedMorphism_left_of_isPullbackSquare (P.isPullbackSquare_objectSquare t)
      ⟨P.yonedaEquiv_symm_overVertexEdgeStruct_functor t, (P.objectSquare_zero t).symm,
        (P.objectSquare_one t).symm, P.yonedaEquiv_symm_overVertexEdgeStruct t⟩ ht
  have ho := (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection o).1
    isFinal_onePointSpace
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at ho
  have ht' : IsTruncatedObject 0 (total (P.functor.app (op ⦋0⦌) t)) :=
    (isTruncatedObject_iff_of_categoricalEquivalence
      (categoricalEquivalence_of_rlp_monomorphisms ho) _).2 ht
  refine ⟨ht, ht', bijective_spacesπ₀_of_comp _ fun z hz ↦ ?_⟩
  have hs : IsSquareWithSides (P.morphismSquare (SSet.yonedaEquiv.symm τ.edge)) (P.edge v)
      ((τ.map P.functor).map (simplicialOvercategoryProjection _))
      (τ.map (simplicialOvercategoryProjection _)) (P.edge t) :=
    ⟨P.yonedaEquiv_symm_edge_source τ, P.yonedaEquiv_symm_map_functor τ,
      P.yonedaEquiv_symm_map_projection τ, P.yonedaEquiv_symm_edge_target τ⟩
  have hc := hS.connectivityAmbient.isNConnective_of_isPullbackSquare
    ((isPullbackSquare_swap _).2 (P.isPullbackSquare_morphismSquare _)) hs.swapSelfProduct
    (hS.isNConnective_map_of_isLocalizationMorphism_zero τ hτ)
  exact ((isLocalizationMorphism_zero_iff_bijective _).1
    ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ _).2
      ⟨ht', fun w hw ↦ hS.connectivityAmbient.isIso_nativePrecomposition _ hc hw⟩)).2 z hz

end

end HigherToposTheory

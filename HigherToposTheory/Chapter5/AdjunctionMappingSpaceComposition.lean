module

public import LeanFormalizations.Quasicategories.KanReplacement
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

import all LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
import LeanFormalizations.Quasicategories.LeftAnodyneOvercategoryRestriction
import LeanFormalizations.Quasicategories.MappingSpacesKan
import all LeanFormalizations.Quasicategories.RelativeMappingSpacePullbacks
import LeanFormalizations.Quasicategories.RelativeOvercategoryPushouts
import LeanFormalizations.Quasicategories.StandardSimplexInitialEdgeFace

/-!
# Right mapping-space composition for adjunctions

The mapping-space diagram in [HTT Proposition 5.2.2.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=361)
uses composition along an actual triangle and compatibility with the maps induced by functors.
Extensions with a fixed source give strict restriction squares. The first-vertex restriction
is a trivial Kan fibration, so these squares determine equalities in the homotopy category
of spaces.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

private abbrev coneFiber {K X : SSet.{u}} (p : K ⟶ X) (x : X _⦋0⦌) :=
  pullback (leftJoinExtensionsProjection p) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)

private theorem coneFiberRestrictTo_comp {K L M X : SSet.{u}}
    {p : M ⟶ X} {q : L ⟶ X} {r : K ⟶ X} (k : K ⟶ L) (l : L ⟶ M)
    (hl : l ≫ p = q) (hk : k ≫ q = r) (x : X _⦋0⦌) :
    coneFiberRestrictTo l hl x ≫ coneFiberRestrictTo k hk x =
      coneFiberRestrictTo (k ≫ l) ((Category.assoc k l p).trans
        ((congrArg (k ≫ ·) hl).trans hk)) x := by
  apply pullback.hom_ext
  · rw [Category.assoc, coneFiberRestrictTo_fst, ← Category.assoc, coneFiberRestrictTo_fst,
      coneFiberRestrictTo_fst, Category.assoc]
    apply congrArg (pullback.fst (leftJoinExtensionsProjection p) (SSet.const x : Δ[0] ⟶ X) ≫ ·)
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    apply Under.UnderMorphism.ext
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, leftJoinExtensionsRestrictTo_app_right]
    let T := SSet.stdSimplex.obj d.unop
    let f : simplicialJoin T M ⟶ X := a.right
    change simplicialJoinBifunctor.map (𝟙 T ×ₘ k) ≫ simplicialJoinBifunctor.map (𝟙 T ×ₘ l) ≫ f =
      simplicialJoinBifunctor.map (𝟙 T ×ₘ (k ≫ l)) ≫ f
    rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp]
  · simp only [Category.assoc, coneFiberRestrictTo_snd]

private theorem coneFiberRestrictTo_congr {K L X : SSet.{u}}
    {p : L ⟶ X} {q : K ⟶ X} {k k' : K ⟶ L} (h : k ≫ p = q) (h' : k' ≫ p = q)
    (x : X _⦋0⦌) (hk : k = k') : coneFiberRestrictTo k h x = coneFiberRestrictTo k' h' x := by
  subst k'
  rfl

private theorem coneFiberRestrictTo_id {K X : SSet.{u}} (p : K ⟶ X) (x : X _⦋0⦌) :
    coneFiberRestrictTo (𝟙 K) (Category.id_comp p) x = 𝟙 (coneFiber p x) := by
  apply pullback.hom_ext
  · rw [coneFiberRestrictTo_fst, Category.id_comp]
    suffices leftJoinExtensionsRestrictTo (𝟙 K) (Category.id_comp p) = 𝟙 _ by
      rw [this, Category.comp_id]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    apply Under.UnderMorphism.ext
    rw [leftJoinExtensionsRestrictTo_app_right]
    let T := SSet.stdSimplex.obj d.unop
    let f : simplicialJoin T K ⟶ X := a.right
    change simplicialJoinBifunctor.map (𝟙 T ×ₘ 𝟙 K) ≫ f = f
    rw [show simplicialJoinBifunctor.map (𝟙 T ×ₘ 𝟙 K) = 𝟙 _ from simplicialJoinBifunctor.map_id _,
      Category.id_comp]
  · rw [coneFiberRestrictTo_snd, Category.id_comp]

private theorem rlp_monomorphisms_coneFiberRestrictTo_of_leftAnodyne {K L X : SSet.{u}}
    [X.Quasicategory] {p : L ⟶ X} {q : K ⟶ X} (k : K ⟶ L) (h : k ≫ p = q)
    (hk : leftAnodyneExtensions k) (x : X _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (coneFiberRestrictTo k h x) := by
  have hpb : IsPullback (pullback.fst (leftJoinExtensionsProjection p) (SSet.const x : Δ[0] ⟶ X))
      (coneFiberRestrictTo k h x) (leftJoinExtensionsRestrictTo k h)
      (pullback.fst (leftJoinExtensionsProjection q) (SSet.const x : Δ[0] ⟶ X)) := by
    refine IsPullback.of_bot ?_ (coneFiberRestrictTo_fst k h x).symm (IsPullback.of_hasPullback _ _)
    rw [coneFiberRestrictTo_snd, leftJoinExtensionsRestrictTo_projection]
    exact IsPullback.of_hasPullback _ _
  apply (monomorphisms SSet.{u}).rlp.of_isPullback hpb
  subst q
  simpa only [leftJoinExtensionsRestrictTo, eqToHom_refl, Category.comp_id] using
    rlp_monomorphisms_leftJoinExtensionsRestrict_of_leftAnodyne k hk p

private theorem isIso_map_of_rlp_monomorphisms {A B : SSet.{u}} [B.KanComplex] (f : A ⟶ B)
    (h : (monomorphisms SSet.{u}).rlp f) : IsIso (toKanHomotopyCategory.map f) := by
  let : Fibration f := (SSet.modelCategoryQuillen.fibration_iff f).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ h)
  let : A.KanComplex := isFibrant_of_fibration f
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan f).2
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms f h)

private theorem rightMappingSpaceOverEdgeToSource_eq_coneFiberRestrictTo {X : SSet.{u}}
    (x : X _⦋0⦌) {y z : X _⦋0⦌} (e : SSet.Edge y z) :
    rightMappingSpaceOverEdgeToSource x e =
      coneFiberRestrictTo (SSet.stdSimplex.δ (1 : Fin 2))
        (e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero y)) x := by
  unfold rightMappingSpaceOverEdgeToSource restrictOverVertex
  apply pullback.hom_ext
  · rw [coneFiberRestrictTo_fst]
    exact pullback.lift_fst _ _ _
  · rw [coneFiberRestrictTo_snd]
    exact pullback.lift_snd _ _ _

@[reassoc]
private theorem map_source_comp_postcompose {X : SSet.{u}} [X.Quasicategory]
    (x : X _⦋0⦌) {y z : X _⦋0⦌} (e : SSet.Edge y z) :
    toKanHomotopyCategory.map (rightMappingSpaceOverEdgeToSource x e) ≫
        toKanHomotopyCategory.map (rightMappingSpacePostcompose x e) =
      toKanHomotopyCategory.map (rightMappingSpaceOverEdgeToTarget x e) := by
  let : (rightMappingSpace x y).KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  have : IsIso (toKanHomotopyCategory.map (rightMappingSpaceOverEdgeToSource x e)) :=
    isIso_map_of_rlp_monomorphisms _ (rlp_rightMappingSpaceOverEdgeToSource x e)
  have hs : toKanHomotopyCategory.map (rightMappingSpaceOverEdgeSection x e) ≫
      toKanHomotopyCategory.map (rightMappingSpaceOverEdgeToSource x e) = 𝟙 _ := by
    rw [← Functor.map_comp, rightMappingSpaceOverEdgeSection_comp]
    exact toKanHomotopyCategory.map_id _
  have hs' : toKanHomotopyCategory.map (rightMappingSpaceOverEdgeToSource x e) ≫
      toKanHomotopyCategory.map (rightMappingSpaceOverEdgeSection x e) = 𝟙 _ := by
    apply (cancel_mono (toKanHomotopyCategory.map (rightMappingSpaceOverEdgeToSource x e))).1
    rw [Category.assoc, hs, Category.comp_id, Category.id_comp]
  unfold rightMappingSpacePostcompose
  rw [Functor.map_comp, ← Category.assoc, hs', Category.id_comp]

/-- Postcomposition along the two short edges of an actual triangle agrees in the
homotopy category of spaces with postcomposition along its long edge. -/
theorem rightMappingSpacePostcompose_comp_in_homotopyCategory {X : SSet.{u}} [X.Quasicategory]
    (x : X _⦋0⦌) {a b c : X _⦋0⦌} {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c}
    {e₀₂ : SSet.Edge a c} (τ : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    toKanHomotopyCategory.map (rightMappingSpacePostcompose x e₀₁) ≫
        toKanHomotopyCategory.map (rightMappingSpacePostcompose x e₁₂) =
      toKanHomotopyCategory.map (rightMappingSpacePostcompose x e₀₂) := by
  let K := toKanHomotopyCategory.{u}
  let r₀₁ : coneFiber (SSet.yonedaEquiv.symm τ.simplex) x ⟶ rightMappingSpaceOverEdge x e₀₁ :=
    coneFiberRestrictTo (SSet.stdSimplex.δ (2 : Fin 3)) τ.δ_two_yonedaEquiv_symm x
  let r₁₂ : coneFiber (SSet.yonedaEquiv.symm τ.simplex) x ⟶ rightMappingSpaceOverEdge x e₁₂ :=
    coneFiberRestrictTo (SSet.stdSimplex.δ (0 : Fin 3)) τ.δ_zero_yonedaEquiv_symm x
  let r₀₂ : coneFiber (SSet.yonedaEquiv.symm τ.simplex) x ⟶ rightMappingSpaceOverEdge x e₀₂ :=
    coneFiberRestrictTo (SSet.stdSimplex.δ (1 : Fin 3)) τ.δ_one_yonedaEquiv_symm x
  have h₀ : r₀₁ ≫ rightMappingSpaceOverEdgeToSource x e₀₁ =
      r₀₂ ≫ rightMappingSpaceOverEdgeToSource x e₀₂ := by
    simp only [r₀₁, r₀₂, rightMappingSpaceOverEdgeToSource_eq_coneFiberRestrictTo]
    dsimp only [rightMappingSpaceOverEdge, rightMappingSpace]
    rw [coneFiberRestrictTo_comp (SSet.stdSimplex.δ (1 : Fin 2)) _ τ.δ_two_yonedaEquiv_symm _ x,
      coneFiberRestrictTo_comp (SSet.stdSimplex.δ (1 : Fin 2)) _ τ.δ_one_yonedaEquiv_symm _ x]
    apply coneFiberRestrictTo_congr
    simp only [CosimplicialObject.δ, ← Functor.map_comp]
    exact congrArg SSet.stdSimplex.map (SimplexCategory.Hom.ext_zero_left _ _ rfl)
  have h₁ : r₀₁ ≫ rightMappingSpaceOverEdgeToTarget x e₀₁ =
      r₁₂ ≫ rightMappingSpaceOverEdgeToSource x e₁₂ := by
    simp only [r₀₁, r₁₂, rightMappingSpaceOverEdgeToSource_eq_coneFiberRestrictTo,
      rightMappingSpaceOverEdgeToTarget_eq_coneFiberRestrictTo]
    dsimp only [rightMappingSpaceOverEdge, rightMappingSpace]
    rw [coneFiberRestrictTo_comp (SSet.stdSimplex.δ (0 : Fin 2)) _ τ.δ_two_yonedaEquiv_symm _ x,
      coneFiberRestrictTo_comp (SSet.stdSimplex.δ (1 : Fin 2)) _ τ.δ_zero_yonedaEquiv_symm _ x]
    apply coneFiberRestrictTo_congr
    simp only [CosimplicialObject.δ, ← Functor.map_comp]
    exact congrArg SSet.stdSimplex.map (SimplexCategory.Hom.ext_zero_left _ _ rfl)
  have h₂ : r₁₂ ≫ rightMappingSpaceOverEdgeToTarget x e₁₂ =
      r₀₂ ≫ rightMappingSpaceOverEdgeToTarget x e₀₂ := by
    simp only [r₁₂, r₀₂, rightMappingSpaceOverEdgeToTarget_eq_coneFiberRestrictTo]
    dsimp only [rightMappingSpaceOverEdge, rightMappingSpace]
    rw [coneFiberRestrictTo_comp (SSet.stdSimplex.δ (0 : Fin 2)) _ τ.δ_zero_yonedaEquiv_symm _ x,
      coneFiberRestrictTo_comp (SSet.stdSimplex.δ (0 : Fin 2)) _ τ.δ_one_yonedaEquiv_symm _ x]
    apply coneFiberRestrictTo_congr
    simp only [CosimplicialObject.δ, ← Functor.map_comp]
    exact congrArg SSet.stdSimplex.map (SimplexCategory.Hom.ext_zero_left _ _ rfl)
  have hinitial : leftAnodyneExtensions
      (SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) := by
    rw [show (SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
        SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) from by
      simp only [CosimplicialObject.δ, ← Functor.map_comp]
      exact congrArg SSet.stdSimplex.map (SimplexCategory.Hom.ext_zero_left _ _ rfl)]
    exact leftAnodyneExtensions_initialVertex 2
  have hrlp : (monomorphisms SSet.{u}).rlp (r₀₁ ≫ rightMappingSpaceOverEdgeToSource x e₀₁) := by
    simp only [r₀₁, rightMappingSpaceOverEdgeToSource_eq_coneFiberRestrictTo]
    dsimp only [rightMappingSpaceOverEdge, rightMappingSpace]
    rw [coneFiberRestrictTo_comp (SSet.stdSimplex.δ (1 : Fin 2)) _ τ.δ_two_yonedaEquiv_symm _ x]
    exact rlp_monomorphisms_coneFiberRestrictTo_of_leftAnodyne _ _ hinitial x
  let : (rightMappingSpace x a).KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x a
  have : IsIso (K.map (r₀₁ ≫ rightMappingSpaceOverEdgeToSource x e₀₁)) :=
    isIso_map_of_rlp_monomorphisms _ hrlp
  apply (cancel_epi (K.map (r₀₁ ≫ rightMappingSpaceOverEdgeToSource x e₀₁))).1
  have h₀' := congrArg K.map h₀
  have h₁' := congrArg K.map h₁
  have h₂' := congrArg K.map h₂
  simp only [K, Functor.map_comp] at h₀' h₁' h₂'
  change K.map (r₀₁ ≫ rightMappingSpaceOverEdgeToSource x e₀₁) ≫
      K.map (rightMappingSpacePostcompose x e₀₁) ≫ K.map (rightMappingSpacePostcompose x e₁₂) = _
  simp only [K, Functor.map_comp]
  rw [Category.assoc, map_source_comp_postcompose_assoc, ← Category.assoc, h₁',
    Category.assoc, map_source_comp_postcompose, h₂', h₀', Category.assoc,
    map_source_comp_postcompose]

/-- Postcomposition by the degenerate edge induces the identity in the homotopy category
of spaces. The degenerate cone gives a section of both endpoint restrictions. -/
theorem rightMappingSpacePostcompose_id_in_homotopyCategory {X : SSet.{u}} [X.Quasicategory]
    (x a : X _⦋0⦌) :
    toKanHomotopyCategory.map (rightMappingSpacePostcompose x (SSet.Edge.id a)) = 𝟙 _ := by
  let e := SSet.Edge.id a
  have he : SSet.stdSimplex.σ (0 : Fin 1) ≫ (SSet.const a : (Δ[0] : SSet.{u}) ⟶ X) =
      SSet.yonedaEquiv.symm e.edge := by
    rw [show e.edge = X.σ 0 a from SSet.Edge.id_edge a, ← SSet.stdSimplex.σ_comp_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero]
  let r : rightMappingSpace x a ⟶ rightMappingSpaceOverEdge x e :=
    coneFiberRestrictTo (SSet.stdSimplex.σ (0 : Fin 1)) he x
  have hr (i : Fin 2) (hi : SSet.stdSimplex.δ i ≫ SSet.yonedaEquiv.symm e.edge = SSet.const a) :
      r ≫ coneFiberRestrictTo (SSet.stdSimplex.δ i) hi x = 𝟙 (coneFiber (SSet.const a : Δ[0] ⟶ X) x) := by
    dsimp only [r, rightMappingSpaceOverEdge, rightMappingSpace]
    rw [coneFiberRestrictTo_comp _ _ he hi x, ← coneFiberRestrictTo_id]
    apply coneFiberRestrictTo_congr
    simp only [CosimplicialObject.δ, CosimplicialObject.σ, ← Functor.map_comp]
    rw [← SSet.stdSimplex.map_id]
    exact congrArg SSet.stdSimplex.map
      (SimplexCategory.Hom.ext_zero_left _ _ (Subsingleton.elim (α := Fin 1) _ _))
  have hs : r ≫ rightMappingSpaceOverEdgeToSource x e = 𝟙 (rightMappingSpace x a) := by
    rw [rightMappingSpaceOverEdgeToSource_eq_coneFiberRestrictTo]
    exact hr _ _
  have ht : r ≫ rightMappingSpaceOverEdgeToTarget x e = 𝟙 (rightMappingSpace x a) := by
    rw [rightMappingSpaceOverEdgeToTarget_eq_coneFiberRestrictTo]
    exact hr _ _
  have h := congrArg (toKanHomotopyCategory.map r ≫ ·) (map_source_comp_postcompose x e)
  rw [← Category.assoc, ← toKanHomotopyCategory.map_comp r (rightMappingSpaceOverEdgeToSource x e),
    ← toKanHomotopyCategory.map_comp r (rightMappingSpaceOverEdgeToTarget x e), hs, ht,
    toKanHomotopyCategory.map_id, Category.id_comp] at h
  exact h

private def coneFiberPostcomp {L X Y : SSet.{u}} {p : L ⟶ X} {q : L ⟶ Y}
    (F : X ⟶ Y) (h : p ≫ F = q) (x : X _⦋0⦌) :
    coneFiber p x ⟶ coneFiber q (F.app (op ⦋0⦌) x) :=
  pullbackMapOverCommonParameter (leftJoinExtensionsPostcomp p F ≫
    eqToHom (congrArg leftJoinExtensions h)) F
    (by rw [Category.assoc, leftJoinExtensions_transport_projection h, leftJoinExtensionsPostcomp_projection])
    (SSet.const_comp x F)

@[reassoc]
private theorem coneFiberPostcomp_fst {L X Y : SSet.{u}} {p : L ⟶ X} {q : L ⟶ Y}
    (F : X ⟶ Y) (h : p ≫ F = q) (x : X _⦋0⦌) :
    coneFiberPostcomp F h x ≫ pullback.fst (leftJoinExtensionsProjection q)
        (SSet.const (F.app (op ⦋0⦌) x)) =
      pullback.fst (leftJoinExtensionsProjection p) (SSet.const x) ≫
        leftJoinExtensionsPostcomp p F ≫ eqToHom (congrArg leftJoinExtensions h) :=
  pullbackMapOverCommonParameter_fst ..

private theorem coneFiberPostcomp_point {X Y : SSet.{u}} (F : X ⟶ Y) (x y : X _⦋0⦌) :
    coneFiberPostcomp F (SSet.const_comp (X := Δ[0]) y F) x = rightMappingSpaceMap F x y := by
  apply pullback.hom_ext
  · rw [coneFiberPostcomp_fst]
    exact mappingProjection_postcomp F x y
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem coneFiberRestrictTo_postcomp {K L X Y : SSet.{u}} (k : K ⟶ L)
    {p : L ⟶ X} {q : K ⟶ X} {p' : L ⟶ Y} {q' : K ⟶ Y} (F : X ⟶ Y)
    (hi : k ≫ p = q) (hi' : k ≫ p' = q') (hp : p ≫ F = p') (hq : q ≫ F = q') (x : X _⦋0⦌) :
    coneFiberRestrictTo k hi x ≫ coneFiberPostcomp F hq x =
      coneFiberPostcomp F hp x ≫ coneFiberRestrictTo k hi' (F.app (op ⦋0⦌) x) := by
  subst p'
  subst q'
  apply pullback.hom_ext
  · simp only [Category.assoc, coneFiberPostcomp_fst, coneFiberRestrictTo_fst,
      eqToHom_refl, Category.comp_id]
    rw [← Category.assoc (coneFiberRestrictTo k hi x), coneFiberRestrictTo_fst,
      ← Category.assoc (coneFiberPostcomp F rfl x), coneFiberPostcomp_fst,
      eqToHom_refl, Category.comp_id, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (leftJoinExtensionsRestrictTo_postcomp k hi F)
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A functor commutes in the homotopy category of spaces with postcomposition by an edge
and by its image. The horizontal maps are the maps of right mapping spaces induced by the
functor. -/
theorem rightMappingSpacePostcompose_naturality_in_homotopyCategory {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] (F : X ⟶ Y) (x : X _⦋0⦌) {a b : X _⦋0⦌}
    (e : SSet.Edge a b) :
    toKanHomotopyCategory.map (rightMappingSpaceMap F x a) ≫
        toKanHomotopyCategory.map (rightMappingSpacePostcompose (F.app (op ⦋0⦌) x) (e.map F)) =
      toKanHomotopyCategory.map (rightMappingSpacePostcompose x e) ≫
        toKanHomotopyCategory.map (rightMappingSpaceMap F x b) := by
  let K := toKanHomotopyCategory.{u}
  let x' := F.app (op ⦋0⦌) x
  have hE : SSet.yonedaEquiv.symm e.edge ≫ F = SSet.yonedaEquiv.symm (e.map F).edge :=
    SSet.yonedaEquiv_symm_comp e.edge F
  let Fₑ : rightMappingSpaceOverEdge x e ⟶ rightMappingSpaceOverEdge x' (e.map F) :=
    coneFiberPostcomp F hE x
  have hs : rightMappingSpaceOverEdgeToSource x e ≫ rightMappingSpaceMap F x a =
      Fₑ ≫ rightMappingSpaceOverEdgeToSource x' (e.map F) := by
    rw [rightMappingSpaceOverEdgeToSource_eq_coneFiberRestrictTo,
      rightMappingSpaceOverEdgeToSource_eq_coneFiberRestrictTo, ← coneFiberPostcomp_point]
    exact coneFiberRestrictTo_postcomp _ F _ _ hE _ x
  have ht : rightMappingSpaceOverEdgeToTarget x e ≫ rightMappingSpaceMap F x b =
      Fₑ ≫ rightMappingSpaceOverEdgeToTarget x' (e.map F) := by
    rw [rightMappingSpaceOverEdgeToTarget_eq_coneFiberRestrictTo,
      rightMappingSpaceOverEdgeToTarget_eq_coneFiberRestrictTo, ← coneFiberPostcomp_point]
    exact coneFiberRestrictTo_postcomp _ F _ _ hE _ x
  let : (rightMappingSpace x a).KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x a
  have : IsIso (K.map (rightMappingSpaceOverEdgeToSource x e)) :=
    isIso_map_of_rlp_monomorphisms _ (rlp_rightMappingSpaceOverEdgeToSource x e)
  apply (cancel_epi (K.map (rightMappingSpaceOverEdgeToSource x e))).1
  have hs' := congrArg K.map hs
  have ht' := congrArg K.map ht
  simp only [K, Functor.map_comp] at hs' ht' ⊢
  rw [← Category.assoc, hs', Category.assoc, map_source_comp_postcompose,
    map_source_comp_postcompose_assoc, ht']

end

end HigherToposTheory

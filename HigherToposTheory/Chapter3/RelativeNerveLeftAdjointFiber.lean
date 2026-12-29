module

public import HigherToposTheory.Chapter3.RelativeNerveLeftAdjoint
public import HigherToposTheory.Chapter1.SliceNerve
import HigherToposTheory.Chapter2.InitialFinalObjects
import LeanFormalizations.Quasicategories.CofinalSmoothBaseChange
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne

/-!
# Fibers of left fibrations and the relative-nerve left adjoint

The last-vertex formula identifies the value at `c` with base change along
`N(C / c) ⟶ N(C)`. The strict fiber includes by the terminal vertex
`𝟙 c` of this ordinary slice. This proves the fiber comparison of
[HTT Remark 3.2.5.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=214),
which refers to Proposition 3.2.5.18.
-/

public section

open CategoryTheory Opposite Limits
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeNerve

noncomputable section

variable {C : Type u} [SmallCategory C]

private def overChainCone {n : ℕ} {c : C} (σ : ComposableArrows C n)
    (f : σ.obj (Fin.last n) ⟶ c) : σ ⟶ (Functor.const _).obj c where
  app i := σ.map (homOfLE (Fin.le_last i)) ≫ f
  naturality i j g := by
    change σ.map g ≫ (σ.map (homOfLE (Fin.le_last j)) ≫ f) =
      (σ.map (homOfLE (Fin.le_last i)) ≫ f) ≫ 𝟙 c
    rw [Category.comp_id, ← Category.assoc, ← σ.map_comp]
    rfl

private def overChain {n : ℕ} {c : C} (σ : ComposableArrows C n)
    (f : σ.obj (Fin.last n) ⟶ c) : ComposableArrows (Over c) n :=
  Over.lift σ (overChainCone σ f)

private theorem overChain_last {n : ℕ} {c : C} (σ : ComposableArrows C n)
    (f : σ.obj (Fin.last n) ⟶ c) : ((overChain σ f).obj (Fin.last n)).hom = f := by
  change σ.map (𝟙 _) ≫ f = f
  rw [σ.map_id, Category.id_comp]

private theorem overChain_eta {n : ℕ} {c : C} (τ : ComposableArrows (Over c) n) :
    overChain (τ ⋙ Over.forget c) ((τ.obj (Fin.last n)).hom) = τ := by
  have h (i : Fin (n + 1)) :
      (overChain (τ ⋙ Over.forget c) ((τ.obj (Fin.last n)).hom)).obj i = τ.obj i := by
    change Over.mk ((τ.map (homOfLE (Fin.le_last i))).left ≫ (τ.obj (Fin.last n)).hom) = _
    rw [Over.w]
    obtain ⟨Y, f, hf⟩ := Over.mk_surjective (τ.obj i)
    rw [← hf]
    rfl
  refine Functor.ext_of_iso (NatIso.ofComponents (fun i ↦ eqToIso (h i)) ?_) h
  intro i j g
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, eqToIso.hom, Over.eqToHom_left]
  change (τ.map g).left ≫ eqToHom _ = eqToHom _ ≫ (τ.map g).left
  exact (Category.comp_id _).trans (Category.id_comp _).symm

private theorem overChain_restrict {c : C} {d e : SimplexCategoryᵒᵖ}
    (a : d ⟶ e) (σ : (nerve C).obj d) (f : σ.obj (Fin.last d.unop.len) ⟶ c) :
    overChain ((nerve C).map a σ) (LeftAdjointSimplex.lastMap a σ ≫ f) =
      (nerve (Over c)).map a (overChain σ f) := by
  let τ : ComposableArrows (Over c) e.unop.len := (nerve (Over c)).map a (overChain σ f)
  have h : (τ.obj (Fin.last e.unop.len)).hom = LeftAdjointSimplex.lastMap a σ ≫ f := by
    rw [LeftAdjointSimplex.lastMap_eq]
    rfl
  change overChain (τ ⋙ Over.forget c) (LeftAdjointSimplex.lastMap a σ ≫ f) = τ
  exact (congrArg (overChain (τ ⋙ Over.forget c)) h.symm).trans (overChain_eta τ)

/-- Forget the arrow to `c` in the degreewise left-adjoint value. -/
def leftAdjointValueToInput (X : Over (nerve C)) (c : C) :
    (leftAdjointFunctor.obj X).obj c ⟶ X.left where
  app _ := ↾fun s ↦ s.simplex

/-- The chain classified by precomposing the last-vertex arrow with each arrow
in the input chain to its last vertex. -/
def leftAdjointValueToOverNerve (X : Over (nerve C)) (c : C) :
    (leftAdjointFunctor.obj X).obj c ⟶ nerve (Over c) where
  app _ := ↾fun s ↦ overChain s.base s.hom
  naturality d e a := by
    apply ConcreteCategory.hom_ext
    intro s
    exact overChain_restrict a s.base s.hom

/-- At each vertex, the slice object is the arrow to the last vertex followed
by the given arrow to `c`. -/
theorem leftAdjointValueToOverNerve_app_obj (X : Over (nerve C)) (c : C)
    (d : SimplexCategoryᵒᵖ) (s : LeftAdjointSimplex X c d) (i : Fin (d.unop.len + 1)) :
    (show ComposableArrows (Over c) d.unop.len from (leftAdjointValueToOverNerve X c).app d s).obj i =
      Over.mk (s.base.map (homOfLE (Fin.le_last i)) ≫ s.hom) := by rfl

/-- The value at `c` is the pullback of the original structure map to the
nerve of the ordinary slice over `c`. -/
theorem isPullback_leftAdjointValue (X : Over (nerve C)) (c : C) :
    IsPullback (leftAdjointValueToInput X c) (leftAdjointValueToOverNerve X c)
      X.hom (nerveMap (Over.forget c)) := by
  apply IsPullback.of_forall_isPullback_app
  intro d
  apply (Types.isPullback_iff _ _ _ _).2
  refine ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro s
    exact s.over
  · intro s t ⟨h, hτ⟩
    change s.simplex = t.simplex at h
    change overChain s.base s.hom = overChain t.base t.hom at hτ
    obtain ⟨x, σ, hs, f⟩ := s
    obtain ⟨y, ρ, ht, g⟩ := t
    dsimp at h hτ
    subst y
    subst σ
    subst ρ
    have hh := congrArg (fun τ : ComposableArrows (Over c) d.unop.len ↦
      (⟨(τ.obj (Fin.last d.unop.len)).left, (τ.obj (Fin.last d.unop.len)).hom⟩ :
        Σ a : C, a ⟶ c)) hτ
    change (⟨_, ((overChain _ f).obj _).hom⟩ : Σ a : C, a ⟶ c) =
      ⟨_, ((overChain _ g).obj _).hom⟩ at hh
    have hfg : f = g := (overChain_last _ f).symm.trans
      ((eq_of_heq (Sigma.mk.inj_iff.mp hh).2).trans (overChain_last _ g))
    subst g
    rfl
  · intro x τ h
    change X.hom.app d x = τ ⋙ Over.forget c at h
    exact ⟨⟨x, _, h, (τ.obj (Fin.last d.unop.len)).hom⟩, rfl, overChain_eta τ⟩

/-- The terminal vertex of the ordinary slice, represented by the identity of `c`. -/
abbrev terminalIdentity (c : C) : (Δ[0] : SSet.{u}) ⟶ nerve (Over c) :=
  nervePoint (Over.mk (𝟙 c))

@[reassoc (attr := simp)]
theorem terminalIdentity_forget (c : C) :
    terminalIdentity c ≫ nerveMap (Over.forget c) = nervePoint c := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  change (nerveMap (Over.forget c)).app (op ⦋0⦌)
      (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (nerveEquiv.symm (Over.mk (𝟙 c))))) =
    SSet.yonedaEquiv (SSet.yonedaEquiv.symm (nerveEquiv.symm c))
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact nerveMap_app_mk₀ _ _

/-- Include the strict fiber of the original structure map at `c` by using
the constant chain at the terminal identity in the slice. -/
def strictFiberToLeftAdjointValue (X : Over (nerve C)) (c : C) :
    pullback X.hom (nervePoint c) ⟶ (leftAdjointFunctor.obj X).obj c :=
  (isPullback_leftAdjointValue X c).lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ terminalIdentity c)
    (by rw [Category.assoc, terminalIdentity_forget, pullback.condition])

@[reassoc (attr := simp)]
theorem strictFiberToLeftAdjointValue_toInput (X : Over (nerve C)) (c : C) :
    strictFiberToLeftAdjointValue X c ≫ leftAdjointValueToInput X c = pullback.fst _ _ :=
  (isPullback_leftAdjointValue X c).lift_fst _ _ _

@[reassoc (attr := simp)]
theorem strictFiberToLeftAdjointValue_toOverNerve (X : Over (nerve C)) (c : C) :
    strictFiberToLeftAdjointValue X c ≫ leftAdjointValueToOverNerve X c =
      pullback.snd _ _ ≫ terminalIdentity c :=
  (isPullback_leftAdjointValue X c).lift_snd _ _ _

/-- In each degree, the inclusion uses the original simplex over the constant
chain at `c` and the identity arrow at its last vertex. -/
theorem strictFiberToLeftAdjointValue_app (X : Over (nerve C)) (c : C) (d : SimplexCategoryᵒᵖ)
    (x : (pullback X.hom (nervePoint c)).obj d) :
    (strictFiberToLeftAdjointValue X c).app d x =
      (⟨(pullback.fst X.hom (nervePoint c)).app d x, (Functor.const _).obj c,
        congrArg (fun k : pullback X.hom (nervePoint c) ⟶ nerve C ↦ k.app d x)
          pullback.condition, 𝟙 c⟩ : LeftAdjointSimplex X c d) := by
  have h := (Types.isPullback_iff _ _ _ _).1 ((isPullback_leftAdjointValue X c).app d)
  apply h.2.1
  constructor
  · exact congrArg (fun k : pullback X.hom (nervePoint c) ⟶ X.left ↦ k.app d x)
      (strictFiberToLeftAdjointValue_toInput X c)
  · refine (congrArg (fun k : pullback X.hom (nervePoint c) ⟶ nerve (Over c) ↦ k.app d x)
      (strictFiberToLeftAdjointValue_toOverNerve X c)).trans ?_
    exact (overChain_eta ((Functor.const _).obj (Over.mk (𝟙 c)))).symm

/-- The strict-fiber inclusion is the base change of the terminal identity
along the left-adjoint value's projection to the ordinary slice nerve. -/
theorem isPullback_strictFiberToLeftAdjointValue (X : Over (nerve C)) (c : C) :
    IsPullback (strictFiberToLeftAdjointValue X c) (pullback.snd _ _)
      (leftAdjointValueToOverNerve X c) (terminalIdentity c) := by
  apply IsPullback.of_right _ (strictFiberToLeftAdjointValue_toOverNerve X c)
    (isPullback_leftAdjointValue X c)
  rw [strictFiberToLeftAdjointValue_toInput, terminalIdentity_forget]
  exact IsPullback.of_hasPullback X.hom (nervePoint c)

/-- Naturality in morphisms of simplicial sets over the original nerve. -/
theorem strictFiberToLeftAdjointValue_naturality {X Y : Over (nerve C)} (f : X ⟶ Y) (c : C) :
    ((Over.pullback (nervePoint c)).map f).left ≫ strictFiberToLeftAdjointValue Y c =
      strictFiberToLeftAdjointValue X c ≫ (leftAdjointFunctor.map f).app c := by
  have hin : (leftAdjointFunctor.map f).app c ≫ leftAdjointValueToInput Y c =
      leftAdjointValueToInput X c ≫ f.left := rfl
  have hover : (leftAdjointFunctor.map f).app c ≫ leftAdjointValueToOverNerve Y c =
      leftAdjointValueToOverNerve X c := rfl
  apply (isPullback_leftAdjointValue Y c).hom_ext
  · rw [Category.assoc, strictFiberToLeftAdjointValue_toInput, Category.assoc, hin,
      strictFiberToLeftAdjointValue_toInput_assoc]
    exact pullback.lift_fst _ _ _
  · rw [Category.assoc, strictFiberToLeftAdjointValue_toOverNerve, ← Category.assoc,
      Category.assoc (strictFiberToLeftAdjointValue X c), hover, strictFiberToLeftAdjointValue_toOverNerve]
    exact congrArg (· ≫ terminalIdentity c) (pullback.lift_snd _ _ _)

/-- The comparison is a natural transformation on the whole original slice. -/
def strictFiberToLeftAdjointValueNatTrans (c : C) :
    Over.pullback (nervePoint c) ⋙ Over.forget _ ⟶
      leftAdjointFunctor ⋙ (evaluation C SSet.{u}).obj c where
  app X := strictFiberToLeftAdjointValue X c
  naturality _ _ f := strictFiberToLeftAdjointValue_naturality f c

/-- The strict-fiber comparison is cofinal for every left fibration over the
original ordinary nerve. -/
theorem isCofinal_strictFiberToLeftAdjointValue (X : Over (nerve C)) (c : C)
    (hX : leftFibrations X.hom) : IsCofinal (strictFiberToLeftAdjointValue X c) := by
  have hFinal : IsFinal (nerve (Over c)) (nerveEquiv.symm (Over.mk (𝟙 c))) :=
    (isFinal_nerve_iff_nonempty_isTerminal _).2 ⟨Over.mkIdTerminal⟩
  exact (isCofinal_iff_isRightCofinal _).2
    ((isRightCofinal_of_rightAnodyne hFinal.rightAnodyneExtensions_point).of_isPullback_leftFibration
      (isPullback_strictFiberToLeftAdjointValue X c).flip
      (leftFibrations.of_isPullback (isPullback_leftAdjointValue X c) hX))

/-- For every left fibration, the actual left adjoint at `c` is geometrically
weakly equivalent to the strict fiber by the terminal-identity inclusion. -/
theorem simplicialGeometricWeakEquivalences_strictFiberToLeftAdjointValue
    (X : Over (nerve C)) (c : C) (hX : leftFibrations X.hom) :
    simplicialGeometricWeakEquivalences (strictFiberToLeftAdjointValue X c) :=
  simplicialGeometricWeakEquivalences_of_isCofinal
    (isCofinal_strictFiberToLeftAdjointValue X c hX)

/-- The fiber inclusion for the original relative nerve is a section of the
actual counit, after identifying the strict fiber with the diagram value. -/
@[reassoc (attr := simp)]
theorem relativeNerveFiberIso_inv_strictFiberToLeftAdjointValue_counit
    (F : C ⥤ SSet.{u}) (c : C) :
    (relativeNerveFiberIso F c).inv ≫
      strictFiberToLeftAdjointValue (relativeNerveFunctor.obj F) c ≫
        ((adjunction (C := C)).counit.app F).app c = 𝟙 (F.obj c) := by
  have hπ : (relativeNerveFiberIso F c).inv ≫
      pullback.fst (relativeNerveProjection F) (nervePoint c) =
        relativeNerveFiberInclusion F c :=
    (isPullback_relativeNerveFiber F c).isoPullback_hom_fst
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro v
  change counitValue ((strictFiberToLeftAdjointValue (relativeNerveFunctor.obj F) c).app d
      ((relativeNerveFiberIso F c).inv.app d v)) = v
  erw [strictFiberToLeftAdjointValue_app]
  have hv := congrArg (fun k : F.obj c ⟶ relativeNerve F ↦ k.app d v) hπ
  change (pullback.fst (relativeNerveProjection F) (nervePoint c)).app d
      ((relativeNerveFiberIso F c).inv.app d v) = constantBaseSimplex F c d.unop v at hv
  have he (s : Simplex F d.unop.len) (hs : s = constantBaseSimplex F c d.unop v) :
      (⟨s, (Functor.const _).obj c, congrArg Simplex.base hs, 𝟙 c⟩ :
        LeftAdjointSimplex (relativeNerveFunctor.obj F) c d) =
      ⟨constantBaseSimplex F c d.unop v, (Functor.const _).obj c, rfl, 𝟙 c⟩ := by
    subst s
    rfl
  erw [he _ hv]
  erw [counitValue_mk, F.map_id]
  change SSet.yonedaEquiv ((constantBaseSimplex F c d.unop v).value (Fin.last d.unop.len)) = v
  change SSet.yonedaEquiv (SSet.stdSimplex.map (prefixInclusion (le_refl d.unop.len)) ≫
      SSet.yonedaEquiv.symm v) = v
  have h : prefixInclusion (le_refl d.unop.len) = 𝟙 ⦋d.unop.len⦌ := by
    ext i : 3
    rfl
  rw [h]
  erw [SSet.stdSimplex.map_id, Category.id_comp, Equiv.apply_symm_apply]

/-- The counit of the original adjunction is a pointwise geometric weak
equivalence on diagrams with Kan values. -/
theorem simplicialGeometricWeakEquivalences_counit_app (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).KanComplex) (c : C) :
    simplicialGeometricWeakEquivalences (((adjunction (C := C)).counit.app F).app c) := by
  let L := toKanHomotopyCategory.{u}
  let i := strictFiberToLeftAdjointValue (relativeNerveFunctor.obj F) c
  let e : F.obj c ⟶ pullback (relativeNerveFunctor.obj F).hom (nervePoint c) :=
    (relativeNerveFiberIso F c).inv
  let ε := ((adjunction (C := C)).counit.app F).app c
  let : IsIso (L.map i) := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_strictFiberToLeftAdjointValue _ _
      (leftFibrations_relativeNerveProjection F hF))
  let : IsIso e := inferInstanceAs (IsIso (relativeNerveFiberIso F c).inv)
  have : IsIso (L.map e ≫ L.map i ≫ L.map ε) := by
    have h : e ≫ i ≫ ε = 𝟙 (F.obj c) :=
      relativeNerveFiberIso_inv_strictFiberToLeftAdjointValue_counit F c
    rw [← L.map_comp, ← L.map_comp, h, L.map_id]
    infer_instance
  have : IsIso (L.map i ≫ L.map ε) := IsIso.of_isIso_comp_left (L.map e) _
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
    (IsIso.of_isIso_comp_left (L.map i) _)

end

end HigherToposTheory.RelativeNerve

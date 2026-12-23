module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Foundations.SimplicialHomotopyFibration
public import HigherToposTheory.Foundations.SimplicialHomotopyInvariance
import HigherToposTheory.Chapter4.WeaklyContractibleRightAnodyneJoins
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.KanQuillenCriterion
import LeanFormalizations.Quasicategories.PrefixPointJoinHornIntersection
import LeanFormalizations.Quasicategories.SubcomplexRangePushout

/-!
# Simplicial homotopy groups and pointed spheres
-/

public section

universe u

open CategoryTheory Limits Simplicial SSet MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed Opposite
open HomotopicalAlgebra
open LeanFormalizations.Quasicategories (boundaryLastVertex HasSimplicialHomotopyInverse)

namespace HigherToposTheory

namespace SimplicialHomotopyGroup

noncomputable section

variable {X : SSet.{u}} {n : ℕ} {x : X _⦋0⦌}

/-! ### The boundary as a union of a horn and a face -/

private theorem horn_last_eq_iSup (n : ℕ) : SSet.horn.{u} (n + 1) (Fin.last (n + 1)) =
    ⨆ j : Fin (n + 1), stdSimplex.face {j.castSucc}ᶜ := by
  apply le_antisymm
  · rw [SSet.horn_eq_iSup]
    apply iSup_le
    rintro ⟨j, hj⟩
    refine Fin.lastCases (motive := fun k ↦ k ≠ Fin.last (n + 1) →
      SSet.stdSimplex.face.{u} {k}ᶜ ≤ ⨆ i : Fin (n + 1), SSet.stdSimplex.face {i.castSucc}ᶜ)
      (fun h ↦ (h rfl).elim)
      (fun i _ ↦ le_iSup (fun k : Fin (n + 1) ↦ SSet.stdSimplex.face.{u} {k.castSucc}ᶜ) i) j hj
  · exact iSup_le fun j ↦ SSet.face_le_horn j.castSucc _ (Fin.castSucc_ne_last j)

private theorem horn_sup_face (n : ℕ) :
    Subcomplex.range (SSet.horn.{u} (n + 1) (Fin.last (n + 1))).ι ⊔
      Subcomplex.range (stdSimplex.δ (Fin.last (n + 1))) = SSet.boundary (n + 1) := by
  rw [show Subcomplex.range (SSet.horn.{u} (n + 1) (Fin.last (n + 1))).ι = _ from
    Subfunctor.range_ι _, horn_last_eq_iSup, stdSimplex.range_δ, SSet.boundary_eq_iSup]
  let face (j : Fin (n + 2)) := stdSimplex.face.{u} {j}ᶜ
  change (⨆ j : Fin (n + 1), face j.castSucc) ⊔ face (Fin.last (n + 1)) = ⨆ j, face j
  apply le_antisymm
  · exact sup_le (iSup_le fun j ↦ le_iSup face j.castSucc) (le_iSup face (Fin.last (n + 1)))
  · refine iSup_le fun j ↦ ?_
    refine Fin.lastCases (motive := fun k ↦ face k ≤ _) le_sup_right (fun k ↦ ?_) j
    exact le_sup_of_le_left (le_iSup (fun j : Fin (n + 1) ↦ face j.castSucc) k)

private theorem horn_preimage_face (n : ℕ) :
    (SSet.horn.{u} (n + 1) (Fin.last (n + 1))).preimage (stdSimplex.δ (Fin.last (n + 1))) =
      SSet.boundary n := by
  rw [horn_last_eq_iSup, Subcomplex.preimage_iSup, SSet.boundary_eq_iSup]
  refine iSup_congr fun j ↦ ?_
  simpa only [Fin.succAbove_last] using
    LeanFormalizations.Quasicategories.preimage_face_delta.{u} (Fin.last (n + 1)) j

/-- The boundary of the last face of `Δ[n + 1]` lies in the last horn. -/
private def boundaryToHorn (n : ℕ) :
    (∂Δ[n] : SSet.{u}) ⟶ (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) :=
  Subcomplex.lift ((∂Δ[n]).ι ≫ stdSimplex.δ (Fin.last (n + 1))) (by
    rintro m _ ⟨z, rfl⟩
    exact (horn_preimage_face n).ge _ z.2)

private def hornToBoundary (n : ℕ) :
    (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) :=
  (SSet.boundary (n + 1)).lift (SSet.horn (n + 1) (Fin.last (n + 1))).ι
    (horn_sup_face n ▸ le_sup_left)

private def faceToBoundary (n : ℕ) : (Δ[n] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) :=
  (SSet.boundary (n + 1)).lift (stdSimplex.δ (Fin.last (n + 1)))
    (horn_sup_face n ▸ le_sup_right)

private theorem boundary_isPushout (n : ℕ) :
    IsPushout (boundaryToHorn.{u} n) (∂Δ[n]).ι (hornToBoundary n) (faceToBoundary n) := by
  have w : CommSq (boundaryToHorn.{u} n) (∂Δ[n]).ι (SSet.horn (n + 1) (Fin.last (n + 1))).ι
      (stdSimplex.δ (Fin.last (n + 1))) := ⟨Subcomplex.lift_ι _ _⟩
  have : Mono (boundaryToHorn.{u} n ≫ (SSet.horn (n + 1) (Fin.last (n + 1))).ι) := by
    rw [w.w]
    infer_instance
  refine Subcomplex.isPushout_of_range_sup_inf w (horn_sup_face n) ?_
  rw [w.w, show Subcomplex.range (SSet.horn.{u} (n + 1) (Fin.last (n + 1))).ι = _ from
    Subfunctor.range_ι _, ← LeanFormalizations.Quasicategories.image_preimage_eq_inf_range, horn_preimage_face,
    Subcomplex.image_eq_range]

private theorem isPullback_pre {A B C D : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C} {a : B ⟶ D}
    {b : C ⟶ D} (h : IsPushout f g a b) (X : SSet.{u}) :
    IsPullback ((pre a).app X) ((pre b).app X) ((pre f).app X) ((pre g).app X) := by
  have hpo (T : SSet.{u}) : IsPushout (f ▷ T) (g ▷ T) (a ▷ T) (b ▷ T) := h.map (tensorRight T)
  have hcomm : (pre a).app X ≫ (pre f).app X = (pre b).app X ≫ (pre g).app X := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, ← pre_map, h.w]
  refine ⟨⟨hcomm⟩, ⟨PullbackCone.isLimitAux' (PullbackCone.mk _ _ hcomm) (fun s ↦ ?_)⟩⟩
  have he : f ▷ s.pt ≫ uncurry s.fst = g ▷ s.pt ≫ uncurry s.snd := by
    rw [← uncurry_pre_app, ← uncurry_pre_app, s.condition]
  refine ⟨curry ((hpo s.pt).desc _ _ he), ?_, ?_, fun {m} h₁ h₂ ↦ ?_⟩
  · apply uncurry_injective
    rw [PullbackCone.mk_fst, uncurry_pre_app, uncurry_curry, IsPushout.inl_desc]
  · apply uncurry_injective
    rw [PullbackCone.mk_snd, uncurry_pre_app, uncurry_curry, IsPushout.inr_desc]
  · apply uncurry_injective
    rw [uncurry_curry]
    apply (hpo s.pt).hom_ext
    · rw [IsPushout.inl_desc, ← uncurry_pre_app]
      exact congrArg uncurry h₁
    · rw [IsPushout.inr_desc, ← uncurry_pre_app]
      exact congrArg uncurry h₂

/-! ### Relative homotopies -/

/-- The map `Δ[n] × Δ[1] ⟶ Δ[n + 1]` which is the inclusion of the last face at the time `0` and
moves the last vertex to the new vertex at the time `1`. -/
private def prismCollapse (n : ℕ) : (Δ[n] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n + 1] where
  app m := ↾fun z ↦ stdSimplex.objMk (n := ⦋n + 1⦌) (m := m)
    { toFun i := if (stdSimplex.objEquiv z.1).toOrderHom i = Fin.last n ∧
        (stdSimplex.objEquiv z.2).toOrderHom i = 1 then Fin.last (n + 1)
        else ((stdSimplex.objEquiv z.1).toOrderHom i).castSucc
      monotone' i j hij := by
        have h₁ := (stdSimplex.objEquiv z.1).toOrderHom.monotone hij
        have h₂ := (stdSimplex.objEquiv z.2).toOrderHom.monotone hij
        dsimp only
        split_ifs with hi hj hj
        · exact le_rfl
        · refine (hj ⟨?_, ?_⟩).elim
          · exact le_antisymm (Fin.le_last _) (hi.1 ▸ h₁)
          · exact le_antisymm (Fin.le_last _) (hi.2 ▸ h₂)
        · exact Fin.le_last _
        · exact Fin.castSucc_le_castSucc_iff.2 h₁ }
  naturality _ _ _ := rfl

private theorem prismCollapse_apply {n d : ℕ} (z : (Δ[n] : SSet.{u}) _⦋d⦌)
    (t : (Δ[1] : SSet.{u}) _⦋d⦌) (i : Fin (d + 1)) :
    ((prismCollapse.{u} n).app (op ⦋d⦌) (z, t) : (Δ[n + 1] : SSet.{u}) _⦋d⦌) i =
      if z i = Fin.last n ∧ t i = 1 then Fin.last (n + 1) else (z i).castSucc := rfl

private theorem δ_app_apply {n d : ℕ} (j : Fin (n + 2)) (z : (Δ[n] : SSet.{u}) _⦋d⦌)
    (i : Fin (d + 1)) :
    ((stdSimplex.{u}.δ j).app (op ⦋d⦌) z : (Δ[n + 1] : SSet.{u}) _⦋d⦌) i = j.succAbove (z i) :=
  rfl

private theorem ι₀_prismCollapse (n : ℕ) :
    ι₀ ≫ prismCollapse.{u} n = stdSimplex.δ (Fin.last n).succ := by
  ext ⟨⟨d⟩⟩ z i
  refine congrArg Fin.val ?_
  refine (prismCollapse_apply z _ i).trans (Eq.trans ?_ (δ_app_apply _ z i).symm)
  rw [ite_eq_right (fun h ↦ zero_ne_one h.2), Fin.succ_last, Fin.succAbove_last]

private theorem ι₁_prismCollapse (n : ℕ) :
    ι₁ ≫ prismCollapse.{u} n = stdSimplex.δ (Fin.last n).castSucc := by
  ext ⟨⟨d⟩⟩ z i
  refine congrArg Fin.val ?_
  refine (prismCollapse_apply z _ i).trans (Eq.trans ?_ (δ_app_apply _ z i).symm)
  by_cases h : z i = Fin.last n
  · rw [ite_eq_left ⟨h, rfl⟩, h, Fin.succAbove_castSucc_self, Fin.succ_last]
  · rw [ite_eq_right (fun h' ↦ h h'.1), Fin.succAbove_of_castSucc_lt _ _
      (Fin.castSucc_lt_castSucc_iff.2 (Fin.lt_last_iff_ne_last.2 h))]

/-- A simplex of `Δ[n + 1]` which misses the vertex `j` lies in the face `j`. -/
private theorem exists_δ_app_eq {n d : ℕ} (j : Fin (n + 2)) (w : (Δ[n + 1] : SSet.{u}) _⦋d⦌)
    (hw : j ∉ Set.range w) : ∃ z, (stdSimplex.{u}.δ j).app (op ⦋d⦌) z = w := by
  have h : w ∈ (Subcomplex.range (stdSimplex.{u}.δ j)).obj (op ⦋d⦌) := by
    rw [stdSimplex.range_δ, stdSimplex.mem_face_iff]
    intro i
    simpa using fun h ↦ hw ⟨i, h⟩
  exact h

/-- A combinatorial homotopy gives a homotopy relative to the boundary. -/
private theorem nonempty_homotopy_of_relStruct {p q : X.PtSimplex n x}
    (h : p.RelStruct q (Fin.last n)) : Nonempty (RelativeMorphism.Homotopy q p) := by
  refine ⟨⟨prismCollapse n ≫ h.map, ?_, ?_, ?_⟩⟩
  · rw [← Category.assoc, ι₀_prismCollapse, h.δ_succ_map]
  · rw [← Category.assoc, ι₁_prismCollapse, h.δ_castSucc_map]
  · ext ⟨⟨d⟩⟩ ⟨z, t⟩
    change h.map.app _ ((prismCollapse n).app _ (z.1, t)) = (SSet.const x : Δ[n] ⟶ X).app _ z.1
    obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range z.1).1 z.2
    by_cases hj' : j = Fin.last n
    · subst hj'
      have hz : (prismCollapse n).app _ (z.1, t) =
          (stdSimplex.{u}.δ (Fin.last n).succ).app (op ⦋d⦌) z.1 := by
        refine stdSimplex.ext _ _ fun i ↦ ?_
        refine (prismCollapse_apply z.1 _ i).trans (Eq.trans ?_ (δ_app_apply _ z.1 i).symm)
        rw [ite_eq_right (fun h ↦ hj ⟨i, h.1⟩), Fin.succ_last, Fin.succAbove_last]
      rw [hz]
      refine (congrArg (fun f : Δ[n] ⟶ X ↦ f.app (op ⦋d⦌) z.1) h.δ_succ_map).trans ?_
      exact congrArg (fun f : (∂Δ[n] : SSet.{u}) ⟶ X ↦ f.app (op ⦋d⦌) z) q.comm
    · obtain ⟨w, hw⟩ := exists_δ_app_eq j.castSucc ((prismCollapse n).app _ (z.1, t)) (by
        rintro ⟨i, hi⟩
        rw [prismCollapse_apply] at hi
        split_ifs at hi with hi'
        · exact (Fin.castSucc_ne_last j) hi.symm
        · exact hj ⟨i, Fin.castSucc_injective _ hi⟩)
      rw [← hw]
      exact congrArg (fun f : Δ[n] ⟶ X ↦ f.app (op ⦋d⦌) w) (h.δ_map_of_lt _
        (Fin.castSucc_lt_castSucc_iff.2 (Fin.lt_last_iff_ne_last.2 hj')))

/-! ### Function complexes -/

private theorem symm_curry_app {A T : SSet.{u}} (φ : A ⊗ T ⟶ X)
    (t : T _⦋0⦌) : (functionSpaceVertexEquiv A X).symm ((curry φ).app (op ⦋0⦌) t) =
      lift (𝟙 A) (SSet.const t) ≫ φ := by
  apply (functionSpaceVertexEquiv A X).injective
  rw [Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp]
  let e := isTerminalTensorUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
  change _ = SSet.yonedaEquiv.symm (SSet.yonedaEquiv
    (e.inv ≫ curry' (lift (𝟙 A) (SSet.const t) ≫ φ) ≫ 𝟙 _))
  rw [Equiv.symm_apply_apply, Category.comp_id]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, curry', uncurry_curry]
  simp only [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [rightUnitor_hom]
  · simp [SSet.yonedaEquiv_symm_zero, SSet.comp_const]

private theorem uncurry_const (K T : SSet.{u}) (f : K ⟶ X) :
    uncurry (SSet.const (functionSpaceVertexEquiv K X f) : T ⟶ (ihom K).obj X) = fst K T ≫ f := by
  let e := CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
    SSet.stdSimplex.isTerminalObj₀.{u}
  have h : (SSet.const (SSet.functionSpaceVertexEquiv K X f) : (Δ[0] : SSet.{u}) ⟶ _) =
      e.inv ≫ curry' f := by
    rw [← SSet.yonedaEquiv_symm_zero]
    simp [SSet.functionSpaceVertexEquiv, e]
  let t := SSet.stdSimplex.isTerminalObj₀.from T
  have ht : (SSet.const (SSet.functionSpaceVertexEquiv K X f) : T ⟶ _) =
      t ≫ SSet.const (SSet.functionSpaceVertexEquiv K X f) := (SSet.comp_const _ _).symm
  rw [ht, h, uncurry_natural_left, uncurry_natural_left, curry', uncurry_curry,
    ← Category.assoc, ← Category.assoc]
  congr 1

private theorem const_ofSimplex_ι (K : SSet.{u}) (x : X _⦋0⦌) :
    (SSet.const ⟨x, Subcomplex.mem_ofSimplex_obj x⟩ : K ⟶ Subcomplex.ofSimplex x) ≫
      (Subcomplex.ofSimplex x).ι = SSet.const x := by
  simp

private theorem app_vertex_of_mem_fiber {E B : SSet.{u}} {p : E ⟶ B} {b : B _⦋0⦌}
    (v : (fiber p b : SSet.{u}) _⦋0⦌) : p.app (op ⦋0⦌) v.1 = b :=
  (congrArg (fun f : (fiber p b : SSet.{u}) ⟶ B ↦ f.app (op ⦋0⦌) v) fiber_ι_comp).trans (by simp)

variable (X n) in
/-- The restriction of maps to the boundary of a simplex. -/
private abbrev boundaryRestriction :
    (ihom (Δ[n] : SSet.{u})).obj X ⟶ (ihom (∂Δ[n] : SSet.{u})).obj X :=
  (pre (∂Δ[n]).ι).app X

variable (X n x) in
/-- The space of simplices whose boundary is constant. -/
private abbrev relativeSimplices : ((ihom (Δ[n] : SSet.{u})).obj X).Subcomplex :=
  fiber (boundaryRestriction X n) (functionSpaceVertexEquiv _ X (SSet.const x))

private def ptOfVertex (v : (relativeSimplices X n x : SSet.{u}) _⦋0⦌) : X.PtSimplex n x where
  map := (functionSpaceVertexEquiv _ X).symm v.1
  comm := by
    apply (functionSpaceVertexEquiv _ X).injective
    rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
    exact (app_vertex_of_mem_fiber v).trans (congrArg _ (const_ofSimplex_ι _ x).symm)

private def vertexOfPt (p : X.PtSimplex n x) : (relativeSimplices X n x : SSet.{u}) _⦋0⦌ :=
  ⟨functionSpaceVertexEquiv _ X p.map, mem_fiber (by
    rw [functionSpaceVertexEquiv_pre, p.comm]
    exact congrArg _ (const_ofSimplex_ι _ x))⟩

private theorem ptOfVertex_vertexOfPt (p : X.PtSimplex n x) : ptOfVertex (vertexOfPt p) = p := by
  ext : 1
  exact Equiv.symm_apply_apply _ _

private theorem vertexOfPt_ptOfVertex (v : (relativeSimplices X n x : SSet.{u}) _⦋0⦌) :
    vertexOfPt (ptOfVertex v) = v :=
  Subtype.ext (Equiv.apply_symm_apply _ _)

/-- Edges of the space of simplices with constant boundary are homotopies relative to the
boundary. -/
private theorem mk_eq_of_map [X.KanComplex] (φ : Δ[1] ⟶ (relativeSimplices X n x : SSet.{u}))
    {t₀ t₁ : (relativeSimplices X n x : SSet.{u}) _⦋0⦌}
    (h₀ : φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = t₀)
    (h₁ : φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = t₁) :
    mk (ptOfVertex t₀) = mk (ptOfVertex t₁) := by
  subst h₀ h₁
  have h (i : Fin 2) : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
      uncurry (φ ≫ (relativeSimplices X n x).ι) =
        (ptOfVertex (φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))).map := by
    rw [← symm_curry_app, curry_uncurry]
    rfl
  refine mk_eq_mk_of_homotopy ⟨uncurry (φ ≫ (relativeSimplices X n x).ι), h 0, h 1, ?_⟩
  rw [← uncurry_pre_app, Category.assoc, fiber_ι_comp, SSet.comp_const, uncurry_const]
  exact congrArg _ (const_ofSimplex_ι _ x).symm

private theorem mk_eq_of_edge [X.KanComplex] {a b : (relativeSimplices X n x : SSet.{u}) _⦋0⦌}
    (e : Edge a b) : mk (ptOfVertex a) = mk (ptOfVertex b) := by
  refine mk_eq_of_map (SSet.yonedaEquiv.symm e.edge) ?_ ?_
  · have h := e.δ_one_yonedaEquiv_symm
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
  · have h := e.δ_zero_yonedaEquiv_symm
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'

private theorem mk_vertexOfPt_eq {p q : X.PtSimplex n x} (H : RelativeMorphism.Homotopy p q) :
    π₀.mk (vertexOfPt p) = π₀.mk (vertexOfPt q) := by
  have h : curry H.h ≫ boundaryRestriction X n = SSet.const
      (functionSpaceVertexEquiv _ X (SSet.const x)) := by
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry, H.rel, uncurry_const, const_ofSimplex_ι]
  let φ : (Δ[1] : SSet.{u}) ⟶ (relativeSimplices X n x : SSet.{u}) :=
    Subcomplex.lift (curry H.h) (range_le_fiber _ h)
  have hφ (i : Fin 2) (r : X.PtSimplex n x)
      (hr : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H.h = r.map) :
      φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) = vertexOfPt r := by
    apply Subtype.ext
    apply (functionSpaceVertexEquiv _ X).symm.injective
    exact (symm_curry_app _ _).trans (hr.trans (Equiv.symm_apply_apply _ _).symm)
  rw [← hφ 0 p H.h₀, ← hφ 1 q H.h₁]
  refine π₀.sound (Edge.mk (SSet.yonedaEquiv φ) ?_ ?_)
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
      SSet.yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
      SSet.yonedaEquiv_const]

variable (X n x) in
/-- The simplicial homotopy group as the components of the space of simplices with constant
boundary. -/
private def equivRelativeSimplices [X.KanComplex] :
    SimplicialHomotopyGroup X n x ≃ π₀ (relativeSimplices X n x : SSet.{u}) where
  toFun := Quot.lift (fun p ↦ π₀.mk (vertexOfPt p)) fun p q ⟨h⟩ ↦
    (mk_vertexOfPt_eq (nonempty_homotopy_of_relStruct h).some).symm
  invFun := π₀.lift (fun v ↦ mk (ptOfVertex v)) fun _ _ e ↦ mk_eq_of_edge e
  left_inv g := by
    induction g using induction_on with | h p =>
    exact congrArg mk (ptOfVertex_vertexOfPt p)
  right_inv c := by
    obtain ⟨v, rfl⟩ := c.mk_surjective
    exact congrArg π₀.mk (vertexOfPt_ptOfVertex v)

end

end SimplicialHomotopyGroup

end HigherToposTheory

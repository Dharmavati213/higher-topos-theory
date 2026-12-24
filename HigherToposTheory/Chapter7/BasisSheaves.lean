module

public import HigherToposTheory.Chapter7.CoherentSpaceSheaves

import all HigherToposTheory.Chapter7.CoherentSpaceSheaves

/-!
# Sheaves of spaces from descent on a basis

Let `B` be a basis of the topology of `X` and let `G` be a diagram `N(Bᵒᵖ) ⟶ C` with values in a
quasicategory `C`. Suppose that `G` satisfies descent for the sieves of `B` which cover a member
of `B` (`IsBasisSheaf`), and that `C` has the limits of the diagrams indexed by the members of `B`
below an open subset. Then the pointwise right Kan extension of `G` along `N(Bᵒᵖ) ⟶ N(Opens(X)ᵒᵖ)`
is an object of `Shv(X; C)`
([HTT Definition 7.3.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=781)) whose
restriction to `B` is `G` itself. This is the form of the comparison lemma used in the proof of
[HTT Corollary 7.2.3.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=758), where the
sections of a map are known to satisfy descent only on the basis of paracompact open subsets.

The basis need not be closed under intersections. The descent condition for `G` refers to all
sieves of `B` below a member of `B`, which contain the members of `B` below the intersections.

## Proof

Let `F` be the right Kan extension and let `S` be a covering sieve of an open subset `U`. Among the
open subsets below `U` consider the members of `B`, the members of `S`, and the members of `S` in
`B`. At every member `V` of `B` the value of `F` is the limit over the members of `S ∩ B` below `V`,
because these form a sieve of `B` covering `V`. By transitivity of pointwise Kan extensions
(`isPointwiseRightKanExtension_iff_of_middleExtension`), `F` below `U` is a right Kan extension of
its values on `S ∩ B`. Since `S` is a lower set, the members of `S ∩ B` below a member of `S` are
all the members of `B` below it, so `F` below `U` is a right Kan extension of its values on `S` as
well. At `U` this is the sheaf condition for `S`.

The extension exists because restriction from pointwise right Kan extensions to diagrams on `B`
with all comma limits is a trivial Kan fibration (`trivialKanFibrations_pointwiseRightRestriction`),
hence surjective on vertices. This is the argument of
`isSheaf_iff_rightKanExtension_and_isCompactOpenSheaf` for the compact open subsets of a
coherent space.

## Main results

- `IsBasisSheaf B G`: descent for the sieves of `B` covering a member of `B`, in the form of
  `isSimplicialPresheafSheaf_iff_isLimitDiagram_posetCone`.
- `basisInclusion B`: the inclusion `N(Bᵒᵖ) ⟶ N(Opens(X)ᵒᵖ)`.
- `isSheaf_of_isPointwiseRightKanExtension`: a pointwise right Kan extension of a diagram on a
  basis satisfying descent is a sheaf.
- `exists_isSheaf_basisInclusion_comp_eq`: every diagram on a basis satisfying descent is the
  restriction of a sheaf, if `C` has the limits of the diagrams on `{V ∈ B | V ≤ U}`.
- `exists_mem_sheavesOfSpace_basisInclusion_comp_eq`: the same as a vertex of `Shv(X; C)`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
  TopologicalSpace
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {X : Type u} [TopologicalSpace X] {C : SSet.{u}}

/-- Two maps into the nerve of a thin category agree if they agree on vertices. -/
private theorem nerve_thin_hom_ext {A : Type u} [SmallCategory A] [Quiver.IsThin A]
    {K : SSet.{u}} {f g : K ⟶ nerve A}
    (h0 : ∀ x : K _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  refine NatTrans.ext (funext fun ⟨n⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine CategoryTheory.Functor.ext (F := f.app (op n) x) (G := g.app (op n) x) (fun i ↦ ?_)
    fun _ _ _ ↦ Subsingleton.elim _ _
  let v : ⦋0⦌ ⟶ n := SimplexCategory.const ⦋0⦌ n i
  have hv := (f.naturality_apply v.op x).symm.trans ((h0 _).trans (g.naturality_apply v.op x))
  exact congrArg (fun z : ComposableArrows A 0 ↦ z.obj 0) hv

/-- **Descent on a basis.** A diagram `G : N(Bᵒᵖ) ⟶ C` on a family `B` of open subsets satisfies
descent if for every member `U` of `B` and every sieve `S` of `B` below `U` whose members cover `U`,
the cone of `G` with apex `U` over `S` is a limit diagram. -/
@[expose]
def IsBasisSheaf (B : Set (Opens X)) (G : nerve Bᵒᵖ ⟶ C) : Prop :=
  ∀ (U : B) (S : Set B), IsLowerSet S → (∀ V ∈ S, V ≤ U) →
    (U.1 : Set X) ⊆ ⋃ V ∈ S, (V.1 : Set X) → IsLimitDiagram (posetCone (· ∈ S) U ≫ G)

/-- The inclusion `N(Bᵒᵖ) ⟶ N(Opens(X)ᵒᵖ)` of a family of open subsets. -/
abbrev basisInclusion (B : Set (Opens X)) : nerve Bᵒᵖ ⟶ nerve (Opens X)ᵒᵖ :=
  nerveMap (posetSubIncl (· ∈ B))

/-- **Right Kan extensions from a basis are sheaves.** Let `B` be a basis of `X` and let
`F : N(Opens(X)ᵒᵖ) ⟶ C` be a pointwise right Kan extension of its restriction to `B`. If the
restriction satisfies descent on `B`, then `F` is a sheaf. -/
theorem isSheaf_of_isPointwiseRightKanExtension {B : Set (Opens X)} (hB : Opens.IsBasis B)
    [C.Quasicategory] (F : nerve (Opens X)ᵒᵖ ⟶ C)
    (hRKE : IsPointwiseRightKanExtension (posetObjProp (· ∈ B))
      ((fullSubcategory (nerve (Opens X)ᵒᵖ) (posetObjProp (· ∈ B))).ι ≫ F) F)
    (hG : IsBasisSheaf B (basisInclusion B ≫ F)) : IsSheaf F := by
  intro U S hSCov
  have hRKE_pt : ∀ V : Opens X, IsLimitDiagram (posetCone (· ∈ B) V ≫ F) := fun V ↦
    (isLimitDiagram_inducedRightCommaCone_iff_posetCone _ F V).1
      ((isPointwiseRightKanExtension_iff.1 hRKE).2 (posetOpVertex V))
  -- Work inside `P_U := { V : Opens X // V ≤ U }`.
  let P_U := { V : Opens X // V ≤ U }
  let F_U : nerve P_Uᵒᵖ ⟶ C := nerveMap (posetBelowIncl U) ≫ F
  let A₀ : P_U → Prop := fun V ↦ V.1 ∈ S ∧ V.1 ∈ B
  let A₁ : P_U → Prop := fun V ↦ V.1 ∈ B
  let B₀ : P_U → Prop := fun V ↦ V.1 ∈ S
  -- (1) `F_U` is a right Kan extension of its values on `B`.
  have hA₁All : ∀ V : P_U, IsLimitDiagram (posetCone A₁ V ≫ F_U) := fun V ↦
    (isLimitDiagram_posetCone_sub_iff U (· ∈ B) F V).2 (hRKE_pt V.1)
  -- (2) On `B`, it is a right Kan extension of its values on `S ∩ B`, by descent on `B`.
  have hA₁MidA₀ : ∀ V : P_U, A₁ V → IsLimitDiagram (posetCone A₀ V ≫ F_U) := by
    intro V hVB
    apply (isLimitDiagram_posetCone_sub_iff U (fun W : Opens X ↦ W ∈ S ∧ W ∈ B) F V).2
    let V' : B := ⟨V.1, hVB⟩
    let SB : Set B := { W | W.1 ∈ S ∧ W.1 ≤ V.1 }
    have hLow : IsLowerSet SB := fun W₁ W₂ hle h ↦
      ⟨hSCov.1 (show W₂.1 ≤ W₁.1 from hle) h.1, (show W₂.1 ≤ W₁.1 from hle).trans h.2⟩
    have hCov : (V'.1 : Set X) ⊆ ⋃ W ∈ SB, (W.1 : Set X) := by
      intro p hp
      obtain ⟨W, hWS, hpW⟩ := Set.mem_iUnion₂.mp (hSCov.2.2 (V.2 hp))
      obtain ⟨W', hW'B, hpW', hW'le⟩ :=
        Opens.isBasis_iff_nbhd.1 hB (show p ∈ W ⊓ V.1 from ⟨hpW, hp⟩)
      exact Set.mem_iUnion₂.mpr ⟨⟨W', hW'B⟩,
        ⟨hSCov.1 (hW'le.trans inf_le_left) hWS, hW'le.trans inf_le_right⟩, hpW'⟩
    have hLim := hG V' SB hLow (fun W hW ↦ hW.2) hCov
    let eSub : nerve (posetSubBelow (· ∈ SB) V')ᵒᵖ ≅
        nerve (posetSubBelow (fun W : Opens X ↦ W ∈ S ∧ W ∈ B) V.1)ᵒᵖ :=
      { hom := nerveMap
          { obj := fun w ↦ op ⟨w.unop.1.1, w.unop.2.1, w.unop.2.2.1, w.unop.1.2⟩
            map := fun f ↦ (homOfLE (leOfHom f.unop)).op }
        inv := nerveMap
          { obj := fun w ↦ op ⟨⟨w.unop.1, w.unop.2.2.2⟩, w.unop.2.1, w.unop.2.2.1, w.unop.2.1⟩
            map := fun f ↦ (homOfLE (leOfHom f.unop)).op }
        hom_inv_id := by
          apply nerve_thin_hom_ext; intro _
          exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
        inv_hom_id := by
          apply nerve_thin_hom_ext; intro _
          exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _) }
    have hConeEq : (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ eSub.hom) :
          simplicialJoin _ _ ⟶ simplicialJoin _ _) ≫
          posetCone (fun W : Opens X ↦ W ∈ S ∧ W ∈ B) V.1 =
        posetCone (· ∈ SB) V' ≫ basisInclusion B := by
      apply nerve_join_hom_ext
      · intro y
        rw [← Category.assoc, joinInl_map, Category.id_comp, posetCone_inl, ← Category.assoc,
          posetCone_inl, SSet.const_comp]
        rfl
      · intro y
        rw [← Category.assoc, joinInr_map, Category.assoc, posetCone_inr, ← Category.assoc,
          posetCone_inr]
        rfl
    have hConeF : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ eSub.hom) ≫
          (posetCone (fun W : Opens X ↦ W ∈ S ∧ W ∈ B) V.1 ≫ F) =
        posetCone (· ∈ SB) V' ≫ (basisInclusion B ≫ F) :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F) hConeEq).trans (Category.assoc _ _ _))
    exact (isLimitDiagram_restrict_iff_of_op_cofinal (isCofinal_of_isIso (O.mapIso eSub).hom) _).2
      (Eq.mpr (congrArg IsLimitDiagram hConeF) hLim)
  -- (3) By transitivity, `F_U` is a right Kan extension of its values on `S ∩ B`.
  have hA₀All : ∀ V : P_U, IsLimitDiagram (posetCone A₀ V ≫ F_U) :=
    (isLimitDiagram_posetCone_of_middle (fun _ h ↦ h.2) F_U hA₁MidA₀).1 hA₁All
  -- (4) By transitivity again, it is a right Kan extension of its values on `S`, hence at `U`.
  have hB₀All : ∀ V : P_U, IsLimitDiagram (posetCone B₀ V ≫ F_U) :=
    (isLimitDiagram_posetCone_of_middle (fun _ h ↦ h.1) F_U (fun V _ ↦ hA₀All V)).2 hA₀All
  exact (isLimitDiagram_posetCone_sub_iff U (· ∈ S) F ⟨U, le_rfl⟩).1 (hB₀All ⟨U, le_rfl⟩)

/-- **Sheaves from descent on a basis.** Let `B` be a basis of `X`, let `C` be a quasicategory, and
let `G : N(Bᵒᵖ) ⟶ C` satisfy descent on `B`. Suppose that for each open subset `U` every diagram
indexed by `{V ∈ B | V ≤ U}ᵒᵖ` has a limit in `C`. Then `G` is the restriction of a sheaf
`F : N(Opens(X)ᵒᵖ) ⟶ C`, which is a pointwise right Kan extension of `G`. -/
theorem exists_isSheaf_basisInclusion_comp_eq {B : Set (Opens X)} (hB : Opens.IsBasis B)
    [C.Quasicategory] (G : nerve Bᵒᵖ ⟶ C) (hG : IsBasisSheaf B G)
    (hLim : ∀ (U : Opens X) (d : nerve (posetSubBelow (· ∈ B) U)ᵒᵖ ⟶ C),
      ∃ q : simplicialLeftCone _ ⟶ C, simplicialLeftConeDiagram.app _ ≫ q = d ∧ IsLimitDiagram q) :
    ∃ F : nerve (Opens X)ᵒᵖ ⟶ C, IsSheaf F ∧ basisInclusion B ≫ F = G ∧
      IsPointwiseRightKanExtension (posetObjProp (· ∈ B))
        ((fullSubcategory (nerve (Opens X)ᵒᵖ) (posetObjProp (· ∈ B))).ι ≫ F) F := by
  let Bn := nerve (Opens X)ᵒᵖ
  let P := posetObjProp (fun V : Opens X ↦ V ∈ B)
  let F₀ : (fullSubcategory Bn P : SSet.{u}) ⟶ C := (posetFullIso (· ∈ B)).inv ≫ G
  -- `F₀` has all outgoing comma limits.
  have hComma : HasRelativeCommaLimits P F₀ (terminal.from C) (terminal.from Bn) := by
    intro x
    obtain ⟨U, rfl⟩ := nerveVertex_surjective x
    let e := posetRightCommaIso (fun V : Opens X ↦ V ∈ B) U.unop
    let diag := coLinkProjection (fullSubcategory Bn P).ι
      (SSet.yonedaEquiv.symm (posetOpVertex U.unop)) ≫ F₀
    obtain ⟨q, hq, hql⟩ := hLim U.unop (e.hom ≫ diag)
    refine ⟨simplicialLeftConeFunctor.map e.inv ≫ q, ?_, terminal.hom_ext _ _, ?_⟩
    · change simplicialLeftConeDiagram.app _ ≫ simplicialLeftConeFunctor.map e.inv ≫ q = diag
      refine (simplicialLeftConeDiagram.naturality_assoc e.inv q).symm.trans ?_
      exact (congrArg (e.inv ≫ ·) hq).trans (Iso.inv_hom_id_assoc _ _)
    · exact (isRelativeLimitDiagram_terminal_iff _).2
        ((isLimitDiagram_restrict_iff_of_op_cofinal (isCofinal_of_isIso (O.mapIso e).inv) q).1 hql)
  let y : (commaLimitDiagrams Bn P C : SSet.{u}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv _ C F₀, by
      rw [mem_fullSubcategory_obj_zero]
      change HasRelativeCommaLimits P
        ((functionSpaceVertexEquiv _ C).symm (functionSpaceVertexEquiv _ C F₀)) _ _
      rw [Equiv.symm_apply_apply]
      exact hComma⟩
  -- Restriction from pointwise right Kan extensions is surjective on vertices.
  have hTriv := trivialKanFibrations_pointwiseRightRestriction Bn P C
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTriv
  let bot0 : (Δ[0] : SSet.{u}).Subcomplex := ⊥
  have hMono : monomorphisms SSet bot0.ι := inferInstanceAs (Mono bot0.ι)
  have : HasLiftingProperty bot0.ι (pointwiseRightRestriction Bn P C) := hTriv _ hMono
  let fromBot : (bot0 : SSet.{u}) ⟶ (pointwiseRightExtensions Bn P C : SSet.{u}) :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ x.2.elim
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro x; exact x.2.elim }
  have hSq : CommSq fromBot bot0.ι (pointwiseRightRestriction Bn P C)
      (SSet.yonedaEquiv.symm y) := ⟨by ext n x; exact x.2.elim⟩
  let x := SSet.yonedaEquiv hSq.lift
  have hx : (pointwiseRightRestriction Bn P C).app (op ⦋0⦌) x = y := by
    rw [← SSet.yonedaEquiv_comp, CommSq.fac_right, Equiv.apply_symm_apply]
  let F := (functionSpaceVertexEquiv Bn C).symm x.val
  have hxF : functionSpaceVertexEquiv Bn C F = x.val := Equiv.apply_symm_apply _ _
  have hRKE : IsPointwiseRightKanExtension P ((fullSubcategory Bn P).ι ≫ F) F :=
    (mem_fullSubcategory_obj_zero (pointwiseRightExtensionObjects Bn P C) x.val).1 x.property
  have hres : (fullSubcategory Bn P).ι ≫ F = F₀ := by
    have h := ConcreteCategory.congr_hom
      (congr_app (pointwiseRightRestriction_ι Bn P C) (op ⦋0⦌)) x
    change ((pointwiseRightRestriction Bn P C).app (op ⦋0⦌) x).1 =
      ((pre (fullSubcategory Bn P).ι).app C).app (op ⦋0⦌) x.val at h
    rw [hx, ← hxF, functionSpaceVertexEquiv_pre] at h
    exact ((functionSpaceVertexEquiv _ C).injective h).symm
  have hBasis : basisInclusion B ≫ F = G := by
    change nerveMap (posetSubIncl (fun V : Opens X ↦ V ∈ B)) ≫ F = G
    rw [← posetFullIso_hom_ι, Category.assoc, hres, Iso.hom_inv_id_assoc]
  refine ⟨F, isSheaf_of_isPointwiseRightKanExtension hB F hRKE (hBasis ▸ hG), hBasis, hRKE⟩

/-- **Sheaves from descent on a basis, as objects of `Shv(X; C)`.** Under the hypotheses of
`exists_isSheaf_basisInclusion_comp_eq`, there is a vertex of `sheavesOfSpace X C` whose diagram
restricts to `G` on `B`. -/
theorem exists_mem_sheavesOfSpace_basisInclusion_comp_eq {B : Set (Opens X)}
    (hB : Opens.IsBasis B) [C.Quasicategory] (G : nerve Bᵒᵖ ⟶ C) (hG : IsBasisSheaf B G)
    (hLim : ∀ (U : Opens X) (d : nerve (posetSubBelow (· ∈ B) U)ᵒᵖ ⟶ C),
      ∃ q : simplicialLeftCone _ ⟶ C, simplicialLeftConeDiagram.app _ ≫ q = d ∧ IsLimitDiagram q) :
    ∃ F : (sheavesOfSpace X C : SSet.{u}) _⦋0⦌,
      basisInclusion B ≫ (functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) C).symm F.val = G := by
  obtain ⟨F, hF, hFG, -⟩ := exists_isSheaf_basisInclusion_comp_eq hB G hG hLim
  exact ⟨⟨functionSpaceVertexEquiv _ C F, (mem_sheavesOfSpace_vertex F).2 hF⟩,
    by rw [Equiv.symm_apply_apply]; exact hFG⟩

end

end HigherToposTheory

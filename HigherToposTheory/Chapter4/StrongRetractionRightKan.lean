module

public import HigherToposTheory.Chapter4.StrongRetractionColimit
import all HigherToposTheory.Chapter4.StrongRetractionColimit
import all HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter2.OvercategoryChange
import HigherToposTheory.Chapter4.CofinalUndercategories
import all HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import all LeanFormalizations.Quasicategories.OvercategoryOpposite
import LeanFormalizations.Quasicategories.FibrationDuality
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Right Kan extension of a strong retraction

The opposite symmetry of the walking retraction and its relative slices,
as used in HTT Remark 4.4.5.13 (April 2017, p. 307,
[PDF p. 325](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=325)).

Reversing a string of arrows interchanges the section and retraction and
fixes the inclusion of the walking idempotent. The opposite of the relative
undercategory therefore identifies with the relative overcategory. The
comparison uses the shared simplicial join reversal and preserves both the
actual indexing projection and the whole join evaluation. A colimit of the
opposite evaluation gives a limit of the original evaluation. Proposition
4.4.5.12 supplies this colimit at each vertex of the walking retract.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (Idem WalkingIdempotent WalkingIdempotentEnd)
open scoped CategoryTheory.Prod Simplicial

namespace HigherToposTheory

universe u v

noncomputable section

private def reverseIndex (n : ℕ) : Fin (n + 1) ⥤ (Fin (n + 1))ᵒᵖ where
  obj i := op i.rev
  map f := (homOfLE (Fin.rev_le_rev.mpr (leOfHom f))).op

private theorem reverseIndex_twice (n : ℕ) :
    reverseIndex n ⋙ (reverseIndex n).op ⋙ unopUnop (Fin (n + 1)) = 𝟭 _ :=
  CategoryTheory.Functor.ext Fin.rev_rev (fun _ _ _ ↦ Subsingleton.elim _ _)

private def reverseChain {D : Type u} [Category.{v} D] {n : ℕ}
    (σ : ComposableArrows D n) : ComposableArrows Dᵒᵖ n :=
  reverseIndex n ⋙ σ.op

private theorem reverseChain_twice {D : Type u} [Category.{v} D] {n : ℕ}
    (σ : ComposableArrows D n) : reverseChain (reverseChain σ) ⋙ unopUnop D = σ := by
  change (reverseIndex n ⋙ (reverseIndex n).op ⋙ unopUnop (Fin (n + 1))) ⋙ σ = σ
  rw [reverseIndex_twice]
  rfl

/-- The simplicial opposite of the ordinary nerve is the nerve of the opposite category. -/
private def nerveOppositeIso (D : Type u) [Category.{v} D] : (nerve D).op ≅ nerve Dᵒᵖ :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso
    (SSet.opObjEquiv.trans ({
      toFun := reverseChain
      invFun σ := reverseChain σ ⋙ unopUnop D
      left_inv := reverseChain_twice
      right_inv σ := by
        change (reverseIndex _ ⋙ (reverseIndex _).op ⋙ unopUnop (Fin (_ + 1))) ⋙ σ = σ
        rw [reverseIndex_twice]
        rfl
    } : ComposableArrows D d.unop.len ≃ ComposableArrows Dᵒᵖ d.unop.len))) (by
      intro a b f
      apply ConcreteCategory.hom_ext
      intro σ
      let G : Fin (b.unop.len + 1) ⥤ Fin (a.unop.len + 1) :=
        (SimplexCategory.toCat.map f.unop).toFunctor
      let G' : Fin (b.unop.len + 1) ⥤ Fin (a.unop.len + 1) :=
        (SimplexCategory.toCat.map (SimplexCategory.rev.map f.unop)).toFunctor
      change (reverseIndex b.unop.len ⋙ G'.op) ⋙ (SSet.opObjEquiv σ).op =
        (G ⋙ reverseIndex a.unop.len) ⋙ (SSet.opObjEquiv σ).op
      have h : reverseIndex b.unop.len ⋙ G'.op = G ⋙ reverseIndex a.unop.len := by
        refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        change op ((f.unop.toOrderHom i.rev.rev).rev) = op ((f.unop.toOrderHom i).rev)
        rw [Fin.rev_rev]
      exact congrArg (fun I ↦ I ⋙ (SSet.opObjEquiv σ).op) h)

private theorem nerveOppositeIso_naturality {D E : Type u} [Category.{v} D] [Category.{v} E]
    (G : D ⥤ E) :
    SSet.opFunctor.map (nerveMap G) ≫ (nerveOppositeIso E).hom =
      (nerveOppositeIso D).hom ≫ nerveMap G.op := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro σ
  rfl

private def nerveIsoOfInverse {D E : Type u} [Category.{v} D] [Category.{v} E]
    (G : D ⥤ E) (H : E ⥤ D) (h₁ : G ⋙ H = 𝟭 D) (h₂ : H ⋙ G = 𝟭 E) :
    nerve D ≅ nerve E where
  hom := nerveMap G
  inv := nerveMap H
  hom_inv_id := by
    change nerveMap (G ⋙ H) = _
    rw [h₁]
    rfl
  inv_hom_id := by
    change nerveMap (H ⋙ G) = _
    rw [h₂]
    rfl

namespace WalkingRetract

private def reverseHom {a b : WalkingRetract} (f : b ⟶ a) : a ⟶ b := by
  cases a <;> cases b
  · exact f
  · exact r
  · exact i
  · exact 𝟙 Y

/-- The opposite symmetry fixes both objects and exchanges the section and the retraction. -/
def reverse : (WalkingRetract)ᵒᵖ ⥤ WalkingRetract where
  obj a := a.unop
  map f := reverseHom f.unop
  map_id := by
    rintro ⟨a⟩
    cases a <;> rfl
  map_comp := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ f g
    change reverseHom (g.unop ≫ f.unop) = reverseHom f.unop ≫ reverseHom g.unop
    cases a <;> cases b <;> cases c
    case X.X.X =>
      generalize f.unop = f'
      generalize g.unop = g'
      rcases f' with ⟨_ | _⟩ <;> rcases g' with ⟨_ | _⟩ <;> rfl
    all_goals rfl

private theorem reverse_reverse_map {a b : WalkingRetract} (f : a ⟶ b) :
    reverse.{u}.map (reverse.{u}.map f.op).op = f := by
  cases a <;> cases b <;> rfl

private def reverseNerveIso : (nerve (WalkingRetract)ᵒᵖ : SSet.{u}) ≅ IdemPlus.{u} :=
  nerveIsoOfInverse reverse.{u} (reverse.{u}.rightOp)
    (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ f ↦ by
      change (reverse.{u}.map (reverse.{u}.map f).op).op = 𝟙 _ ≫ f ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
      exact congrArg Quiver.Hom.op (reverse_reverse_map f.unop)))
    (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ f ↦ by
      change reverse.{u}.map (reverse.{u}.map f.op).op = 𝟙 _ ≫ f ≫ 𝟙 _
      simpa only [Category.id_comp, Category.comp_id] using reverse_reverse_map f))

end WalkingRetract

open WalkingRetract (idemInclusion)

private def reverseIdem : (WalkingIdempotent.{u})ᵒᵖ ⥤ WalkingIdempotent.{u} where
  obj a := a.unop
  map f := f.unop
  map_id _ := rfl
  map_comp {a b c} f g := by
    rw [unop_comp]
    generalize f.unop = f'
    generalize g.unop = g'
    rcases f' with ⟨_ | _⟩ <;> rcases g' with ⟨_ | _⟩ <;> rfl

private def reverseIdemNerveIso : nerve (WalkingIdempotent.{u})ᵒᵖ ≅ (Idem : SSet.{u}) :=
  nerveIsoOfInverse reverseIdem.{u} reverseIdem.{u}.rightOp
    (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp [reverseIdem]))
    (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp [reverseIdem]))

/-- Reversal of the actual nerve of the walking retract. -/
def idemPlusOppositeIso : IdemPlus.{u}.op ≅ IdemPlus.{u} :=
  nerveOppositeIso WalkingRetract ≪≫ WalkingRetract.reverseNerveIso

/-- Reversal of the actual nerve of the walking idempotent. -/
def idemOppositeIso : (Idem : SSet.{u}).op ≅ (Idem : SSet.{u}) :=
  nerveOppositeIso WalkingIdempotent ≪≫ reverseIdemNerveIso

/-- Reversal preserves the inclusion at X. -/
theorem idemOppositeIso_inclusion :
    SSet.opFunctor.map idemToIdemPlus.{u} ≫ idemPlusOppositeIso.{u}.hom =
      idemOppositeIso.{u}.hom ≫ idemToIdemPlus.{u} := by
  change SSet.opFunctor.map (nerveMap idemInclusion.{u}) ≫
      (nerveOppositeIso WalkingRetract).hom ≫ nerveMap WalkingRetract.reverse =
    ((nerveOppositeIso WalkingIdempotent).hom ≫ nerveMap reverseIdem) ≫
      nerveMap idemInclusion
  rw [← Category.assoc, nerveOppositeIso_naturality, Category.assoc, Category.assoc]
  congr 1

/-- Reversal fixes the actual nerve point of each object of the walking retract. -/
theorem idemPlusOppositeIso_point (v : WalkingRetract) :
    (SSet.stdSimplex.opIso ⦋0⦌).inv ≫
      SSet.opFunctor.map (nervePoint v : (Δ[0] : SSet.{u}) ⟶ IdemPlus.{u}) ≫
        idemPlusOppositeIso.{u}.hom = nervePoint v := by
  apply SSet.yonedaEquiv.injective
  rw [← Category.assoc, SSet.yonedaEquiv_comp,
    LeanFormalizations.Quasicategories.yonedaEquiv_map_op]
  apply ComposableArrows.ext₀
  cases v <;> rfl

/-- Reversing the section edge gives the retraction edge. -/
theorem idemPlusOppositeIso_section :
    idemPlusOppositeIso.{u}.hom.app (op ⦋1⦌)
      (SSet.opObjEquiv.symm (ComposableArrows.mk₁ WalkingRetract.i.{u})) =
        ComposableArrows.mk₁ WalkingRetract.r.{u} := by
  refine ComposableArrows.ext₁ (by rfl) (by rfl) ?_
  rfl

open LeanFormalizations.Quasicategories (joinExtensions leftJoinExtensions
  joinExtensionsOpIso joinExtensionsOpIso_projection joinExtensionsOpIso_hom_app_right
  simplicialJoinOpIso simplicialJoinOpIso_naturality oppositeUnderJoinSimplexIso
  simplicialJoinUnderRightAdjunction simplicialJoinUnderRight_homEquiv_app_right yonedaEquiv_map_op)

private def opUndercategoryIso {K C : SSet.{u}} (p : K ⟶ C) :
    (simplicialUndercategory p).op ≅ simplicialOvercategory (SSet.opFunctor.map p) :=
  SSet.opFunctor.mapIso (simplicialUndercategoryIsoShared p) ≪≫ joinExtensionsOpIso p ≪≫
    (simplicialOvercategoryIsoShared _).symm

private theorem opUndercategoryIso_projection {K C : SSet.{u}} (p : K ⟶ C) :
    (opUndercategoryIso p).hom ≫ simplicialOvercategoryProjection (SSet.opFunctor.map p) =
      SSet.opFunctor.map (simplicialUndercategoryProjection p) := by
  rw [opUndercategoryIso, Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc,
    ← simplicialOvercategoryIsoShared_projection (SSet.opFunctor.map p),
    Iso.symm_hom, Iso.inv_hom_id_assoc, joinExtensionsOpIso_projection,
    Functor.mapIso_hom, ← Functor.map_comp, simplicialUndercategoryIsoShared_projection]

set_option backward.isDefEq.respectTransparency false in
private theorem joinOpIso_inv_naturality {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (SSet.opFunctor.map g ×ₘ SSet.opFunctor.map f) ≫
      (simplicialJoinOpIso X' Y').inv = (simplicialJoinOpIso X Y).inv ≫
        SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (f ×ₘ g)) := by
  apply (cancel_mono (simplicialJoinOpIso X' Y').hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    simplicialJoinOpIso_naturality, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem opUndercategoryIso_evaluate {K C T : SSet.{u}}
    (p : K ⟶ C) (x : T ⟶ simplicialUndercategory p) :
    (simplicialOvercategoryHomEquiv (SSet.opFunctor.map p) T.op
      (SSet.opFunctor.map x ≫ (opUndercategoryIso p).hom)).val =
      (simplicialJoinOpIso K T).inv ≫
        SSet.opFunctor.map (simplicialUndercategoryHomEquiv p T x).val := by
  let g := (simplicialUndercategoryHomEquiv p T x).val
  let q := SSet.opFunctor.map p
  let e := (simplicialJoinUnderRightAdjunction K.op).homEquiv T.op (Under.mk q)
  let k : (LeanFormalizations.Quasicategories.simplicialJoinUnderRight K.op).obj T.op ⟶ Under.mk q :=
    Under.homMk ((simplicialJoinOpIso K T).inv ≫ SSet.opFunctor.map g) (by
      change simplicialJoinInr T.op K.op ≫ (simplicialJoinOpIso K T).inv ≫ SSet.opFunctor.map g = q
      simp only [HigherToposTheory.simplicialJoinInr]
      rw [← LeanFormalizations.Quasicategories.simplicialJoinOpIso_inl, Category.assoc,
        Iso.hom_inv_id_assoc, ← Functor.map_comp]
      exact congrArg SSet.opFunctor.map (simplicialUndercategoryHomEquiv p T x).property)
  have hk : e k = SSet.opFunctor.map x ≫ (joinExtensionsOpIso p).hom := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro s
    apply Under.UnderMorphism.ext
    let z : SSet.stdSimplex.obj d.unop ⟶ T := SSet.yonedaEquiv.symm (SSet.opObjEquiv s)
    have hz : SSet.yonedaEquiv.symm s =
        (SSet.stdSimplex.opIso d.unop).inv ≫ SSet.opFunctor.map z := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, yonedaEquiv_map_op, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    have hx := simplicialUndercategoryHomEquiv_naturality p z x
    rw [simplicialUndercategoryHomEquiv_stdSimplex_right, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply] at hx
    rw [simplicialJoinUnderRight_homEquiv_app_right]
    change simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm s ×ₘ 𝟙 K.op) ≫
      ((simplicialJoinOpIso K T).inv ≫ SSet.opFunctor.map g) =
      ((joinExtensionsOpIso p).hom.app d ((SSet.opFunctor.map x).app d s)).right
    simp only [HigherToposTheory.simplicialJoinBifunctor]
    rw [joinExtensionsOpIso_hom_app_right, SSet.opFunctor_map]
    change _ = (oppositeUnderJoinSimplexIso K d.unop).inv ≫
      SSet.opFunctor.map ((x.app d (SSet.opObjEquiv s)).right)
    rw [hx, hz, oppositeUnderJoinSimplexIso, Iso.trans_inv, Functor.mapIso_inv,
      Functor.map_comp]
    simp only [HigherToposTheory.simplicialJoinBifunctor]
    simp only [Iso.prod_inv, Iso.refl_inv, ← Category.assoc]
    rw [show ((SSet.stdSimplex.opIso d.unop).inv ≫ SSet.opFunctor.map z) ×ₘ 𝟙 K.op =
        ((SSet.stdSimplex.opIso d.unop).inv ×ₘ 𝟙 K.op) ≫
          (SSet.opFunctor.map z ×ₘ 𝟙 K.op) by simp only [prod_comp, Category.id_comp],
      Functor.map_comp, ← SSet.opFunctor.map_id K]
    simp only [Category.assoc]
    rw [reassoc_of% joinOpIso_inv_naturality (𝟙 K) z]
  have he := simplicialOvercategoryIsoShared_homEquiv q
    (SSet.opFunctor.map x ≫ (opUndercategoryIso p).hom)
  have hh : (SSet.opFunctor.map x ≫ (opUndercategoryIso p).hom) ≫
      (simplicialOvercategoryIsoShared q).hom = e k := by
    rw [hk, opUndercategoryIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, Category.assoc, Category.assoc]
    change SSet.opFunctor.map x ≫ (SSet.opFunctor.mapIso (Iso.refl _)).hom ≫
      (joinExtensionsOpIso p).hom ≫ (simplicialOvercategoryIsoShared q).inv ≫
        (simplicialOvercategoryIsoShared q).hom = _
    rw [Iso.inv_hom_id, Category.comp_id, Functor.mapIso_refl, Iso.refl_hom, Category.id_comp]
  change (e.symm ((SSet.opFunctor.map x ≫ (opUndercategoryIso p).hom) ≫
    (simplicialOvercategoryIsoShared q).hom)).right = _ at he
  rw [hh, Equiv.symm_apply_apply] at he
  exact he.symm

private def overcategoryChangeIso {A K C D : SSet.{u}} (p : K ⟶ C) (r : A ⟶ D)
    (i : A ≅ K) (q : C ≅ D) (h : i.hom ≫ p ≫ q.hom = r) :
    simplicialOvercategory p ≅ simplicialOvercategory r where
  hom := simplicialOvercategoryChange p i.hom q.hom h
  inv := simplicialOvercategoryChange r i.inv q.inv (by
    simp [← h, Category.assoc])
  hom_inv_id := by
    apply (simplicialOvercategoryHomEquiv p _).injective
    apply Subtype.ext
    have he := simplicialOvercategoryHomEquiv_change p i.hom q.hom h
      (𝟙 (simplicialOvercategory p))
    rw [Category.id_comp] at he
    rw [simplicialOvercategoryHomEquiv_change, he]
    simp [← Category.assoc, ← Functor.map_comp, prod_comp, ← prod_id]; simp
  inv_hom_id := by
    apply (simplicialOvercategoryHomEquiv r _).injective
    apply Subtype.ext
    have he := simplicialOvercategoryHomEquiv_change (r := p) r i.inv q.inv
      (by simp [← h, Category.assoc]) (𝟙 (simplicialOvercategory r))
    rw [Category.id_comp] at he
    rw [simplicialOvercategoryHomEquiv_change, he]
    simp [← Category.assoc, ← Functor.map_comp, prod_comp, ← prod_id]; simp

/-- The actual relative undercategory v / Idem of the specified vertex. -/
abbrev strongRetractionUnderSlice (v : WalkingRetract) : SSet.{u} :=
  pullback idemToIdemPlus.{u} (simplicialUndercategoryProjection
    (nervePoint v : (Δ[0] : SSet.{u}) ⟶ IdemPlus.{u}))

/-- The left cone on the relative undercategory extends the actual slice evaluation. -/
@[expose] def strongRetractionUnderSliceCone (v : WalkingRetract) :
    simplicialJoin (Δ[0] : SSet.{u}) (strongRetractionUnderSlice.{u} v) ⟶ IdemPlus.{u} :=
  (simplicialUndercategoryHomEquiv (nervePoint v) _ (pullback.snd _ _)).val

/-- The apex of the relative cone is the original vertex. -/
@[reassoc (attr := simp)]
theorem strongRetractionUnderSliceCone_inl (v : WalkingRetract) :
    simplicialJoinInl Δ[0] (strongRetractionUnderSlice.{u} v) ≫ strongRetractionUnderSliceCone v =
      nervePoint v :=
  (simplicialUndercategoryHomEquiv _ _ _).property

/-- The base of the relative cone projects to Idem, followed by its inclusion. -/
@[reassoc (attr := simp)]
theorem strongRetractionUnderSliceCone_inr (v : WalkingRetract) :
    simplicialJoinInr Δ[0] (strongRetractionUnderSlice.{u} v) ≫ strongRetractionUnderSliceCone v =
      pullback.fst idemToIdemPlus.{u} (simplicialUndercategoryProjection (nervePoint v)) ≫
        idemToIdemPlus.{u} := by
  rw [strongRetractionUnderSliceCone, ← simplicialUndercategoryProjection_homEquiv,
    ← pullback.condition]

private def strongRetractionVertexOppositeSliceIso (v : WalkingRetract) :
    (simplicialUndercategory (nervePoint v : (Δ[0] : SSet.{u}) ⟶ IdemPlus.{u})).op ≅
      simplicialOvercategory (nervePoint v : (Δ[0] : SSet.{u}) ⟶ IdemPlus.{u}) :=
  opUndercategoryIso (nervePoint v) ≪≫
    overcategoryChangeIso (SSet.opFunctor.map (nervePoint v)) (nervePoint v)
      (SSet.stdSimplex.opIso ⦋0⦌).symm idemPlusOppositeIso.{u} (idemPlusOppositeIso_point v)

private theorem strongRetractionVertexOppositeSliceIso_projection (v : WalkingRetract) :
    (strongRetractionVertexOppositeSliceIso.{u} v).hom ≫
      simplicialOvercategoryProjection (nervePoint v) =
      SSet.opFunctor.map (simplicialUndercategoryProjection (nervePoint v)) ≫
        idemPlusOppositeIso.{u}.hom := by
  simp only [strongRetractionVertexOppositeSliceIso, Iso.trans_hom, Category.assoc]
  rw [overcategoryChangeIso, simplicialOvercategoryChange_projection,
    ← Category.assoc, opUndercategoryIso_projection]

private theorem strongRetractionOppositeRelativeSlice_isPullback (v : WalkingRetract) :
    IsPullback
      (SSet.opFunctor.map (pullback.fst idemToIdemPlus.{u}
        (simplicialUndercategoryProjection (nervePoint v))) ≫ idemOppositeIso.{u}.hom)
      (SSet.opFunctor.map (pullback.snd idemToIdemPlus.{u}
        (simplicialUndercategoryProjection (nervePoint v))) ≫
          (strongRetractionVertexOppositeSliceIso.{u} v).hom)
      idemToIdemPlus.{u} (simplicialOvercategoryProjection (nervePoint v)) := by
  let : PreservesLimits SSet.opFunctor.{u} :=
    SSet.opEquivalence.{u}.symm.toAdjunction.rightAdjoint_preservesLimits
  have h := SSet.opFunctor.{u}.map_isPullback (IsPullback.of_hasPullback idemToIdemPlus.{u}
    (simplicialUndercategoryProjection (nervePoint v)))
  refine h.of_iso (Iso.refl _) idemOppositeIso.{u} (strongRetractionVertexOppositeSliceIso v)
    idemPlusOppositeIso.{u} ?_ ?_ idemOppositeIso_inclusion ?_
  · simp only [Iso.refl_hom, Category.id_comp]
  · simp only [Iso.refl_hom, Category.id_comp]
  · exact (strongRetractionVertexOppositeSliceIso_projection v).symm

/-- Opposite duality identifies the actual undercategory pullback with the
overcategory pullback after reversing the walking retract. -/
def strongRetractionOppositeRelativeSlice (v : WalkingRetract) :
    (strongRetractionUnderSlice.{u} v).op ≅
      pullback idemToIdemPlus.{u} (simplicialOvercategoryProjection (nervePoint v)) :=
  (strongRetractionOppositeRelativeSlice_isPullback.{u} v).isoPullback

/-- The comparison respects the actual projection to the indexing idempotent. -/
theorem strongRetractionOppositeRelativeSlice_fst (v : WalkingRetract) :
    (strongRetractionOppositeRelativeSlice.{u} v).hom ≫ pullback.fst _ _ =
      SSet.opFunctor.map (pullback.fst idemToIdemPlus.{u}
        (simplicialUndercategoryProjection (nervePoint v))) ≫ idemOppositeIso.{u}.hom :=
  (strongRetractionOppositeRelativeSlice_isPullback.{u} v).isoPullback_hom_fst

private theorem strongRetractionOppositeRelativeSlice_snd (v : WalkingRetract) :
    (strongRetractionOppositeRelativeSlice.{u} v).hom ≫ pullback.snd _ _ =
      SSet.opFunctor.map (pullback.snd idemToIdemPlus.{u}
        (simplicialUndercategoryProjection (nervePoint v))) ≫
        (strongRetractionVertexOppositeSliceIso.{u} v).hom :=
  (strongRetractionOppositeRelativeSlice_isPullback.{u} v).isoPullback_hom_snd

/-- After reversing the walking retract, the relative overcategory evaluation
is the opposite of the actual relative undercategory cone. -/
theorem strongRetractionOppositeRelativeSlice_evaluation (v : WalkingRetract) :
    simplicialJoinBifunctor.map ((strongRetractionOppositeRelativeSlice.{u} v).hom ×ₘ
      𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialOvercategoryHomEquiv (nervePoint v) _ (pullback.snd _ _)).val =
      simplicialJoinBifunctor.map
        (𝟙 (strongRetractionUnderSlice.{u} v).op ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
        (simplicialJoinOpIso (Δ[0] : SSet.{u}) (strongRetractionUnderSlice.{u} v)).inv ≫
        SSet.opFunctor.map (strongRetractionUnderSliceCone v) ≫ idemPlusOppositeIso.{u}.hom := by
  rw [← simplicialOvercategoryHomEquiv_naturality, strongRetractionOppositeRelativeSlice_snd,
    strongRetractionVertexOppositeSliceIso, Iso.trans_hom, ← Category.assoc (SSet.opFunctor.map _),
    overcategoryChangeIso, simplicialOvercategoryHomEquiv_change, opUndercategoryIso_evaluate]
  rfl

private def oppositeLeftCone {K C : SSet.{u}} (g : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) :
    simplicialJoin K.op (Δ[0] : SSet.{u}) ⟶ C.op :=
  simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
    (simplicialJoinOpIso (Δ[0] : SSet.{u}) K).inv ≫ SSet.opFunctor.map g

private theorem oppositeLeftCone_restrict {K C : SSet.{u}}
    (g : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) :
    simplicialJoinInl K.op Δ[0] ≫ oppositeLeftCone g =
      SSet.opFunctor.map (simplicialJoinInr Δ[0] K ≫ g) := by
  rw [oppositeLeftCone, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
  simp only [HigherToposTheory.simplicialJoinInl, HigherToposTheory.simplicialJoinInr]
  change (LeanFormalizations.Quasicategories.simplicialJoinInl K.op (Δ[0] : SSet.{u}).op) ≫
    (simplicialJoinOpIso (Δ[0] : SSet.{u}) K).inv ≫
      SSet.opFunctor.map (show LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C from g) = _
  rw [← LeanFormalizations.Quasicategories.simplicialJoinOpIso_inr, Category.assoc,
    Iso.hom_inv_id_assoc, ← Functor.map_comp]
  rfl

private theorem colimitCocone_of_isColimitDiagram {K C : SSet.{u}} (p : K ⟶ C)
    (g : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (h : simplicialJoinInl K Δ[0] ≫ g = p)
    (hg : IsColimitDiagram g) (c : (joinExtensions p) _⦋0⦌) (hc : c.right = g) :
    LeanFormalizations.Quasicategories.IsColimitCocone p c := by
  subst p
  let v := (simplicialUndercategoryVertexEquiv _).symm ⟨g, rfl⟩
  have hv := (isInfinityColimit_iff_isColimitCocone _ v).1 hg
  convert hv using 1
  apply Under.UnderMorphism.ext
  rw [hc, simplicialUndercategoryIsoShared, Iso.refl_hom]
  let t := (simplicialUndercategoryHomEquiv (simplicialJoinInl K Δ[0] ≫ g) Δ[0]).symm ⟨g, rfl⟩
  simp only [NatTrans.id_app]
  change g = (SSet.yonedaEquiv t).right
  rw [← simplicialUndercategoryHomEquiv_stdSimplex_right, Equiv.apply_symm_apply]

private theorem limitCone_of_colimit_opposite {K C : SSet.{u}}
    (g : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) (hg : IsColimitDiagram (oppositeLeftCone g)) :
    IsLimitDiagram g := by
  let p := simplicialJoinInr Δ[0] K ≫ g
  let t := (simplicialOvercategoryHomEquiv p Δ[0]).symm ⟨g, rfl⟩
  let v := SSet.yonedaEquiv t
  let w := (simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) v
  let e := (simplicialJoinUnderRightAdjunction K).homEquiv Δ[0] (Under.mk p)
  have hw : w.right = g := by
    have he := simplicialOvercategoryIsoShared_homEquiv p t
    change (e.symm (t ≫ (simplicialOvercategoryIsoShared p).hom)).right = _ at he
    rw [Equiv.apply_symm_apply] at he
    have ha := simplicialJoinUnderRight_homEquiv_app_right
      (e.symm (t ≫ (simplicialOvercategoryIsoShared p).hom)) (op ⦋0⦌)
      (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at ha
    change w.right = _ at ha
    rw [← prod_id] at ha
    rw [LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id
      ((Δ[0] : SSet.{u}), K)] at ha
    exact ha.trans ((Category.id_comp _).trans he)
  let j := LeanFormalizations.Quasicategories.leftJoinExtensionsOpIso p
  let c := j.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm w)
  have hc : c.right = oppositeLeftCone g := by
    change (LeanFormalizations.Quasicategories.oppositeJoinSimplexIso K ⦋0⦌).inv ≫
      SSet.opFunctor.map (SSet.opObjEquiv (SSet.opObjEquiv.symm w)).right = _
    rw [Equiv.apply_symm_apply, hw, LeanFormalizations.Quasicategories.oppositeJoinSimplexIso,
      Iso.trans_inv, Functor.mapIso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc]
    rfl
  have h₁ := colimitCocone_of_isColimitDiagram _ _ (oppositeLeftCone_restrict g) hg c hc
  have h₂ := LeanFormalizations.Quasicategories.IsFinal.map_iso h₁
    (SSet.opFunctor.mapIso j.symm)
  have h₃ := LeanFormalizations.Quasicategories.IsFinal.map_iso h₂
    (SSet.opFunctorCompOpFunctorIso.app (leftJoinExtensions p))
  change IsInfinityLimit p v
  apply (isInfinityLimit_iff_isLimitCone p v).2
  change LeanFormalizations.Quasicategories.IsFinal (leftJoinExtensions p) w
  have hw' : ((SSet.opFunctorCompOpFunctorIso.app (leftJoinExtensions p)).hom.app (op ⦋0⦌))
      ((SSet.opFunctor.mapIso j.symm).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm c)) = w := by
    rw [Functor.mapIso_hom, SSet.opFunctor_map, Equiv.apply_symm_apply, Iso.symm_hom]
    change SSet.opObjEquiv (j.inv.app (op ⦋0⦌) c) = w
    rw [show j.inv.app (op ⦋0⦌) c = SSet.opObjEquiv.symm w from
      ConcreteCategory.congr_hom (congr_app j.hom_inv_id (op ⦋0⦌)) _, Equiv.apply_symm_apply]
  rwa [hw'] at h₃

private theorem isColimitDiagram_precomp_iso {K L C : SSet.{u}} [C.Quasicategory]
    (e : K ≅ L) (g : simplicialJoin L (Δ[0] : SSet.{u}) ⟶ C) (h : IsColimitDiagram g) :
    IsColimitDiagram (simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ g) := by
  let p := simplicialJoinInl L Δ[0] ≫ g
  let t := (simplicialUndercategoryHomEquiv p Δ[0]).symm ⟨g, rfl⟩
  let c := SSet.yonedaEquiv t
  let f := simplicialUndercategoryChange (r := e.hom ≫ p) p e.hom (𝟙 C) (by simp)
  have hc := ((isCofinal_of_isIso e.hom).isInitial_simplicialUndercategoryRestrict_iff p c).1 h
  change IsInfinityColimit (e.hom ≫ p) (f.app (op ⦋0⦌) c) at hc
  rw [← SSet.yonedaEquiv_comp] at hc
  have h' := (isInfinityColimit_iff_isColimitDiagram _ _).1 hc
  simp only [simplicialUndercategoryVertexEquiv, Equiv.trans_apply, Equiv.symm_apply_apply] at h'
  have ht : (simplicialUndercategoryHomEquiv p Δ[0] t).val = g := by
    rw [show t = (simplicialUndercategoryHomEquiv p Δ[0]).symm ⟨g, rfl⟩ from rfl,
      Equiv.apply_symm_apply]
  rw [simplicialUndercategoryHomEquiv_change, ht, Category.comp_id] at h'
  exact h'

/-- Opposite transport of the pointwise left Kan comparison for the actual
inclusion of the walking idempotent. -/
theorem strongRetraction_isRightKanExtension_of_opposite {C : SSet.{u}} [C.op.Quasicategory]
    (F : IdemPlus.{u} ⟶ C) (v : WalkingRetract)
    (h : IsColimitDiagram
      ((simplicialOvercategoryHomEquiv (nervePoint v) _ (pullback.snd idemToIdemPlus.{u}
        (simplicialOvercategoryProjection (nervePoint v)))).val ≫
          idemPlusOppositeIso.{u}.inv ≫ SSet.opFunctor.map F)) :
    IsLimitDiagram (strongRetractionUnderSliceCone v ≫ F) := by
  apply limitCone_of_colimit_opposite
  have h' := isColimitDiagram_precomp_iso (strongRetractionOppositeRelativeSlice v) _ h
  rw [← Category.assoc, strongRetractionOppositeRelativeSlice_evaluation] at h'
  let m : simplicialJoin (strongRetractionUnderSlice.{u} v).op (Δ[0] : SSet.{u}) ⟶
      simplicialJoin (strongRetractionUnderSlice.{u} v).op (Δ[0] : SSet.{u}).op :=
    simplicialJoinBifunctor.map (𝟙 _ ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv)
  let n : simplicialJoin (strongRetractionUnderSlice.{u} v).op (Δ[0] : SSet.{u}).op ⟶
      (simplicialJoin (Δ[0] : SSet.{u}) (strongRetractionUnderSlice.{u} v)).op :=
    (simplicialJoinOpIso _ _).inv
  let g := SSet.opFunctor.map (strongRetractionUnderSliceCone v)
  have he : (m ≫ n ≫ g ≫ idemPlusOppositeIso.{u}.hom) ≫
      idemPlusOppositeIso.{u}.inv ≫ SSet.opFunctor.map F =
        m ≫ n ≫ g ≫ SSet.opFunctor.map F := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  change IsColimitDiagram ((m ≫ n ≫ g ≫ idemPlusOppositeIso.{u}.hom) ≫
    idemPlusOppositeIso.{u}.inv ≫ SSet.opFunctor.map F) at h'
  rw [he] at h'
  change IsColimitDiagram (m ≫ n ≫ SSet.opFunctor.map (strongRetractionUnderSliceCone v ≫ F))
  rw [show SSet.opFunctor.map (strongRetractionUnderSliceCone v ≫ F) =
    g ≫ SSet.opFunctor.map F from SSet.opFunctor.map_comp _ _]
  exact h'

/-- HTT Remark 4.4.5.13. Every strong retraction diagram is a right Kan
extension of its restriction to the walking idempotent. Its actual relative
undercategory evaluation cone is limiting at every vertex. -/
theorem strongRetraction_isRightKanExtension {C : SSet.{u}} [C.Quasicategory]
    (F : IdemPlus.{u} ⟶ C) (v : WalkingRetract) :
    IsLimitDiagram (strongRetractionUnderSliceCone v ≫ F) := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  exact strongRetraction_isRightKanExtension_of_opposite F v
    (strongRetraction_isLeftKanExtension (idemPlusOppositeIso.{u}.inv ≫ SSet.opFunctor.map F) v)

end

end HigherToposTheory

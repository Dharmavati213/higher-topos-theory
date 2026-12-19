module

public import HigherToposTheory.Chapter4.Cofinality

import HigherToposTheory.Chapter2.ContravariantModelStructure
import LeanFormalizations.Quasicategories.FilteredColimitMonoLifting
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Filtered colimits of right anodyne maps

[HTT Corollary 4.1.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=248),
April 2017, printed p. 230.

We use the small-object factorization for right horns and prove that its iterated
cell-attachment functor preserves filtered colimits. For a right anodyne input, the
right fibration in this factorization is cofinal, hence a trivial Kan fibration by
Corollary 4.1.1.11. Trivial Kan fibrations and monomorphisms are both stable under
filtered colimits. Proposition 4.1.1.3 then identifies the resulting cofinal
monomorphism as right anodyne.
-/

open CategoryTheory Limits Opposite

universe u v w

namespace HigherToposTheory

section ArrowColimits

variable {C : Type v} [Category.{u} C] [HasColimitsOfSize.{u, u} C]
  {J : Type u} [SmallCategory J] [IsFiltered J]

private theorem arrow_hom_exists_of_isColimit {D : J ⥤ Arrow C} {c : Cocone D}
    (hc : IsColimit c) {f : Arrow C} [IsFinitelyPresentable.{u} f.left]
    [IsFinitelyPresentable.{u} f.right] (s : f ⟶ c.pt) :
    ∃ (j : J) (q : f ⟶ D.obj j), q ≫ c.ι.app j = s := by
  -- Represent both components at a common stage, then advance until the square commutes.
  let hleft := isColimitOfPreserves Arrow.leftFunc hc
  let hright := isColimitOfPreserves Arrow.rightFunc hc
  obtain ⟨i, a, ha⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hleft s.left
  obtain ⟨j, b, hb⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hright s.right
  let k := IsFiltered.max i j
  let a' := a ≫ (D.map (IsFiltered.leftToMax i j)).left
  let b' := b ≫ (D.map (IsFiltered.rightToMax i j)).right
  have ha' : a' ≫ (c.ι.app k).left = s.left := by
    dsimp [a', k]
    rw [Category.assoc, ← Arrow.comp_left, c.w]
    exact ha
  have hb' : b' ≫ (c.ι.app k).right = s.right := by
    dsimp [b', k]
    rw [Category.assoc, ← Arrow.comp_right, c.w]
    exact hb
  have eq : (f.hom ≫ b') ≫ (c.ι.app k).right =
      (a' ≫ (D.obj k).hom) ≫ (c.ι.app k).right := by
    have hw : (c.ι.app k).left ≫ c.pt.hom = (D.obj k).hom ≫ (c.ι.app k).right :=
      (c.ι.app k).w
    rw [Category.assoc, hb', Category.assoc, ← hw, ← Category.assoc, ha']
    exact s.w.symm
  obtain ⟨l, e, he⟩ := (Types.FilteredColimit.isColimit_eq_iff'
    (isColimitOfPreserves (coyoneda.obj (op f.left)) hright) (f.hom ≫ b')
      (a' ≫ (D.obj k).hom)).mp eq
  change (f.hom ≫ b') ≫ (D.map e).right = (a' ≫ (D.obj k).hom) ≫ (D.map e).right at he
  refine ⟨l, Arrow.homMk (a' ≫ (D.map e).left) (b' ≫ (D.map e).right) ?_, ?_⟩
  · simpa only [Category.assoc, Arrow.w] using he.symm
  · ext
    · change (a' ≫ (D.map e).left) ≫ (c.ι.app l).left = s.left
      rwa [Category.assoc, ← Arrow.comp_left, c.w]
    · change (b' ≫ (D.map e).right) ≫ (c.ι.app l).right = s.right
      rwa [Category.assoc, ← Arrow.comp_right, c.w]

private theorem arrow_isFinitelyPresentable (f : Arrow C) [IsFinitelyPresentable.{u} f.left]
    [IsFinitelyPresentable.{u} f.right] : IsFinitelyPresentable.{u} f := by
  apply isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.mpr
  constructor
  intro J _ _
  constructor
  intro D
  constructor
  intro c hc
  refine ⟨Types.FilteredColimit.isColimitOf' _ _ (fun s ↦ ?_) (fun j a b h ↦ ?_)⟩
  · obtain ⟨j, q, hq⟩ := arrow_hom_exists_of_isColimit hc s
    exact ⟨j, q, hq.symm⟩
  · change a ≫ c.ι.app j = b ≫ c.ι.app j at h
    have hleft := isColimitOfPreserves (coyoneda.obj (op f.left))
      (isColimitOfPreserves Arrow.leftFunc hc)
    have hright := isColimitOfPreserves (coyoneda.obj (op f.right))
      (isColimitOfPreserves Arrow.rightFunc hc)
    obtain ⟨k, e, he⟩ := (Types.FilteredColimit.isColimit_eq_iff' hleft a.left b.left).mp
      (congrArg Arrow.Hom.left h)
    obtain ⟨l, g, hg⟩ := (Types.FilteredColimit.isColimit_eq_iff' hright
      (a ≫ D.map e).right (b ≫ D.map e).right).mp (by
        change (a ≫ D.map e).right ≫ (c.ι.app k).right =
          (b ≫ D.map e).right ≫ (c.ι.app k).right
        simpa only [← Arrow.comp_right, Category.assoc, c.w] using congrArg Arrow.Hom.right h)
    refine ⟨l, e ≫ g, ?_⟩
    change a ≫ D.map (e ≫ g) = b ≫ D.map (e ≫ g)
    rw [Functor.map_comp, ← Category.assoc, ← Category.assoc]
    ext
    · change (a.left ≫ (D.map e).left) ≫ (D.map g).left =
        (b.left ≫ (D.map e).left) ≫ (D.map g).left
      exact congrArg (· ≫ (D.map g).left) he
    · exact hg

end ArrowColimits

section CellAttachment

open CategoryTheory.SmallObject

variable {C : Type v} [Category.{u} C] [HasColimitsOfSize.{u, u} C]
  {I : Type w} {A B : I → C} (f : ∀ i, A i ⟶ B i)
  [∀ {X S : C} (p : X ⟶ S), HasColimitsOfShape (Discrete (FunctorObjIndex f p)) C]
  {J : Type u} [SmallCategory J] [IsFiltered J]

private noncomputable def cell {p : Arrow C} {i : I} (s : Arrow.mk (f i) ⟶ p) :
    B i ⟶ functorObj f p.hom :=
  Sigma.ι (functorObjTgtFamily f p.hom) ⟨i, s.left, s.right, s.w⟩ ≫ ρFunctorObj f p.hom

@[reassoc]
private theorem cell_naturality {p q : Arrow C} {i : I} (s : Arrow.mk (f i) ⟶ p)
    (m : p ⟶ q) : cell f s ≫ functorMap f m = cell f (s ≫ m) := by
  simp [cell, functorMap, ι_functorMapTgt_assoc f m i s.left s.right s.w _ rfl _ rfl]

@[reassoc]
private theorem cell_boundary {p : Arrow C} {i : I} (s : Arrow.mk (f i) ⟶ p) :
    f i ≫ cell f s = s.left ≫ ιFunctorObj f p.hom :=
  FunctorObjIndex.comm f p.hom ⟨i, s.left, s.right, s.w⟩

set_option backward.isDefEq.respectTransparency false in
private theorem preservesColimit_cellAttachment [∀ i, IsFinitelyPresentable.{u} (A i)]
    [∀ i, IsFinitelyPresentable.{u} (B i)] (D : J ⥤ Arrow C) :
    PreservesColimit D (SmallObject.functor f) := by
  constructor
  intro c hc
  refine ⟨Comma.fstSndJointlyReflectColimit (L := 𝟭 C) (R := 𝟭 C) ?_ ?_⟩
  · let hleft := isColimitOfPreserves Arrow.leftFunc hc
    let hA (i : I) : IsFinitelyPresentable.{u} (Arrow.mk (f i)).left :=
      ‹∀ i, IsFinitelyPresentable (A i)› i
    let hB (i : I) : IsFinitelyPresentable.{u} (Arrow.mk (f i)).right :=
      ‹∀ i, IsFinitelyPresentable (B i)› i
    have homColimit (i : I) : IsColimit ((coyoneda.obj (op (Arrow.mk (f i)))).mapCocone c) := by
      let := hA i
      let := hB i
      let := arrow_isFinitelyPresentable (Arrow.mk (f i))
      let := isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.mp
        (show IsFinitelyPresentable.{u} (Arrow.mk (f i)) from inferInstance)
      exact isColimitOfPreserves _ hc
    let F := D ⋙ SmallObject.functor f ⋙ Arrow.leftFunc
    change IsColimit ((SmallObject.functor f ⋙ Arrow.leftFunc).mapCocone c)
    let leftCocone (s : Cocone F) : Cocone (D ⋙ Arrow.leftFunc) :=
      ⟨s.pt, Functor.whiskerLeft D (Functor.whiskerRight (ε f) Arrow.leftFunc) ≫ s.ι⟩
    have left_fac (s : Cocone F) (j : J) :
        (c.ι.app j).left ≫ hleft.desc (leftCocone s) =
          ιFunctorObj f (D.obj j).hom ≫ s.ι.app j := hleft.fac (leftCocone s) j
    let cellCocone (s : Cocone F) (i : I) : Cocone (D ⋙ coyoneda.obj (op (Arrow.mk (f i)))) :=
      ⟨B i ⟶ s.pt, { app := fun j ↦ TypeCat.ofHom (fun t ↦ cell f (i := i) t ≫ s.ι.app j)
                     naturality := fun j j' e ↦ by
                       ext t
                       change cell f (t ≫ D.map e) ≫ s.ι.app j' = cell f t ≫ s.ι.app j
                       rw [← cell_naturality_assoc]
                       exact congrArg (cell f t ≫ ·) (s.w e) }⟩
    -- Each cell in the colimit arrow has the compatible image prescribed at the stages.
    let liftCell (s : Cocone F) (i : I) := (homColimit i).desc (cellCocone s i)
    have liftCell_fac (s : Cocone F) {i : I} {j : J} (t : Arrow.mk (f i) ⟶ D.obj j) :
        liftCell s i (t ≫ c.ι.app j) = cell f t ≫ s.ι.app j :=
      ConcreteCategory.congr_hom ((homColimit i).fac (cellCocone s i) j) t
    let lift (s : Cocone F) : functorObj f c.pt.hom ⟶ s.pt :=
      pushout.desc (hleft.desc (leftCocone s)) (Sigma.desc (fun x ↦
        liftCell s x.i (Arrow.homMk x.t x.b x.w))) (by
          ext x
          rcases x with ⟨i, t, b, w⟩
          let p : Arrow.mk (f i) ⟶ c.pt := Arrow.homMk t b w
          let := hA i
          let := hB i
          obtain ⟨j, q, hq⟩ := arrow_hom_exists_of_isColimit hc p
          simp only [Sigma.ι_comp_desc_assoc, Sigma.ι_map_assoc, Sigma.ι_comp_desc]
          change p.left ≫ hleft.desc (leftCocone s) = f i ≫ liftCell s i p
          rw [← hq, liftCell_fac, cell_boundary_assoc]
          change (q.left ≫ (c.ι.app j).left) ≫ hleft.desc (leftCocone s) =
            q.left ≫ ιFunctorObj f (D.obj j).hom ≫ s.ι.app j
          rw [Category.assoc, left_fac])
    refine { desc := lift, fac := ?_, uniq := ?_ }
    · intro s j
      change functorMap f (c.ι.app j) ≫ lift s = s.ι.app j
      apply pushout.hom_ext
      · change ιFunctorObj f (D.obj j).hom ≫ functorMap f (c.ι.app j) ≫ lift s = _
        rw [ιFunctorObj_naturality_assoc]
        change (c.ι.app j).left ≫ pushout.inl _ _ ≫ pushout.desc _ _ _ = _
        rw [pushout.inl_desc, left_fac]
      · ext x
        rcases x with ⟨i, t, b, w⟩
        let q : Arrow.mk (f i) ⟶ D.obj j := Arrow.homMk t b w
        have eq : cell f q ≫ functorMap f (c.ι.app j) ≫ lift s = cell f q ≫ s.ι.app j := by
          rw [cell_naturality_assoc]
          change (Sigma.ι _ _ ≫ pushout.inr _ _) ≫ pushout.desc _ _ _ = _
          rw [Category.assoc, pushout.inr_desc, Sigma.ι_comp_desc]
          exact liftCell_fac s q
        simpa only [cell, q, Arrow.homMk_left, Arrow.homMk_right, Category.assoc] using! eq
    · intro s m hm
      have hstage (j : J) : functorMap f (c.ι.app j) ≫ m = s.ι.app j := hm j
      apply pushout.hom_ext
      · change ιFunctorObj f c.pt.hom ≫ m = pushout.inl _ _ ≫ pushout.desc _ _ _
        rw [pushout.inl_desc]
        apply hleft.hom_ext
        intro j
        change (c.ι.app j).left ≫ ιFunctorObj f c.pt.hom ≫ m = _
        rw [← ιFunctorObj_naturality_assoc, hstage]
        exact (left_fac s j).symm
      · ext x
        rcases x with ⟨i, t, b, w⟩
        let p : Arrow.mk (f i) ⟶ c.pt := Arrow.homMk t b w
        let := hA i
        let := hB i
        obtain ⟨j, q, hq⟩ := arrow_hom_exists_of_isColimit hc p
        have eval : cell f p ≫ lift s = liftCell s i p := by
          change (Sigma.ι (functorObjTgtFamily f c.pt.hom) ⟨i, t, b, w⟩ ≫
            pushout.inr _ _) ≫ pushout.desc _ _ _ = _
          rw [Category.assoc, pushout.inr_desc, Sigma.ι_comp_desc]
        have eq : cell f p ≫ m = cell f p ≫ lift s := by
          rw [eval, ← hq, ← cell_naturality_assoc, hstage, liftCell_fac]
        simpa only [cell, p, Arrow.homMk_left, Arrow.homMk_right, Category.assoc] using! eq
  · change IsColimit (Arrow.rightFunc.mapCocone c)
    exact isColimitOfPreserves Arrow.rightFunc hc

end CellAttachment

section Iteration

open CategoryTheory.SmallObject

variable {C : Type v} [Category.{u} C] [HasColimitsOfSize.{u, u} C]
  {J K : Type u} [SmallCategory J]

private theorem preservesColimit_colimit_functors [SmallCategory K] (D : J ⥤ C)
    (F : K ⥤ C ⥤ C) (h : ∀ k, PreservesColimit D (F.obj k)) :
    PreservesColimit D (colimit F) := by
  let : PreservesColimit D F.flip := preservesColimit_of_evaluation F.flip D h
  let : PreservesColimit D (F.flip ⋙ colim) := inferInstance
  exact preservesColimit_of_natIso D (colimitFlipIsoCompColim F.flip).symm

private theorem preservesColimit_iteration [LinearOrder K] [OrderBot K]
    [SuccOrder K] [WellFoundedLT K] (D : J ⥤ C) {F : C ⥤ C} (ε : 𝟭 C ⟶ F)
    (hF : ∀ G : J ⥤ C, PreservesColimit G F) :
    PreservesColimit D ((SuccStruct.ofNatTrans ε).iteration K) := by
  let Φ := SuccStruct.ofNatTrans ε
  have h (k : K) : PreservesColimit D ((Φ.iterationFunctor K).obj k) := by
    induction k using SuccOrder.limitRecOn with
    | isMin k hk =>
      rw [show k = ⊥ from le_antisymm (hk bot_le) bot_le]
      let : PreservesColimit D Φ.X₀ := inferInstanceAs (PreservesColimit D (𝟭 C))
      exact preservesColimit_of_natIso D (Φ.iterationFunctorObjBotIso K).symm
    | succ k hk ih =>
      let := ih
      let := hF (D ⋙ (Φ.iterationFunctor K).obj k)
      have inst : PreservesColimit D (Φ.succ ((Φ.iterationFunctor K).obj k)) :=
        inferInstanceAs (PreservesColimit D (((Φ.iterationFunctor K).obj k) ⋙ F))
      exact preservesColimit_of_natIso D (Φ.iterationFunctorObjSuccIso k hk).symm
    | isSuccLimit k hk ih =>
      let G := (Set.principalSegIio k).monotone.functor ⋙ Φ.iterationFunctor K
      let c := (Set.principalSegIio k).cocone (Φ.iterationFunctor K)
      let hc := (Φ.iterationFunctor K).isColimitOfIsWellOrderContinuous k hk
      let := preservesColimit_colimit_functors D G (fun j ↦ ih j.1 j.2)
      exact preservesColimit_of_natIso D (colimit.isoColimitCocone ⟨c, hc⟩)
  exact preservesColimit_colimit_functors D _ h

end Iteration

section RightAnodyne

open CategoryTheory.SmallObject MorphismProperty SSet
open scoped Simplicial

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

private def rightHorns : MorphismProperty SSet.{u} :=
  .ofHoms (fun i : Σ n : ℕ, {j : Fin (n + 2) // 0 < j} ↦ (horn (i.1 + 1) i.2.val).ι)

private theorem rightHorns_rlp {X Y : SSet.{u}} (f : X ⟶ Y) :
    rightHorns.rlp f ↔ IsRightFibration f := by
  constructor
  · intro h n i hi
    exact h _ ⟨(⟨n, ⟨i, hi⟩⟩ : Σ m : ℕ, {j : Fin (m + 2) // 0 < j})⟩
  · intro h
    rintro _ _ _ ⟨⟨n, i, hi⟩⟩
    exact h n i hi

private instance : rightHorns.{u}.IsCardinalForSmallObjectArgument Cardinal.aleph0.{u} where
  isSmall := isSmall_ofHoms _
  preservesColimit f hf _ _ := by
    obtain ⟨⟨n, i, hi⟩⟩ := hf
    infer_instance

private theorem preservesColimit_rightHornIteration {J : Type u} [SmallCategory J]
    [IsFiltered J] (D : J ⥤ Arrow SSet.{u}) :
    PreservesColimit D (iteration rightHorns.{u} Cardinal.aleph0.{u}) := by
  let := SmallObject.hasColimitsOfShape_discrete rightHorns.{u} Cardinal.aleph0.{u}
  have h (i : rightHorns.{u}.toSet) : i.1.left.Finite ∧ i.1.right.Finite := by
    rcases i with ⟨⟨A, B, f⟩, hf⟩
    change rightHorns f at hf
    obtain ⟨⟨n, j, hj⟩⟩ := hf
    change (Λ[n + 1, j] : SSet.{u}).Finite ∧ (Δ[n + 1] : SSet.{u}).Finite
    exact ⟨inferInstance, inferInstance⟩
  let : ∀ i : rightHorns.{u}.toSet, IsFinitelyPresentable.{u} i.1.left := fun i ↦ by
    let := (h i).1
    infer_instance
  let : ∀ i : rightHorns.{u}.toSet, IsFinitelyPresentable.{u} i.1.right := fun i ↦ by
    let := (h i).2
    infer_instance
  exact preservesColimit_iteration D (ε rightHorns.{u}.homFamily)
    (preservesColimit_cellAttachment rightHorns.{u}.homFamily)

private theorem trivialKanFibrations_of_arrowColimit {J : Type u} [SmallCategory J]
    [IsFiltered J] {D : J ⥤ Arrow SSet.{u}} {c : Cocone D} (hc : IsColimit c)
    (h : ∀ j, trivialKanFibrations (D.obj j).hom) : trivialKanFibrations c.pt.hom := by
  -- The chosen colimit of the component maps presents the specified arrow colimit.
  let f := Functor.whiskerLeft D Arrow.leftToRight
  let hleft := isColimitOfPreserves Arrow.leftFunc hc
  let hright := isColimitOfPreserves Arrow.rightFunc hc
  let e₁ := colimit.isoColimitCocone ⟨Arrow.leftFunc.mapCocone c, hleft⟩
  let e₂ := colimit.isoColimitCocone ⟨Arrow.rightFunc.mapCocone c, hright⟩
  have w : e₁.hom ≫ c.pt.hom = colimMap f ≫ e₂.hom := by
    apply colimit.hom_ext
    intro j
    simp only [e₁, e₂, colimit.isoColimitCocone_ι_hom_assoc, ι_colimMap_assoc,
      colimit.isoColimitCocone_ι_hom]
    exact (c.ι.app j).w
  change SSet.modelCategoryQuillen.I.rlp c.pt.hom
  rw [← SSet.rlp_monomorphisms]
  have H : ∀ j, (monomorphisms SSet.{u}).rlp (f.app j) := fun j ↦ by
    rw [SSet.rlp_monomorphisms]
    exact h j
  exact ((monomorphisms SSet.{u}).rlp.arrow_iso_iff
    (Arrow.isoMk (f := Arrow.mk (colimMap f)) (g := c.pt) e₁ e₂ w)).1
    (SSet.rlp_monomorphisms_colimitMap_of_filtered f H)

private theorem rightHornFactorization {X Y : SSet.{u}} (f : X ⟶ Y) :
    IsRightAnodyne (ιObj rightHorns.{u} Cardinal.aleph0.{u} f) ∧
      IsRightFibration (πObj rightHorns.{u} Cardinal.aleph0.{u} f) := by
  refine ⟨?_, (rightHorns_rlp _).1 (rlp_πObj rightHorns.{u} Cardinal.aleph0.{u} f)⟩
  intro A B p hp
  exact llp_rlp_ιObj rightHorns.{u} Cardinal.aleph0.{u} f p ((rightHorns_rlp p).2 hp)

/-- [HTT Corollary 4.1.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=248).
The colimit of a filtered diagram of right anodyne arrows of simplicial sets is right anodyne. -/
public theorem isRightAnodyne_of_isColimit_of_filtered {J : Type u} [SmallCategory J]
    [IsFiltered J] {D : J ⥤ Arrow SSet.{u}} {c : Cocone D} (hc : IsColimit c)
    (h : ∀ j, IsRightAnodyne (D.obj j).hom) : IsRightAnodyne c.pt.hom := by
  let T := iteration rightHorns.{u} Cardinal.aleph0.{u}
  let := preservesColimit_rightHornIteration D
  have rightFactor_iff (p : Arrow SSet.{u}) :
      trivialKanFibrations (T.obj p).hom ↔
        trivialKanFibrations (πObj rightHorns.{u} Cardinal.aleph0.{u} p.hom) := by
    rcases p with ⟨X, Y, f⟩
    have eq := πObj_ιIteration_app_right rightHorns.{u} Cardinal.aleph0.{u} f
    have heq : trivialKanFibrations (T.obj (Arrow.mk f)).hom ↔
        trivialKanFibrations (πObj rightHorns.{u} Cardinal.aleph0.{u} f ≫
          ((ιIteration rightHorns.{u} Cardinal.aleph0.{u}).app (Arrow.mk f)).right) := by
      change trivialKanFibrations ((iteration rightHorns.{u} Cardinal.aleph0.{u}).obj
        (Arrow.mk f)).hom ↔ _
      exact (congrArg (fun g ↦ trivialKanFibrations g) eq).symm.to_iff
    exact heq.trans (trivialKanFibrations.cancel_right_of_respectsIso
      (πObj rightHorns.{u} Cardinal.aleph0.{u} f)
      ((ιIteration rightHorns.{u} Cardinal.aleph0.{u}).app (Arrow.mk f)).right)
  have ht : trivialKanFibrations (T.obj c.pt).hom := by
    apply trivialKanFibrations_of_arrowColimit (isColimitOfPreserves T hc)
    intro j
    obtain ⟨hl, hr⟩ := rightHornFactorization (D.obj j).hom
    refine (rightFactor_iff _).2 ((isCofinal_iff_trivialKanFibrations_of_isRightFibration hr).1 ?_)
    apply (isCofinal_comp_iff_of_isRightAnodyne hl _).1
    rw [ιObj_πObj]
    exact isCofinal_of_isRightAnodyne (h j)
  have hmono : Mono c.pt.hom :=
    IsStableUnderColimitsOfShape.condition (W := monomorphisms SSet.{u})
      (D ⋙ Arrow.leftFunc) (D ⋙ Arrow.rightFunc) _ _
      (isColimitOfPreserves Arrow.leftFunc hc) (isColimitOfPreserves Arrow.rightFunc hc)
      (Functor.whiskerLeft D Arrow.leftToRight) (fun j ↦ mono_of_isRightAnodyne (h j))
      c.pt.hom (fun j ↦ (c.ι.app j).w)
  refine (isCofinal_iff_isRightAnodyne_of_mono c.pt.hom).1 ?_
  obtain ⟨hl, _⟩ := rightHornFactorization c.pt.hom
  rw [← ιObj_πObj rightHorns.{u} Cardinal.aleph0.{u} c.pt.hom]
  exact (isCofinal_comp_iff_of_isRightAnodyne hl _).2
    (isCofinal_of_trivialKanFibrations ((rightFactor_iff c.pt).1 ht))

/-- The chosen colimit arrow of a filtered diagram of right anodyne arrows is right anodyne. -/
public theorem isRightAnodyne_colimit_of_filtered {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ Arrow SSet.{u}) (h : ∀ j, IsRightAnodyne (D.obj j).hom) :
    IsRightAnodyne (colimit D).hom :=
  isRightAnodyne_of_isColimit_of_filtered (colimit.isColimit D) h

end RightAnodyne

end HigherToposTheory

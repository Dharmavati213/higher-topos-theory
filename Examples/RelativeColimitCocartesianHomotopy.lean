import HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter2.NerveInnerFibrations
import HigherToposTheory.Chapter2.NerveLeftFibrations
import HigherToposTheory.Chapter4.RelativeColimitCocartesianHomotopy

/-!
Concrete witnesses and negative controls for HTT Proposition 4.3.1.9
(`HigherToposTheory.Chapter4.RelativeColimitCocartesianHomotopy`).

Run with
`lake env lean -DwarningAsError=true Examples/RelativeColimitCocartesianHomotopy.lean`
after building the Book.

1. **Positive witness (`pos_prop_4_3_1_9`)**: For the indiscrete groupoid `IndiscreteBool` on two
   objects `false, true` mapping to `Fin 1`, the nerve map `pPos` is a left fibration over a point.
   A genuinely non-constant homotopy `hPos : Δ[1] ⊗ (Δ[0] ⋆ Δ[0]) ⟶ nerve IndiscreteBool` moves
   from the constant colimit cone at `false` to the constant cone at `true` along the non-degenerate
   isomorphism `false ⟶ true`. Both hypotheses of HTT Proposition 4.3.1.9 hold, and the theorem
   transfers the `pPos`-colimit property from `h₀` to `h₁`. We also instantiate the degenerate-base
   coCartesian undercategory restriction theorem on the non-degenerate edge `false ⟶ true`.

2. **Negative control 1 (`neg_control_non_cocartesian_edge`) — dropping hypothesis (1)**:
   Over `p : Δ[1] ⟶ Δ[0]`, the map `min : Δ[1] ⊗ (Δ[0] ⋆ Δ[0]) ⟶ Δ[1]` satisfies hypothesis (2)
   trivially (`S = Δ[0]`) and is constant at `0` on `K = Δ[0]`, while moving the cone apex along the
   non-coCartesian edge `0 ⟶ 1`. Here `h₀` (`0 ⟶ 0`) is a `p`-colimit whereas `h₁` (`0 ⟶ 1`) is
   not a `p`-colimit.

3. **Negative control 2 (`neg_control_non_degenerate_base_edge`) — dropping hypothesis (2)**:
   For `F : WalkingCospan ⥤ Fin 2` sending `left, right ↦ 0` and `one ↦ 1`, `p = nerveMap F` is a
   left fibration, so every edge is `p`-coCartesian. With `K = ⊥_ SSet`, moving along the
   `p`-coCartesian edge `inl : left ⟶ one` satisfies hypothesis (1) while violating hypothesis (2)
   (`p(inl) = (0 ⟶ 1)` is non-degenerate). Here `h₁` (`one`) is a `p`-colimit of `∅`, whereas `h₀`
   (`left`) is not a `p`-colimit of `∅`.
-/

open CategoryTheory CartesianMonoidalCategory Limits HigherToposTheory SSet
open scoped CategoryTheory.Prod MonoidalCategory Simplicial

namespace RelativeColimitCocartesianHomotopyExamples

noncomputable section

/-! ### Shared helpers -/

/-- The `0`-simplex of a nerve determined by an object. -/
private def objOf {C : Type} [SmallCategory C] (x : C) : (Δ[0] : SSet.{0}) ⟶ nerve C :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₀ x)

private theorem nerve_obj_eq {C : Type} [SmallCategory C] {n : ℕ}
    (u : (Δ[n] : SSet.{0}) ⟶ nerve C) (i : Fin (n + 1)) :
    (show ComposableArrows C n from SSet.yonedaEquiv u).obj i =
      (show ComposableArrows C 0 from
        SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) ≫ u)).obj 0 := by
  have hnat := congrArg (fun k ↦ (show ComposableArrows C 0 from
      k (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))).obj 0)
    (u.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op)
  rw [SSet.yonedaEquiv_comp]
  exact hnat.symm

private theorem stdSimplex_toOrderHom_eq {m n : ℕ}
    (u : (Δ[n] : SSet.{0}) ⟶ Δ[m]) (i : Fin (n + 1)) :
    (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv u)).toOrderHom i =
      (SSet.stdSimplex.objEquiv
        (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) ≫ u))).toOrderHom 0 := by
  have hnat := congrArg (fun k ↦ (SSet.stdSimplex.objEquiv
      (k (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)))).toOrderHom 0)
    (u.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op)
  rw [SSet.yonedaEquiv_comp]
  exact hnat.symm

private def pullbackMapIso {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : SSet.{0}}
    {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁} {f₂ : X₂ ⟶ Z₂} {g₂ : Y₂ ⟶ Z₂}
    (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂) (eZ : Z₁ ≅ Z₂)
    (h1 : f₁ ≫ eZ.hom = eX.hom ≫ f₂) (h2 : g₁ ≫ eZ.hom = eY.hom ≫ g₂) :
    pullback f₁ g₁ ≅ pullback f₂ g₂ where
  hom := pullback.lift (pullback.fst f₁ g₁ ≫ eX.hom) (pullback.snd f₁ g₁ ≫ eY.hom) (by
    rw [Category.assoc, ← h1, Category.assoc, ← h2, ← Category.assoc, ← Category.assoc,
      pullback.condition])
  inv := pullback.lift (pullback.fst f₂ g₂ ≫ eX.inv) (pullback.snd f₂ g₂ ≫ eY.inv) (by
    have h1' : f₂ ≫ eZ.inv = eX.inv ≫ f₁ := by
      rw [Iso.comp_inv_eq, Category.assoc, h1, Iso.inv_hom_id_assoc]
    have h2' : g₂ ≫ eZ.inv = eY.inv ≫ g₁ := by
      rw [Iso.comp_inv_eq, Category.assoc, h2, Iso.inv_hom_id_assoc]
    rw [Category.assoc, ← h1', Category.assoc, ← h2', ← Category.assoc, ← Category.assoc,
      pullback.condition])
  hom_inv_id := by apply pullback.hom_ext <;> simp [Category.assoc]
  inv_hom_id := by apply pullback.hom_ext <;> simp [Category.assoc]

private theorem undercategoryChange_id {K C : SSet.{0}} (q : K ⟶ C) :
    simplicialUndercategoryChange (r := q) q (𝟙 K) (𝟙 C) (by simp) = 𝟙 _ := by
  apply (simplicialUndercategoryHomEquiv q (simplicialUndercategory q)).injective
  apply Subtype.ext
  rw [← Category.id_comp (simplicialUndercategoryChange (r := q) q (𝟙 K) (𝟙 C) (by simp)),
    simplicialUndercategoryHomEquiv_change, Category.comp_id]
  have hid : simplicialJoinBifunctor.map (𝟙 K ×ₘ 𝟙 (simplicialUndercategory q)) = 𝟙 _ := by
    rw [← prod_id]; exact simplicialJoinBifunctor.map_id _
  rw [hid, Category.id_comp]

private theorem undercategoryChange_comp {A B C' X Y Z : SSet.{0}}
    (p : C' ⟶ X) {r : B ⟶ Y} {s : A ⟶ Z}
    (i : B ⟶ C') (q : X ⟶ Y) (h₁ : i ≫ p ≫ q = r)
    (j : A ⟶ B) (t : Y ⟶ Z) (h₂ : j ≫ r ≫ t = s) :
    simplicialUndercategoryChange p i q h₁ ≫ simplicialUndercategoryChange r j t h₂ =
      simplicialUndercategoryChange p (j ≫ i) (q ≫ t)
        (by rw [Category.assoc, ← Category.assoc i, ← Category.assoc (i ≫ p),
          Category.assoc i, h₁, h₂]) := by
  apply (simplicialUndercategoryHomEquiv s (simplicialUndercategory p)).injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_change,
    ← Category.id_comp (simplicialUndercategoryChange p i q h₁),
    simplicialUndercategoryHomEquiv_change,
    ← Category.id_comp (simplicialUndercategoryChange p (j ≫ i) (q ≫ t) _),
    simplicialUndercategoryHomEquiv_change, ← Category.assoc (simplicialJoinBifunctor.map _),
    ← Category.assoc (simplicialJoinBifunctor.map _), ← CategoryTheory.Functor.map_comp,
    prod_comp, Category.id_comp, Category.assoc, Category.assoc]

/-- A trivial Kan fibration is surjective on `0`-simplices (lifting against `∂Δ[0] ↪ Δ[0]`). -/
private theorem surjective_app_zero_of_trivialKanFibrations {A B : SSet.{0}} {f : A ⟶ B}
    (hf : trivialKanFibrations f) (b : B _⦋0⦌) :
    ∃ a : A _⦋0⦌, f.app (Opposite.op ⦋0⦌) a = b := by
  have : HasLiftingProperty (boundary.{0} 0).ι f := hf (boundary 0).ι ⟨0⟩
  have hEmpty : ∀ d, IsEmpty ((boundary.{0} 0).toSSet.obj d) := by
    intro d
    refine ⟨fun x ↦ ?_⟩
    have hx : x.val ∈ (⊥ : Subcomplex (Δ[0] : SSet.{0})).obj d := by
      simpa [boundary_zero] using x.property
    exact hx
  let top : (boundary.{0} 0).toSSet ⟶ A :=
    { app := fun d ↦ TypeCat.ofHom (fun x ↦ (hEmpty d).elim x)
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext
        intro x
        exact (hEmpty _).elim x }
  let bot : (Δ[0] : SSet.{0}) ⟶ B := SSet.yonedaEquiv.symm b
  have sq : CommSq top (boundary.{0} 0).ι f bot :=
    ⟨by apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; exact (hEmpty d).elim x⟩
  let l : (Δ[0] : SSet.{0}) ⟶ A := sq.lift
  refine ⟨SSet.yonedaEquiv l, ?_⟩
  rw [← SSet.yonedaEquiv_comp, CommSq.fac_right]
  exact Equiv.apply_symm_apply _ _

/-- A morphism of simplicial sets that is bijective on simplices of every dimension is a trivial
Kan fibration (being an isomorphism). -/
private theorem trivialKanFibrations_of_bijective_app {A B : SSet.{0}} (f : A ⟶ B)
    (hbij : ∀ d : SimplexCategoryᵒᵖ, Function.Bijective (f.app d)) :
    trivialKanFibrations f := by
  have : ∀ d, IsIso (f.app d) := fun d ↦ (isIso_iff_bijective (f.app d)).2 (hbij d)
  have : IsIso f := (NatTrans.isIso_iff_isIso_app f).2 inferInstance
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro U V i _
  infer_instance

/-- Every constant cone `Δ[0] ⋆ Δ[0] ⟶ X` is a `p`-colimit diagram for any inner fibration
`p : X ⟶ S` over a quasicategory `S`. -/
private theorem trivialKanFibrations_const_pointCone {X S : SSet.{0}} [S.Quasicategory]
    (p : X ⟶ S) [InnerFibration p] (x : X _⦋0⦌) :
    trivialKanFibrations (simplicialUndercategoryRelativeComparison
      (simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0]) (SSet.const x) p) := by
  let e1 : (Δ[1] : SSet.{0}) ⊗ Δ[0] ≅ Δ[1] :=
    { hom := fst Δ[1] Δ[0]
      inv := lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1])
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := lift_fst _ _ }
  let eJoin : simplicialJoin (Δ[0] : SSet.{0}) Δ[0] ≅ (Δ[1] : SSet.{0}) ⊗ Δ[0] :=
    simplicialJoinStdIso 0 0 ≪≫ e1.symm
  let i₀ : (Δ[0] : SSet.{0}) ⟶ (Δ[1] : SSet.{0}) ⊗ Δ[0] :=
    lift (stdSimplex.isTerminalObj₀.from Δ[0] ≫ SSet.stdSimplex.δ (1 : Fin 2)) (𝟙 Δ[0])
  have hi₀_eq : simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0] ≫ eJoin.hom = i₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [eJoin, e1, i₀]
      rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Category.assoc, lift_fst, Category.comp_id,
        simplicialJoinStdIso_inl, lift_fst]
      have hterm : stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0}) = 𝟙 Δ[0] :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hterm, Category.id_comp]
      apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.objEquiv.injective
      ext j
      fin_cases j
      rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hnat : trivialKanFibrations (simplicialUndercategoryRelativeComparison
      i₀ (SSet.const x : (Δ[1] : SSet.{0}) ⊗ Δ[0] ⟶ X) p) := by
    refine trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_isCocartesian_natTrans
      p (SSet.const x) (fun _ ↦ ?_)
    rw [SSet.comp_const]
    change IsCartesianEdge (SSet.opFunctor.map p) _
    have hconst : LeanFormalizations.Quasicategories.opEdgeMap (SSet.const x) =
        SSet.const (SSet.opObjEquiv.symm x) := by
      apply SSet.yonedaEquiv.injective
      dsimp only [LeanFormalizations.Quasicategories.opEdgeMap]
      rw [SSet.yonedaEquiv_comp]
      apply SSet.opObjEquiv.injective
      change (SSet.const x : (Δ[1] : SSet.{0}) ⟶ X).app (Opposite.op ⦋1⦌)
          (SSet.opObjEquiv (SSet.yonedaEquiv (SSet.stdSimplex.opIso ⦋1⦌).inv)) =
        SSet.opObjEquiv (SSet.yonedaEquiv (SSet.const (SSet.opObjEquiv.symm x) : (Δ[1] : SSet.{0}) ⟶ X.op))
      have hr : SSet.opObjEquiv (SSet.yonedaEquiv (SSet.const (SSet.opObjEquiv.symm x) :
          (Δ[1] : SSet.{0}) ⟶ X.op)) = (SSet.const x : (Δ[1] : SSet.{0}) ⟶ X).app (Opposite.op ⦋1⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
        change X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (SSet.opObjEquiv (SSet.opObjEquiv.symm x)) =
          X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x
        rw [Equiv.apply_symm_apply]
      rw [hr]
      rfl
    rw [hconst]
    have : S.op.Quasicategory := quasicategory_op
    have : InnerFibration (SSet.opFunctor.map p) :=
      (SSet.innerFibration_iff _).2
        ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations p).1
          ((SSet.innerFibration_iff p).1 inferInstance))
    exact isPCartesianEdge_const (SSet.opFunctor.map p : X.op ⟶ S.op) _
  -- Transport along the isomorphism `eJoin : Δ[0] ⋆ Δ[0] ≅ Δ[1] ⊗ Δ[0]`.
  let eTop : simplicialUndercategory (SSet.const x : (Δ[1] : SSet.{0}) ⊗ Δ[0] ⟶ X) ≅
      simplicialUndercategory (SSet.const x : simplicialJoin (Δ[0] : SSet.{0}) Δ[0] ⟶ X) :=
    { hom := simplicialUndercategoryChange (r := SSet.const x) (SSet.const x) eJoin.hom (𝟙 X)
        (by rw [Category.comp_id, SSet.comp_const])
      inv := simplicialUndercategoryChange (r := SSet.const x) (SSet.const x) eJoin.inv (𝟙 X)
        (by rw [Category.comp_id, SSet.comp_const])
      hom_inv_id := by
        rw [undercategoryChange_comp]
        simp only [eJoin.inv_hom_id, Category.id_comp]
        exact undercategoryChange_id _
      inv_hom_id := by
        rw [undercategoryChange_comp]
        simp only [eJoin.hom_inv_id, Category.id_comp]
        exact undercategoryChange_id _ }
  let eR : simplicialUndercategory ((SSet.const x : (Δ[1] : SSet.{0}) ⊗ Δ[0] ⟶ X) ≫ p) ≅
      simplicialUndercategory ((SSet.const x : simplicialJoin (Δ[0] : SSet.{0}) Δ[0] ⟶ X) ≫ p) :=
    { hom := simplicialUndercategoryChange (r := SSet.const x ≫ p) (SSet.const x ≫ p) eJoin.hom
        (𝟙 S) (by rw [Category.comp_id, ← Category.assoc, SSet.comp_const])
      inv := simplicialUndercategoryChange (r := SSet.const x ≫ p) (SSet.const x ≫ p) eJoin.inv
        (𝟙 S) (by rw [Category.comp_id, ← Category.assoc, SSet.comp_const])
      hom_inv_id := by
        rw [undercategoryChange_comp]
        simp only [eJoin.inv_hom_id, Category.id_comp]
        exact undercategoryChange_id _
      inv_hom_id := by
        rw [undercategoryChange_comp]
        simp only [eJoin.hom_inv_id, Category.id_comp]
        exact undercategoryChange_id _ }
  have h1 : i₀ ≫ (SSet.const x : (Δ[1] : SSet.{0}) ⊗ Δ[0] ⟶ X) =
      simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0] ≫ SSet.const x := by
    rw [SSet.comp_const, SSet.comp_const]
  have h2 : i₀ ≫ (SSet.const x : (Δ[1] : SSet.{0}) ⊗ Δ[0] ⟶ X) ≫ p =
      simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0] ≫ SSet.const x ≫ p := by
    rw [← Category.assoc, SSet.comp_const, ← Category.assoc, SSet.comp_const]
  let eL : simplicialUndercategory (i₀ ≫ (SSet.const x : (Δ[1] : SSet.{0}) ⊗ Δ[0] ⟶ X)) ≅
      simplicialUndercategory (simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0] ≫ SSet.const x) :=
    eqToIso (congrArg simplicialUndercategory h1)
  let eB : simplicialUndercategory (i₀ ≫ (SSet.const x : (Δ[1] : SSet.{0}) ⊗ Δ[0] ⟶ X) ≫ p) ≅
      simplicialUndercategory (simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0] ≫ SSet.const x ≫ p) :=
    eqToIso (congrArg simplicialUndercategory h2)
  have hsqL : simplicialUndercategoryChange (r := i₀ ≫ SSet.const x ≫ p) (i₀ ≫ SSet.const x)
      (𝟙 Δ[0]) p (by simp) ≫ eB.hom =
      eL.hom ≫ simplicialUndercategoryChange (r := simplicialJoinInl Δ[0] Δ[0] ≫ SSet.const x ≫ p)
        (simplicialJoinInl Δ[0] Δ[0] ≫ SSet.const x) (𝟙 Δ[0]) p (by simp) := by
    have hg : ∀ {g₁ : (Δ[0] : SSet.{0}) ⟶ X} {g₂ : (Δ[0] : SSet.{0}) ⟶ S}
        (hg1 : i₀ ≫ SSet.const x = g₁) (hg2 : i₀ ≫ SSet.const x ≫ p = g₂),
        simplicialUndercategoryChange (r := i₀ ≫ SSet.const x ≫ p) (i₀ ≫ SSet.const x) (𝟙 Δ[0]) p
          (by simp) ≫ (eqToIso (congrArg simplicialUndercategory hg2)).hom =
        (eqToIso (congrArg simplicialUndercategory hg1)).hom ≫
          simplicialUndercategoryChange (r := g₂) g₁ (𝟙 Δ[0]) p
            (by rw [Category.id_comp, ← hg1, ← hg2, Category.assoc]) := by
      rintro _ _ rfl rfl
      simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id]
    exact hg h1 h2
  have hsqR : simplicialUndercategoryChange (r := i₀ ≫ SSet.const x ≫ p) (SSet.const x ≫ p)
      i₀ (𝟙 S) (by simp) ≫ eB.hom =
      eR.hom ≫ simplicialUndercategoryChange (r := simplicialJoinInl Δ[0] Δ[0] ≫ SSet.const x ≫ p)
        (SSet.const x ≫ p) (simplicialJoinInl Δ[0] Δ[0]) (𝟙 S) (by simp) := by
    have hg : ∀ {g : (Δ[0] : SSet.{0}) ⟶ S} (hg : i₀ ≫ SSet.const x ≫ p = g),
        simplicialUndercategoryChange (r := i₀ ≫ SSet.const x ≫ p) (SSet.const x ≫ p) i₀ (𝟙 S)
          (by simp) ≫ (eqToIso (congrArg simplicialUndercategory hg)).hom =
        simplicialUndercategoryChange (r := g) (SSet.const x ≫ p) i₀ (𝟙 S)
          (by rw [Category.comp_id, hg]) := by
      rintro _ rfl
      simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id]
    rw [hg h2, undercategoryChange_comp]
    congr 1
    exact hi₀_eq.symm
  let eBot := pullbackMapIso eL eR eB hsqL hsqR
  have hcomm : eTop.hom ≫ simplicialUndercategoryRelativeComparison
      (simplicialJoinInl Δ[0] Δ[0]) (SSet.const x) p =
      simplicialUndercategoryRelativeComparison i₀ (SSet.const x) p ≫ eBot.hom := by
    apply pullback.hom_ext
    · calc (eTop.hom ≫ simplicialUndercategoryRelativeComparison
            (simplicialJoinInl Δ[0] Δ[0]) (SSet.const x) p) ≫ pullback.fst _ _
          = eTop.hom ≫ (simplicialUndercategoryRelativeComparison
              (simplicialJoinInl Δ[0] Δ[0]) (SSet.const x) p ≫ pullback.fst _ _) :=
            Category.assoc _ _ _
        _ = eTop.hom ≫ simplicialUndercategoryChange
              (r := simplicialJoinInl Δ[0] Δ[0] ≫ SSet.const x) (SSet.const x)
              (simplicialJoinInl Δ[0] Δ[0]) (𝟙 X) (by simp) :=
            congrArg (eTop.hom ≫ ·) (simplicialUndercategoryRelativeComparison_fst _ _ _)
        _ = simplicialUndercategoryChange (r := simplicialJoinInl Δ[0] Δ[0] ≫ SSet.const x)
              (SSet.const x) i₀ (𝟙 X) (by rw [Category.comp_id, h1]) := by
            refine (undercategoryChange_comp (SSet.const x : (Δ[1] : SSet.{0}) ⊗ Δ[0] ⟶ X)
              eJoin.hom (𝟙 X) (by rw [Category.comp_id, SSet.comp_const])
              (simplicialJoinInl Δ[0] Δ[0]) (𝟙 X) (by simp)).trans ?_
            congr 1
        _ = simplicialUndercategoryChange (r := i₀ ≫ SSet.const x) (SSet.const x) i₀ (𝟙 X)
              (by simp) ≫ eL.hom := by
            have hg : ∀ {g : (Δ[0] : SSet.{0}) ⟶ X} (hg : i₀ ≫ SSet.const x = g),
                simplicialUndercategoryChange (r := i₀ ≫ SSet.const x) (SSet.const x) i₀ (𝟙 X)
                  (by simp) ≫ (eqToIso (congrArg simplicialUndercategory hg)).hom =
                simplicialUndercategoryChange (r := g) (SSet.const x) i₀ (𝟙 X)
                  (by rw [Category.comp_id, hg]) := by
              rintro _ rfl
              simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id]
            exact (hg h1).symm
        _ = (simplicialUndercategoryRelativeComparison i₀ (SSet.const x) p ≫ pullback.fst _ _) ≫
              eL.hom :=
            congrArg (· ≫ eL.hom) (simplicialUndercategoryRelativeComparison_fst _ _ _).symm
        _ = simplicialUndercategoryRelativeComparison i₀ (SSet.const x) p ≫
              (pullback.fst _ _ ≫ eL.hom) := Category.assoc _ _ _
        _ = simplicialUndercategoryRelativeComparison i₀ (SSet.const x) p ≫
              (eBot.hom ≫ pullback.fst _ _) :=
            congrArg (_ ≫ ·) (pullback.lift_fst _ _ _).symm
        _ = (simplicialUndercategoryRelativeComparison i₀ (SSet.const x) p ≫ eBot.hom) ≫
              pullback.fst _ _ := (Category.assoc _ _ _).symm
    · calc (eTop.hom ≫ simplicialUndercategoryRelativeComparison
            (simplicialJoinInl Δ[0] Δ[0]) (SSet.const x) p) ≫ pullback.snd _ _
          = eTop.hom ≫ (simplicialUndercategoryRelativeComparison
              (simplicialJoinInl Δ[0] Δ[0]) (SSet.const x) p ≫ pullback.snd _ _) :=
            Category.assoc _ _ _
        _ = eTop.hom ≫ simplicialUndercategoryChange (r := SSet.const x ≫ p) (SSet.const x)
              (𝟙 _) p (by simp) :=
            congrArg (eTop.hom ≫ ·) (simplicialUndercategoryRelativeComparison_snd _ _ _)
        _ = simplicialUndercategoryChange (r := SSet.const x ≫ p) (SSet.const x) (𝟙 _) p
              (by simp) ≫ eR.hom := by
            rw [undercategoryChange_comp, undercategoryChange_comp]
            simp only [Category.id_comp, Category.comp_id]
        _ = (simplicialUndercategoryRelativeComparison i₀ (SSet.const x) p ≫ pullback.snd _ _) ≫
              eR.hom :=
            congrArg (· ≫ eR.hom) (simplicialUndercategoryRelativeComparison_snd _ _ _).symm
        _ = simplicialUndercategoryRelativeComparison i₀ (SSet.const x) p ≫
              (pullback.snd _ _ ≫ eR.hom) := Category.assoc _ _ _
        _ = simplicialUndercategoryRelativeComparison i₀ (SSet.const x) p ≫
              (eBot.hom ≫ pullback.snd _ _) :=
            congrArg (_ ≫ ·) (pullback.lift_snd _ _ _).symm
        _ = (simplicialUndercategoryRelativeComparison i₀ (SSet.const x) p ≫ eBot.hom) ≫
              pullback.snd _ _ := (Category.assoc _ _ _).symm
  let eArr : Arrow.mk (simplicialUndercategoryRelativeComparison i₀ (SSet.const x) p) ≅
      Arrow.mk (simplicialUndercategoryRelativeComparison (simplicialJoinInl Δ[0] Δ[0])
        (SSet.const x) p) :=
    Arrow.isoMk eTop eBot hcomm
  intro A B j hj
  exact (HasLiftingProperty.iff_of_arrow_iso_right j eArr).1 (hnat j hj)

/-! ### 1. Positive witness: non-constant coCartesian homotopy in the indiscrete groupoid on `Bool` -/

/-- The indiscrete groupoid on two objects `false` and `true`. -/
private structure IndiscreteBool : Type where
  val : Bool

private instance : SmallCategory IndiscreteBool where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

private instance : Quiver.IsThin IndiscreteBool :=
  fun _ _ ↦ inferInstanceAs (Subsingleton PUnit)

private def GPos : IndiscreteBool ⥤ Fin 1 where
  obj _ := 0
  map _ := 𝟙 0

private abbrev pPos : nerve IndiscreteBool ⟶ nerve (Fin 1) := nerveMap GPos

private instance : InnerFibration pPos := innerFibration_nerveMap GPos

private theorem cofiberedInGroupoids_GPos : CofiberedInGroupoids GPos := by
  refine ⟨?_, ?_⟩
  · intro x y _
    exact ⟨x, PUnit.unit, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · intro _ _ _ _
    refine ⟨fun a b _ ↦ Subsingleton.elim a b, fun _ ↦ ⟨PUnit.unit, ?_⟩⟩
    apply Subtype.ext
    ext <;> exact Subsingleton.elim _ _

private theorem isLeftFibration_pPos : IsLeftFibration pPos :=
  (cofiberedInGroupoids_iff_isLeftFibration_nerveMap GPos).1 cofiberedInGroupoids_GPos

/-- The non-degenerate isomorphism edge `false ⟶ true` in `nerve IndiscreteBool`. -/
private def edgeFalseTrue : (Δ[1] : SSet.{0}) ⟶ nerve IndiscreteBool :=
  SSet.yonedaEquiv.symm (@nerve.edgeMk IndiscreteBool _ ⟨false⟩ ⟨true⟩ PUnit.unit).edge

private def hPos : (Δ[1] : SSet.{0}) ⊗ simplicialJoin (Δ[0] : SSet.{0}) Δ[0] ⟶
    nerve IndiscreteBool :=
  fst (Δ[1] : SSet.{0}) (simplicialJoin (Δ[0] : SSet.{0}) Δ[0]) ≫ edgeFalseTrue

/-- Positive witness for HTT Proposition 4.3.1.9 on a non-constant homotopy moving from `false`
to `true` along the non-degenerate isomorphism `false ⟶ true`. -/
theorem pos_prop_4_3_1_9 :
    trivialKanFibrations (simplicialUndercategoryRelativeComparison
      (simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0])
      (lift (stdSimplex.isTerminalObj₀.from _ ≫ SSet.stdSimplex.δ (0 : Fin 2)) (𝟙 _) ≫ hPos)
      pPos) := by
  have hcocart : ∀ x : (simplicialJoin (Δ[0] : SSet.{0}) Δ[0]) _⦋0⦌,
      IsCocartesianEdge pPos (lift (𝟙 (Δ[1] : SSet.{0})) (SSet.const x) ≫ hPos) := fun _ ↦
    (isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_of_leftFibrations _
        ((isLeftFibration_iff_leftFibrations _).1 isLeftFibration_pPos) _)
  have hdeg : ∃ s : (nerve (Fin 1)) _⦋0⦌,
      lift (𝟙 (Δ[1] : SSet.{0}))
        (stdSimplex.isTerminalObj₀.from Δ[1] ≫ simplicialJoinInr (Δ[0] : SSet.{0}) Δ[0]) ≫
        hPos ≫ pPos = SSet.const s := by
    refine ⟨SSet.yonedaEquiv (objOf (0 : Fin 1)), ?_⟩
    apply SSet.yonedaEquiv.injective
    apply nerve.ext_of_isThin
    funext i
    exact Subsingleton.elim _ _
  have hiff :=
    trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCocartesian_homotopy
      pPos hPos hcocart hdeg
  refine hiff.1 ?_
  have hh0 : lift (stdSimplex.isTerminalObj₀.from _ ≫ SSet.stdSimplex.δ (1 : Fin 2)) (𝟙 _) ≫
      hPos = SSet.const (SSet.yonedaEquiv (objOf (⟨false⟩ : IndiscreteBool))) := by
    dsimp only [hPos]
    rw [← Category.assoc, lift_fst, Category.assoc]
    have h0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ edgeFalseTrue =
        objOf (⟨false⟩ : IndiscreteBool) := by
      apply SSet.yonedaEquiv.injective
      apply nerve.ext_of_isThin
      funext i
      fin_cases i
      rfl
    rw [h0]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro s
    apply nerve.ext_of_isThin
    funext i
    rfl
  rw [hh0]
  exact trivialKanFibrations_const_pointCone pPos _

/-- Positive witness for the degenerate-base coCartesian undercategory restriction theorem on the
non-degenerate isomorphism `false ⟶ true`. -/
theorem pos_degenerate_cocartesian_restrict :
    trivialKanFibrations
      (simplicialUndercategoryChange (r := SSet.stdSimplex.δ (1 : Fin 2) ≫ edgeFalseTrue)
        edgeFalseTrue (SSet.stdSimplex.δ (1 : Fin 2)) (𝟙 (nerve IndiscreteBool)) (by simp)) := by
  refine trivialKanFibrations_simplicialUndercategoryRestrict_of_isCocartesianEdge_degenerate
    pPos edgeFalseTrue ?_ ?_
  · exact (isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_of_leftFibrations _
        ((isLeftFibration_iff_leftFibrations _).1 isLeftFibration_pPos) _)
  · refine ⟨SSet.yonedaEquiv (objOf (0 : Fin 1)), ?_⟩
    apply SSet.yonedaEquiv.injective
    apply nerve.ext_of_isThin
    funext i
    exact Subsingleton.elim _ _

/-! ### 2. Negative control 1: dropping hypothesis (1) (non-coCartesian edge) -/

/-- The `min` map `Δ[1] ⊗ Δ[1] ⟶ Δ[1]` sending `(a, b) ↦ a ⊓ b` on vertices. -/
private def minEdge : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ Δ[1] where
  app d := TypeCat.ofHom fun xy ↦
    SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        ⟨fun i ↦
            (SSet.stdSimplex.objEquiv ((fst (Δ[1] : SSet.{0}) Δ[1]).app d xy)).toOrderHom i ⊓
            (SSet.stdSimplex.objEquiv ((snd (Δ[1] : SSet.{0}) Δ[1]).app d xy)).toOrderHom i,
          fun _ _ h ↦ inf_le_inf
            ((SSet.stdSimplex.objEquiv ((fst (Δ[1] : SSet.{0}) Δ[1]).app d xy)).toOrderHom.monotone h)
            ((SSet.stdSimplex.objEquiv ((snd (Δ[1] : SSet.{0}) Δ[1]).app d xy)).toOrderHom.monotone h)⟩)
  naturality d₁ d₂ φ := by
    apply ConcreteCategory.hom_ext
    intro xy
    apply SSet.stdSimplex.objEquiv.injective
    ext i
    have h1 : (SSet.stdSimplex.objEquiv ((fst (Δ[1] : SSet.{0}) Δ[1]).app d₂
        (((Δ[1] : SSet.{0}) ⊗ Δ[1]).map φ xy))).toOrderHom i =
        (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{0}).map φ
          ((fst (Δ[1] : SSet.{0}) Δ[1]).app d₁ xy))).toOrderHom i :=
      congrArg (fun k ↦ (SSet.stdSimplex.objEquiv (k xy)).toOrderHom i)
        ((fst (Δ[1] : SSet.{0}) Δ[1]).naturality φ)
    have h2 : (SSet.stdSimplex.objEquiv ((snd (Δ[1] : SSet.{0}) Δ[1]).app d₂
        (((Δ[1] : SSet.{0}) ⊗ Δ[1]).map φ xy))).toOrderHom i =
        (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{0}).map φ
          ((snd (Δ[1] : SSet.{0}) Δ[1]).app d₁ xy))).toOrderHom i :=
      congrArg (fun k ↦ (SSet.stdSimplex.objEquiv (k xy)).toOrderHom i)
        ((snd (Δ[1] : SSet.{0}) Δ[1]).naturality φ)
    change ((SSet.stdSimplex.objEquiv ((fst (Δ[1] : SSet.{0}) Δ[1]).app d₂
        (((Δ[1] : SSet.{0}) ⊗ Δ[1]).map φ xy))).toOrderHom i ⊓
      (SSet.stdSimplex.objEquiv ((snd (Δ[1] : SSet.{0}) Δ[1]).app d₂
        (((Δ[1] : SSet.{0}) ⊗ Δ[1]).map φ xy))).toOrderHom i).val = _
    rw [h1, h2]
    rfl

private theorem minEdge_app_orderHom {d : SimplexCategoryᵒᵖ}
    (xy : ((Δ[1] : SSet.{0}) ⊗ Δ[1]).obj d) (i : Fin (d.unop.len + 1)) :
    (SSet.stdSimplex.objEquiv (minEdge.app d xy)).toOrderHom i =
      (SSet.stdSimplex.objEquiv ((fst (Δ[1] : SSet.{0}) Δ[1]).app d xy)).toOrderHom i ⊓
      (SSet.stdSimplex.objEquiv ((snd (Δ[1] : SSet.{0}) Δ[1]).app d xy)).toOrderHom i :=
  rfl

private def hNonCocart :
    (Δ[1] : SSet.{0}) ⊗ simplicialJoin (Δ[0] : SSet.{0}) Δ[0] ⟶ Δ[1] :=
  ((Δ[1] : SSet.{0}) ◁ (simplicialJoinStdIso 0 0).hom) ≫ minEdge

private abbrev pTerm : (Δ[1] : SSet.{0}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from Δ[1]

private instance : InnerFibration pTerm :=
  (quasicategory_iff_of_isTerminal pTerm stdSimplex.isTerminalObj₀).1 inferInstance

/-- **Negative control 1 (dropping hypothesis (1) of HTT Proposition 4.3.1.9).**
For `p : Δ[1] ⟶ Δ[0]` and `h = min : Δ[1] ⊗ (Δ[0] ⋆ Δ[0]) ⟶ Δ[1]`, hypothesis (2) holds
trivially (`S = Δ[0]`), `h₀` (`0 ⟶ 0`) is a `p`-colimit diagram, yet `h₁` (`0 ⟶ 1`) is NOT a
`p`-colimit diagram. -/
theorem neg_control_non_cocartesian_edge :
    (∃ s : (Δ[0] : SSet.{0}) _⦋0⦌,
      lift (𝟙 (Δ[1] : SSet.{0}))
        (stdSimplex.isTerminalObj₀.from Δ[1] ≫ simplicialJoinInr (Δ[0] : SSet.{0}) Δ[0]) ≫
        hNonCocart ≫ pTerm = SSet.const s) ∧
    trivialKanFibrations (simplicialUndercategoryRelativeComparison
      (simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0])
      (lift (stdSimplex.isTerminalObj₀.from _ ≫ SSet.stdSimplex.δ (1 : Fin 2)) (𝟙 _) ≫
        hNonCocart) pTerm) ∧
    ¬ trivialKanFibrations (simplicialUndercategoryRelativeComparison
      (simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0])
      (lift (stdSimplex.isTerminalObj₀.from _ ≫ SSet.stdSimplex.δ (0 : Fin 2)) (𝟙 _) ≫
        hNonCocart) pTerm) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨SSet.stdSimplex.obj₀Equiv.symm 0, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  · have hh0 : lift (stdSimplex.isTerminalObj₀.from _ ≫ SSet.stdSimplex.δ (1 : Fin 2)) (𝟙 _) ≫
        hNonCocart = SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
      let K' := simplicialJoin (Δ[0] : SSet.{0}) Δ[0]
      let u : K' ⟶ (Δ[1] : SSet.{0}) ⊗ Δ[1] :=
        lift (stdSimplex.isTerminalObj₀.from K' ≫ SSet.stdSimplex.δ (1 : Fin 2)) (𝟙 K') ≫
          ((Δ[1] : SSet.{0}) ◁ (simplicialJoinStdIso 0 0).hom)
      have hu1 : u ≫ fst (Δ[1] : SSet.{0}) Δ[1] =
          stdSimplex.isTerminalObj₀.from K' ≫ SSet.stdSimplex.δ (1 : Fin 2) := by
        dsimp only [u]
        rw [Category.assoc, whiskerLeft_fst, lift_fst]
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro s
      apply SSet.stdSimplex.objEquiv.injective
      ext i
      change ((SSet.stdSimplex.objEquiv (minEdge.app d (u.app d s))).toOrderHom i).val = _
      rw [minEdge_app_orderHom]
      have hfst0 : (SSet.stdSimplex.objEquiv ((fst (Δ[1] : SSet.{0}) Δ[1]).app d (u.app d s))).toOrderHom i =
          (0 : Fin 2) := by
        have h := congrArg (fun k ↦ (SSet.stdSimplex.objEquiv (k.app d s)).toOrderHom i) hu1
        exact h
      rw [hfst0]
      rfl
    rw [hh0]
    exact trivialKanFibrations_const_pointCone pTerm _
  · intro hTriv
    let K' := simplicialJoin (Δ[0] : SSet.{0}) Δ[0]
    let inlK : (Δ[0] : SSet.{0}) ⟶ K' := simplicialJoinInl Δ[0] Δ[0]
    let h1 : K' ⟶ Δ[1] :=
      lift (stdSimplex.isTerminalObj₀.from K' ≫ SSet.stdSimplex.δ (0 : Fin 2)) (𝟙 K') ≫ hNonCocart
    have hh1_eq : h1 = (simplicialJoinStdIso 0 0).hom := by
      let u : K' ⟶ (Δ[1] : SSet.{0}) ⊗ Δ[1] :=
        lift (stdSimplex.isTerminalObj₀.from K' ≫ SSet.stdSimplex.δ (0 : Fin 2)) (𝟙 K') ≫
          ((Δ[1] : SSet.{0}) ◁ (simplicialJoinStdIso 0 0).hom)
      have hu1 : u ≫ fst (Δ[1] : SSet.{0}) Δ[1] =
          stdSimplex.isTerminalObj₀.from K' ≫ SSet.stdSimplex.δ (0 : Fin 2) := by
        dsimp only [u]
        rw [Category.assoc, whiskerLeft_fst, lift_fst]
      have hu2 : u ≫ snd (Δ[1] : SSet.{0}) Δ[1] = (simplicialJoinStdIso 0 0).hom := by
        dsimp only [u]
        rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, Category.id_comp]
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro s
      apply SSet.stdSimplex.objEquiv.injective
      ext i
      change ((SSet.stdSimplex.objEquiv (minEdge.app d (u.app d s))).toOrderHom i).val = _
      rw [minEdge_app_orderHom]
      have hfst1 : (SSet.stdSimplex.objEquiv ((fst (Δ[1] : SSet.{0}) Δ[1]).app d (u.app d s))).toOrderHom i =
          (1 : Fin 2) := by
        have h := congrArg (fun k ↦ (SSet.stdSimplex.objEquiv (k.app d s)).toOrderHom i) hu1
        exact h
      have hsnd : (SSet.stdSimplex.objEquiv ((snd (Δ[1] : SSet.{0}) Δ[1]).app d (u.app d s))).toOrderHom i =
          (SSet.stdSimplex.objEquiv ((simplicialJoinStdIso 0 0).hom.app d s)).toOrderHom i := by
        have h := congrArg (fun k ↦ (SSet.stdSimplex.objEquiv (k.app d s)).toOrderHom i) hu2
        exact h
      rw [hfst1, hsnd]
      exact congrArg Fin.val (inf_eq_right.mpr (Fin.le_last _))
    -- Construct a 0-simplex `b` of `Δ[1]_{0/} ×_{Δ[0]_{0/}} Δ[0]_{h1 ≫ p/}` whose first leg is `0 → 0`.
    let c0 : (Δ[0] : SSet.{0}) ⟶ simplicialUndercategory (inlK ≫ h1) :=
      (simplicialUndercategoryHomEquiv (inlK ≫ h1) Δ[0]).symm
        ⟨SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)), by
          rw [SSet.comp_const, hh1_eq, simplicialJoinStdIso_inl]
          apply SSet.yonedaEquiv.injective
          apply SSet.stdSimplex.objEquiv.injective
          ext i; fin_cases i; rfl⟩
    let cS : (Δ[0] : SSet.{0}) ⟶ simplicialUndercategory (h1 ≫ pTerm) :=
      (simplicialUndercategoryHomEquiv (h1 ≫ pTerm) Δ[0]).symm
        ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    have hcompat : c0 ≫ simplicialUndercategoryChange (r := inlK ≫ h1 ≫ pTerm) (inlK ≫ h1)
        (𝟙 Δ[0]) pTerm (by simp) =
        cS ≫ simplicialUndercategoryChange (r := inlK ≫ h1 ≫ pTerm) (h1 ≫ pTerm) inlK (𝟙 Δ[0])
          (by simp) := by
      apply (simplicialUndercategoryHomEquiv (inlK ≫ h1 ≫ pTerm) Δ[0]).injective
      apply Subtype.ext
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    let bMap : (Δ[0] : SSet.{0}) ⟶ pullback
        (simplicialUndercategoryChange (r := inlK ≫ h1 ≫ pTerm) (inlK ≫ h1) (𝟙 Δ[0]) pTerm
          (by simp))
        (simplicialUndercategoryChange (r := inlK ≫ h1 ≫ pTerm) (h1 ≫ pTerm) inlK (𝟙 Δ[0])
          (by simp)) :=
      pullback.lift c0 cS hcompat
    obtain ⟨a, ha⟩ := surjective_app_zero_of_trivialKanFibrations hTriv (SSet.yonedaEquiv bMap)
    let aMap : (Δ[0] : SSet.{0}) ⟶ simplicialUndercategory h1 := SSet.yonedaEquiv.symm a
    have haMap : aMap ≫ simplicialUndercategoryRelativeComparison inlK h1 pTerm = bMap := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact ha
    have hfst : aMap ≫ simplicialUndercategoryChange (r := inlK ≫ h1) h1 inlK (𝟙 Δ[1])
        (by simp) = c0 :=
      calc aMap ≫ simplicialUndercategoryChange (r := inlK ≫ h1) h1 inlK (𝟙 Δ[1]) (by simp)
          = aMap ≫ (simplicialUndercategoryRelativeComparison inlK h1 pTerm ≫ pullback.fst _ _) :=
            congrArg (aMap ≫ ·) (simplicialUndercategoryRelativeComparison_fst inlK h1 pTerm).symm
        _ = (aMap ≫ simplicialUndercategoryRelativeComparison inlK h1 pTerm) ≫ pullback.fst _ _ :=
            (Category.assoc _ _ _).symm
        _ = bMap ≫ pullback.fst _ _ := congrArg (· ≫ pullback.fst _ _) haMap
        _ = c0 := pullback.lift_fst _ _ _
    let g : simplicialJoin K' (Δ[0] : SSet.{0}) ⟶ Δ[1] :=
      ((simplicialUndercategoryHomEquiv h1 Δ[0]) aMap).1
    have hg_inl : simplicialJoinInl K' (Δ[0] : SSet.{0}) ≫ g = h1 :=
      ((simplicialUndercategoryHomEquiv h1 Δ[0]) aMap).2
    have hg_rest : simplicialJoinBifunctor.map (inlK ×ₘ 𝟙 (Δ[0] : SSet.{0})) ≫ g =
        SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
      have h := congrArg (fun u ↦ ((simplicialUndercategoryHomEquiv (inlK ≫ h1) Δ[0]) u).1) hfst
      rw [simplicialUndercategoryHomEquiv_change, Category.comp_id] at h
      simpa [c0] using h
    let e2 : (Δ[2] : SSet.{0}) ≅ simplicialJoin K' (Δ[0] : SSet.{0}) :=
      (simplicialJoinStdIso 1 0).symm ≪≫
        simplicialJoinBifunctor.mapIso ((simplicialJoinStdIso 0 0).symm.prod (Iso.refl Δ[0]))
    let σ : ⦋2⦌ ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (e2.hom ≫ g))
    have hσ1 : σ.toOrderHom 1 = 1 := by
      have hv : (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) ≫ e2.hom) ≫ g =
          SSet.stdSimplex.δ (0 : Fin 2) := by
        have hcomp : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) ≫ e2.hom =
            simplicialJoinInr (Δ[0] : SSet.{0}) Δ[0] ≫ simplicialJoinInl K' Δ[0] := by
          apply (Iso.cancel_iso_inv_right _ _ e2).1
          rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
          dsimp only [e2]
          rw [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.prod_inv, Iso.symm_inv,
            Iso.refl_inv, Category.assoc, ← Category.assoc (simplicialJoinInl K' Δ[0]),
            simplicialJoinInl_naturality, Category.assoc, simplicialJoinStdIso_inl,
            ← Category.assoc, simplicialJoinStdIso_inr]
          apply SSet.yonedaEquiv.injective
          apply SSet.stdSimplex.objEquiv.injective
          ext i; fin_cases i; rfl
        rw [hcomp, Category.assoc, hg_inl, hh1_eq, simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective
        apply SSet.stdSimplex.objEquiv.injective
        ext i; fin_cases i; rfl
      rw [stdSimplex_toOrderHom_eq (e2.hom ≫ g) 1, ← Category.assoc, hv]
      rfl
    have hσ2 : σ.toOrderHom 2 = 0 := by
      have hv : (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) ≫ e2.hom) ≫ g =
          SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
        have hcomp : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) ≫ e2.hom =
            simplicialJoinInr (Δ[0] : SSet.{0}) Δ[0] ≫
              simplicialJoinBifunctor.map (inlK ×ₘ 𝟙 (Δ[0] : SSet.{0})) := by
          apply (Iso.cancel_iso_inv_right _ _ e2).1
          rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
          dsimp only [e2]
          rw [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.prod_inv, Iso.symm_inv,
            Iso.refl_inv, Category.assoc, ← Category.assoc (simplicialJoinInr Δ[0] Δ[0]),
            simplicialJoinInr_naturality, Category.id_comp, ← Category.assoc (simplicialJoinInr K' Δ[0]),
            simplicialJoinInr_naturality, Category.id_comp, simplicialJoinStdIso_inr]
          apply SSet.yonedaEquiv.injective
          apply SSet.stdSimplex.objEquiv.injective
          ext i; fin_cases i; rfl
        rw [hcomp, Category.assoc, hg_rest, SSet.comp_const]
      rw [stdSimplex_toOrderHom_eq (e2.hom ≫ g) 2, ← Category.assoc, hv]
      rfl
    have hle : σ.toOrderHom 1 ≤ σ.toOrderHom 2 := σ.toOrderHom.monotone (by decide)
    rw [hσ1, hσ2] at hle
    exact absurd hle (by decide)

/-! ### 3. Negative control 2: dropping hypothesis (2) (non-degenerate base edge) -/

private abbrev zeroToOne : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

/-- The functor `WalkingCospan ⥤ Fin 2` sending `left, right ↦ 0` and `one ↦ 1`. -/
private abbrev FCospan : WalkingCospan ⥤ Fin 2 := cospan zeroToOne zeroToOne

private abbrev pCospan : nerve WalkingCospan ⟶ nerve (Fin 2) := nerveMap FCospan

private instance : InnerFibration pCospan := innerFibration_nerveMap FCospan

private theorem not_one_le_zero {a b : Fin 2} (f : a ⟶ b) (ha : a = 1) (hb : b = 0) : False :=
  absurd (ha ▸ hb ▸ leOfHom f) (by decide)

private theorem cofiberedInGroupoids_FCospan : CofiberedInGroupoids FCospan := by
  refine ⟨?_, ?_⟩
  · rintro (_ | ⟨⟨⟩⟩) y f <;> fin_cases y
    · exact (not_one_le_zero f rfl rfl).elim
    · exact ⟨WalkingCospan.one, 𝟙 _, rfl, Subsingleton.elim _ _⟩
    · exact ⟨WalkingCospan.left, 𝟙 _, rfl, Subsingleton.elim _ _⟩
    · exact ⟨WalkingCospan.one, WalkingCospan.Hom.inl, rfl, Subsingleton.elim _ _⟩
    · exact ⟨WalkingCospan.right, 𝟙 _, rfl, Subsingleton.elim _ _⟩
    · exact ⟨WalkingCospan.one, WalkingCospan.Hom.inr, rfl, Subsingleton.elim _ _⟩
  · intro x y f z
    refine ⟨fun a b _ ↦ Subsingleton.elim a b, ?_⟩
    rintro ⟨⟨a, b⟩, -⟩
    have f' : WidePullbackShape.Hom x y := f
    cases f' with
    | id => exact ⟨a, Subsingleton.elim _ _⟩
    | term j =>
      rcases z with _ | j'
      · exact ⟨𝟙 _, Subsingleton.elim _ _⟩
      · rcases j' with _ | _ <;> exact absurd (leOfHom b) (by simp)

private theorem isLeftFibration_pCospan : IsLeftFibration pCospan :=
  (cofiberedInGroupoids_iff_isLeftFibration_nerveMap FCospan).1 cofiberedInGroupoids_FCospan

private def edgeInl : (Δ[1] : SSet.{0}) ⟶ nerve WalkingCospan :=
  SSet.yonedaEquiv.symm (nerve.edgeMk WalkingCospan.Hom.inl).edge

private abbrev emptySSet : SSet.{0} := ⊥_ SSet.{0}

private def hNonDegBase :
    (Δ[1] : SSet.{0}) ⊗ simplicialJoin emptySSet (Δ[0] : SSet.{0}) ⟶ nerve WalkingCospan :=
  fst (Δ[1] : SSet.{0}) (simplicialJoin emptySSet (Δ[0] : SSet.{0})) ≫ edgeInl

/-- Every morphism out of `WalkingCospan.one` ends at `WalkingCospan.one`. -/
private theorem eq_one_of_hom_from_one {b : WalkingCospan} (f : WalkingCospan.one ⟶ b) :
    b = WalkingCospan.one := by
  have f' : WidePullbackShape.Hom WalkingCospan.one b := f
  cases f' with
  | id => rfl

/-- There is no arrow `left ⟶ right` in `WalkingCospan`. -/
private theorem noArrowLeftRight {a b : WalkingCospan} (f : a ⟶ b)
    (ha : a = WalkingCospan.left) (hb : b = WalkingCospan.right) : False := by
  have f' : WidePullbackShape.Hom a b := f
  cases f' with
  | id => exact absurd (ha.symm.trans hb) (by intro h; cases h)
  | term _ => exact absurd hb (by intro h; cases h)

/-- **Negative control 2 (dropping hypothesis (2) of HTT Proposition 4.3.1.9).**
For the left fibration `pCospan : nerve WalkingCospan ⟶ nerve (Fin 2)` and `K = ⊥_ SSet`, moving
along the `pCospan`-coCartesian edge `inl : left ⟶ one` satisfies hypothesis (1) while violating
hypothesis (2) (`p(inl) = (0 ⟶ 1)` is non-degenerate). Here `h₁` (`one`) is a `pCospan`-colimit
of `∅`, whereas `h₀` (`left`) is NOT a `pCospan`-colimit of `∅`. -/
theorem neg_control_non_degenerate_base_edge :
    (∀ x : (simplicialJoin emptySSet (Δ[0] : SSet.{0})) _⦋0⦌,
      IsCocartesianEdge pCospan (lift (𝟙 (Δ[1] : SSet.{0})) (SSet.const x) ≫ hNonDegBase)) ∧
    ¬ (∃ s : (nerve (Fin 2)) _⦋0⦌,
      lift (𝟙 (Δ[1] : SSet.{0}))
        (stdSimplex.isTerminalObj₀.from Δ[1] ≫ simplicialJoinInr emptySSet (Δ[0] : SSet.{0})) ≫
        hNonDegBase ≫ pCospan = SSet.const s) ∧
    trivialKanFibrations (simplicialUndercategoryRelativeComparison
      (simplicialJoinInl emptySSet (Δ[0] : SSet.{0}))
      (lift (stdSimplex.isTerminalObj₀.from _ ≫ SSet.stdSimplex.δ (0 : Fin 2)) (𝟙 _) ≫
        hNonDegBase) pCospan) ∧
    ¬ trivialKanFibrations (simplicialUndercategoryRelativeComparison
      (simplicialJoinInl emptySSet (Δ[0] : SSet.{0}))
      (lift (stdSimplex.isTerminalObj₀.from _ ≫ SSet.stdSimplex.δ (1 : Fin 2)) (𝟙 _) ≫
        hNonDegBase) pCospan) := by
  let K' := simplicialJoin emptySSet (Δ[0] : SSet.{0})
  let inlK : emptySSet ⟶ K' := simplicialJoinInl emptySSet Δ[0]
  let eUnit : (Δ[0] : SSet.{0}) ≅ K' := simplicialJoinLeftUnitIso initialIsInitial Δ[0]
  let h0 : K' ⟶ nerve WalkingCospan :=
    lift (stdSimplex.isTerminalObj₀.from K' ≫ SSet.stdSimplex.δ (1 : Fin 2)) (𝟙 K') ≫ hNonDegBase
  let h1 : K' ⟶ nerve WalkingCospan :=
    lift (stdSimplex.isTerminalObj₀.from K' ≫ SSet.stdSimplex.δ (0 : Fin 2)) (𝟙 K') ≫ hNonDegBase
  have hh0_pt : eUnit.hom ≫ h0 = objOf WalkingCospan.left := by
    dsimp only [h0, hNonDegBase]
    rw [← Category.assoc, ← Category.assoc, Category.assoc eUnit.hom, lift_fst, ← Category.assoc]
    have hterm : eUnit.hom ≫ stdSimplex.isTerminalObj₀.from K' = 𝟙 Δ[0] :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hterm, Category.id_comp]
    apply SSet.yonedaEquiv.injective
    apply nerve.ext_of_isThin
    funext i; fin_cases i; rfl
  have hh1_pt : eUnit.hom ≫ h1 = objOf WalkingCospan.one := by
    dsimp only [h1, hNonDegBase]
    rw [← Category.assoc, ← Category.assoc, Category.assoc eUnit.hom, lift_fst, ← Category.assoc]
    have hterm : eUnit.hom ≫ stdSimplex.isTerminalObj₀.from K' = 𝟙 Δ[0] :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hterm, Category.id_comp]
    apply SSet.yonedaEquiv.injective
    apply nerve.ext_of_isThin
    funext i; fin_cases i; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _
    exact (isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_of_leftFibrations _
        ((isLeftFibration_iff_leftFibrations _).1 isLeftFibration_pCospan) _)
  · rintro ⟨s, hs⟩
    have hcomp : lift (𝟙 (Δ[1] : SSet.{0}))
        (stdSimplex.isTerminalObj₀.from Δ[1] ≫ simplicialJoinInr emptySSet (Δ[0] : SSet.{0})) ≫
        hNonDegBase ≫ pCospan = edgeInl ≫ pCospan := by
      dsimp only [hNonDegBase]
      rw [← Category.assoc, ← Category.assoc, lift_fst, Category.id_comp]
    rw [hcomp] at hs
    have hv0 := congrArg (fun u ↦ (show ComposableArrows (Fin 2) 1 from SSet.yonedaEquiv u).obj 0) hs
    have hv1 := congrArg (fun u ↦ (show ComposableArrows (Fin 2) 1 from SSet.yonedaEquiv u).obj 1) hs
    have h01 : (0 : Fin 2) = 1 := by
      change (0 : Fin 2) = _ at hv0
      change (1 : Fin 2) = _ at hv1
      exact hv0.trans hv1.symm
    exact absurd h01 (by decide)
  · -- `h1` (`one`) is a `pCospan`-colimit: the comparison is a bijection on `d`-simplices
    -- because both domain and codomain have a unique `d`-simplex (constant at `one`).
    refine trivialKanFibrations_of_bijective_app _ (fun d ↦ ?_)
    let n := d.unop.len
    let eJoin : (Δ[n + 1] : SSet.{0}) ≅ simplicialJoin K' (Δ[n] : SSet.{0}) :=
      eqToIso (congrArg (fun k ↦ (Δ[k + 1] : SSet.{0})) (Nat.zero_add n).symm) ≪≫
        (simplicialJoinStdIso 0 n).symm ≪≫
        simplicialJoinBifunctor.mapIso (eUnit.prod (Iso.refl Δ[n]))
    let constOne : (Δ[n] : SSet.{0}) ⟶ simplicialUndercategory h1 :=
      (simplicialUndercategoryHomEquiv h1 Δ[n]).symm
        ⟨SSet.const (SSet.yonedaEquiv (objOf WalkingCospan.one)), by
          rw [SSet.comp_const]
          apply (Iso.cancel_iso_hom_left eUnit _ _).1
          rw [hh1_pt, SSet.comp_const]
          apply SSet.yonedaEquiv.injective; apply nerve.ext_of_isThin; funext i; fin_cases i; rfl⟩
    have hpt0 : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) ≫ eJoin.hom =
        eUnit.hom ≫ simplicialJoinInl K' Δ[n] := by
      apply (Iso.cancel_iso_inv_right _ _ eJoin).1
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      dsimp only [eJoin]
      rw [Iso.trans_inv, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.prod_inv,
        Iso.refl_inv, Category.assoc, Category.assoc,
        ← Category.assoc (simplicialJoinInl K' Δ[n]) (simplicialJoinBifunctor.map _),
        simplicialJoinInl_naturality, Category.assoc,
        ← Category.assoc (simplicialJoinInl Δ[0] Δ[n]) (simplicialJoinStdIso 0 n).hom,
        simplicialJoinStdIso_inl, ← Category.assoc eUnit.hom, Iso.hom_inv_id, Category.id_comp]
      have hcast : ∀ {m : ℕ} (hm : m = n) (f : ⦋0⦌ ⟶ ⦋m + 1⦌) (g : ⦋0⦌ ⟶ ⦋n + 1⦌),
          (f.toOrderHom 0).val = (g.toOrderHom 0).val →
          SSet.stdSimplex.map f ≫ (eqToIso (congrArg (fun k ↦ (Δ[k + 1] : SSet.{0})) hm)).hom =
            SSet.stdSimplex.map g := by
        rintro _ rfl f g hfg
        simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id]
        apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.objEquiv.injective
        ext j; fin_cases j; exact hfg
      exact (hcast (Nat.zero_add n) (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋n⦌)
        (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)
        (by
          change ((AugmentedSimplexCategory.inl' ⦋0⦌ ⦋n⦌).toOrderHom 0).val = 0
          simp [AugmentedSimplexCategory.inl'_eval])).symm
    have hdom_uniq : ∀ a : (simplicialUndercategory h1).obj d,
        a = SSet.yonedaEquiv constOne := by
      intro a
      let aMap : (Δ[n] : SSet.{0}) ⟶ simplicialUndercategory h1 := SSet.yonedaEquiv.symm a
      have haMap : aMap = constOne := by
        apply (simplicialUndercategoryHomEquiv h1 Δ[n]).injective
        apply Subtype.ext
        apply (Iso.cancel_iso_hom_left eJoin _ _).1
        apply SSet.yonedaEquiv.injective
        apply nerve.ext_of_isThin
        funext i
        let c : ComposableArrows WalkingCospan (n + 1) :=
          SSet.yonedaEquiv (eJoin.hom ≫ ((simplicialUndercategoryHomEquiv h1 Δ[n]) aMap).1)
        have hc0 : c.obj 0 = WalkingCospan.one := by
          rw [nerve_obj_eq (eJoin.hom ≫ ((simplicialUndercategoryHomEquiv h1 Δ[n]) aMap).1) 0,
            ← Category.assoc, hpt0, Category.assoc,
            ((simplicialUndercategoryHomEquiv h1 Δ[n]) aMap).2, hh1_pt]
          rfl
        have hci : c.obj i = WalkingCospan.one :=
          eq_one_of_hom_from_one (eqToHom hc0.symm ≫ c.map (homOfLE (Fin.zero_le i)))
        have hrhs : (show ComposableArrows WalkingCospan (n + 1) from
            SSet.yonedaEquiv (eJoin.hom ≫ ((simplicialUndercategoryHomEquiv h1 Δ[n]) constOne).1)).obj i =
            WalkingCospan.one := by
          dsimp only [constOne]
          rw [Equiv.apply_symm_apply, SSet.comp_const]
          rfl
        exact hci.trans hrhs.symm
      rw [← Equiv.apply_symm_apply SSet.yonedaEquiv a]
      exact congrArg SSet.yonedaEquiv haMap
    have hcod_uniq : ∀ b : (pullback
        (simplicialUndercategoryChange (r := inlK ≫ h1 ≫ pCospan) (inlK ≫ h1) (𝟙 emptySSet)
          pCospan (by simp))
        (simplicialUndercategoryChange (r := inlK ≫ h1 ≫ pCospan) (h1 ≫ pCospan) inlK
          (𝟙 (nerve (Fin 2))) (by simp))).obj d,
        b = (simplicialUndercategoryRelativeComparison inlK h1 pCospan).app d
          (SSet.yonedaEquiv constOne) := by
      intro b
      let bMap : (Δ[n] : SSet.{0}) ⟶ _ := SSet.yonedaEquiv.symm b
      have hbMap : bMap = constOne ≫ simplicialUndercategoryRelativeComparison inlK h1 pCospan := by
        apply pullback.hom_ext
        · -- Left leg lands in `X_{∅/} ≅ X`: vertices lie over `1 ∈ Fin 2` hence must be `one`.
          apply (simplicialUndercategoryHomEquiv (inlK ≫ h1) Δ[n]).injective
          apply Subtype.ext
          let eEmpty : (Δ[n] : SSet.{0}) ≅ simplicialJoin emptySSet (Δ[n] : SSet.{0}) :=
            simplicialJoinLeftUnitIso initialIsInitial Δ[n]
          apply (Iso.cancel_iso_hom_left eEmpty _ _).1
          apply SSet.yonedaEquiv.injective
          apply nerve.ext_of_isThin
          funext i
          let fX : (Δ[n] : SSet.{0}) ⟶ nerve WalkingCospan :=
            eEmpty.hom ≫ ((simplicialUndercategoryHomEquiv (inlK ≫ h1) Δ[n])
              (bMap ≫ pullback.fst _ _)).1
          let gS : simplicialJoin K' (Δ[n] : SSet.{0}) ⟶ nerve (Fin 2) :=
            ((simplicialUndercategoryHomEquiv (h1 ≫ pCospan) Δ[n]) (bMap ≫ pullback.snd _ _)).1
          have hcond : fX ≫ pCospan = eEmpty.hom ≫
              simplicialJoinBifunctor.map (inlK ×ₘ 𝟙 (Δ[n] : SSet.{0})) ≫ gS := by
            have hpb : (bMap ≫ pullback.fst _ _) ≫
                simplicialUndercategoryChange (r := inlK ≫ h1 ≫ pCospan) (inlK ≫ h1)
                  (𝟙 emptySSet) pCospan (by simp) =
                (bMap ≫ pullback.snd _ _) ≫
                simplicialUndercategoryChange (r := inlK ≫ h1 ≫ pCospan) (h1 ≫ pCospan)
                  inlK (𝟙 (nerve (Fin 2))) (by simp) :=
              (Category.assoc _ _ _).trans
                ((congrArg (bMap ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm)
            have h := congrArg (fun u ↦ eEmpty.hom ≫
                ((simplicialUndercategoryHomEquiv (inlK ≫ h1 ≫ pCospan) Δ[n]) u).1) hpb
            rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change] at h
            have hid : simplicialJoinBifunctor.map (𝟙 emptySSet ×ₘ 𝟙 (Δ[n] : SSet.{0})) = 𝟙 _ := by
              rw [← prod_id]; exact simplicialJoinBifunctor.map_id _
            calc fX ≫ pCospan
                = eEmpty.hom ≫
                    (((simplicialUndercategoryHomEquiv (inlK ≫ h1) Δ[n])
                      (bMap ≫ pullback.fst _ _)).1 ≫ pCospan) := Category.assoc _ _ _
              _ = eEmpty.hom ≫
                    (𝟙 _ ≫ ((simplicialUndercategoryHomEquiv (inlK ≫ h1) Δ[n])
                      (bMap ≫ pullback.fst _ _)).1 ≫ pCospan) :=
                    congrArg (eEmpty.hom ≫ ·) (Category.id_comp _).symm
              _ = eEmpty.hom ≫
                    (simplicialJoinBifunctor.map (𝟙 emptySSet ×ₘ 𝟙 (Δ[n] : SSet.{0})) ≫
                      ((simplicialUndercategoryHomEquiv (inlK ≫ h1) Δ[n])
                        (bMap ≫ pullback.fst _ _)).1 ≫ pCospan) :=
                    congrArg (fun k ↦ eEmpty.hom ≫ k ≫ _) hid.symm
              _ = eEmpty.hom ≫
                    (simplicialJoinBifunctor.map (inlK ×ₘ 𝟙 (Δ[n] : SSet.{0})) ≫ gS ≫
                      𝟙 (nerve (Fin 2))) := h
              _ = eEmpty.hom ≫ simplicialJoinBifunctor.map (inlK ×ₘ 𝟙 (Δ[n] : SSet.{0})) ≫ gS :=
                    congrArg (fun k ↦ eEmpty.hom ≫
                      simplicialJoinBifunctor.map (inlK ×ₘ 𝟙 (Δ[n] : SSet.{0})) ≫ k)
                      (Category.comp_id gS)
          let cS : ComposableArrows (Fin 2) (n + 1) := SSet.yonedaEquiv (eJoin.hom ≫ gS)
          have hcS0 : cS.obj 0 = 1 := by
            rw [nerve_obj_eq (eJoin.hom ≫ gS) 0, ← Category.assoc, hpt0, Category.assoc,
              ((simplicialUndercategoryHomEquiv (h1 ≫ pCospan) Δ[n]) _).2, ← Category.assoc,
              hh1_pt]
            rfl
          have hcSi : cS.obj i.succ = 1 := by
            have hle : (1 : Fin 2) ≤ cS.obj i.succ := by
              rw [← hcS0]
              exact leOfHom (cS.map (homOfLE (Fin.zero_le i.succ)))
            exact le_antisymm (Fin.le_last _) hle
          have hfx_p : FCospan.obj ((show ComposableArrows WalkingCospan n from
              SSet.yonedaEquiv fX).obj i) = 1 := by
            have hcomm : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) ≫
                eEmpty.hom ≫ simplicialJoinBifunctor.map (inlK ×ₘ 𝟙 (Δ[n] : SSet.{0})) =
                SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i.succ) ≫ eJoin.hom := by
              apply (Iso.cancel_iso_inv_right _ _ eJoin).1
              rw [Category.assoc (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i.succ)),
                Iso.hom_inv_id, Category.comp_id]
              dsimp only [eJoin, eEmpty]
              rw [Iso.trans_inv, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.prod_inv,
                Iso.refl_inv, simplicialJoinLeftUnitIso_hom, Category.assoc, Category.assoc,
                ← Category.assoc (simplicialJoinInr emptySSet Δ[n]), simplicialJoinInr_naturality,
                Category.id_comp, Category.assoc, ← Category.assoc (simplicialJoinInr K' Δ[n]),
                simplicialJoinInr_naturality, Category.id_comp,
                ← Category.assoc (simplicialJoinInr Δ[0] Δ[n]), simplicialJoinStdIso_inr]
              have hcast : ∀ {m : ℕ} (hm : m = n) (f : ⦋0⦌ ⟶ ⦋m + 1⦌) (g : ⦋0⦌ ⟶ ⦋n + 1⦌),
                  (f.toOrderHom 0).val = (g.toOrderHom 0).val →
                  SSet.stdSimplex.map f ≫
                    (eqToIso (congrArg (fun k ↦ (Δ[k + 1] : SSet.{0})) hm)).hom =
                    SSet.stdSimplex.map g := by
                rintro _ rfl f g hfg
                simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id]
                apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.objEquiv.injective
                ext j; fin_cases j; exact hfg
              rw [← Category.assoc, ← SSet.stdSimplex.map_comp]
              exact hcast (Nat.zero_add n)
                (SimplexCategory.const ⦋0⦌ ⦋n⦌ i ≫ AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n⦌)
                (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i.succ)
                (by
                  change ((AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n⦌).toOrderHom i).val = i.succ.val
                  simp only [AugmentedSimplexCategory.inr'_eval, Fin.val_cast, Fin.val_natAdd,
                    Fin.val_succ]
                  omega)
            have hpt : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) ≫ fX ≫ pCospan =
                SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i.succ) ≫
                  eJoin.hom ≫ gS := by
              calc SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) ≫ fX ≫ pCospan
                  = SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) ≫
                      eEmpty.hom ≫ simplicialJoinBifunctor.map (inlK ×ₘ 𝟙 (Δ[n] : SSet.{0})) ≫
                      gS := congrArg (_ ≫ ·) hcond
                _ = (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) ≫
                      eEmpty.hom ≫ simplicialJoinBifunctor.map (inlK ×ₘ 𝟙 (Δ[n] : SSet.{0}))) ≫
                      gS := by simp only [Category.assoc]
                _ = (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i.succ) ≫
                      eJoin.hom) ≫ gS := congrArg (· ≫ gS) hcomm
                _ = SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i.succ) ≫
                      eJoin.hom ≫ gS := Category.assoc _ _ _
            have hlhs : FCospan.obj ((show ComposableArrows WalkingCospan n from
                SSet.yonedaEquiv fX).obj i) =
                (show ComposableArrows (Fin 2) 0 from SSet.yonedaEquiv
                  (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) ≫ fX ≫ pCospan)).obj 0 := by
              rw [← nerve_obj_eq (fX ≫ pCospan) i]
              rfl
            rw [hlhs, hpt, ← nerve_obj_eq (eJoin.hom ≫ gS) i.succ]
            exact hcSi
          have hobj : (show ComposableArrows WalkingCospan n from SSet.yonedaEquiv fX).obj i =
              WalkingCospan.one := by
            generalize hdef : (show ComposableArrows WalkingCospan n from
              SSet.yonedaEquiv fX).obj i = obj at hfx_p ⊢
            rcases obj with _ | ⟨⟨⟩⟩
            · rfl
            · exact absurd hfx_p (by decide)
            · exact absurd hfx_p (by decide)
          have hrhs : (show ComposableArrows WalkingCospan n from
              SSet.yonedaEquiv (eEmpty.hom ≫ ((simplicialUndercategoryHomEquiv (inlK ≫ h1) Δ[n])
                ((constOne ≫ simplicialUndercategoryRelativeComparison inlK h1 pCospan) ≫
                  pullback.fst _ _)).1)).obj i = WalkingCospan.one := by
            have hleg : (constOne ≫ simplicialUndercategoryRelativeComparison inlK h1 pCospan) ≫
                pullback.fst _ _ =
                constOne ≫ simplicialUndercategoryChange (r := inlK ≫ h1) h1 inlK
                  (𝟙 (nerve WalkingCospan)) (by simp) :=
              (Category.assoc _ _ _).trans
                (congrArg (constOne ≫ ·) (simplicialUndercategoryRelativeComparison_fst _ _ _))
            rw [hleg, simplicialUndercategoryHomEquiv_change, Category.comp_id]
            dsimp only [constOne]
            rw [Equiv.apply_symm_apply, SSet.comp_const, SSet.comp_const]
            rfl
          exact hobj.trans hrhs.symm
        · -- Right leg lands in `(nerve (Fin 2))_{1/}`, where every `d`-simplex is constantly `1`.
          apply (simplicialUndercategoryHomEquiv (h1 ≫ pCospan) Δ[n]).injective
          apply Subtype.ext
          apply (Iso.cancel_iso_hom_left eJoin _ _).1
          apply SSet.yonedaEquiv.injective
          apply nerve.ext_of_isThin
          funext i
          let gL : simplicialJoin K' (Δ[n] : SSet.{0}) ⟶ nerve (Fin 2) :=
            ((simplicialUndercategoryHomEquiv (h1 ≫ pCospan) Δ[n]) (bMap ≫ pullback.snd _ _)).1
          let cL : ComposableArrows (Fin 2) (n + 1) := SSet.yonedaEquiv (eJoin.hom ≫ gL)
          have hcL0 : cL.obj 0 = 1 := by
            rw [nerve_obj_eq (eJoin.hom ≫ gL) 0, ← Category.assoc, hpt0, Category.assoc,
              ((simplicialUndercategoryHomEquiv (h1 ≫ pCospan) Δ[n]) _).2, ← Category.assoc,
              hh1_pt]
            rfl
          have hcLi : cL.obj i = 1 := by
            have hle : (1 : Fin 2) ≤ cL.obj i := by
              rw [← hcL0]
              exact leOfHom (cL.map (homOfLE (Fin.zero_le i)))
            exact le_antisymm (Fin.le_last _) hle
          let gR : simplicialJoin K' (Δ[n] : SSet.{0}) ⟶ nerve (Fin 2) :=
            ((simplicialUndercategoryHomEquiv (h1 ≫ pCospan) Δ[n])
              ((constOne ≫ simplicialUndercategoryRelativeComparison inlK h1 pCospan) ≫
                pullback.snd _ _)).1
          have hcRi : (show ComposableArrows (Fin 2) (n + 1) from
              SSet.yonedaEquiv (eJoin.hom ≫ gR)).obj i = 1 := by
            have hleg : (constOne ≫ simplicialUndercategoryRelativeComparison inlK h1 pCospan) ≫
                pullback.snd _ _ =
                constOne ≫ simplicialUndercategoryChange (r := h1 ≫ pCospan) h1 (𝟙 K') pCospan
                  (by simp) :=
              (Category.assoc _ _ _).trans
                (congrArg (constOne ≫ ·) (simplicialUndercategoryRelativeComparison_snd _ _ _))
            have hid : simplicialJoinBifunctor.map (𝟙 K' ×ₘ 𝟙 (Δ[n] : SSet.{0})) = 𝟙 _ := by
              rw [← prod_id]; exact simplicialJoinBifunctor.map_id _
            have hgR : gR = SSet.const (SSet.yonedaEquiv (objOf WalkingCospan.one)) ≫ pCospan := by
              dsimp only [gR]
              rw [hleg, simplicialUndercategoryHomEquiv_change, hid, Category.id_comp]
              dsimp only [constOne]
              rw [Equiv.apply_symm_apply]
            rw [hgR, SSet.const_comp, SSet.comp_const]
            rfl
          exact hcLi.trans hcRi.symm
      exact (Equiv.apply_symm_apply SSet.yonedaEquiv b).symm.trans
        ((congrArg SSet.yonedaEquiv hbMap).trans (SSet.yonedaEquiv_comp _ _))
    refine ⟨fun a₁ a₂ _ ↦ (hdom_uniq a₁).trans (hdom_uniq a₂).symm,
      fun b ↦ ⟨SSet.yonedaEquiv constOne, (hcod_uniq b).symm⟩⟩
  · -- `h0` (`left`) is NOT a `pCospan`-colimit: `(right, 0 → 0)` has no lift in `X_{left/}`.
    intro hTriv
    let eEmpty : (Δ[0] : SSet.{0}) ≅ simplicialJoin emptySSet (Δ[0] : SSet.{0}) :=
      simplicialJoinLeftUnitIso initialIsInitial Δ[0]
    let cX : (Δ[0] : SSet.{0}) ⟶ simplicialUndercategory (inlK ≫ h0) :=
      (simplicialUndercategoryHomEquiv (inlK ≫ h0) Δ[0]).symm
        ⟨eEmpty.inv ≫ objOf WalkingCospan.right, initialIsInitial.hom_ext _ _⟩
    let cS : (Δ[0] : SSet.{0}) ⟶ simplicialUndercategory (h0 ≫ pCospan) :=
      (simplicialUndercategoryHomEquiv (h0 ≫ pCospan) Δ[0]).symm
        ⟨SSet.const (SSet.yonedaEquiv (objOf (0 : Fin 2))), by
          rw [SSet.comp_const]
          apply (Iso.cancel_iso_hom_left eUnit _ _).1
          rw [← Category.assoc, hh0_pt, SSet.comp_const]
          apply SSet.yonedaEquiv.injective; apply nerve.ext_of_isThin; funext i; fin_cases i; rfl⟩
    have hcompat : cX ≫ simplicialUndercategoryChange (r := inlK ≫ h0 ≫ pCospan) (inlK ≫ h0)
        (𝟙 emptySSet) pCospan (by simp) =
        cS ≫ simplicialUndercategoryChange (r := inlK ≫ h0 ≫ pCospan) (h0 ≫ pCospan) inlK
          (𝟙 (nerve (Fin 2))) (by simp) := by
      apply (simplicialUndercategoryHomEquiv (inlK ≫ h0 ≫ pCospan) Δ[0]).injective
      apply Subtype.ext
      apply (Iso.cancel_iso_hom_left eEmpty _ _).1
      rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change,
        Category.comp_id]
      have hid : simplicialJoinBifunctor.map (𝟙 emptySSet ×ₘ 𝟙 (Δ[0] : SSet.{0})) = 𝟙 _ := by
        rw [← prod_id]; exact simplicialJoinBifunctor.map_id _
      rw [hid, Category.id_comp]
      dsimp only [cX, cS]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← Category.assoc, Iso.hom_inv_id_assoc,
        SSet.comp_const, SSet.comp_const]
      apply SSet.yonedaEquiv.injective; apply nerve.ext_of_isThin; funext i; fin_cases i; rfl
    let bMap : (Δ[0] : SSet.{0}) ⟶ _ := pullback.lift cX cS hcompat
    obtain ⟨a, ha⟩ := surjective_app_zero_of_trivialKanFibrations hTriv (SSet.yonedaEquiv bMap)
    let aMap : (Δ[0] : SSet.{0}) ⟶ simplicialUndercategory h0 := SSet.yonedaEquiv.symm a
    have haMap : aMap ≫ simplicialUndercategoryRelativeComparison inlK h0 pCospan = bMap := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact ha
    have hfst : aMap ≫ simplicialUndercategoryChange (r := inlK ≫ h0) h0 inlK
        (𝟙 (nerve WalkingCospan)) (by simp) = cX :=
      calc aMap ≫ simplicialUndercategoryChange (r := inlK ≫ h0) h0 inlK
              (𝟙 (nerve WalkingCospan)) (by simp)
          = aMap ≫ (simplicialUndercategoryRelativeComparison inlK h0 pCospan ≫ pullback.fst _ _) :=
            congrArg (aMap ≫ ·) (simplicialUndercategoryRelativeComparison_fst inlK h0 pCospan).symm
        _ = (aMap ≫ simplicialUndercategoryRelativeComparison inlK h0 pCospan) ≫ pullback.fst _ _ :=
            (Category.assoc _ _ _).symm
        _ = bMap ≫ pullback.fst _ _ := congrArg (· ≫ pullback.fst _ _) haMap
        _ = cX := pullback.lift_fst _ _ _
    let g : simplicialJoin K' (Δ[0] : SSet.{0}) ⟶ nerve WalkingCospan :=
      ((simplicialUndercategoryHomEquiv h0 Δ[0]) aMap).1
    let e1 : (Δ[1] : SSet.{0}) ≅ simplicialJoin K' (Δ[0] : SSet.{0}) :=
      (simplicialJoinStdIso 0 0).symm ≪≫
        simplicialJoinBifunctor.mapIso (eUnit.prod (Iso.refl Δ[0]))
    let arr : ComposableArrows WalkingCospan 1 := SSet.yonedaEquiv (e1.hom ≫ g)
    have hsrc : arr.obj 0 = WalkingCospan.left := by
      have hpt : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫ e1.hom =
          eUnit.hom ≫ simplicialJoinInl K' Δ[0] := by
        apply (Iso.cancel_iso_inv_right _ _ e1).1
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        dsimp only [e1]
        rw [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.prod_inv, Iso.refl_inv,
          Category.assoc, ← Category.assoc (simplicialJoinInl K' Δ[0]),
          simplicialJoinInl_naturality, Category.assoc, simplicialJoinStdIso_inl,
          ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
        apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.objEquiv.injective
        ext j; fin_cases j; rfl
      rw [nerve_obj_eq (e1.hom ≫ g) 0, ← Category.assoc, hpt, Category.assoc,
        ((simplicialUndercategoryHomEquiv h0 Δ[0]) aMap).2, hh0_pt]
      rfl
    have htgt : arr.obj 1 = WalkingCospan.right := by
      have hpt : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ e1.hom =
          eEmpty.hom ≫ simplicialJoinBifunctor.map (inlK ×ₘ 𝟙 (Δ[0] : SSet.{0})) := by
        apply (Iso.cancel_iso_inv_right _ _ e1).1
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        dsimp only [e1, eEmpty]
        rw [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.prod_inv, Iso.refl_inv,
          simplicialJoinLeftUnitIso_hom, Category.assoc,
          ← Category.assoc (simplicialJoinInr emptySSet Δ[0]), simplicialJoinInr_naturality,
          Category.id_comp, ← Category.assoc (simplicialJoinInr K' Δ[0]),
          simplicialJoinInr_naturality, Category.id_comp, simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.objEquiv.injective
        ext j; fin_cases j; rfl
      have hrest := congrArg (fun u ↦ eEmpty.hom ≫
          ((simplicialUndercategoryHomEquiv (inlK ≫ h0) Δ[0]) u).1) hfst
      rw [simplicialUndercategoryHomEquiv_change, Category.comp_id] at hrest
      dsimp only [cX] at hrest
      rw [Equiv.apply_symm_apply, Iso.hom_inv_id_assoc] at hrest
      rw [nerve_obj_eq (e1.hom ≫ g) 1, ← Category.assoc, hpt, Category.assoc, hrest]
      rfl
    exact noArrowLeftRight (arr.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) hsrc htgt

end

end RelativeColimitCocartesianHomotopyExamples

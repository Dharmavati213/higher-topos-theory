module

public import HigherToposTheory.Chapter4.DiagramDecompositionSimplexJoin

/-!
# The second assertion of HTT Proposition 4.2.3.4

[HTT Proposition 4.2.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=267), printed
pp. 249–250 (April 9, 2017). Let `q : K_F → C` restrict to `p` on `K` and to a colimit diagram
along each `π′_I : K_I^▷ → K_F`. Then the restriction `C_{q/} → C_{p/}` is a trivial Kan
fibration. `trivialKanFibrations_decompositionRestrict` proves this for every simplicial set `C`
and colimit diagrams in the Book's sense. `trivialKanFibrations_decompositionRestrict_of_isHInitial`
is the printed form, for an ∞-category `C` and colimits as in Definition 1.2.13.4. Together with
the first assertion (`HigherToposTheory.Chapter4.DiagramDecompositionExtension`) this gives the
whole proposition (`extension_and_trivialKanFibrations` and
`extension_and_trivialKanFibrations_of_isHInitial`).

## A variant route

The source composes a transfinite tower of trivial fibrations, each a pullback of one given by
Lemma 4.2.3.3. The Book does not use Lemma 4.2.3.3. It solves each lifting problem with the
construction of the first assertion, filling cells through an isomorphism.

* A lifting problem for `∂Δ[m] ⊆ Δ[m]` is an extension problem along
  `W = (K ⋆ Δ[m]) ∪ (K_F ⋆ ∂Δ[m]) ⊆ K_F ⋆ Δ[m]` (`simplexJoinBoundary`), by
  `hasLiftingProperty_restrict_of_extend` and the pushout `simplicialJoin_isPushout`.
* The isomorphism `K_F ⋆ Δ[m] ≅ K_{F′}` of
  `HigherToposTheory.Chapter4.DiagramDecompositionSimplexJoin` carries `W` onto `K′_{X₀}`
  (`range_simplexJoinBoundary_le`, `range_joinBoundary_le`). The simplices of the join are
  sorted through the concrete join: the pure ones lie in `K_F` or in `Δ[m]`, and a mixed one goes
  to a splice. A splice lies in `K′_{X₀}` exactly when its simplex
  of `K_F` lies in `K` or its simplex of `Δ[m]` lies in `∂Δ[m]`.
* The induced map on `K′_{X₀}` restricts to `q` on `K_F`, so its restrictions along the `π′_I`
  are colimit diagrams, and it extends over `K_{F′}` (`exists_joinDiagram_extension`). Composing
  with the isomorphism solves the extension problem (`hasLiftingProperty_decompositionRestrict`).
-/

@[expose] public section

universe u

open CategoryTheory Opposite SimplexCategory Limits
open scoped Simplicial CategoryTheory.Prod
open HigherToposTheory.DiagramDecompositionRetraction.Assembly (Shape BlockOperator reindex)
open LeanFormalizations.Quasicategories (UniqueMixedSimplices)
open AugmentedSimplexCategory (inl' inr')

namespace HigherToposTheory.DiagramDecomposition

noncomputable section

/-! ### Faces of the mixed simplices of a concrete join -/

section ConcreteFaces

variable {L Y : SSet.{u}} {D : CutFamily.{u}}

theorem concreteJoinInr_comp_inv :
    concreteJoinInr ≫ inv (concreteJoinComparison L Y) = simplicialJoinInr L Y := by
  rw [IsIso.comp_inv_eq, simplicialJoinInr_concreteJoinComparison]

/-- A map out of a concrete join sends the face of a mixed simplex spanned by its prefix to the
image of the simplex of `L`. -/
theorem app_mixed_restrict_inl (G : concreteJoin L Y ⟶ D.toSSet) {p q : ℕ} (x : L _⦋p⦌)
    (y : Y _⦋q⦌) (h : (Shape.mixed p q).total = p + q + 1 + 1) :
    (G.app (op ⦋p + q + 1⦌) (⟨.mixed p q, h, (x, y)⟩ : (joinFamily L Y).Simplex _)).restrict
      (inl' ⦋p⦌ ⦋q⦌).toOrderHom = G.app _ (concreteJoinInl.app (op ⦋p⦌) x) := by
  refine (NatTrans.naturality_apply G (inl' ⦋p⦌ ⦋q⦌).op _).symm.trans (congrArg (G.app _) ?_)
  refine (CutFamily.Simplex.restrict_inl_mixed (D := joinFamily L Y) (x, y) h).trans ?_
  change (⟨.leftOnly p, rfl, L.map (𝟙 ⦋p⦌).op x⟩ : (joinFamily L Y).Simplex p) = _
  rw [op_id, Functor.map_id_apply]
  rfl

/-- A map out of a concrete join sends the face of a mixed simplex spanned by its suffix to the
image of the simplex of `Y`. -/
theorem app_mixed_restrict_inr (G : concreteJoin L Y ⟶ D.toSSet) {p q : ℕ} (x : L _⦋p⦌)
    (y : Y _⦋q⦌) (h : (Shape.mixed p q).total = p + q + 1 + 1) :
    (G.app (op ⦋p + q + 1⦌) (⟨.mixed p q, h, (x, y)⟩ : (joinFamily L Y).Simplex _)).restrict
      (inr' ⦋p⦌ ⦋q⦌).toOrderHom = G.app _ (concreteJoinInr.app (op ⦋q⦌) y) := by
  refine (NatTrans.naturality_apply G (inr' ⦋p⦌ ⦋q⦌).op _).symm.trans (congrArg (G.app _) ?_)
  refine (CutFamily.Simplex.restrict_inr_mixed (D := joinFamily L Y) (x, y) h).trans ?_
  change (⟨.rightOnly q, _, Y.map (𝟙 ⦋q⦌).op y⟩ : (joinFamily L Y).Simplex q) = _
  rw [op_id, Functor.map_id_apply]
  rfl

end ConcreteFaces

/-! ### The subset `(K ⋆ Δ[m]) ∪ (K_F ⋆ ∂Δ[m])` and `K′_{X₀}` -/

section Subset

variable {K : SSet.{u}} {I : Type u} [SmallCategory I] (m : ℕ) (F : I ⥤ Over K)

/-- The comparison `K_F ⋆ Δ[m] → K_{F′}` on the concrete join. -/
abbrev concreteJoinComparisonJoin :
    concreteJoin (decompositionSSet F) Δ[m] ⟶ decompositionSSet (joinDiagram m F) :=
  inv (concreteJoinComparison _ _) ≫ joinComparison m F

theorem concreteJoinInl_comparisonJoin :
    concreteJoinInl ≫ concreteJoinComparisonJoin m F = (joinDiagramHom m F).map := by
  rw [← Category.assoc, concreteJoinInl_comp_inv, simplicialJoinInl_joinComparison]

theorem concreteJoinInr_comparisonJoin :
    concreteJoinInr ≫ concreteJoinComparisonJoin m F = ordinalInclusion m F := by
  rw [← Category.assoc, concreteJoinInr_comp_inv, simplicialJoinInr_joinComparison]

variable {m F} in
/-- A simplex of `K_{F′}` with the faces of a splice of `x ∈ K_F` and `y ∈ Δ[m]` lies in
`K′_{X₀}` exactly when `x` lies in `K` or `y` misses a vertex of `[m]`. -/
theorem mem_decompositionSubcomplex_joinBoundary_iff {p q : ℕ} (x : (cutFamily F).Simplex p)
    (y : Fin (q + 1) →o Fin (m + 1)) (t : (cutFamily (joinDiagram m F)).Simplex (p + q + 1))
    (h₁ : t.restrict (inl' ⦋p⦌ ⦋q⦌).toOrderHom = (joinDiagramHom m F).map.app (op ⦋p⦌) x)
    (h₂ : t.restrict (inr' ⦋p⦌ ⦋q⦌).toOrderHom =
      ⟨.rightOnly q, Nat.zero_add _, reindex (ordinalChain m) y⟩) :
    t ∈ (decompositionSubcomplex (joinDiagram m F) (joinBoundary I m)).obj (op ⦋p + q + 1⦌) ↔
      x.shape = .leftOnly p ∨ ¬ Function.Surjective y := by
  rw [eq_splice x y t h₁ h₂]
  exact splice_mem_joinBoundary_iff x y

end Subset

/-! ### `(K ⋆ Δ[m]) ∪ (K_F ⋆ ∂Δ[m])` corresponds to `K′_{X₀}` -/

section Identification

variable {K : SSet.{u}} {I : Type u} [SmallCategory I] (m : ℕ) (F : I ⥤ Over K)

private theorem inv_app_app {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] {n : SimplexCategoryᵒᵖ}
    (x : X.obj n) :
    (inv f).app n (f.app n x) = x :=
  congrArg (fun g : X ⟶ X ↦ g.app n x) (IsIso.hom_inv_id f)

private theorem app_inv_app {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] {n : SimplexCategoryᵒᵖ}
    (y : Y.obj n) :
    f.app n ((inv f).app n y) = y :=
  congrArg (fun g : Y ⟶ Y ↦ g.app n y) (IsIso.inv_hom_id f)

/-- The simplicial subset `(K ⋆ Δ[m]) ∪ (K_F ⋆ ∂Δ[m])` of `K_F ⋆ Δ[m]`. -/
abbrev simplexJoinBoundary : (simplicialJoin (decompositionSSet F) Δ[m]).Subcomplex :=
  SSet.Subcomplex.range (simplicialJoinBifunctor.map (prefixInclusion F ×ₘ 𝟙 (Δ[m] : SSet.{u}))) ⊔
    SSet.Subcomplex.range
      (simplicialJoinBifunctor.map (𝟙 (decompositionSSet F) ×ₘ (SSet.boundary m).ι))

/-- On `K_F ⋆ ∂Δ[m]` the comparison factors through the concrete join. -/
theorem map_boundary_joinComparison :
    simplicialJoinBifunctor.map (𝟙 (decompositionSSet F) ×ₘ (SSet.boundary m).ι) ≫
        joinComparison m F =
      concreteJoinComparison _ _ ≫ concreteJoinMapRight (SSet.boundary m).ι ≫
        inv (concreteJoinComparison _ _) ≫ joinComparison m F := by
  rw [← Category.assoc (concreteJoinComparison _ _), ← concreteJoinComparison_naturality,
    Category.assoc, IsIso.hom_inv_id_assoc]

/-- The faces of the image of a mixed simplex of the concrete join `K_F ⋆ Δ[m]` in `K_{F′}`. -/
theorem concreteJoinComparisonJoin_mixed {p q : ℕ} (x : (decompositionSSet F) _⦋p⦌)
    (y : (Δ[m] : SSet.{u}) _⦋q⦌) (h : (Shape.mixed p q).total = p + q + 1 + 1) :
    ((concreteJoinComparisonJoin m F).app _ ⟨.mixed p q, h, (x, y)⟩).restrict
        (inl' ⦋p⦌ ⦋q⦌).toOrderHom = (joinDiagramHom m F).map.app (op ⦋p⦌) x ∧
      ((concreteJoinComparisonJoin m F).app _ ⟨.mixed p q, h, (x, y)⟩).restrict
        (inr' ⦋p⦌ ⦋q⦌).toOrderHom = ⟨.rightOnly q, Nat.zero_add _,
          reindex (ordinalChain m) (SSet.stdSimplex.asOrderHom y)⟩ :=
  ⟨(app_mixed_restrict_inl _ x y h).trans
    (congrArg (fun f ↦ f.app (op ⦋p⦌) x) (concreteJoinInl_comparisonJoin m F)),
  (app_mixed_restrict_inr _ x y h).trans
    (congrArg (fun f ↦ f.app (op ⦋q⦌) y) (concreteJoinInr_comparisonJoin m F))⟩

/-- The comparison carries `(K ⋆ Δ[m]) ∪ (K_F ⋆ ∂Δ[m])` into `K′_{X₀}`. -/
theorem range_simplexJoinBoundary_le :
    SSet.Subcomplex.range ((simplexJoinBoundary m F).ι ≫ joinComparison m F) ≤
      decompositionSubcomplex (joinDiagram m F) (joinBoundary I m) := by
  rintro ⟨⟨n⟩⟩ _ ⟨⟨z, hz⟩, rfl⟩
  change (joinComparison m F).app _ z ∈ _
  rcases hz with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · change (simplicialJoinBifunctor.map _ ≫ joinComparison m F).app _ w ∈ _
    rw [map_prefixInclusion_joinComparison]
    exact range_cellMap_le (joinDiagram m F) (σ := ordinalChain m) (X := joinBoundary I m)
      (Or.inl fun _ ↦ ⟨_, rfl⟩) _ ⟨(concreteJoinComparison K Δ[m]).app _ w, rfl⟩
  · change (simplicialJoinBifunctor.map _ ≫ joinComparison m F).app _ w ∈ _
    rw [map_boundary_joinComparison]
    change (concreteJoinComparisonJoin m F).app _ ((concreteJoinMapRight (SSet.boundary m).ι).app _
      ((concreteJoinComparison _ _).app _ w)) ∈ _
    generalize (concreteJoinComparison _ _).app _ w = s
    obtain ⟨sh, hsh, d⟩ := s
    cases sh with
    | leftOnly k =>
      obtain rfl : n = k := by
        simp only [Shape.total, Shape.frontCount, Shape.backCount] at hsh; omega
      exact Set.mem_of_eq_of_mem
        (congrArg (fun f ↦ f.app (op ⦋n⦌) d) (concreteJoinInl_comparisonJoin m F))
        (range_joinDiagramHom_map_le m F _ ⟨d, rfl⟩)
    | rightOnly k =>
      obtain rfl : n = k := by
        simp only [Shape.total, Shape.frontCount, Shape.backCount] at hsh; omega
      exact Set.mem_of_eq_of_mem
        (congrArg (fun f ↦ f.app (op ⦋n⦌) d.1) (concreteJoinInr_comparisonJoin m F))
        (Or.inl fun _ ↦ ⟨_, rfl⟩)
    | mixed p q =>
      obtain rfl : n = p + q + 1 := by
        simp only [Shape.total, Shape.frontCount, Shape.backCount] at hsh; omega
      obtain ⟨h₁, h₂⟩ := concreteJoinComparisonJoin_mixed m F d.1 d.2.1 hsh
      exact (mem_decompositionSubcomplex_joinBoundary_iff _ _ _ h₁ h₂).2 (Or.inr d.2.2)

/-- The comparison carries `K′_{X₀}` into `(K ⋆ Δ[m]) ∪ (K_F ⋆ ∂Δ[m])`. -/
theorem range_joinBoundary_le :
    SSet.Subcomplex.range ((decompositionSubcomplex (joinDiagram m F) (joinBoundary I m)).ι ≫
      inv (joinComparison m F)) ≤ simplexJoinBoundary m F := by
  rintro ⟨⟨n⟩⟩ _ ⟨⟨t, ht⟩, rfl⟩
  change (inv (joinComparison m F)).app _ t ∈ _
  obtain ⟨s, rfl⟩ : ∃ s, (concreteJoinComparisonJoin m F).app _ s = t :=
    ⟨(concreteJoinComparison _ _).app _ ((inv (joinComparison m F)).app _ t), by
      change (joinComparison m F).app _ ((inv (concreteJoinComparison _ _)).app _
        ((concreteJoinComparison _ _).app _ _)) = t
      rw [inv_app_app]
      exact app_inv_app (joinComparison m F) t⟩
  change (inv (joinComparison m F)).app _ ((joinComparison m F).app _
    ((inv (concreteJoinComparison _ _)).app _ s)) ∈ _
  rw [inv_app_app]
  obtain ⟨sh, hsh, d⟩ := s
  cases sh with
  | leftOnly k =>
    obtain rfl : n = k := by
      simp only [Shape.total, Shape.frontCount, Shape.backCount] at hsh; omega
    exact Or.inr ⟨(simplicialJoinInl _ _).app _ d,
      (congrArg (fun f : decompositionSSet F ⟶ simplicialJoin (decompositionSSet F) Δ[m] ↦
        f.app (op ⦋n⦌) d) (simplicialJoinInl_naturality (𝟙 _) (SSet.boundary m).ι)).trans
      (congrArg (fun f : decompositionSSet F ⟶ simplicialJoin (decompositionSSet F) Δ[m] ↦
        f.app (op ⦋n⦌) d) (concreteJoinInl_comp_inv (Y := Δ[m]))).symm⟩
  | rightOnly k =>
    obtain rfl : n = k := by
      simp only [Shape.total, Shape.frontCount, Shape.backCount] at hsh; omega
    exact Or.inl ⟨(simplicialJoinInr _ _).app _ d,
      (congrArg (fun f : (Δ[m] : SSet.{u}) ⟶ simplicialJoin (decompositionSSet F) Δ[m] ↦
        f.app (op ⦋n⦌) d) (simplicialJoinInr_naturality (prefixInclusion F)
          (𝟙 (Δ[m] : SSet.{u})))).trans
      (congrArg (fun f : (Δ[m] : SSet.{u}) ⟶ simplicialJoin (decompositionSSet F) Δ[m] ↦
        f.app (op ⦋n⦌) d) (concreteJoinInr_comp_inv (L := decompositionSSet F))).symm⟩
  | mixed p q =>
    obtain rfl : n = p + q + 1 := by
      simp only [Shape.total, Shape.frontCount, Shape.backCount] at hsh; omega
    obtain ⟨x, y⟩ := d
    obtain ⟨h₁, h₂⟩ := concreteJoinComparisonJoin_mixed m F x y hsh
    rcases (mem_decompositionSubcomplex_joinBoundary_iff _ _ _ h₁ h₂).1 ht with hx | hy
    · obtain ⟨sx, hsx, e⟩ := x
      change sx = _ at hx
      subst hx
      -- the simplex lies in the cell of `[m]`, the image of `K ⋆ Δ[m]`
      let s' : (concreteJoin K Δ[m]) _⦋p + q + 1⦌ := ⟨.mixed p q, hsh, (e, y)⟩
      have hcell : (cellMap (joinDiagram m F) (ordinalChain m)).app _ s' =
          (concreteJoinComparisonJoin m F).app _ ⟨.mixed p q, hsh, (⟨.leftOnly p, hsx, e⟩, y)⟩ :=
        (eq_splice _ _ _ (app_mixed_restrict_inl _ e y hsh)
          (app_mixed_restrict_inr _ e y hsh)).trans (eq_splice _ _ _ h₁ h₂).symm
      have he := congrArg ((inv (joinComparison m F)).app _)
        ((congrArg (fun f ↦ f.app _ ((inv (concreteJoinComparison K Δ[m])).app _ s'))
          (map_prefixInclusion_joinComparison m F)).trans
            ((congrArg ((cellMap (joinDiagram m F) (ordinalChain m)).app _)
              (app_inv_app (concreteJoinComparison K Δ[m]) s')).trans hcell))
      change (inv (joinComparison m F)).app _ ((joinComparison m F).app _
        ((simplicialJoinBifunctor.map (prefixInclusion F ×ₘ 𝟙 (Δ[m] : SSet.{u}))).app _
          ((inv (concreteJoinComparison K Δ[m])).app _ s'))) =
        (inv (joinComparison m F)).app _ ((joinComparison m F).app _ _) at he
      rw [inv_app_app, inv_app_app] at he
      exact Or.inl ⟨_, he⟩
    · have nat : concreteJoinMapRight (SSet.boundary m).ι ≫ inv (concreteJoinComparison _ _) =
          inv (concreteJoinComparison _ _) ≫ simplicialJoinBifunctor.map
            (𝟙 (decompositionSSet F) ×ₘ (SSet.boundary m).ι) := by
        rw [IsIso.comp_inv_eq, Category.assoc, concreteJoinComparison_naturality,
          IsIso.inv_hom_id_assoc]
      exact Or.inr ⟨(inv (concreteJoinComparison _ _)).app _
        (⟨.mixed p q, hsh, (x, ⟨y, hy⟩)⟩ : (joinFamily _ (∂Δ[m] : SSet.{u})).Simplex _),
        (congrArg (fun f ↦ f.app _ (⟨.mixed p q, hsh, (x, ⟨y, hy⟩)⟩ :
          (joinFamily _ (∂Δ[m] : SSet.{u})).Simplex _)) nat).symm⟩

end Identification

/-! ### Proposition 4.2.3.4, the trivial fibration -/

section Conclusion

variable {K : SSet.{u}} {I : Type u} [SmallCategory I] (F : I ⥤ Over K) {C : SSet.{u}}

/-- The lifting problems against `∂Δ[m] ⊆ Δ[m]`, solved by extending over `K_{F′}`. -/
theorem hasLiftingProperty_decompositionRestrict (m : ℕ) (q : decompositionSSet F ⟶ C)
    (hc : ∀ i, IsColimitDiagram (coneMap F i ≫ q)) :
    HasLiftingProperty (SSet.boundary m).ι (simplicialUndercategoryChange
      (r := prefixInclusion F ≫ q) q (prefixInclusion F) (𝟙 C) (by simp)) := by
  let W := simplexJoinBoundary m F
  let V := decompositionSubcomplex (joinDiagram m F) (joinBoundary I m)
  have po := simplicialJoin_isPushout (prefixInclusion F) (SSet.boundary m).ι (Q := W) rfl
  refine hasLiftingProperty_restrict_of_extend (SSet.boundary m).ι (prefixInclusion F) q po.flip
    (SSet.Subcomplex.lift_ι _ _) (SSet.Subcomplex.lift_ι _ _) fun d hd ↦ ?_
  let u : (W : SSet.{u}) ⟶ V :=
    SSet.Subcomplex.lift (W.ι ≫ joinComparison m F) (range_simplexJoinBoundary_le m F)
  let u' : (V : SSet.{u}) ⟶ W :=
    SSet.Subcomplex.lift (V.ι ≫ inv (joinComparison m F)) (range_joinBoundary_le m F)
  have hu : u ≫ V.ι = W.ι ≫ joinComparison m F := SSet.Subcomplex.lift_ι _ _
  have hu' : u' ≫ W.ι = V.ι ≫ inv (joinComparison m F) := SSet.Subcomplex.lift_ι _ _
  have huu' : u ≫ u' = 𝟙 _ := by
    rw [← cancel_mono W.ι, Category.assoc, hu', ← Category.assoc, hu, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  -- on `K_F`, the map `u' ≫ d` is `q`
  have hl : SSet.Subcomplex.lift (joinDiagramHom m F).map (range_joinDiagramHom_map_le m F) ≫ u' =
      simplicialJoinInl _ _ ≫ W.lift (simplicialJoinBifunctor.map
        (𝟙 (decompositionSSet F) ×ₘ (SSet.boundary m).ι)) le_sup_right := by
    rw [← cancel_mono W.ι, Category.assoc, hu', ← Category.assoc, SSet.Subcomplex.lift_ι,
      Category.assoc, SSet.Subcomplex.lift_ι, ← simplicialJoinInl_joinComparison,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id, simplicialJoinInl_naturality,
      Category.id_comp]
  obtain ⟨r, hr⟩ := exists_joinDiagram_extension m F (u' ≫ d) fun i ↦ by
    rw [← Category.assoc (SSet.Subcomplex.lift _ _), hl, Category.assoc]
    exact hd ▸ hc i
  refine ⟨joinComparison m F ≫ r, ?_⟩
  rw [← Category.assoc, ← hu, Category.assoc, hr, ← Category.assoc, huu', Category.id_comp]

/-- **HTT Proposition 4.2.3.4**, second assertion. Let `q : K_F → C` restrict to `p` on `K` and
to a colimit diagram along each `π′_I : K_I^▷ → K_F`. Then the restriction `C_{q/} → C_{p/}` is a
trivial Kan fibration. -/
theorem trivialKanFibrations_decompositionRestrict (p : K ⟶ C) (q : decompositionSSet F ⟶ C)
    (hp : prefixInclusion F ≫ q = p) (hc : ∀ i, IsColimitDiagram (coneMap F i ≫ q)) :
    trivialKanFibrations (simplicialUndercategoryChange (r := p) q (prefixInclusion F) (𝟙 C)
      (by rw [Category.comp_id, hp])) := by
  subst hp
  exact (trivialKanFibrations_iff _).2 fun m ↦ hasLiftingProperty_decompositionRestrict F m q hc

/-- **HTT Proposition 4.2.3.4**, second assertion, with colimits in the printed sense of
Definition 1.2.13.4: `C` is an ∞-category and each `q_I` is initial in `C_{p_I/}` in the sense
of Remark 1.2.12.6. -/
theorem trivialKanFibrations_decompositionRestrict_of_isHInitial [C.Quasicategory] (p : K ⟶ C)
    (qI : ∀ i, simplicialRightCone (F.obj i).left ⟶ C)
    (hc : ∀ i, SimplicialMap.IsHInitial
      ((simplicialUndercategoryVertexEquiv (simplicialJoinInl (F.obj i).left Δ[0] ≫ qI i)).symm
        ⟨qI i, rfl⟩))
    (q : decompositionSSet F ⟶ C) (hp : prefixInclusion F ≫ q = p)
    (hq : ∀ i, coneMap F i ≫ q = qI i) :
    trivialKanFibrations (simplicialUndercategoryChange (r := p) q (prefixInclusion F) (𝟙 C)
      (by rw [Category.comp_id, hp])) :=
  trivialKanFibrations_decompositionRestrict F p q hp fun i ↦ by
    have h := (isColimitDiagram_iff_isHInitial _).2 (hc i)
    rw [← hq i] at h
    exact h

/-- **HTT Proposition 4.2.3.4**, both assertions, for colimit diagrams in the Book's sense. -/
theorem extension_and_trivialKanFibrations (p : K ⟶ C)
    (qI : ∀ i, simplicialRightCone (F.obj i).left ⟶ C)
    (hqI : ∀ i, simplicialRightConeDiagram.app (F.obj i).left ≫ qI i = (F.obj i).hom ≫ p)
    (hc : ∀ i, IsColimitDiagram (qI i)) :
    (∃ q : decompositionSSet F ⟶ C, prefixInclusion F ≫ q = p ∧ ∀ i, coneMap F i ≫ q = qI i) ∧
      ∀ (q : decompositionSSet F ⟶ C) (hp : prefixInclusion F ≫ q = p),
        (∀ i, coneMap F i ≫ q = qI i) →
          trivialKanFibrations (simplicialUndercategoryChange (r := p) q (prefixInclusion F) (𝟙 C)
            (by rw [Category.comp_id, hp])) :=
  ⟨exists_decomposition_extension F p qI hqI hc, fun q hp hq ↦
    trivialKanFibrations_decompositionRestrict F p q hp fun i ↦ (hq i).symm ▸ hc i⟩

/-- **HTT Proposition 4.2.3.4**, as printed: `C` is an ∞-category and the `q_I` are colimits in
the sense of Definition 1.2.13.4. -/
theorem extension_and_trivialKanFibrations_of_isHInitial [C.Quasicategory]
    (p : K ⟶ C) (qI : ∀ i, simplicialRightCone (F.obj i).left ⟶ C)
    (hqI : ∀ i, simplicialRightConeDiagram.app (F.obj i).left ≫ qI i = (F.obj i).hom ≫ p)
    (hc : ∀ i, SimplicialMap.IsHInitial
      ((simplicialUndercategoryVertexEquiv (simplicialJoinInl (F.obj i).left Δ[0] ≫ qI i)).symm
        ⟨qI i, rfl⟩)) :
    (∃ q : decompositionSSet F ⟶ C, prefixInclusion F ≫ q = p ∧ ∀ i, coneMap F i ≫ q = qI i) ∧
      ∀ (q : decompositionSSet F ⟶ C) (hp : prefixInclusion F ≫ q = p),
        (∀ i, coneMap F i ≫ q = qI i) →
          trivialKanFibrations (simplicialUndercategoryChange (r := p) q (prefixInclusion F) (𝟙 C)
            (by rw [Category.comp_id, hp])) :=
  extension_and_trivialKanFibrations F p qI hqI fun i ↦
    (isColimitDiagram_iff_isHInitial _).2 (hc i)

end Conclusion

end

end HigherToposTheory.DiagramDecomposition

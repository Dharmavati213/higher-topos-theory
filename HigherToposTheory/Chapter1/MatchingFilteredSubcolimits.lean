module

public import Mathlib.CategoryTheory.Presentable.Basic
import Mathlib.Order.TransfiniteIteration
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-!
# Matching filtered subcolimits

HTT Lemma A.2.6.6 (April 2017, printed pp. 819–820).
The ordinary-category proof chooses comparison maps and eventual equalities over the
given isomorphism of total colimits. Closing the prescribed sets of indices under those
choices and under upper bounds makes the comparison maps descend to inverse maps.
The cardinal argument uses the transfinite iteration pattern from
[Mathlib’s sharply smaller cardinal development](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Presentable/SharplyLT/Basic.lean)
(Joël Riou, Apache 2.0).
-/

public section

open CategoryTheory Limits Cardinal

universe w v u

namespace HigherToposTheory

private structure IndexChoices (A B : Type w) where
  stage : A → B
  align : A × A → B
  inverse : A → A

private theorem hasCardinalLT_range {X Y : Type w} {τ : Cardinal.{w}}
    (f : X → Y) (h : HasCardinalLT X τ) : HasCardinalLT (Set.range f) τ :=
  h.of_surjective _ Set.rangeFactorization_surjective

open scoped Classical in
private noncomputable def enlargeIndices {A B : Type w} [PartialOrder B] (τ : Cardinal.{w})
    [Fact τ.IsRegular] [IsCardinalFiltered B τ] (f : IndexChoices A B)
    (g : IndexChoices B A) (S : Set A) (T : Set B) : Set B :=
  if hT : HasCardinalLT T τ then
    T ∪ Set.range (fun a : S ↦ f.stage a) ∪
      Set.range (fun p : S × S ↦ f.align (p.1, p.2)) ∪
      Set.range (fun b : T ↦ g.inverse b) ∪
      {IsCardinalFiltered.max (fun b : T ↦ b.val) hT}
  else T

private theorem subset_enlargeIndices {A B : Type w} [PartialOrder B] (τ : Cardinal.{w})
    [Fact τ.IsRegular] [IsCardinalFiltered B τ] (f : IndexChoices A B)
    (g : IndexChoices B A) (S : Set A) (T : Set B) :
    T ⊆ enlargeIndices τ f g S T := by
  classical
  by_cases hT : HasCardinalLT T τ
  · rw [enlargeIndices, dite_eq_left hT]
    intro b hb
    exact Or.inl (Or.inl (Or.inl (Or.inl hb)))
  · simp [enlargeIndices, hT]

private theorem hasCardinalLT_enlargeIndices {A B : Type w} [PartialOrder B]
    {τ : Cardinal.{w}} [Fact τ.IsRegular] [IsCardinalFiltered B τ] (f : IndexChoices A B)
    (g : IndexChoices B A) {S : Set A} {T : Set B} (hS : HasCardinalLT S τ)
    (hT : HasCardinalLT T τ) : HasCardinalLT (enlargeIndices τ f g S T) τ := by
  classical
  rw [enlargeIndices, dite_eq_left hT]
  have hτ : aleph0 ≤ τ := IsRegular.aleph0_le Fact.out
  refine hasCardinalLT_union hτ (hasCardinalLT_union hτ
    (hasCardinalLT_union hτ (hasCardinalLT_union hτ hT
      (hasCardinalLT_range _ hS)) (hasCardinalLT_range _ (hasCardinalLT_prod hτ hS hS)))
    (hasCardinalLT_range _ hT)) (hasCardinalLT_of_finite _ _ hτ)

private theorem exists_closed_filtered_indices {A B : Type w} [PartialOrder A] [PartialOrder B]
    {κ τ : Cardinal.{w}} [Fact κ.IsRegular] [Fact τ.IsRegular]
    [IsCardinalFiltered A τ] [IsCardinalFiltered B τ] (hκτ : κ < τ)
    (f : IndexChoices A B) (g : IndexChoices B A) {S₀ : Set A} {T₀ : Set B}
    (hS₀ : HasCardinalLT S₀ τ) (hT₀ : HasCardinalLT T₀ τ) :
    ∃ (S : Set A) (T : Set B), S₀ ⊆ S ∧ T₀ ⊆ T ∧
      HasCardinalLT S τ ∧ HasCardinalLT T τ ∧
      IsCardinalFiltered S κ ∧ IsCardinalFiltered T κ ∧
      Set.MapsTo f.stage S T ∧ Set.MapsTo g.stage T S ∧
      Set.MapsTo f.align (S ×ˢ S) T ∧ Set.MapsTo g.align (T ×ˢ T) S ∧
      Set.MapsTo f.inverse S S ∧ Set.MapsTo g.inverse T T := by
  classical
  have hκ : κ.IsRegular := Fact.out
  let J := κ.ord.ToType
  have : Nonempty J := Cardinal.nonempty_ord_toType hκ.ne_zero
  let : OrderBot J := WellFoundedLT.toOrderBot J
  have : NoMaxOrder J := Cardinal.noMaxOrder hκ.aleph0_le
  let next (p : Set A × Set B) :=
    (enlargeIndices τ g f p.2 p.1, enlargeIndices τ f g p.1 p.2)
  let stage (j : J) := supTransfiniteIterate next j (S₀, T₀)
  have hnext (p : Set A × Set B) : p ≤ next p :=
    ⟨subset_enlargeIndices τ g f p.2 p.1, subset_enlargeIndices τ f g p.1 p.2⟩
  have hmono : Monotone stage := supTransfiniteIterate_monotone _ hnext
  have hsmall (j : J) : HasCardinalLT (stage j).1 τ ∧ HasCardinalLT (stage j).2 τ := by
    induction j using SuccOrder.limitRecOn with
    | isMin j hj => simpa [stage, hj.eq_bot] using And.intro hS₀ hT₀
    | succ j hj ih =>
      simpa only [stage, supTransfiniteIterate_succ_of_not_isMax _ _ hj, next] using
        And.intro (hasCardinalLT_enlargeIndices g f ih.2 ih.1)
          (hasCardinalLT_enlargeIndices f g ih.1 ih.2)
    | isSuccLimit j hj ih =>
      have hprefix : HasCardinalLT (Set.Iio j) τ := HasCardinalLT.of_injective
        (by simpa [J, hasCardinalLT_iff_cardinal_mk_lt] using hκτ) _ Subtype.val_injective
      simpa only [stage, supTransfiniteIterate_limit _ _ hj, Prod.fst_iSup, Prod.snd_iSup,
        Set.iSup_eq_iUnion] using
        And.intro (hasCardinalLT_iUnion _ hprefix (fun k ↦ (ih k.1 k.2).1))
          (hasCardinalLT_iUnion _ hprefix (fun k ↦ (ih k.1 k.2).2))
  let SA := ⋃ j : J, (stage j).1
  let SB := ⋃ j : J, (stage j).2
  have hJ : HasCardinalLT J τ := by simpa [J, hasCardinalLT_iff_cardinal_mk_lt] using hκτ
  have hcover {X : Type w} (U : J → Set X) (hU : Monotone U)
      {K : Type w} (a : K → (⋃ j, U j : Set X)) (hK : HasCardinalLT K κ) :
      ∃ j, ∀ k, (a k).val ∈ U j := by
    have h (k : K) : ∃ j, (a k).val ∈ U j := Set.mem_iUnion.mp (a k).property
    choose j hj using h
    refine ⟨IsCardinalFiltered.max j hK, fun k ↦ ?_⟩
    exact hU (leOfHom (IsCardinalFiltered.toMax j hK k)) (hj k)
  have hA (j : J) : enlargeIndices τ g f (stage j).2 (stage j).1 ⊆ SA := by
    rw [← show (stage (Order.succ j)).1 = enlargeIndices τ g f (stage j).2 (stage j).1 by
      simp [stage, next, supTransfiniteIterate_succ]]
    exact Set.subset_iUnion (fun k : J ↦ (stage k).1) (Order.succ j)
  have hB (j : J) : enlargeIndices τ f g (stage j).1 (stage j).2 ⊆ SB := by
    rw [← show (stage (Order.succ j)).2 = enlargeIndices τ f g (stage j).1 (stage j).2 by
      simp [stage, next, supTransfiniteIterate_succ]]
    exact Set.subset_iUnion (fun k : J ↦ (stage k).2) (Order.succ j)
  refine ⟨SA, SB, ?_, ?_, hasCardinalLT_iUnion _ hJ (fun j ↦ (hsmall j).1),
    hasCardinalLT_iUnion _ hJ (fun j ↦ (hsmall j).2), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [stage] using (Set.subset_iUnion (fun j ↦ (stage j).1) (⊥ : J))
  · simpa [stage] using (Set.subset_iUnion (fun j ↦ (stage j).2) (⊥ : J))
  · refine isCardinalFiltered_preorder SA κ (fun K a hK ↦ ?_)
    rw [← hasCardinalLT_iff_cardinal_mk_lt] at hK
    obtain ⟨j, hj⟩ := hcover (fun j ↦ (stage j).1) (fun _ _ h ↦ (hmono h).1) a hK
    let b := IsCardinalFiltered.max (fun x : (stage j).1 ↦ x.val) (hsmall j).1
    refine ⟨⟨b, hA j ?_⟩, fun k ↦ leOfHom
      (IsCardinalFiltered.toMax (fun x : (stage j).1 ↦ x.val) (hsmall j).1 ⟨_, hj k⟩)⟩
    rw [enlargeIndices, dite_eq_left (hsmall j).1]
    exact Or.inr rfl
  · refine isCardinalFiltered_preorder SB κ (fun K a hK ↦ ?_)
    rw [← hasCardinalLT_iff_cardinal_mk_lt] at hK
    obtain ⟨j, hj⟩ := hcover (fun j ↦ (stage j).2) (fun _ _ h ↦ (hmono h).2) a hK
    let b := IsCardinalFiltered.max (fun x : (stage j).2 ↦ x.val) (hsmall j).2
    refine ⟨⟨b, hB j ?_⟩, fun k ↦ leOfHom
      (IsCardinalFiltered.toMax (fun x : (stage j).2 ↦ x.val) (hsmall j).2 ⟨_, hj k⟩)⟩
    rw [enlargeIndices, dite_eq_left (hsmall j).2]
    exact Or.inr rfl
  · intro a ha
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ha
    apply hB j
    rw [enlargeIndices, dite_eq_left (hsmall j).2]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨a, hj⟩, rfl⟩)))
  · intro b hb
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hb
    apply hA j
    rw [enlargeIndices, dite_eq_left (hsmall j).1]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨b, hj⟩, rfl⟩)))
  · rintro ⟨a, a'⟩ ⟨ha, ha'⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ha
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ha'
    apply hB (max j k)
    rw [enlargeIndices, dite_eq_left (hsmall (max j k)).2]
    exact Or.inl (Or.inl (Or.inr
      ⟨(⟨a, (hmono (le_max_left j k)).1 hj⟩, ⟨a', (hmono (le_max_right j k)).1 hk⟩), rfl⟩))
  · rintro ⟨b, b'⟩ ⟨hb, hb'⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hb
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hb'
    apply hA (max j k)
    rw [enlargeIndices, dite_eq_left (hsmall (max j k)).1]
    exact Or.inl (Or.inl (Or.inr
      ⟨(⟨b, (hmono (le_max_left j k)).2 hj⟩, ⟨b', (hmono (le_max_right j k)).2 hk⟩), rfl⟩))
  · intro a ha
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ha
    apply hA j
    rw [enlargeIndices, dite_eq_left (hsmall j).1]
    exact Or.inl (Or.inr ⟨⟨a, hj⟩, rfl⟩)
  · intro b hb
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hb
    apply hB j
    rw [enlargeIndices, dite_eq_left (hsmall j).2]
    exact Or.inl (Or.inr ⟨⟨b, hj⟩, rfl⟩)

section Comparison

variable {A B : Type w} [PartialOrder A] [PartialOrder B]
  {C : Type u} [Category.{v} C] {F : A ⥤ C} {G : B ⥤ C}
  [HasColimitsOfSize.{w, w} C]

private structure DiagramLifts (q : colimit F ⟶ colimit G) where
  stage : A → B
  leg (a : A) : F.obj a ⟶ G.obj (stage a)
  fac (a : A) : leg a ≫ colimit.ι G (stage a) = colimit.ι F a ≫ q

private noncomputable def diagramLifts (τ : Cardinal.{w}) [Fact τ.IsRegular]
    [IsCardinalFiltered B τ] [∀ a, IsCardinalPresentable (F.obj a) τ]
    (q : colimit F ⟶ colimit G) : DiagramLifts q := by
  choose b f hf using fun a : A ↦ IsCardinalPresentable.exists_hom_of_isColimit τ
    (colimit.isColimit G) (colimit.ι F a ≫ q)
  exact ⟨b, f, hf⟩

private structure AlignedLifts {q : colimit F ⟶ colimit G} (f : DiagramLifts q)
    {a a' : A} (p : a ⟶ a') where
  stage : B
  left : f.stage a ⟶ stage
  right : f.stage a' ⟶ stage
  comm : f.leg a ≫ G.map left = (F.map p ≫ f.leg a') ≫ G.map right

private noncomputable def alignLifts {q : colimit F ⟶ colimit G} (f : DiagramLifts q)
    (τ : Cardinal.{w}) [Fact τ.IsRegular] [IsCardinalFiltered B τ]
    {a a' : A} [IsCardinalPresentable (F.obj a) τ] (p : a ⟶ a') : AlignedLifts f p := by
  have eq : f.leg a ≫ colimit.ι G (f.stage a) =
      (F.map p ≫ f.leg a') ≫ colimit.ι G (f.stage a') := by
    rw [f.fac a, Category.assoc, f.fac a', colimit.w_assoc]
  apply Classical.choice
  obtain ⟨b, l, r, h⟩ :=
    IsCardinalPresentable.exists_eq_of_isColimit τ (colimit.isColimit G) _ _ eq
  exact ⟨⟨b, l, r, h⟩⟩

private structure ComposedLifts (e : colimit F ≅ colimit G)
    (f : DiagramLifts e.hom) (g : DiagramLifts e.inv) (a : A) where
  stage : A
  left : g.stage (f.stage a) ⟶ stage
  right : a ⟶ stage
  comm : (f.leg a ≫ g.leg (f.stage a)) ≫ F.map left = F.map right

private noncomputable def composeLifts (e : colimit F ≅ colimit G)
    (f : DiagramLifts e.hom) (g : DiagramLifts e.inv)
    (τ : Cardinal.{w}) [Fact τ.IsRegular] [IsCardinalFiltered A τ]
    (a : A) [IsCardinalPresentable (F.obj a) τ] : ComposedLifts e f g a := by
  have eq : (f.leg a ≫ g.leg (f.stage a)) ≫ colimit.ι F (g.stage (f.stage a)) =
      𝟙 (F.obj a) ≫ colimit.ι F a := by
    rw [Category.assoc, g.fac, ← Category.assoc, f.fac]
    simp
  apply Classical.choice
  obtain ⟨b, l, r, h⟩ :=
    IsCardinalPresentable.exists_eq_of_isColimit τ (colimit.isColimit F) _ _ eq
  exact ⟨⟨b, l, r, by simpa using h⟩⟩

private abbrev restrictDiagram (F : A ⥤ C) (S : Set A) : S ⥤ C :=
  S.mono_coe.functor ⋙ F

private theorem restrictDiagram_colimit_w {S : Set A} {a a' : S} (p : a.val ⟶ a'.val) :
    F.map p ≫ colimit.ι (restrictDiagram F S) a' = colimit.ι (restrictDiagram F S) a :=
  colimit.w (restrictDiagram F S) (homOfLE (leOfHom p))

private noncomputable def restrictedComparison {q : colimit F ⟶ colimit G}
    (f : DiagramLifts q) {S : Set A} {T : Set B} (hf : Set.MapsTo f.stage S T)
    (align : ∀ {a a' : A} (p : a ⟶ a'), AlignedLifts f p)
    (ha : ∀ {a a' : A} (p : a ⟶ a'), a ∈ S → a' ∈ S → (align p).stage ∈ T) :
    colimit (restrictDiagram F S) ⟶ colimit (restrictDiagram G T) :=
  colimit.desc _
    { pt := _
      ι :=
        { app a := f.leg a.val ≫ colimit.ι (restrictDiagram G T) ⟨_, hf a.property⟩
          naturality a a' p := by
            let r := align (homOfLE (leOfHom p : a.val ≤ a'.val))
            let b : T := ⟨r.stage, ha _ a.property a'.property⟩
            have hl := restrictDiagram_colimit_w (F := G) (a := ⟨_, hf a.property⟩) (a' := b) r.left
            have hr := restrictDiagram_colimit_w (F := G) (a := ⟨_, hf a'.property⟩) (a' := b) r.right
            change F.map (homOfLE (leOfHom p : a.val ≤ a'.val)) ≫
                (f.leg a'.val ≫ colimit.ι (restrictDiagram G T) ⟨_, hf a'.property⟩) =
              (f.leg a.val ≫ colimit.ι (restrictDiagram G T) ⟨_, hf a.property⟩) ≫ 𝟙 _
            rw [← hl, ← hr, Category.comp_id, ← Category.assoc (f.leg a.val),
              ← Category.assoc (f.leg a'.val), ← Category.assoc, ← Category.assoc]
            rw [r.comm] } }

private theorem restrictedComparison_ι {q : colimit F ⟶ colimit G}
    (f : DiagramLifts q) {S : Set A} {T : Set B} (hf : Set.MapsTo f.stage S T)
    (align : ∀ {a a' : A} (p : a ⟶ a'), AlignedLifts f p)
    (ha : ∀ {a a' : A} (p : a ⟶ a'), a ∈ S → a' ∈ S → (align p).stage ∈ T) (a : S) :
    colimit.ι (restrictDiagram F S) a ≫ restrictedComparison f hf align ha =
      f.leg a.val ≫ colimit.ι (restrictDiagram G T) ⟨_, hf a.property⟩ :=
  colimit.ι_desc ..

private theorem restrictedComparison_comp_pre {q : colimit F ⟶ colimit G}
    (f : DiagramLifts q) {S : Set A} {T : Set B} (hf : Set.MapsTo f.stage S T)
    (align : ∀ {a a' : A} (p : a ⟶ a'), AlignedLifts f p)
    (ha : ∀ {a a' : A} (p : a ⟶ a'), a ∈ S → a' ∈ S → (align p).stage ∈ T) :
    restrictedComparison f hf align ha ≫ colimit.pre G T.mono_coe.functor =
      colimit.pre F S.mono_coe.functor ≫ q := by
  apply colimit.hom_ext
  intro a
  rw [← Category.assoc, restrictedComparison_ι, Category.assoc, colimit.ι_pre_assoc,
    colimit.ι_pre]
  exact f.fac a.val

private theorem restrictedComparison_inverse (e : colimit F ≅ colimit G)
    (f : DiagramLifts e.hom) (g : DiagramLifts e.inv)
    {S : Set A} {T : Set B} (hf : Set.MapsTo f.stage S T) (hg : Set.MapsTo g.stage T S)
    (alignF : ∀ {a a' : A} (p : a ⟶ a'), AlignedLifts f p)
    (alignG : ∀ {b b' : B} (p : b ⟶ b'), AlignedLifts g p)
    (haF : ∀ {a a' : A} (p : a ⟶ a'), a ∈ S → a' ∈ S → (alignF p).stage ∈ T)
    (haG : ∀ {b b' : B} (p : b ⟶ b'), b ∈ T → b' ∈ T → (alignG p).stage ∈ S)
    (back : ∀ a, ComposedLifts e f g a) (hback : ∀ a ∈ S, (back a).stage ∈ S) :
    restrictedComparison f hf alignF haF ≫ restrictedComparison g hg alignG haG =
      𝟙 (colimit (restrictDiagram F S)) := by
  apply colimit.hom_ext
  intro a
  let r := back a.val
  let a' : S := ⟨r.stage, hback a.val a.property⟩
  rw [← Category.assoc, restrictedComparison_ι, Category.assoc, restrictedComparison_ι,
    Category.comp_id]
  rw [← restrictDiagram_colimit_w (F := F) (a' := a') r.left,
    ← Category.assoc (g.leg _), ← Category.assoc, ← Category.assoc, r.comm]
  exact restrictDiagram_colimit_w (F := F) (a' := a') r.right

/-- HTT Lemma A.2.6.6. Two isomorphic colimits of τ-presentable objects indexed
by τ-filtered posets admit isomorphic κ-filtered subcolimits containing any
prescribed τ-small sets of indices. The comparison commutes with the maps to
the total colimits. Regularity and κ < τ suffice for the ordinary-category proof. -/
theorem exists_matching_filtered_subcolimits
    {κ τ : Cardinal.{w}} [Fact κ.IsRegular] [Fact τ.IsRegular] (hκτ : κ < τ)
    [IsCardinalFiltered A τ] [IsCardinalFiltered B τ]
    (F : A ⥤ C) (G : B ⥤ C)
    [∀ a, IsCardinalPresentable (F.obj a) τ] [∀ b, IsCardinalPresentable (G.obj b) τ]
    (e : colimit F ≅ colimit G) {S₀ : Set A} {T₀ : Set B}
    (hS₀ : HasCardinalLT S₀ τ) (hT₀ : HasCardinalLT T₀ τ) :
    ∃ (S : Set A) (T : Set B), S₀ ⊆ S ∧ T₀ ⊆ T ∧
      HasCardinalLT S τ ∧ HasCardinalLT T τ ∧
      IsCardinalFiltered S κ ∧ IsCardinalFiltered T κ ∧
      ∃ e' : colimit (S.mono_coe.functor ⋙ F) ≅ colimit (T.mono_coe.functor ⋙ G),
        e'.hom ≫ colimit.pre G T.mono_coe.functor =
          colimit.pre F S.mono_coe.functor ≫ e.hom := by
  classical
  let f := diagramLifts τ e.hom
  let g := diagramLifts τ e.inv
  let fAlign {a a' : A} (p : a ⟶ a') := alignLifts f τ p
  let gAlign {b b' : B} (p : b ⟶ b') := alignLifts g τ p
  let fBack a := composeLifts e f g τ a
  let gBack b := composeLifts e.symm g f τ b
  let fChoice : IndexChoices A B :=
    ⟨f.stage, fun (a, a') ↦ if h : a ≤ a' then (fAlign (homOfLE h)).stage else f.stage a,
      fun a ↦ (fBack a).stage⟩
  let gChoice : IndexChoices B A :=
    ⟨g.stage, fun (b, b') ↦ if h : b ≤ b' then (gAlign (homOfLE h)).stage else g.stage b,
      fun b ↦ (gBack b).stage⟩
  obtain ⟨S, T, hS₁, hT₁, hS₂, hT₂, hS₃, hT₃, hf, hg, hfa, hga, hfb, hgb⟩ :=
    exists_closed_filtered_indices hκτ fChoice gChoice hS₀ hT₀
  have haF {a a' : A} (p : a ⟶ a') (h : a ∈ S) (h' : a' ∈ S) : (fAlign p).stage ∈ T := by
    have hm := hfa (x := (a, a')) ⟨h, h'⟩
    change (if h : a ≤ a' then (fAlign (homOfLE h)).stage else f.stage a) ∈ T at hm
    rw [dite_eq_left (leOfHom p)] at hm
    have eq := congrArg (fun r : a ⟶ a' ↦ (fAlign r).stage)
      (show homOfLE (leOfHom p) = p from Subsingleton.elim _ _)
    exact eq ▸ hm
  have haG {b b' : B} (p : b ⟶ b') (h : b ∈ T) (h' : b' ∈ T) : (gAlign p).stage ∈ S := by
    have hm := hga (x := (b, b')) ⟨h, h'⟩
    change (if h : b ≤ b' then (gAlign (homOfLE h)).stage else g.stage b) ∈ S at hm
    rw [dite_eq_left (leOfHom p)] at hm
    have eq := congrArg (fun r : b ⟶ b' ↦ (gAlign r).stage)
      (show homOfLE (leOfHom p) = p from Subsingleton.elim _ _)
    exact eq ▸ hm
  refine ⟨S, T, hS₁, hT₁, hS₂, hT₂, hS₃, hT₃, ?_, ?_⟩
  · exact
      { hom := restrictedComparison f hf fAlign haF
        inv := restrictedComparison g hg gAlign haG
        hom_inv_id := restrictedComparison_inverse e f g hf hg fAlign gAlign haF haG fBack
          (fun a ha ↦ hfb ha)
        inv_hom_id := restrictedComparison_inverse e.symm g f hg hf gAlign fAlign haG haF gBack
          (fun b hb ↦ hgb hb) }
  · exact restrictedComparison_comp_pre f hf fAlign haF

end Comparison
end HigherToposTheory

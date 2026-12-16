module

public import HigherToposTheory.Chapter2.HornPrismRetracts
public import HigherToposTheory.Chapter3.MarkedAnodyne
public import HigherToposTheory.Chapter3.MarkedLimits

/-!
# Marked prisms

HTT Proposition 3.1.1.5 (April 9, 2017, printed p. 148,
[PDF p. 166](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=166)) compares the last horn
generators (2) of Definition 3.1.1.1 with two families of prism inclusions:

* (2′) `markedPrismInclusions`: `((∂Δⁿ)♭ × (Δ¹)♯) ⊔_{(∂Δⁿ)♭ × {1}♯} ((Δⁿ)♭ × {1}♯) ⊆
  (Δⁿ)♭ × (Δ¹)♯` for `n ≥ 0`;
* (2″) `relativeMarkedPrismInclusions`: `(A♭ × (Δ¹)♯) ⊔_{A♭ × {1}♯} (B♭ × {1}♯) ⊆ B♭ × (Δ¹)♯`
  for every simplicial subset `A ⊆ B`.

This file sets up both families and shows that the weak saturation of (2″)
contains (2) (`lastHornGenerators_le_weakSaturation_relativeMarkedPrismInclusions`). The
comparison of (2′) with (2″) and with Definition 3.1.1.1 is in
`HigherToposTheory.Chapter3.MarkedPrismGenerators`.

## The prisms

For a marked simplicial set `X` and a simplicial subset `A ⊆ X`, `markedPrism X A` is the
simplicial subset `(A × Δ¹) ∪ (X × {1})` of `X × (Δ¹)♯`, with the induced marking: an edge is
marked when its image in `X` is marked. The inclusion is `markedPrismInclusion X A`. For `X = B♭`
this is the map of (2″): the square of `A♭ × {1}♯`, `A♭ × (Δ¹)♯`, `B♭ × {1}♯` and the prism is a
pushout in `Set⁺_Δ` (`isPushout_markedPrism`), so the inclusion is the pushout-product of
`A♭ ⟶ B♭` with `{1}♯ ⟶ (Δ¹)♯` (`markedPrismInclusionIso`). Its underlying map of simplicial sets
is Mathlib's `Subcomplex.unionProd`.

## The last horns as retracts

The source exhibits the inclusion `(Λⁿₙ, E ∩ (Λⁿₙ)₁) ⊆ (Δⁿ, E)` as a retract of the prism on
`(Λⁿₙ, E ∩ (Λⁿₙ)₁) ⊆ (Δⁿ, E)`. The section is `Δⁿ ≅ Δⁿ × {0}`, and the retraction
`Δⁿ × Δ¹ ⟶ Δⁿ` sends `(n - 1, 1)` to `n` and every other vertex `(m, i)` to `m`
(`lastHornFold`). Both are built with `HornPrism.section_` and `HornPrism.retraction`. The
section carries the final edge to the edge from `(n - 1, 0)` to `(n, 0)`, whose image in `Δⁿ` is
not degenerate. So it is not a marked map into `(Δⁿ)♭ × (Δ¹)♯`, and the prism is formed in
`(Δⁿ, E) × (Δ¹)♯`. The retraction carries the edge from `(n - 1, 0)` to `(n - 1, 1)` to the final
edge, so it is a marked map.

The source then calls this prism a pushout of the flat prism on `Λⁿₙ ⊆ Δⁿ`. That holds for
`n ≥ 2`, where the final edge lies in `Λⁿₙ` (`isPushout_markedPrism_flat`), but not for `n = 1`:
then `(Δ¹, E) = (Δ¹)♯`, and the prism pushout marks neither the edge from `(0, 0)` to `(1, 0)`
nor the diagonal of `(Δ¹)♯ × (Δ¹)♯`. For `n = 1` we use a different retraction, which exhibits
`{1} ⊆ (Δ¹)♯` as a retract of the flat prism on `Λ¹₁ ⊆ Δ¹` itself
(`lastHornInclusionZeroRetract`): the section is `m ↦ (0, m)` and the retraction is
`(m, i) ↦ max m i`. In Definition 3.1.1.1 the Book indexes the last horns by `n + 1`, so the
source's case `n = 1` is `lastHornInclusion 0`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Opposite
  SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- The subcomplex `{1}` of the interval supported at the terminal vertex. -/
def terminalEndpoint : (Δ[1] : SSet.{u}).Subcomplex :=
  stdSimplex.face {1}

/-- A simplex of `Δ¹` lies in `{1}` when all of its vertices are `1`. -/
theorem mem_terminalEndpoint {d : ℕ} (x : (Δ[1] : SSet.{u}) _⦋d⦌) :
    x ∈ terminalEndpoint.obj (op ⦋d⦌) ↔ ∀ j, x j = 1 := by
  simp [terminalEndpoint, stdSimplex.mem_face_iff]

namespace MarkedSSet

/-! ### Simplicial subsets with the induced marking -/

/-- For simplicial subsets `A ≤ B` of `X`, the inclusion of `A` into `B`, with the markings
induced from `X`. -/
@[simps]
def comapHomOfLE (X : MarkedSSet.{u}) {A B : X.obj.Subcomplex} (h : A ≤ B) :
    X.comap A.ι ⟶ X.comap B.ι where
  hom := Subcomplex.homOfLE h
  map_mem he := he

@[reassoc (attr := simp)]
theorem comapHomOfLE_comapHom (X : MarkedSSet.{u}) {A B : X.obj.Subcomplex} (h : A ≤ B) :
    X.comapHomOfLE h ≫ X.comapHom B.ι = X.comapHom A.ι :=
  rfl

@[reassoc (attr := simp)]
theorem comapHomOfLE_comp (X : MarkedSSet.{u}) {A B C : X.obj.Subcomplex} (h : A ≤ B)
    (h' : B ≤ C) : X.comapHomOfLE h ≫ X.comapHomOfLE h' = X.comapHomOfLE (h.trans h') :=
  rfl

theorem comapHomOfLE_refl (X : MarkedSSet.{u}) (A : X.obj.Subcomplex) :
    X.comapHomOfLE (le_refl A) = 𝟙 _ :=
  rfl

/-- The induced marking on the top simplicial subset is the marking of `X`. -/
instance isIso_comapHom_top (X : MarkedSSet.{u}) : IsIso (X.comapHom (⊤ : X.obj.Subcomplex).ι) :=
  ⟨⟨⟨(Subcomplex.topIso X.obj).inv, fun he ↦ he⟩, hom_ext (Subcomplex.topIso X.obj).hom_inv_id,
    hom_ext (Subcomplex.topIso X.obj).inv_hom_id⟩⟩

/-- A section `s` and a retraction `r` of marked simplicial sets that carry the simplicial
subsets `A` and `B` into each other exhibit the inclusion of `A` as a retract of the inclusion of
`B`, both with the induced markings. -/
noncomputable def comapRetractArrowOfSection {X Y : MarkedSSet.{u}} {A : X.obj.Subcomplex}
    {B : Y.obj.Subcomplex} {s : X ⟶ Y} {r : Y ⟶ X} (hsr : s ≫ r = 𝟙 X)
    (hs : Subcomplex.range (A.ι ≫ s.hom) ≤ B) (hr : Subcomplex.range (B.ι ≫ r.hom) ≤ A) :
    RetractArrow (X.comapHom A.ι) (Y.comapHom B.ι) where
  i := Arrow.homMk (⟨B.lift (A.ι ≫ s.hom) hs, fun he ↦ s.map_mem he⟩ :
    X.comap A.ι ⟶ Y.comap B.ι) s rfl
  r := Arrow.homMk (⟨A.lift (B.ι ≫ r.hom) hr, fun he ↦ r.map_mem he⟩ :
    Y.comap B.ι ⟶ X.comap A.ι) r rfl
  retract := by
    apply Arrow.hom_ext
    · apply hom_ext
      apply (cancel_mono A.ι).1
      change A.ι ≫ s.hom ≫ r.hom = 𝟙 _ ≫ A.ι
      rw [← comp_hom, hsr, id_hom, Category.comp_id, Category.id_comp]
    · exact hsr

/-- A commutative square of marked simplicial sets is a pushout if the underlying square of
simplicial sets is a pushout and every marked edge of the corner is the image of a marked edge of
one of the two sides, or degenerate. -/
theorem isPushout_of_isPushout_hom {A B C P : MarkedSSet.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {inl : B ⟶ P} {inr : C ⟶ P} (h : IsPushout f.hom g.hom inl.hom inr.hom)
    (hP : ∀ e ∈ P.marked, (∃ e' ∈ B.marked, e' ≫ inl.hom = e) ∨
      (∃ e' ∈ C.marked, e' ≫ inr.hom = e) ∨ ∃ x, SSet.const x = e) :
    IsPushout f g inl inr := by
  refine ⟨⟨hom_ext h.w⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_)
    (fun s m h₁ h₂ ↦ ?_)⟩⟩
  · refine ⟨h.desc s.inl.hom s.inr.hom (congrArg Hom.hom s.condition), fun {e} he ↦ ?_⟩
    rcases hP e he with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩ | ⟨x, rfl⟩
    · rw [Category.assoc, h.inl_desc]
      exact s.inl.map_mem he'
    · rw [Category.assoc, h.inr_desc]
      exact s.inr.map_mem he'
    · exact s.pt.const_comp_mem x _
  · exact hom_ext (h.inl_desc _ _ _)
  · exact hom_ext (h.inr_desc _ _ _)
  · exact hom_ext (h.hom_ext ((congrArg Hom.hom h₁).trans (h.inl_desc _ _ _).symm)
      ((congrArg Hom.hom h₂).trans (h.inr_desc _ _ _).symm))

/-! ### The prisms -/

/-- The prism `(A × Δ¹) ∪ (X × {1})` on a simplicial subset `A` of a marked simplicial set `X`, as
a simplicial subset of `X × (Δ¹)♯` with the induced marking. -/
abbrev markedPrism (X : MarkedSSet.{u}) (A : X.obj.Subcomplex) : MarkedSSet.{u} :=
  (X ⊗ sharp.obj Δ[1]).comap (A.unionProd terminalEndpoint).ι

/-- The inclusion of the prism `(A × Δ¹) ∪ (X × {1})` into `X × (Δ¹)♯`. -/
abbrev markedPrismInclusion (X : MarkedSSet.{u}) (A : X.obj.Subcomplex) :
    markedPrism X A ⟶ X ⊗ sharp.obj Δ[1] :=
  comapHom _ _

/-- HTT Proposition 3.1.1.5 (2′): the inclusions
`((∂Δⁿ)♭ × (Δ¹)♯) ⊔_{(∂Δⁿ)♭ × {1}♯} ((Δⁿ)♭ × {1}♯) ⊆ (Δⁿ)♭ × (Δ¹)♯` for `n ≥ 0`. -/
def markedPrismInclusions : MorphismProperty MarkedSSet.{u} :=
  .ofHoms fun n : ℕ ↦ markedPrismInclusion (flat.obj Δ[n]) (boundary n)

/-- HTT Proposition 3.1.1.5 (2″): the inclusions `(A♭ × (Δ¹)♯) ⊔_{A♭ × {1}♯} (B♭ × {1}♯) ⊆
B♭ × (Δ¹)♯` for all simplicial subsets `A ⊆ B`. -/
def relativeMarkedPrismInclusions : MorphismProperty MarkedSSet.{u} :=
  .ofHoms fun S : Σ B : SSet.{u}, B.Subcomplex ↦ markedPrismInclusion (flat.obj S.1) S.2

theorem markedPrismInclusion_mem_relativeMarkedPrismInclusions (B : SSet.{u})
    (A : B.Subcomplex) : relativeMarkedPrismInclusions (markedPrismInclusion (flat.obj B) A) :=
  ⟨(⟨B, A⟩ : Σ B : SSet.{u}, B.Subcomplex)⟩

/-- Each map of (2′) is a map of (2″) (HTT Proposition 3.1.1.5). -/
theorem markedPrismInclusions_le_relativeMarkedPrismInclusions :
    markedPrismInclusions.{u} ≤ relativeMarkedPrismInclusions := by
  rintro _ _ _ ⟨n⟩
  exact markedPrismInclusion_mem_relativeMarkedPrismInclusions _ _

/-! ### The prisms as pushouts -/

/-- An edge whose `1`-simplex lies in a simplicial subset factors through it. -/
private theorem range_le_of_mem {K : SSet.{u}} (A : K.Subcomplex) (e : (Δ[1] : SSet.{u}) ⟶ K)
    (h : SSet.yonedaEquiv e ∈ A.obj (op ⦋1⦌)) : Subcomplex.range e ≤ A := by
  rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
  exact h

/-- The inclusion `B♭ × {1}♯ ⟶ (A × Δ¹) ∪ (B × {1})`. -/
@[simps]
noncomputable def markedPrismι₁ {B : SSet.{u}} (A : B.Subcomplex) :
    flat.obj B ⊗ sharp.obj (terminalEndpoint : SSet.{u}) ⟶ markedPrism (flat.obj B) A where
  hom := Subcomplex.unionProd.ι₁ A terminalEndpoint
  map_mem {e} he := by
    have key (e' : (Δ[1] : SSet.{u}) ⟶ B ⊗ (terminalEndpoint : SSet.{u})) :
        (e' ≫ Subcomplex.unionProd.ι₁ A terminalEndpoint ≫ (A.unionProd terminalEndpoint).ι) ≫
          fst B Δ[1] = e' ≫ fst _ _ := by
      rw [Category.assoc, Subcomplex.unionProd.ι₁_ι, whiskerLeft_fst]
    exact ⟨(congrArg (· ∈ (flat.obj B).marked) (key e)).mpr he.1, trivial⟩

/-- The inclusion `A♭ × (Δ¹)♯ ⟶ (A × Δ¹) ∪ (B × {1})`. -/
@[simps]
noncomputable def markedPrismι₂ {B : SSet.{u}} (A : B.Subcomplex) :
    flat.obj (A : SSet.{u}) ⊗ sharp.obj Δ[1] ⟶ markedPrism (flat.obj B) A where
  hom := Subcomplex.unionProd.ι₂ A terminalEndpoint
  map_mem {e} he := by
    have key (e' : (Δ[1] : SSet.{u}) ⟶ (A : SSet.{u}) ⊗ Δ[1]) :
        (e' ≫ Subcomplex.unionProd.ι₂ A terminalEndpoint ≫ (A.unionProd terminalEndpoint).ι) ≫
          fst B Δ[1] = (e' ≫ fst _ _) ≫ A.ι := by
      rw [Category.assoc, Subcomplex.unionProd.ι₂_ι, whiskerRight_fst, Category.assoc]
    exact ⟨(congrArg (· ∈ (flat.obj B).marked) (key e)).mpr ((flat.map A.ι).map_mem he.1),
      trivial⟩

/-- The prism `(A × Δ¹) ∪ (B × {1})` with the induced marking is the pushout
`(A♭ × (Δ¹)♯) ⊔_{A♭ × {1}♯} (B♭ × {1}♯)` in `Set⁺_Δ`, as in HTT Proposition 3.1.1.5 (2″). -/
theorem isPushout_markedPrism {B : SSet.{u}} (A : B.Subcomplex) :
    IsPushout (flat.map A.ι ▷ sharp.obj (terminalEndpoint : SSet.{u}))
      (flat.obj (A : SSet.{u}) ◁ sharp.map terminalEndpoint.ι) (markedPrismι₁ A)
      (markedPrismι₂ A) := by
  refine isPushout_of_isPushout_hom ?_ ?_
  · simp only [whiskerRight_hom, whiskerLeft_hom]
    exact Subcomplex.unionProd.isPushout A terminalEndpoint
  · intro e' he'
    obtain ⟨⟨x, hx⟩, -⟩ := he'
    let e : (Δ[1] : SSet.{u}) ⟶ (A.unionProd terminalEndpoint : SSet.{u}) := e'
    let ι := (A.unionProd terminalEndpoint).ι
    have hx' : e ≫ ι ≫ fst _ _ = SSet.const x := by rw [← Category.assoc]; exact hx.symm
    have hy : SSet.yonedaEquiv (e ≫ ι) ∈ (A.unionProd terminalEndpoint).obj (op ⦋1⦌) := by
      rw [SSet.yonedaEquiv_comp]
      exact (SSet.yonedaEquiv e).2
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hy with hT | hA
    · have hT' : Subcomplex.range (e ≫ ι ≫ snd _ _) ≤ terminalEndpoint := by
        rw [← Category.assoc]
        exact range_le_of_mem _ _ (by rw [SSet.yonedaEquiv_comp]; exact hT)
      refine Or.inl ⟨lift (e ≫ ι ≫ fst _ _) (Subcomplex.lift _ hT'), ⟨?_, trivial⟩, ?_⟩
      · change lift _ _ ≫ fst _ _ ∈ (flat.obj B).marked
        rw [lift_fst, hx']
        exact ⟨x, rfl⟩
      · change _ ≫ Subcomplex.unionProd.ι₁ A terminalEndpoint = e
        apply (cancel_mono ι).1
        rw [Category.assoc, Subcomplex.unionProd.ι₁_ι]
        apply CartesianMonoidalCategory.hom_ext <;> simp [ι]
    · have hA' : Subcomplex.range (e ≫ ι ≫ fst _ _) ≤ A := by
        rw [← Category.assoc]
        exact range_le_of_mem _ _ (by rw [SSet.yonedaEquiv_comp]; exact hA)
      refine Or.inr (Or.inl ⟨lift (Subcomplex.lift _ hA') (e ≫ ι ≫ snd _ _), ⟨?_, trivial⟩, ?_⟩)
      · change lift _ _ ≫ fst _ _ ∈ (flat.obj (A : SSet.{u})).marked
        rw [lift_fst]
        have h : Subcomplex.lift _ hA' ≫ A.ι = SSet.const x := by
          rw [Subcomplex.lift_ι, hx']
        exact ⟨_, (eq_const_of_comp_eq_const A.ι h).symm⟩
      · change _ ≫ Subcomplex.unionProd.ι₂ A terminalEndpoint = e
        apply (cancel_mono ι).1
        rw [Category.assoc, Subcomplex.unionProd.ι₂_ι]
        apply CartesianMonoidalCategory.hom_ext <;> simp [ι]

/-- The prism `(A × Δ¹) ∪ (B × {1})` as a pushout-product of `A♭ ⟶ B♭` with `{1}♯ ⟶ (Δ¹)♯`. -/
@[simps]
noncomputable def markedPrismPushoutObjObj {B : SSet.{u}} (A : B.Subcomplex) :
    (curriedTensor MarkedSSet.{u}).PushoutObjObj (flat.map A.ι)
      (sharp.map terminalEndpoint.ι) where
  pt := markedPrism (flat.obj B) A
  inl := markedPrismι₁ A
  inr := markedPrismι₂ A
  isPushout := isPushout_markedPrism A
  ι := markedPrismInclusion (flat.obj B) A
  inl_ι := hom_ext rfl
  inr_ι := hom_ext rfl

/-- The map of HTT Proposition 3.1.1.5 (2″) for `A ⊆ B` is the pushout-product of `A♭ ⟶ B♭` with
`{1}♯ ⟶ (Δ¹)♯`. -/
noncomputable def markedPrismInclusionIso {B : SSet.{u}} (A : B.Subcomplex) :
    Arrow.mk (markedPrismInclusion (flat.obj B) A) ≅
      Arrow.mk (flat.map A.ι) □ Arrow.mk (sharp.map terminalEndpoint.ι) :=
  Functor.PushoutObjObj.ι_iso_of_iso_left (f₁ := Arrow.mk (flat.map A.ι))
    (f₁' := Arrow.mk (flat.map A.ι)) (f₂ := Arrow.mk (sharp.map terminalEndpoint.ι))
    (markedPrismPushoutObjObj A) (Functor.PushoutObjObj.ofHasPushout _ _ _) (Iso.refl _)

/-! ### Edges of the marked standard simplex -/

/-- Two edges of `Δ[m]` with the same vertices are equal. -/
theorem stdSimplex_edge_ext {m : ℕ} {a b : (Δ[1] : SSet.{u}) ⟶ Δ[m]}
    (h₀ : SSet.yonedaEquiv a 0 = SSet.yonedaEquiv b 0)
    (h₁ : SSet.yonedaEquiv a 1 = SSet.yonedaEquiv b 1) : a = b := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  fin_cases j
  exacts [h₀, h₁]

/-- An edge of `(Δⁿ⁺¹, E)` is marked exactly when its vertices agree or it is the final edge. -/
theorem mem_stdSimplexFinalEdgeMarked_iff (n : ℕ) (a : (Δ[1] : SSet.{u}) ⟶ Δ[n + 1]) :
    a ∈ (stdSimplexFinalEdgeMarked n).marked ↔
      SSet.yonedaEquiv a 0 = SSet.yonedaEquiv a 1 ∨
        (SSet.yonedaEquiv a 0 = (Fin.last n).castSucc ∧
          SSet.yonedaEquiv a 1 = Fin.last (n + 1)) := by
  constructor
  · rintro (rfl | ⟨x, rfl⟩)
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl rfl
  · rintro (h | ⟨h₀, h₁⟩)
    · exact Or.inr ⟨stdSimplex.obj₀Equiv.symm (SSet.yonedaEquiv a 0),
        stdSimplex_edge_ext rfl h⟩
    · exact Or.inl (stdSimplex_edge_ext h₀ h₁)

/-! ### The last horns as retracts of prisms -/

/-- The vertex map `[n + 1] × [1] → [n + 1]` of the retraction in the proof of HTT
Proposition 3.1.1.5: it sends `(n, 1)` to `n + 1` and every other `(m, i)` to `m`. -/
def lastHornFold (n : ℕ) : Fin (n + 2) × Fin 2 →o Fin (n + 2) where
  toFun a := if a.1 = (Fin.last n).castSucc ∧ a.2 = 1 then Fin.last (n + 1) else a.1
  monotone' a b hab := by
    have h₁ : a.1.val ≤ b.1.val := hab.1
    have h₂ : a.2.val ≤ b.2.val := hab.2
    have hb₁ := b.1.isLt
    have hb₂ := b.2.isLt
    dsimp only
    split_ifs with ha hb hb <;> simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_last] at ha hb
    · exact le_rfl
    · rw [Fin.le_def, Fin.val_last]
      omega
    · exact Fin.le_last _
    · exact hab.1

theorem lastHornFold_apply (n : ℕ) (a : Fin (n + 2) × Fin 2) :
    lastHornFold n a =
      if a.1 = (Fin.last n).castSucc ∧ a.2 = 1 then Fin.last (n + 1) else a.1 :=
  rfl

private theorem lastHornFold_val (n : ℕ) (a : Fin (n + 2) × Fin 2) :
    (lastHornFold n a).val = if a.1.val = n ∧ a.2.val = 1 then n + 1 else a.1.val := by
  rw [lastHornFold_apply]
  split_ifs with h₁ h₂ h₂ <;> simp_all [Fin.ext_iff]

/-- The section `Δⁿ⁺¹ ≅ Δⁿ⁺¹ × {0} ⊆ Δⁿ⁺¹ × Δ¹` as a map `(Δⁿ⁺¹, E) ⟶ (Δⁿ⁺¹, E) × (Δ¹)♯`. -/
noncomputable def lastHornSection (n : ℕ) :
    stdSimplexFinalEdgeMarked.{u} n ⟶ stdSimplexFinalEdgeMarked n ⊗ sharp.obj Δ[1] :=
  ofEdgesLift _ _ (HornPrism.section_ (n := n + 1) (m := 1) (OrderHom.const _ 0)) (by
    rintro _ rfl
    refine ⟨?_, trivial⟩
    change (finalEdge n ≫ HornPrism.section_ _) ≫ fst _ _ ∈ _
    rw [Category.assoc, HornPrism.section_fst, Category.comp_id]
    exact Or.inl rfl)

/-- The retraction `(Δⁿ⁺¹, E) × (Δ¹)♯ ⟶ (Δⁿ⁺¹, E)` of the proof of HTT Proposition 3.1.1.5. It
carries the edge from `(n, 0)` to `(n, 1)` to the final edge. -/
noncomputable def lastHornRetraction (n : ℕ) :
    stdSimplexFinalEdgeMarked.{u} n ⊗ sharp.obj Δ[1] ⟶ stdSimplexFinalEdgeMarked n where
  hom := HornPrism.retraction (lastHornFold n)
  map_mem {e} he := by
    replace he := (mem_stdSimplexFinalEdgeMarked_iff n (e ≫ fst _ _)).1 he.1
    rw [mem_stdSimplexFinalEdgeMarked_iff]
    let p : Fin 2 →o Fin (n + 2) × Fin 2 := prodStdSimplex.objEquiv (SSet.yonedaEquiv e)
    have h₁ : (p 0).1 ≤ (p 1).1 := (p.monotone (Fin.zero_le _)).1
    have h₂ : (p 0).2 ≤ (p 1).2 := (p.monotone (Fin.zero_le _)).2
    change (p 0).1 = (p 1).1 ∨ ((p 0).1 = _ ∧ (p 1).1 = _) at he
    change lastHornFold n (p 0) = lastHornFold n (p 1) ∨
      (lastHornFold n (p 0) = _ ∧ lastHornFold n (p 1) = _)
    have h₁' : (p 0).1.val ≤ (p 1).1.val := h₁
    have h₂' : (p 0).2.val ≤ (p 1).2.val := h₂
    have := (p 1).1.isLt
    have := (p 1).2.isLt
    simp only [Fin.ext_iff, lastHornFold_val, Fin.val_castSucc, Fin.val_last] at he ⊢
    split_ifs <;> omega

theorem lastHornSection_hom (n : ℕ) :
    (lastHornSection.{u} n).hom = HornPrism.section_ (n := n + 1) (m := 1) (OrderHom.const _ 0) :=
  rfl

theorem lastHornRetraction_hom (n : ℕ) :
    (lastHornRetraction.{u} n).hom = HornPrism.retraction (lastHornFold n) :=
  rfl

theorem lastHornSection_retraction (n : ℕ) :
    lastHornSection.{u} n ≫ lastHornRetraction n = 𝟙 _ :=
  hom_ext (show HornPrism.section_ _ ≫ HornPrism.retraction (lastHornFold n) = 𝟙 _ from
    HornPrism.section_retraction fun a ↦ by
      change lastHornFold n (a, 0) = a
      rw [lastHornFold_apply]
      exact ite_eq_right_iff.2 fun h ↦ absurd h.2 (by simp))

/-- The horn inclusion `(Λⁿ⁺¹ₙ₊₁, E ∩ (Λⁿ⁺¹ₙ₊₁)₁) ⊆ (Δⁿ⁺¹, E)` is a retract of the prism on it, as
in the proof of HTT Proposition 3.1.1.5. -/
noncomputable def lastHornPrismRetract (n : ℕ) :
    RetractArrow (lastHornInclusion.{u} n)
      (markedPrismInclusion (stdSimplexFinalEdgeMarked n) Λ[n + 1, Fin.last (n + 1)]) := by
  have hs : Subcomplex.range (Λ[n + 1, Fin.last (n + 1)].ι ≫ (lastHornSection n).hom) ≤
      Λ[n + 1, Fin.last (n + 1)].unionProd terminalEndpoint := by
    rw [lastHornSection_hom]
    exact HornPrism.range_le_unionProd _ _ (HornPrism.section_fst _)
  have hr : Subcomplex.range ((Λ[n + 1, Fin.last (n + 1)].unionProd terminalEndpoint).ι ≫
      (lastHornRetraction n).hom) ≤ Λ[n + 1, Fin.last (n + 1)] := by
    rw [lastHornRetraction_hom]
    refine HornPrism.range_retraction_le _ (fun a ↦ ?_) (fun d y hy ↦ ⟨(Fin.last n).castSucc,
      (Fin.castSucc_lt_last _).ne, fun a j h ↦ ?_⟩)
    · rw [lastHornFold_apply]
      split_ifs <;> simp
    · rw [lastHornFold_apply, (mem_terminalEndpoint y).1 hy j] at h
      split_ifs at h with ha
      · exact (Fin.castSucc_lt_last _).ne h.symm
      · exact ha ⟨h, rfl⟩
  exact comapRetractArrowOfSection (X := stdSimplexFinalEdgeMarked n)
    (Y := stdSimplexFinalEdgeMarked n ⊗ sharp.obj Δ[1]) (s := lastHornSection n)
    (r := lastHornRetraction n) (A := Λ[n + 1, Fin.last (n + 1)])
    (B := Λ[n + 1, Fin.last (n + 1)].unionProd terminalEndpoint)
    (lastHornSection_retraction n) hs hr

/-- The prism on `A ⊆ X` is the pushout of the prism on `A♭ ⊆ X♭` when every marked edge of `X`
is degenerate or lies in `A`. -/
theorem isPushout_markedPrism_flat (X : MarkedSSet.{u}) (A : X.obj.Subcomplex)
    (hX : ∀ e ∈ X.marked, (∃ x, SSet.const x = e) ∨ SSet.yonedaEquiv e ∈ A.obj (op ⦋1⦌)) :
    IsPushout
      (⟨𝟙 _, fun {e} he ↦ ⟨by
        obtain ⟨x, hx⟩ := he.1
        exact (congrArg (· ∈ X.marked) (Category.comp_id e ▸ hx)).mp (X.const_mem x),
          trivial⟩⟩ : markedPrism (flat.obj X.obj) A ⟶ markedPrism X A)
      (markedPrismInclusion (flat.obj X.obj) A) (markedPrismInclusion X A)
      (⟨𝟙 _, fun {e} he ↦ ⟨by
        obtain ⟨x, hx⟩ := he.1
        exact (congrArg (· ∈ X.marked) (Category.comp_id e ▸ hx)).mp (X.const_mem x),
          trivial⟩⟩ : flat.obj X.obj ⊗ sharp.obj Δ[1] ⟶ X ⊗ sharp.obj Δ[1]) := by
  have h : IsPushout (𝟙 _) (A.unionProd terminalEndpoint).ι (A.unionProd terminalEndpoint).ι
      (𝟙 (X.obj ⊗ Δ[1])) := IsPushout.of_horiz_isIso ⟨rfl⟩
  refine isPushout_of_isPushout_hom h ?_
  rintro e ⟨he, -⟩
  rcases hX _ he with ⟨x, hx⟩ | hA
  · exact Or.inr (Or.inl ⟨e, ⟨⟨x, hx⟩, trivial⟩, Category.comp_id e⟩)
  · exact Or.inl ⟨Subcomplex.lift e (range_le_of_mem _ e
      ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hA))), ⟨he, trivial⟩, rfl⟩

/-! ### The first last horn -/

/-- The vertex map `[1] × [1] → [1]` of the retraction for the horn `Λ¹₁`: `(m, i) ↦ max m i`. -/
def maxFold : Fin 2 × Fin 2 →o Fin 2 where
  toFun a := max a.1 a.2
  monotone' _ _ h := max_le_max h.1 h.2

/-- The section `Δ¹ ⟶ Δ¹ × Δ¹`, `m ↦ (0, m)`, as a map `(Δ¹)♯ ⟶ (Δ¹)♭ × (Δ¹)♯`. Every edge of
`(Δ¹, E)` is marked. -/
@[simps]
noncomputable def lastHornZeroSection :
    stdSimplexFinalEdgeMarked.{u} 0 ⟶ flat.obj Δ[0 + 1] ⊗ sharp.obj Δ[1] where
  hom := lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)
  map_mem {e} _ := ⟨⟨stdSimplex.obj₀Equiv.symm 0, by
    change _ = (e ≫ lift _ _) ≫ fst _ _
    rw [Category.assoc, lift_fst, SSet.comp_const]⟩, trivial⟩

/-- Every edge of `Δ¹` is marked in `(Δ¹, E)`, which is `(Δ¹)♯`. -/
theorem mem_stdSimplexFinalEdgeMarked_zero (a : (Δ[1] : SSet.{u}) ⟶ Δ[0 + 1]) :
    a ∈ (stdSimplexFinalEdgeMarked 0).marked := by
  rw [mem_stdSimplexFinalEdgeMarked_iff]
  generalize SSet.yonedaEquiv a = y
  have h : y 0 ≤ y 1 := stdSimplex.monotone_apply y (show (0 : Fin 2) ≤ 1 by decide)
  have h' := (y 1).isLt
  rw [Fin.le_def] at h
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
  omega

/-- The retraction `(Δ¹)♭ × (Δ¹)♯ ⟶ (Δ¹)♯`, `(m, i) ↦ max m i`. -/
@[simps]
noncomputable def lastHornZeroRetraction :
    flat.obj Δ[0 + 1] ⊗ sharp.obj Δ[1] ⟶ stdSimplexFinalEdgeMarked.{u} 0 where
  hom := HornPrism.retraction maxFold
  map_mem _ := mem_stdSimplexFinalEdgeMarked_zero _

theorem lastHornZeroSection_retraction :
    lastHornZeroSection.{u} ≫ lastHornZeroRetraction = 𝟙 _ := by
  apply hom_ext
  change lift (SSet.const _) (𝟙 _) ≫ HornPrism.retraction maxFold = 𝟙 _
  ext ⟨⟨d⟩⟩ : 1
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro j
  change max (0 : Fin 2) (x j) = x j
  exact max_eq_right (Fin.zero_le _)

/-- The horn inclusion `{1} ⊆ (Δ¹)♯` of Definition 3.1.1.1 (2) for `n = 1` is a retract of the
map of HTT Proposition 3.1.1.5 (2″) for `Λ¹₁ ⊆ Δ¹`. -/
noncomputable def lastHornInclusionZeroRetract :
    RetractArrow (lastHornInclusion.{u} 0)
      (markedPrismInclusion (flat.obj Δ[0 + 1]) Λ[0 + 1, Fin.last (0 + 1)]) :=
  comapRetractArrowOfSection lastHornZeroSection_retraction
    (by
      rintro ⟨⟨d⟩⟩ _ ⟨⟨x, hx⟩, rfl⟩
      apply (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ?_)
      change x ∈ terminalEndpoint.obj _
      rw [mem_terminalEndpoint]
      intro j
      obtain ⟨b, hb, hmiss⟩ := (mem_horn_iff_notMem_range x _).1 hx
      have hb' : b = 0 := by
        fin_cases b
        · rfl
        · exact absurd rfl hb
      subst hb'
      have h := (x j).isLt
      rcases Fin.eq_zero_or_eq_succ (x j) with h0 | ⟨k, hk⟩
      · exact absurd ⟨j, h0⟩ hmiss
      · rw [hk]
        fin_cases k
        rfl)
    (HornPrism.range_retraction_le _ (fun a ↦ by
      change max a.1 a.2 = a.1 ∨ max a.1 a.2 = Fin.last 1
      obtain ⟨a, b⟩ := a
      fin_cases a <;> fin_cases b <;> decide) (fun d y hy ↦ ⟨0, by decide, fun a j h ↦ by
        change max a (y j) = 0 at h
        rw [(mem_terminalEndpoint y).1 hy j] at h
        exact absurd h (by fin_cases a <;> decide)⟩))

/-- The generators (2) of Definition 3.1.1.1 lie in the weak saturation of
(2″) (HTT Proposition 3.1.1.5). -/
theorem lastHornGenerators_le_weakSaturation_relativeMarkedPrismInclusions :
    lastHornGenerators.{u} ≤ weakSaturation.{u} relativeMarkedPrismInclusions := by
  rintro _ _ _ ⟨n⟩
  cases n with
  | zero =>
    exact (weakSaturation.{u} _).of_retract lastHornInclusionZeroRetract
      (le_weakSaturation _ _ (markedPrismInclusion_mem_relativeMarkedPrismInclusions _ _))
  | succ k =>
    refine (weakSaturation.{u} _).of_retract (lastHornPrismRetract (k + 1)) ?_
    refine (weakSaturation.{u} _).of_isPushout
      (isPushout_markedPrism_flat _ _ ?_)
      (le_weakSaturation _ _ (markedPrismInclusion_mem_relativeMarkedPrismInclusions _ _))
    rintro e (rfl | ⟨x, rfl⟩)
    · refine Or.inr ((mem_horn_iff_notMem_range _ _).2 ⟨0, (Fin.last_pos).ne, ?_⟩)
      rintro ⟨j, hj⟩
      fin_cases j
      · change (Fin.last (k + 1)).castSucc = 0 at hj
        exact absurd (congrArg Fin.val hj) (by simp)
      · change Fin.last (k + 1 + 1) = 0 at hj
        exact absurd (congrArg Fin.val hj) (by simp)
    · exact Or.inl ⟨x, rfl⟩

end MarkedSSet

end HigherToposTheory

module

public import HigherToposTheory.Chapter3.MarkedCartesianFibrations
public import HigherToposTheory.Chapter3.MarkedPrismFiltration
public import HigherToposTheory.Chapter3.MarkedPushoutProducts

/-!
# Extending prisms against Cartesian fibrations

HTT Lemma 4.2.2.3 (April 9, 2017, printed p. 243,
[PDF p. 261](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=261)). For `n > 0` let
`B = (Λⁿₙ × Δ¹) ∪ (Δⁿ × ∂Δ¹)`, a simplicial subset of `Δⁿ × Δ¹` (`lastHornBoundaryPrism`). Let `A`
be a simplicial set and `q : Y ⟶ S` a Cartesian fibration. A commutative square from the inclusion
`A × B ⊆ A × Δⁿ × Δ¹` to `q` has a diagonal filler if, for each vertex `a` of `A`, the image of
`{a} × Δ^{n-1,n} × {1}` under its top map is `q`-Cartesian (`exists_lift_lastHornBoundaryPrism`,
stated with `n + 1` in place of `n`).

## Route

The source replaces `q` by `Y^A ⟶ S^A` (Proposition 3.1.2.1) to reach `A = Δ⁰`. We use the marked
simplicial sets of Chapter 3 instead. Let `E` consist of the edge `Δ^{n-1,n} × {1}` and the
degenerate edges of `Δⁿ × Δ¹` (`lastHornPrismMarked`). The inclusion of `B` with the induced
marking into `(Δⁿ × Δ¹, E)` is marked anodyne (`markedAnodyne_lastHornPrismMarked`), and so is its
product with `A♭` (Proposition 3.1.2.3). The marked edges of `A♭ × (Δⁿ × Δ¹, E)` are the degenerate
edges and the edges `{a} × Δ^{n-1,n} × {1}`, so the hypothesis says exactly that the top map is a
marked map into `Y♮`, and Proposition 3.1.1.6 gives the filler. The pushout-product of the
generator `(Λⁿₙ, E) ⊆ (Δⁿ, E)` with `∂Δ¹ ⊆ Δ¹` would not do: its marking also contains
`Δ^{n-1,n} × {0}`, about which the hypothesis says nothing.

## The filtration

Write `σₖ` for the simplex `prismSimplex k` of Proposition 2.1.2.6, which runs along `Δⁿ × {0}` up
to `(k, 0)` and then along `Δⁿ × {1}` from `(k, 1)`. The source attaches `σₙ, …, σ₁` to `B` along
inner horns and then `σ₀` along `Λⁿ⁺¹ₙ₊₁`. For `n ≥ 2` the inner steps are not pushouts of horns as
stated (hub issue #2033). For `0 < k < n` the face of `σₖ` without its last vertex `(n, 1)` lies
over the face of `Δⁿ` opposite `n`, which is not in `Λⁿₙ`, and no earlier simplex contains it. For
`n = 2` and `k = 1` this face is the triangle `(0, 0), (1, 0), (1, 1)`, so `σ₁` does not meet
`B ∪ σ₂` in `Λ³₁`.

We attach these faces first: they are the simplices at positions `k ≥ 1` of the prism
`Δⁿ⁻¹ × Δ¹` over that face (`faceStage`). The simplex at position `0` of that prism is left out: it
is the face of `σ₀` without `(n, 1)`, the face missing from the final horn `Λⁿ⁺¹ₙ₊₁`, and it is
attached together with `σ₀`. Then `σₙ, …, σ₁` attach along inner horns
(`innerStage`). Both steps compare each preimage with the filtration of Proposition 2.1.2.6
(`attachStage_preimage`, from `prismStage_preimage`). For the last step, the map
`Δⁿ × Δ¹ ⟶ Δⁿ⁺¹` that identifies `(a, 0)` with `(a, 1)` for `a > 0` (`collapseMap`) has `σ₀` as a
section, and the preimage of `Λⁿ⁺¹ₙ₊₁` is the stage before the last
(`innerStage_eq_collapseHorn`). So `σ₀` attaches along `Λⁿ⁺¹ₙ₊₁`, whose final edge is
`Δ^{n-1,n} × {1}`, and the step is a pushout of the generator (2) of Definition 3.1.1.1.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Opposite
  SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- The simplicial subset `B = (Λⁿₙ × Δ¹) ∪ (Δⁿ × ∂Δ¹)` of `Δⁿ × Δ¹` (HTT Lemma 4.2.2.3). -/
abbrev lastHornBoundaryPrism (n : ℕ) : (Δ[n] ⊗ Δ[1] : SSet.{u}).Subcomplex :=
  Λ[n, Fin.last n].unionProd ∂Δ[1]

namespace LastHornPrism

/-! ### Attaching prism simplices along a monomorphism -/

section Attach

variable {Z : SSet.{u}} {m : ℕ} (g : (Δ[m] ⊗ Δ[1] : SSet.{u}) ⟶ Z) (T : Z.Subcomplex)

/-- `T` together with the images under `g` of the simplices `prismSimplex j` for `k ≤ j`. -/
def attachStage (k : ℕ) : Z.Subcomplex :=
  T ⊔ ⨆ (j : {j : Fin (m + 1) // k ≤ j.val}), Subcomplex.range (prismSimplex j.val ≫ g)

theorem le_attachStage (k : ℕ) : T ≤ attachStage g T k :=
  le_sup_left

theorem range_le_attachStage {k : ℕ} (j : Fin (m + 1)) (h : k ≤ j.val) :
    Subcomplex.range (prismSimplex.{u} j ≫ g) ≤ attachStage g T k :=
  le_sup_of_le_right (le_iSup (fun l : {l : Fin (m + 1) // k ≤ l.val} ↦
    Subcomplex.range (prismSimplex l.val ≫ g)) ⟨j, h⟩)

/-- Stage `k` is stage `k + 1` with the simplex at `k` attached. -/
theorem attachStage_succ (k : Fin (m + 1)) :
    attachStage g T (k.val + 1) ⊔ Subcomplex.range (prismSimplex k ≫ g) =
      attachStage g T k.val := by
  apply le_antisymm
  · refine sup_le (sup_le le_sup_left (iSup_le fun j ↦ ?_)) (range_le_attachStage g T k le_rfl)
    exact range_le_attachStage g T j.val (by have := j.property; omega)
  · refine sup_le (le_sup_of_le_left le_sup_left) (iSup_le fun j ↦ ?_)
    by_cases h : j.val = k
    · simpa only [h] using (le_sup_right : Subcomplex.range (prismSimplex.{u} k ≫ g) ≤ _)
    · have hj := j.property
      have hne : j.val.val ≠ k.val := fun e ↦ h (Fin.ext e)
      exact le_sup_of_le_left (range_le_attachStage g T j.val (by omega))

/-- The stages decrease. -/
theorem attachStage_succ_le (k : Fin (m + 1)) :
    attachStage g T (k.val + 1) ≤ attachStage g T k.val :=
  le_sup_left.trans_eq (attachStage_succ g T k)

/-- The filtration starts at `T`. -/
theorem attachStage_of_le {k : ℕ} (hk : m + 1 ≤ k) : attachStage g T k = T := by
  have : IsEmpty {j : Fin (m + 1) // k ≤ j.val} :=
    ⟨fun j ↦ by have := j.val.isLt; have := j.property; omega⟩
  simp [attachStage]

/-- For a monomorphism `g`, the preimage under `g` of the range of `f ≫ g` is the range of `f`. -/
private theorem preimage_range_comp_of_mono {W : SSet.{u}} (f : W ⟶ Δ[m] ⊗ Δ[1]) [Mono g] :
    (Subcomplex.range (f ≫ g)).preimage g = Subcomplex.range f := by
  rw [Subcomplex.range_comp, Subcomplex.preimage_image]

variable [Mono g]

/-- The simplex at `k` meets stage `k + 1` in the horn `Λᵐ⁺¹ₖ`, provided `T` meets it as the initial
prism does. -/
theorem attachStage_preimage {k : Fin (m + 1)}
    (hT : (T.preimage g).preimage (prismSimplex k) =
      (initialPrism m).preimage (prismSimplex k)) :
    (attachStage g T (k.val + 1)).preimage (prismSimplex k ≫ g) =
      horn (m + 1) k.castSucc := by
  rw [← prismStage_preimage k, Subcomplex.preimage_comp, attachStage, prismStage,
    Subcomplex.preimage_max, Subcomplex.preimage_max, Subcomplex.preimage_max, hT,
    Subcomplex.preimage_iSup, Subcomplex.preimage_iSup, Subcomplex.preimage_iSup]
  simp only [preimage_range_comp_of_mono]

/-- Stage `k + 1` is included in stage `k` by a pushout of the inner horn `Λᵐ⁺¹ₖ ⊆ Δᵐ⁺¹`. -/
private theorem innerAnodyne_attachStage_step {k : Fin (m + 1)} (hk : 0 < k.val)
    (hT : (T.preimage g).preimage (prismSimplex k) =
      (initialPrism m).preimage (prismSimplex k)) :
    innerAnodyneExtensions (Subcomplex.homOfLE (attachStage_succ_le g T k)) := by
  have h₁ : Subcomplex.range ((horn (m + 1) k.castSucc).ι ≫ prismSimplex k ≫ g) ≤
      attachStage g T (k.val + 1) := by
    rw [Subcomplex.range_comp, show Subcomplex.range (horn (m + 1) k.castSucc).ι =
      horn (m + 1) k.castSucc from Subfunctor.range_ι _, Subcomplex.image_le_iff,
      attachStage_preimage g T hT]
  exact innerAnodyneExtensions.of_isPushout
    (isPushout_attachSimplex (prismSimplex k ≫ g) (attachStage_succ g T k)
      (attachStage_preimage g T hT) h₁ (range_le_attachStage g T k le_rfl)
      (attachStage_succ_le g T k)).flip
    (innerAnodyneExtensions.horn_ι (Fin.lt_def.2 hk) (Fin.castSucc_lt_last k))

/-- Attaching the prism simplices at `k ≥ 1` along `g` is inner anodyne. -/
theorem innerAnodyne_attachStage
    (hT : ∀ k : Fin (m + 1), 0 < k.val →
      (T.preimage g).preimage (prismSimplex k) = (initialPrism m).preimage (prismSimplex k)) :
    innerAnodyneExtensions (Subcomplex.homOfLE (le_attachStage g T 1)) := by
  suffices h : ∀ d k, k + d = m + 1 → 0 < k →
      innerAnodyneExtensions (Subcomplex.homOfLE (le_attachStage g T k)) from
    h m 1 (by omega) one_pos
  intro d
  induction d with
  | zero =>
    intro k hk _
    have key (S : Z.Subcomplex) (h : T ≤ S) (hS : S = T) :
        innerAnodyneExtensions (Subcomplex.homOfLE h) := by
      subst hS
      rw [Subcomplex.homOfLE_refl]
      exact innerAnodyneExtensions.id_mem _
    exact key _ _ (attachStage_of_le g T (by omega))
  | succ d ih =>
    intro k hk hk₀
    have h := innerAnodyneExtensions.comp_mem _ _ (ih (k + 1) (by omega) (by omega))
      (innerAnodyne_attachStage_step g T (k := ⟨k, by omega⟩) hk₀ (hT _ hk₀))
    rwa [Subcomplex.homOfLE_comp] at h

end Attach

/-! ### The face opposite the last vertex -/

section Face

variable {m : ℕ}

/-- The face `Δᵐ × Δ¹ ⊆ Δᵐ⁺¹ × Δ¹` over the face of `Δᵐ⁺¹` opposite its last vertex. -/
abbrev lastFacePrism (m : ℕ) : (Δ[m] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[m + 1] ⊗ Δ[1] :=
  stdSimplex.δ (Fin.last (m + 1)) ▷ Δ[1]

instance : Mono (lastFacePrism.{u} m) := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨⟨d⟩⟩
  rw [mono_iff_injective]
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  refine Prod.ext (stdSimplex.ext _ _ fun j ↦ ?_) h₂
  have := congrArg (fun z : (Δ[m + 1] : SSet.{u}) _⦋d⦌ ↦ z j) h₁
  change (Fin.last (m + 1)).succAbove (a j) = (Fin.last (m + 1)).succAbove (a' j) at this
  exact Fin.succAbove_right_injective this

/-- The chain at `k` of `Δᵐ⁺¹ × Δ¹` restricts to the chain at `k` of `Δᵐ × Δ¹`. -/
private theorem prismWalk_castSucc (k : Fin (m + 1)) (a : Fin (m + 2)) :
    prismWalk k.castSucc a.castSucc = ((prismWalk k a).1.castSucc, (prismWalk k a).2) := by
  rw [prismWalk_apply, prismWalk_apply]
  by_cases h : a.val ≤ k.val
  · simp [h]
  · simp [h]

/-- Removing the last vertex of the simplex at `k` of `Δᵐ⁺¹ × Δ¹` gives the simplex at `k` of the
face `Δᵐ × Δ¹`. -/
theorem δ_last_comp_prismSimplex (k : Fin (m + 1)) :
    stdSimplex.δ (Fin.last (m + 2)) ≫ prismSimplex.{u} k.castSucc =
      prismSimplex k ≫ lastFacePrism m := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
  refine Prod.ext (stdSimplex.ext _ _ fun j ↦ ?_) (stdSimplex.ext _ _ fun j ↦ ?_)
  · change (prismWalk k.castSucc ((Fin.last (m + 2)).succAbove j)).1 =
      (Fin.last (m + 1)).succAbove (prismWalk k j).1
    rw [Fin.succAbove_last, Fin.succAbove_last, prismWalk_castSucc]
  · change (prismWalk k.castSucc ((Fin.last (m + 2)).succAbove j)).2 = (prismWalk k j).2
    rw [Fin.succAbove_last, prismWalk_castSucc]

end Face

/-! ### Membership -/

section Membership

variable {m : ℕ}

/-- The two vertices of `Δ¹`. -/
private theorem fin_two_cases (t : Fin 2) : t = 0 ∨ t = 1 := by
  omega

/-- A simplex lies in `(Δᵐ × {0}) ∪ (∂Δᵐ × Δ¹)` when it lies in the lower row or misses a
column. -/
private theorem mem_initialPrism_iff {d : ℕ} (y : (Δ[m] ⊗ Δ[1] : SSet.{u}) _⦋d⦌) :
    y ∈ (initialPrism m).obj _ ↔ (∀ j, y.2 j = 0) ∨ ∃ a, a ∉ Set.range y.1 := by
  refine (Subcomplex.mem_unionProd_iff _ _ y).trans
    (or_congr ?_ (mem_boundary_iff_notMem_range _))
  simp [initialEndpoint, stdSimplex.mem_face_iff]

/-- A simplex lies in `B` when it misses a row or a column other than the last. -/
theorem mem_lastHornBoundaryPrism_iff {d : ℕ} (y : (Δ[m + 1] ⊗ Δ[1] : SSet.{u}) _⦋d⦌) :
    y ∈ (lastHornBoundaryPrism (m + 1)).obj _ ↔
      (∃ e, e ∉ Set.range y.2) ∨ ∃ (a : Fin (m + 2)) (_ : a ≠ Fin.last (m + 1)),
        a ∉ Set.range y.1 :=
  (Subcomplex.mem_unionProd_iff _ _ y).trans
    (or_congr (mem_boundary_iff_notMem_range _) (mem_horn_iff_notMem_range _ _))

/-- A vertex of `Δⁿ⁺¹ × Δ¹` lies in `B`. -/
theorem mem_lastHornBoundaryPrism_of_vertex {n : ℕ} (x : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    x ∈ (lastHornBoundaryPrism (n + 1)).obj _ := by
  refine (mem_lastHornBoundaryPrism_iff x).2 (Or.inl ?_)
  rcases fin_two_cases (x.2 0) with h | h
  · refine ⟨1, ?_⟩
    rintro ⟨j, hj⟩
    obtain rfl : j = 0 := Fin.ext (by have := j.isLt; omega)
    rw [h] at hj
    exact absurd hj (by decide)
  · refine ⟨0, ?_⟩
    rintro ⟨j, hj⟩
    obtain rfl : j = 0 := Fin.ext (by have := j.isLt; omega)
    rw [h] at hj
    exact absurd hj (by decide)

/-- On the simplex at `k > 0`, the vertices on the upper row avoid the column `0`. -/
private theorem prismWalk_fst_ne_zero {k : Fin (m + 1)} (hk : 0 < k.val) (a : Fin (m + 2))
    (h : (prismWalk k a).2 = 1) : (prismWalk k a).1 ≠ 0 := by
  have hle := ((mem_range_prismWalk k (prismWalk k a).1 (prismWalk k a).2).1 ⟨a, rfl⟩).2 h
  intro h₀
  rw [h₀, Fin.le_def] at hle
  simp only [Fin.val_zero] at hle
  omega

/-- On the simplex at `k > 0`, a simplex that misses one of the rows `Δᵐ × {0}` and `Δᵐ × {1}`
lies in the initial prism `(Δᵐ × {0}) ∪ (∂Δᵐ × Δ¹)`. -/
private theorem mem_initialPrism_of_notMem_range_snd {k : Fin (m + 1)} (hk : 0 < k.val) {d : ℕ}
    (x : (Δ[m + 1] : SSet.{u}) _⦋d⦌) {e : Fin 2}
    (he : e ∉ Set.range ((prismSimplex k).app _ x).2) :
    (∀ j, ((prismSimplex k).app _ x).2 j = 0) ∨
      ∃ a, a ∉ Set.range ((prismSimplex k).app _ x).1 := by
  rcases fin_two_cases e with rfl | rfl
  · refine Or.inr ⟨0, ?_⟩
    rintro ⟨j, hj⟩
    rcases fin_two_cases (((prismSimplex k).app _ x).2 j) with h | h
    · exact he ⟨j, h⟩
    · exact prismWalk_fst_ne_zero hk (x j) h hj
  · refine Or.inl fun j ↦ ?_
    rcases fin_two_cases (((prismSimplex k).app _ x).2 j) with h | h
    · exact h
    · exact absurd ⟨j, h⟩ he

end Membership

/-! ### The collapse `Δᵐ⁺¹ × Δ¹ ⟶ Δᵐ⁺²` -/

section Collapse

variable {m : ℕ}

/-- The vertex map `[m + 1] × [1] → [m + 2]` sending `(0, t)` to `t` and `(a, t)` to `a + 1` for
`a > 0`. -/
def collapse (m : ℕ) : Fin (m + 2) × Fin 2 →o Fin (m + 3) where
  toFun a := ⟨if a.1.val = 0 then a.2.val else a.1.val + 1, by
    have := a.1.isLt; have := a.2.isLt; split_ifs <;> omega⟩
  monotone' a b h := by
    have h₁ := Fin.le_def.1 h.1
    have h₂ := Fin.le_def.1 h.2
    have := a.2.isLt
    have := b.2.isLt
    rw [Fin.le_def]
    dsimp only
    split_ifs <;> omega

private theorem collapse_mk_val (a : Fin (m + 2)) (t : Fin 2) :
    (collapse m (a, t)).val = if a.val = 0 then t.val else a.val + 1 :=
  rfl

/-- The map `Δᵐ⁺¹ × Δ¹ ⟶ Δᵐ⁺²` induced by `collapse`. -/
abbrev collapseMap (m : ℕ) : (Δ[m + 1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[m + 2] :=
  HornPrism.retraction (collapse m)

/-- The simplex at `0` is a section of the collapse. -/
theorem prismSimplex_zero_comp_collapseMap :
    prismSimplex.{u} (0 : Fin (m + 2)) ≫ collapseMap m = 𝟙 _ := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  apply stdSimplex.ext
  intro j
  change collapse m (prismWalk 0 j) = j
  apply Fin.ext
  rw [← Prod.eta (prismWalk 0 j), collapse_mk_val, prismWalk_apply]
  split_ifs with h h' h' <;> simp only [Fin.val_zero, Fin.val_one] at h h' ⊢ <;> omega

/-- Only `(0, 0)` collapses to `0`. -/
private theorem collapse_eq_zero_iff (a : Fin (m + 2)) (t : Fin 2) :
    collapse m (a, t) = 0 ↔ a = 0 ∧ t = 0 := by
  simp only [Fin.ext_iff, collapse_mk_val, Fin.val_zero]
  split_ifs with h <;> simp [h]

/-- Only `(0, 1)` collapses to `1`. -/
private theorem collapse_eq_one_iff (a : Fin (m + 2)) (t : Fin 2) :
    collapse m (a, t) = 1 ↔ a = 0 ∧ t = 1 := by
  have := t.isLt
  simp only [Fin.ext_iff, collapse_mk_val, Fin.val_zero, Fin.val_one]
  split_ifs <;> omega

/-- For `b > 0`, exactly the column `b` collapses to `b + 1`. -/
private theorem collapse_eq_succ_iff (a : Fin (m + 2)) (t : Fin 2) {b : Fin (m + 2)} (hb : b ≠ 0) :
    collapse m (a, t) = b.succ ↔ a = b := by
  have := t.isLt
  have hb' : b.val ≠ 0 := fun h ↦ hb (Fin.ext h)
  simp only [Fin.ext_iff, collapse_mk_val, Fin.val_succ]
  split_ifs <;> omega

end Collapse

/-! ### The three steps of the filtration -/

section Steps

variable (m : ℕ)

/-- `B` with the prism simplices at `k ≥ 1` of the face `Δᵐ × Δ¹` attached. -/
abbrev faceStage : (Δ[m + 1] ⊗ Δ[1] : SSet.{u}).Subcomplex :=
  attachStage (lastFacePrism m) (lastHornBoundaryPrism (m + 1)) 1

/-- `B` with all the prism simplices at `k ≥ 1` attached. -/
abbrev innerStage : (Δ[m + 1] ⊗ Δ[1] : SSet.{u}).Subcomplex :=
  attachStage (𝟙 _) (faceStage m) 1

/-- The preimage of `Λᵐ⁺²ₘ₊₂` under the collapse. -/
abbrev collapseHorn : (Δ[m + 1] ⊗ Δ[1] : SSet.{u}).Subcomplex :=
  Λ[m + 2, Fin.last (m + 2)].preimage (collapseMap m)

/-- On the simplices at `k ≥ 1` of the face `Δᵐ × Δ¹`, the preimage of `B` agrees with the initial
prism. -/
private theorem faceStage_condition (k : Fin (m + 1)) (hk : 0 < k.val) :
    ((lastHornBoundaryPrism (m + 1)).preimage (lastFacePrism m)).preimage (prismSimplex k) =
      (initialPrism m).preimage (prismSimplex.{u} k) := by
  ext ⟨⟨d⟩⟩ x
  let y := (prismSimplex.{u} k).app _ x
  change (lastFacePrism m).app _ y ∈ (lastHornBoundaryPrism (m + 1)).obj _ ↔
    y ∈ (initialPrism m).obj _
  rw [mem_lastHornBoundaryPrism_iff, mem_initialPrism_iff]
  constructor
  · rintro (⟨e, he⟩ | ⟨a, ha, hmiss⟩)
    · exact mem_initialPrism_of_notMem_range_snd hk x he
    · obtain ⟨b, rfl⟩ := Fin.eq_castSucc_of_ne_last ha
      refine Or.inr ⟨b, ?_⟩
      rintro ⟨j, hj⟩
      refine hmiss ⟨j, ?_⟩
      change (Fin.last (m + 1)).succAbove (y.1 j) = _
      rw [Fin.succAbove_last, hj]
  · rintro (h | ⟨b, hb⟩)
    · refine Or.inl ⟨1, ?_⟩
      rintro ⟨j, hj⟩
      exact absurd ((h j).symm.trans hj) (by decide)
    · refine Or.inr ⟨b.castSucc, (Fin.castSucc_lt_last b).ne, ?_⟩
      rintro ⟨j, hj⟩
      change (Fin.last (m + 1)).succAbove (y.1 j) = _ at hj
      rw [Fin.succAbove_last] at hj
      exact hb ⟨j, Fin.castSucc_injective _ hj⟩

/-- On the simplices at `k ≥ 1` of `Δᵐ⁺¹ × Δ¹`, the face stage agrees with the initial prism. -/
private theorem innerStage_condition (k : Fin (m + 2)) (hk : 0 < k.val) :
    ((faceStage m).preimage (𝟙 _)).preimage (prismSimplex k) =
      (initialPrism (m + 1)).preimage (prismSimplex.{u} k) := by
  rw [Subcomplex.preimage_id]
  ext ⟨⟨d⟩⟩ x
  let y := (prismSimplex.{u} k).app _ x
  change y ∈ (faceStage m).obj _ ↔ y ∈ (initialPrism (m + 1)).obj _
  rw [mem_initialPrism_iff]
  have toB (h : y ∈ (lastHornBoundaryPrism (m + 1)).obj _) : y ∈ (faceStage m).obj _ :=
    le_attachStage _ _ 1 _ h
  constructor
  · rintro (hy | hy)
    · rcases (mem_lastHornBoundaryPrism_iff y).1 hy with ⟨e, he⟩ | ⟨a, -, hmiss⟩
      · exact mem_initialPrism_of_notMem_range_snd hk x he
      · exact Or.inr ⟨a, hmiss⟩
    · rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hy
      obtain ⟨j, w, hw⟩ := hy
      refine Or.inr ⟨Fin.last _, ?_⟩
      rintro ⟨i, hi⟩
      rw [← hw] at hi
      change (Fin.last (m + 1)).succAbove _ = _ at hi
      rw [Fin.succAbove_last] at hi
      exact (Fin.castSucc_lt_last _).ne hi
  · rintro (h | ⟨a, ha⟩)
    · exact toB ((mem_lastHornBoundaryPrism_iff y).2
        (Or.inl ⟨1, fun ⟨j, hj⟩ ↦ absurd ((h j).symm.trans hj) (by decide)⟩))
    · by_cases ha' : a = Fin.last (m + 1)
      · subst ha'
        by_cases hk' : k = Fin.last (m + 1)
        · subst hk'
          refine toB ((mem_lastHornBoundaryPrism_iff y).2 (Or.inl ⟨1, ?_⟩))
          rintro ⟨j, hj⟩
          have hle := ((mem_range_prismWalk _ (prismWalk _ (x j)).1 (prismWalk _ (x j)).2).1
            ⟨x j, rfl⟩).2 hj
          exact ha ⟨j, le_antisymm (Fin.le_last _) hle⟩
        · obtain ⟨k', rfl⟩ := Fin.eq_castSucc_of_ne_last hk'
          have hx : x ∈ (Subcomplex.range (stdSimplex.δ (Fin.last (m + 2)))).obj _ := by
            rw [stdSimplex.range_δ, stdSimplex.mem_face_iff]
            intro j
            simp only [Finset.mem_compl, Finset.mem_singleton]
            intro hj
            refine ha ⟨j, Fin.ext ?_⟩
            change (prismWalk k'.castSucc (x j)).1.val = m + 1
            rw [hj, prismWalk_fst_of_lt _ _ (by simp; omega)]
            simp
          obtain ⟨x', hx'⟩ := hx
          refine Or.inr ?_
          rw [Subfunctor.iSup_obj, Set.mem_iUnion]
          refine ⟨⟨k', hk⟩, x', ?_⟩
          change (prismSimplex k' ≫ lastFacePrism m).app _ x' = y
          rw [← δ_last_comp_prismSimplex]
          change (prismSimplex k'.castSucc).app _ ((stdSimplex.δ _).app _ x') = _
          rw [hx']
      · exact toB ((mem_lastHornBoundaryPrism_iff y).2 (Or.inr ⟨a, ha', ha⟩))

/-- For `k ≥ 1` the simplex at `k` avoids `(0, 1)`, the only vertex over `1`. -/
private theorem range_prismSimplex_le_collapseHorn (k : Fin (m + 2)) (hk : 0 < k.val) :
    Subcomplex.range (prismSimplex.{u} k) ≤ collapseHorn m := by
  rintro ⟨⟨d⟩⟩ _ ⟨x, rfl⟩
  change (collapseMap m).app _ ((prismSimplex k).app _ x) ∈ (horn _ _).obj _
  rw [mem_horn_iff_notMem_range]
  refine ⟨1, by simp [Fin.ext_iff], ?_⟩
  rintro ⟨j, hj⟩
  obtain ⟨h₁, h₂⟩ := (collapse_eq_one_iff _ _).1 hj
  exact prismWalk_fst_ne_zero hk (x j) h₂ h₁

/-- The collapse carries `B` into `Λᵐ⁺²ₘ₊₂`. -/
private theorem lastHornBoundaryPrism_le_collapseHorn :
    lastHornBoundaryPrism.{u} (m + 1) ≤ collapseHorn m := by
  rintro ⟨⟨d⟩⟩ y hy
  change (collapseMap m).app _ y ∈ (horn _ _).obj _
  rw [mem_horn_iff_notMem_range]
  rcases (mem_lastHornBoundaryPrism_iff y).1 hy with ⟨e, he⟩ | ⟨a, ha, hmiss⟩
  · rcases fin_two_cases e with rfl | rfl
    · refine ⟨0, by simp [Fin.ext_iff], ?_⟩
      rintro ⟨j, hj⟩
      exact he ⟨j, ((collapse_eq_zero_iff _ _).1 hj).2⟩
    · refine ⟨1, by simp [Fin.ext_iff], ?_⟩
      rintro ⟨j, hj⟩
      exact he ⟨j, ((collapse_eq_one_iff _ _).1 hj).2⟩
  · by_cases ha₀ : a = 0
    · subst ha₀
      refine ⟨0, by simp [Fin.ext_iff], ?_⟩
      rintro ⟨j, hj⟩
      exact hmiss ⟨j, ((collapse_eq_zero_iff _ _).1 hj).1⟩
    · refine ⟨a.succ, fun h ↦ ha (by rw [← Fin.succ_last] at h; exact Fin.succ_injective _ h), ?_⟩
      rintro ⟨j, hj⟩
      exact hmiss ⟨j, (collapse_eq_succ_iff _ _ ha₀).1 hj⟩

/-- The stage before the last is the preimage of `Λᵐ⁺²ₘ₊₂` under the collapse. -/
theorem innerStage_eq_collapseHorn : innerStage.{u} m = collapseHorn m := by
  apply le_antisymm
  · refine sup_le (sup_le (lastHornBoundaryPrism_le_collapseHorn m) (iSup_le fun j ↦ ?_))
      (iSup_le fun j ↦ ?_)
    · rw [← δ_last_comp_prismSimplex]
      exact (Subfunctor.range_comp_le _ _).trans
        (range_prismSimplex_le_collapseHorn m _ (by rw [Fin.val_castSucc]; exact j.property))
    · rw [Category.comp_id]
      exact range_prismSimplex_le_collapseHorn m _ (by have := j.property; omega)
  · rintro ⟨⟨d⟩⟩ y hy
    change (collapseMap m).app _ y ∈ (horn _ _).obj _ at hy
    obtain ⟨b, hb, hmiss⟩ := (mem_horn_iff_notMem_range _ _).1 hy
    have hv (j : Fin (d + 1)) : collapse m (y.1 j, y.2 j) ≠ b := fun h ↦ hmiss ⟨j, h⟩
    have toB (h : y ∈ (lastHornBoundaryPrism (m + 1)).obj _) : y ∈ (innerStage m).obj _ :=
      le_attachStage _ _ 1 _ (le_attachStage _ _ 1 _ h)
    by_cases hb₀ : b = 0
    · subst hb₀
      apply toB
      rw [mem_lastHornBoundaryPrism_iff]
      by_cases h : ∃ j₀, y.2 j₀ = 0
      · obtain ⟨j₀, hj₀⟩ := h
        refine Or.inr ⟨0, by simp [Fin.ext_iff], ?_⟩
        rintro ⟨j, hj⟩
        have h₂ : y.2 j = 1 := by
          rcases fin_two_cases (y.2 j) with h₂ | h₂
          · exact absurd ((collapse_eq_zero_iff _ _).2 ⟨hj, h₂⟩) (hv j)
          · exact h₂
        rcases le_total j j₀ with hle | hle
        · have : y.2 j ≤ y.2 j₀ := stdSimplex.monotone_apply y.2 hle
          rw [h₂, hj₀] at this
          exact absurd this (by decide)
        · have : y.1 j₀ ≤ y.1 j := stdSimplex.monotone_apply y.1 hle
          rw [hj] at this
          exact hv j₀ ((collapse_eq_zero_iff _ _).2 ⟨le_antisymm this (Fin.zero_le _), hj₀⟩)
      · exact Or.inl ⟨0, fun ⟨j, hj⟩ ↦ h ⟨j, hj⟩⟩
    by_cases hb₁ : b = 1
    · subst hb₁
      let lower : Fin (d + 1) → ℕ := fun j ↦ if y.2 j = 0 then (y.1 j).val else 0
      have hle (j : Fin (d + 1)) : lower j ≤ Finset.univ.sup lower :=
        Finset.le_sup (Finset.mem_univ j)
      have hbound : Finset.univ.sup lower ≤ m + 1 := Finset.sup_le fun j _ ↦ by
        dsimp [lower]
        have := (y.1 j).isLt
        split_ifs <;> omega
      have hup (j : Fin (d + 1)) (hj : y.2 j = 1) :
          max 1 (Finset.univ.sup lower) ≤ (y.1 j).val := by
        apply max_le
        · by_contra h
          exact hv j ((collapse_eq_one_iff _ _).2 ⟨Fin.ext (by rw [Fin.val_zero]; omega), hj⟩)
        · apply Finset.sup_le
          intro i _
          dsimp [lower]
          split_ifs with hi
          · apply Fin.le_def.mp
            exact stdSimplex.monotone_apply y.1 (le_of_not_ge fun h ↦ by
              have ht : y.2 j ≤ y.2 i := stdSimplex.monotone_apply y.2 h
              rw [hj, hi] at ht
              exact (by decide : ¬(1 : Fin 2) ≤ 0) ht)
          · exact Nat.zero_le _
      let k : Fin (m + 2) := ⟨max 1 (Finset.univ.sup lower), by omega⟩
      refine range_le_attachStage (𝟙 _) (faceStage m) k (le_max_left _ _) _ ?_
      rw [Category.comp_id]
      refine (mem_range_prismSimplex k y).2 fun j ↦ ?_
      rw [← Prod.eta (prodStdSimplex.objEquiv y j), mem_range_prismWalk]
      change (y.2 j = 0 → y.1 j ≤ k) ∧ (y.2 j = 1 → k ≤ y.1 j)
      constructor
      · intro hj
        apply Fin.le_def.mpr
        have := hle j
        simp only [lower, hj, ite_true] at this
        exact this.trans (le_max_right _ _)
      · intro hj
        exact Fin.le_def.mpr (hup j hj)
    · apply toB
      rw [mem_lastHornBoundaryPrism_iff]
      obtain ⟨c, rfl⟩ : ∃ c : Fin (m + 2), b = c.succ := ⟨b.pred hb₀, (Fin.succ_pred _ _).symm⟩
      have hc₀ : c ≠ 0 := by
        rintro rfl
        exact hb₁ Fin.succ_zero_eq_one
      refine Or.inr ⟨c, fun h ↦ hb (by rw [h, Fin.succ_last]), ?_⟩
      rintro ⟨j, hj⟩
      exact hv j ((collapse_eq_succ_iff _ _ hc₀).2 hj)

/-- A simplex through `(0, 1)` lies in the simplex at `0`. -/
theorem collapseHorn_sup_range :
    collapseHorn.{u} m ⊔ Subcomplex.range (prismSimplex 0) = ⊤ := by
  apply top_unique
  rintro ⟨⟨d⟩⟩ y -
  by_cases h : ∃ j₁, y.1 j₁ = 0 ∧ y.2 j₁ = 1
  · obtain ⟨j₁, h₁, h₂⟩ := h
    refine Or.inr ((mem_range_prismSimplex 0 y).2 fun j ↦ ?_)
    rw [← Prod.eta (prodStdSimplex.objEquiv y j), mem_range_prismWalk]
    refine ⟨fun hj ↦ ?_, fun _ ↦ Fin.zero_le _⟩
    change y.1 j ≤ 0
    rcases le_total j j₁ with hle | hle
    · exact (show y.1 j ≤ y.1 j₁ from stdSimplex.monotone_apply y.1 hle).trans h₁.le
    · have : y.2 j₁ ≤ y.2 j := stdSimplex.monotone_apply y.2 hle
      change y.2 j = 0 at hj
      rw [h₂, hj] at this
      exact absurd this (by decide)
  · refine Or.inl ?_
    change (collapseMap m).app _ y ∈ (horn _ _).obj _
    rw [mem_horn_iff_notMem_range]
    refine ⟨1, by simp [Fin.ext_iff], ?_⟩
    rintro ⟨j, hj⟩
    exact h ⟨j, (collapse_eq_one_iff _ _).1 hj⟩

/-- The simplex at `0` meets the stage before the last in `Λᵐ⁺²ₘ₊₂`. -/
theorem collapseHorn_preimage :
    (collapseHorn.{u} m).preimage (prismSimplex 0) = Λ[m + 2, Fin.last (m + 2)] := by
  rw [← Subcomplex.preimage_comp, prismSimplex_zero_comp_collapseMap, Subcomplex.preimage_id]

/-- `B` lies in the stage before the last. -/
theorem lastHornBoundaryPrism_le_innerStage :
    lastHornBoundaryPrism.{u} (m + 1) ≤ innerStage m :=
  (le_attachStage _ _ 1).trans (le_attachStage _ _ 1)

/-- Attaching the face stage and then the simplices at `k ≥ 1` is inner anodyne. -/
theorem innerAnodyne_innerStage :
    innerAnodyneExtensions (Subcomplex.homOfLE (lastHornBoundaryPrism_le_innerStage.{u} m)) := by
  have h := innerAnodyneExtensions.comp_mem _ _
    (innerAnodyne_attachStage (lastFacePrism m) _ (faceStage_condition m))
    (innerAnodyne_attachStage (𝟙 _) (faceStage m) (innerStage_condition m))
  rwa [Subcomplex.homOfLE_comp] at h

end Steps

end LastHornPrism

open LastHornPrism

/-- The edge `Δ^{n, n+1} × {1}` of `Δⁿ⁺¹ × Δ¹`. -/
def lastHornPrismEdge (n : ℕ) : (Δ[1] : SSet.{u}) ⟶ Δ[n + 1] ⊗ Δ[1] :=
  lift (MarkedSSet.finalEdge n) (SSet.const (stdSimplex.obj₀Equiv.symm 1))

/-- The final edge of the simplex at `0` is `Δ^{n, n+1} × {1}`. -/
theorem finalEdge_comp_prismSimplex_zero (n : ℕ) :
    MarkedSSet.finalEdge (n + 1) ≫ prismSimplex.{u} (0 : Fin (n + 2)) = lastHornPrismEdge n := by
  apply CartesianMonoidalCategory.hom_ext
  · apply MarkedSSet.stdSimplex_edge_ext
    · change (prismWalk (0 : Fin (n + 2)) (Fin.last (n + 1)).castSucc).1 = (Fin.last n).castSucc
      exact Fin.ext (by rw [prismWalk_fst_of_lt _ _ (by simp)]; simp)
    · change (prismWalk (0 : Fin (n + 2)) (Fin.last (n + 2))).1 = Fin.last (n + 1)
      exact Fin.ext (by rw [prismWalk_fst_of_lt _ _ (by simp)]; simp)
  · apply MarkedSSet.stdSimplex_edge_ext
    · change (prismWalk (0 : Fin (n + 2)) (Fin.last (n + 1)).castSucc).2 = 1
      exact prismWalk_snd_of_lt _ _ (by simp)
    · change (prismWalk (0 : Fin (n + 2)) (Fin.last (n + 2))).2 = 1
      exact prismWalk_snd_of_lt _ _ (by simp)

/-- A degenerate edge of `Δⁿ⁺¹ × Δ¹` lies in `B`. -/
private theorem range_const_le_lastHornBoundaryPrism {n : ℕ}
    (x : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    Subcomplex.range (SSet.const x : (Δ[1] : SSet.{u}) ⟶ _) ≤ lastHornBoundaryPrism (n + 1) := by
  rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) x,
    ← SSet.yonedaEquiv_symm_zero]
  have h : Subcomplex.range (SSet.yonedaEquiv.symm x) ≤ lastHornBoundaryPrism (n + 1) := by
    rw [Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply, Subcomplex.ofSimplex_le_iff]
    exact mem_lastHornBoundaryPrism_of_vertex x
  exact (Subfunctor.range_comp_le _ _).trans h

/-- The edge `Δ^{n, n+1} × {1}` lies in `B`. -/
theorem range_lastHornPrismEdge_le (n : ℕ) :
    Subcomplex.range (lastHornPrismEdge.{u} n) ≤ lastHornBoundaryPrism (n + 1) := by
  rw [← finalEdge_comp_prismSimplex_zero, Subcomplex.range_eq_ofSimplex,
    Subcomplex.ofSimplex_le_iff]
  refine (mem_lastHornBoundaryPrism_iff _).2 (Or.inl ⟨0, ?_⟩)
  rintro ⟨j, hj⟩
  fin_cases j
  · change (prismWalk (0 : Fin (n + 2)) (Fin.last (n + 1)).castSucc).2 = 0 at hj
    rw [prismWalk_snd_of_lt _ _ (by simp)] at hj
    exact absurd hj (by decide)
  · change (prismWalk (0 : Fin (n + 2)) (Fin.last (n + 2))).2 = 0 at hj
    rw [prismWalk_snd_of_lt _ _ (by simp)] at hj
    exact absurd hj (by decide)

/-- The edge `Δ^{n, n+1} × {1}` of `B`. -/
def lastHornBoundaryPrismEdge (n : ℕ) :
    (Δ[1] : SSet.{u}) ⟶ (lastHornBoundaryPrism (n + 1) : SSet.{u}) :=
  Subcomplex.lift (lastHornPrismEdge n) (range_lastHornPrismEdge_le n)

namespace MarkedSSet

/-- `Δⁿ⁺¹ × Δ¹` with the edge `Δ^{n, n+1} × {1}` and the degenerate edges marked. -/
abbrev lastHornPrismMarked (n : ℕ) : MarkedSSet.{u} :=
  ofEdges (Δ[n + 1] ⊗ Δ[1]) {lastHornPrismEdge n}

/-- Every marked edge of `(Δⁿ⁺¹ × Δ¹, E)` lies in `B`. -/
private theorem range_le_of_mem_lastHornPrismMarked {n : ℕ}
    {e : (Δ[1] : SSet.{u}) ⟶ Δ[n + 1] ⊗ Δ[1]} (he : e ∈ (lastHornPrismMarked n).marked) :
    Subcomplex.range e ≤ lastHornBoundaryPrism (n + 1) := by
  rcases he with rfl | ⟨x, rfl⟩
  · exact range_lastHornPrismEdge_le n
  · exact range_const_le_lastHornBoundaryPrism x

/-- An inclusion of simplicial subsets with the induced markings is marked anodyne if it is
inner anodyne and every marked edge of the larger subset lies in the smaller one. -/
theorem markedAnodyne_comapHomOfLE {X : MarkedSSet.{u}} {S S' : X.obj.Subcomplex} (h : S ≤ S')
    (hi : innerAnodyneExtensions (Subcomplex.homOfLE h))
    (hX : ∀ e ∈ X.marked, Subcomplex.range e ≤ S) : markedAnodyne (X.comapHomOfLE h) := by
  have sq : IsPushout (flat.map (Subcomplex.homOfLE h))
      ((flatHomEquiv _ (X.comap S.ι)).symm (𝟙 _)) ((flatHomEquiv _ (X.comap S'.ι)).symm (𝟙 _))
      (X.comapHomOfLE h) := by
    refine isPushout_of_isPushout_hom (IsPushout.id_vert _) fun e he ↦ Or.inr (Or.inl ?_)
    have hr := hX (e ≫ S'.ι) he
    refine ⟨S.lift (e ≫ S'.ι) hr, ?_, ?_⟩
    · change S.lift (e ≫ S'.ι) hr ≫ S.ι ∈ X.marked
      rwa [Subcomplex.lift_ι]
    · apply (cancel_mono S'.ι).1
      change S.lift (e ≫ S'.ι) hr ≫ Subcomplex.homOfLE h ≫ S'.ι = e ≫ S'.ι
      rw [Subcomplex.homOfLE_ι, Subcomplex.lift_ι]
  exact markedAnodyne.of_isPushout sq.flip (markedAnodyne_flat_map hi)

/-- The simplex at `0` is a marked map `(Δⁿ⁺², E') ⟶ (Δⁿ⁺¹ × Δ¹, E)`, where `E'` marks the final
edge. -/
theorem comp_prismSimplex_zero_mem_lastHornPrismMarked {n : ℕ}
    {a : (Δ[1] : SSet.{u}) ⟶ Δ[n + 1 + 1]} (ha : a ∈ (stdSimplexFinalEdgeMarked (n + 1)).marked) :
    a ≫ prismSimplex (0 : Fin (n + 2)) ∈ (lastHornPrismMarked n).marked := by
  rcases ha with rfl | ⟨x, rfl⟩
  · exact Or.inl (finalEdge_comp_prismSimplex_zero n)
  · exact (lastHornPrismMarked n).const_comp_mem x _

/-- The last step: attaching the simplex at `0` along `Λⁿ⁺²ₙ₊₂` is a pushout of the generator (2)
of Definition 3.1.1.1. -/
theorem markedAnodyne_collapseHorn_le_top (n : ℕ) :
    markedAnodyne ((lastHornPrismMarked.{u} n).comapHomOfLE (le_top : collapseHorn n ≤ ⊤)) := by
  let X := lastHornPrismMarked.{u} n
  have h₁ : Subcomplex.range (Λ[n + 1 + 1, Fin.last (n + 1 + 1)].ι ≫ prismSimplex 0) ≤
      collapseHorn n := by
    rw [Subcomplex.range_comp, show Subcomplex.range Λ[n + 1 + 1, Fin.last (n + 1 + 1)].ι =
      Λ[n + 1 + 1, Fin.last (n + 1 + 1)] from Subfunctor.range_ι _, Subcomplex.image_le_iff,
      collapseHorn_preimage]
  let attach : (stdSimplexFinalEdgeMarked (n + 1)).comap Λ[n + 1 + 1, Fin.last (n + 1 + 1)].ι ⟶
      X.comap (collapseHorn n).ι :=
    { hom := (collapseHorn n).lift _ h₁
      map_mem := fun {e} he ↦ by
        change e ≫ (collapseHorn n).lift _ h₁ ≫ (collapseHorn n).ι ∈ X.marked
        rw [Subcomplex.lift_ι, ← Category.assoc]
        exact comp_prismSimplex_zero_mem_lastHornPrismMarked he }
  let simplex : stdSimplexFinalEdgeMarked (n + 1) ⟶ X.comap (⊤ : X.obj.Subcomplex).ι :=
    { hom := (⊤ : X.obj.Subcomplex).lift (prismSimplex 0) le_top
      map_mem := fun {e} he ↦ by
        change e ≫ (⊤ : X.obj.Subcomplex).lift _ le_top ≫ (⊤ : X.obj.Subcomplex).ι ∈ X.marked
        rw [Subcomplex.lift_ι]
        exact comp_prismSimplex_zero_mem_lastHornPrismMarked he }
  have sq : IsPushout (lastHornInclusion (n + 1)) attach simplex
      (X.comapHomOfLE (le_top : collapseHorn n ≤ ⊤)) := by
    refine isPushout_of_isPushout_hom (isPushout_attachSimplex (prismSimplex 0)
      (collapseHorn_sup_range n) (collapseHorn_preimage n) h₁ le_top le_top) fun e he ↦
        Or.inr (Or.inl ?_)
    have hle : Subcomplex.range (e ≫ (⊤ : X.obj.Subcomplex).ι) ≤ collapseHorn n :=
      (range_le_of_mem_lastHornPrismMarked he).trans (lastHornBoundaryPrism_le_collapseHorn n)
    refine ⟨(collapseHorn n).lift (e ≫ (⊤ : X.obj.Subcomplex).ι) hle, ?_, ?_⟩
    · change (collapseHorn n).lift _ hle ≫ (collapseHorn n).ι ∈ X.marked
      rw [Subcomplex.lift_ι]
      exact he
    · apply (cancel_mono (⊤ : X.obj.Subcomplex).ι).1
      change (collapseHorn n).lift _ hle ≫ Subcomplex.homOfLE le_top ≫ (⊤ : X.obj.Subcomplex).ι =
        e ≫ (⊤ : X.obj.Subcomplex).ι
      rw [Subcomplex.homOfLE_ι, Subcomplex.lift_ι]
  exact markedAnodyne.of_isPushout sq.flip (markedAnodyne_lastHornInclusion (n + 1))

/-- The inclusion `(B, E ∩ B₁) ⊆ (Δⁿ⁺¹ × Δ¹, E)`, where `E` consists of `Δ^{n, n+1} × {1}` and
the degenerate edges, is marked anodyne. -/
theorem markedAnodyne_lastHornPrismMarked (n : ℕ) :
    markedAnodyne ((lastHornPrismMarked.{u} n).comapHom (lastHornBoundaryPrism (n + 1)).ι) := by
  let X := lastHornPrismMarked.{u} n
  have h₁ : markedAnodyne (X.comapHomOfLE (lastHornBoundaryPrism_le_innerStage n)) :=
    markedAnodyne_comapHomOfLE _ (innerAnodyne_innerStage n)
      fun _ he ↦ range_le_of_mem_lastHornPrismMarked he
  have key (S : X.obj.Subcomplex) (hS : S = collapseHorn n)
      (h : lastHornBoundaryPrism (n + 1) ≤ S) (hh : markedAnodyne (X.comapHomOfLE h)) :
      markedAnodyne (X.comapHom (lastHornBoundaryPrism (n + 1)).ι) := by
    subst hS
    have := isIso_comapHom_top X
    exact markedAnodyne.comp_mem _ _
      (markedAnodyne.comp_mem _ _ hh (markedAnodyne_collapseHorn_le_top n))
      (markedAnodyne.of_isIso (X.comapHom (⊤ : X.obj.Subcomplex).ι))
  exact key _ (innerStage_eq_collapseHorn n) _ h₁

end MarkedSSet

open MarkedSSet in
/-- HTT Lemma 4.2.2.3, for `n + 1 > 0` in place of `n`. Let `B = (Λⁿ⁺¹ₙ₊₁ × Δ¹) ∪ (Δⁿ⁺¹ × ∂Δ¹)`,
let `A` be a simplicial set and `q : Y ⟶ S` a Cartesian fibration. A commutative square from
`A × B ⊆ A × Δⁿ⁺¹ × Δ¹` to `q` has a diagonal filler `f` if, for every vertex `a` of `A`, the top
map `f₀` sends `{a} × Δ^{n, n+1} × {1}` to a `q`-Cartesian edge. -/
theorem exists_lift_lastHornBoundaryPrism {A Y S : SSet.{u}} {q : Y ⟶ S}
    (hq : IsCartesianFibration q) (n : ℕ)
    (f₀ : A ⊗ (lastHornBoundaryPrism (n + 1) : SSet.{u}) ⟶ Y) (g : A ⊗ (Δ[n + 1] ⊗ Δ[1]) ⟶ S)
    (w : f₀ ≫ q = A ◁ (lastHornBoundaryPrism (n + 1)).ι ≫ g)
    (hf₀ : ∀ a : A _⦋0⦌,
      IsCartesianEdge q (lift (SSet.const a) (lastHornBoundaryPrismEdge n) ≫ f₀)) :
    ∃ f : A ⊗ (Δ[n + 1] ⊗ Δ[1]) ⟶ Y,
      A ◁ (lastHornBoundaryPrism (n + 1)).ι ≫ f = f₀ ∧ f ≫ q = g := by
  let B := lastHornBoundaryPrism.{u} (n + 1)
  let X := lastHornPrismMarked.{u} n
  let top : flat.obj A ⊗ X.comap B.ι ⟶ natural q hq :=
    { hom := f₀
      map_mem := fun {e} he ↦ by
        let e' : (Δ[1] : SSet.{u}) ⟶ A ⊗ (B : SSet.{u}) := e
        obtain ⟨⟨a, ha⟩, he₂⟩ := he
        change SSet.const a = e' ≫ fst _ _ at ha
        change (e' ≫ snd _ _) ≫ B.ι ∈ X.marked at he₂
        change IsCartesianEdge q (e' ≫ f₀)
        rcases he₂ with h | ⟨x, hx⟩
        · have he : e' = lift (SSet.const a) (lastHornBoundaryPrismEdge n) := by
            apply CartesianMonoidalCategory.hom_ext
            · rw [lift_fst]
              exact ha.symm
            · rw [lift_snd]
              apply (cancel_mono B.ι).1
              exact h.trans (Subcomplex.lift_ι _ _).symm
          rw [he]
          exact hf₀ a
        · let r := stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})
          let s : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
          rw [Category.assoc] at hx
          have he : e' = r ≫ s ≫ e' := by
            apply CartesianMonoidalCategory.hom_ext
            · rw [Category.assoc, Category.assoc, ← ha, SSet.comp_const, SSet.comp_const]
            · apply (cancel_mono B.ι).1
              simp only [Category.assoc]
              rw [← hx, SSet.comp_const, SSet.comp_const]
          rw [he, Category.assoc]
          exact (natural q hq).comp_vertex_mem r _ }
  let bot : flat.obj A ⊗ X ⟶ sharp.obj S := (sharpHomEquiv _ S).symm g
  have sq : CommSq top (flat.obj A ◁ X.comapHom B.ι) (naturalHom q hq) bot :=
    ⟨hom_ext (by rw [comp_hom, comp_hom, whiskerLeft_hom]; exact w)⟩
  have := rlp_markedAnodyne_naturalHom hq _
    (markedAnodyne_whiskerLeft (markedAnodyne_lastHornPrismMarked n) (flat.obj A))
  refine ⟨sq.lift.hom, ?_, congrArg Hom.hom sq.fac_right⟩
  have h := congrArg Hom.hom sq.fac_left
  rwa [comp_hom, whiskerLeft_hom] at h

end HigherToposTheory

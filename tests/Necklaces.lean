import HigherToposTheory

/-!
Root-import regressions for the necklaces of Hebestreit, Heuts and Ruit, *A short proof of the
straightening theorem*, Definition 6.1 and the first step of Lemma 6.11. Run with
`lake env lean -DwarningAsError=true tests/Necklaces.lean` after building the Book.

* The empty necklace is the point `Δ[0]`, with equal endpoints.
* A necklace with one bead is the whole simplex.
* The necklace `Δ[1] ∨ Δ[1]` is the horn `Λ[2, 1]`, and its inclusion is the inner horn
  inclusion.
* Necklaces are wedges, their inclusions are inner anodyne, and they are categorical intervals.
-/

open CategoryTheory Limits MorphismProperty SSet Opposite
open HigherToposTheory
open scoped Simplicial

universe u

namespace NecklacesTests
noncomputable section

/-! ### The empty necklace -/

example : NecklaceShape.nil.{u}.dim = 0 :=
  rfl

example : necklaceSubcomplex.{u} [] = ⊤ :=
  necklaceSubcomplex_nil

-- The inclusion of the empty necklace is an isomorphism onto `Δ[0]`.
example : IsIso (necklaceInclusion NecklaceShape.nil.{u}).hom := by
  change IsIso (⊤ : (Δ[0] : SSet.{u}).Subcomplex).ι
  infer_instance

-- Its two endpoints agree.
example : (necklaceShape NecklaceShape.nil.{u}).src = (necklaceShape NecklaceShape.nil).tgt :=
  rfl

/-! ### One bead -/

example : (NecklaceShape.bead.{u} 3 (by norm_num)).dim = 3 :=
  rfl

example : necklaceSubcomplex.{u} [3] = ⊤ :=
  necklaceSubcomplex_singleton 3

example (n : ℕ) (hn : 0 < n) : IsIso (necklaceInclusion (NecklaceShape.bead.{u} n hn)).hom := by
  change IsIso (necklaceSubcomplex.{u} [n]).ι
  rw [necklaceSubcomplex_singleton]
  infer_instance

-- One bead is a categorical interval because `Δ[n]` is one.
example (n : ℕ) (hn : 0 < n) :
    IsCategoricalInterval (necklaceShape (NecklaceShape.bead.{u} n hn)).toSSet
      (necklaceShape (NecklaceShape.bead n hn)).src (necklaceShape (NecklaceShape.bead n hn)).tgt :=
  isCategoricalInterval_necklaceShape _

/-! ### Two beads: `Δ[1] ∨ Δ[1] = Λ[2, 1]` -/

/-- The necklace `Δ[1] ∨ Δ[1]` is the horn `Λ[2, 1]` as a subcomplex of `Δ[2]`. -/
theorem necklaceSubcomplex_one_one :
    (necklaceSubcomplex.{u} [1, 1] : (Δ[2] : SSet.{u}).Subcomplex) = horn 2 1 := by
  have h : (necklaceSubcomplex.{u} [1, 1] : (Δ[2] : SSet.{u}).Subcomplex) =
      segmentFace 0 1 2 ⊔ segmentFace 1 1 2 := by
    rw [necklaceSubcomplex_cons, necklaceSubcomplex_singleton, Subcomplex.image_top,
      range_subinterval]
    rfl
  rw [h]
  ext ⟨d⟩ x
  induction d using SimplexCategory.rec with | _ d
  simp only [Subfunctor.max_obj, Set.mem_union, mem_segmentFace_iff, mem_horn_iff_notMem_range]
  constructor
  · rintro (hx | hx)
    · refine ⟨2, by decide, fun ⟨i, hi⟩ ↦ ?_⟩
      have := (hx i).2
      rw [hi] at this
      simp at this
    · refine ⟨0, by decide, fun ⟨i, hi⟩ ↦ ?_⟩
      have := (hx i).1
      rw [hi] at this
      simp at this
  · rintro ⟨j, hj, hjx⟩
    fin_cases j
    · right
      intro i
      refine ⟨?_, by have := (x i).isLt; omega⟩
      by_contra h
      exact hjx ⟨i, Fin.ext (by simp at h ⊢; omega)⟩
    · exact absurd rfl hj
    · left
      intro i
      refine ⟨Nat.zero_le _, ?_⟩
      by_contra h
      exact hjx ⟨i, Fin.ext (by have := (x i).isLt; simp at h ⊢; omega)⟩

-- The inclusion of `Δ[1] ∨ Δ[1]` is inner anodyne, consistently with Mathlib's inner horns.
example : innerAnodyneExtensions (necklaceSubcomplex.{u} [1, 1]).ι :=
  innerAnodyneExtensions_necklaceSubcomplex_ι _

example : innerAnodyneExtensions (horn.{u} 2 1).ι := by
  rw [← necklaceSubcomplex_one_one]
  exact innerAnodyneExtensions_necklaceSubcomplex_ι _

-- The wedge decomposition of `Δ[1] ∨ Δ[1]`.
example :
    IsPushout (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1)) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (SSet.const (necklaceSubcomplexSrc [1])) (necklaceHead 1 [1]) (necklaceTail 1 [1]) :=
  isPushout_necklaceSubcomplex_cons 1 [1]

/-! ### Longer necklaces and the interval property -/

/-- The necklace `Δ[2] ∨ Δ[1] ∨ Δ[3]`. -/
abbrev T₂₁₃ : NecklaceShape.{u} :=
  .cons 2 (by norm_num) (.cons 1 (by norm_num) (.bead 3 (by norm_num)))

example : T₂₁₃.{u}.dim = 6 :=
  rfl

example : innerAnodyneExtensions (necklaceInclusion T₂₁₃.{u}).hom :=
  innerAnodyneExtensions_necklaceInclusion _

example : IsCategoricalInterval (necklaceShape T₂₁₃.{u}).toSSet (necklaceShape T₂₁₃).src
    (necklaceShape T₂₁₃).tgt :=
  isCategoricalInterval_necklaceShape _

-- The inclusion preserves the endpoints.
example : (necklaceInclusion T₂₁₃.{u}).hom.app (op ⦋0⦌) (necklaceShape T₂₁₃).tgt =
    stdSimplex.obj₀Equiv.symm 6 :=
  (necklaceInclusion T₂₁₃.{u}).map_tgt

-- The hypothesis `hreal` of HHR Proposition 6.9 for the necklace family.
example : ∀ T : NecklaceShape.{u},
    IsCategoricalInterval (necklaceShape T).toSSet (necklaceShape T).src (necklaceShape T).tgt :=
  isCategoricalInterval_necklaceShape

-- Necklaces over a doubly pointed simplicial set form a small category.
example (B : DoublyPointedSSet.{u}) : Category.{u} (ShapedOver necklaceShape.{u} B) :=
  inferInstance

end

end NecklacesTests

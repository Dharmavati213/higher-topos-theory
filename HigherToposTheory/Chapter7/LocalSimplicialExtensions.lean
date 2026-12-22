module

public import HigherToposTheory.Chapter7.CoveringDimensionHomotopyDim

import Mathlib.AlgebraicTopology.SimplicialSet.Presentable

/-!
# Local extension of maps of finite simplicial sets

Let `G` be a presheaf of simplicial sets on a topological space `X`. Suppose that for every `k` each
map `∂Δ[k] ⟶ G(U)` extends to `Δ[k]` on the members of an open cover of `U`, that is,
`IsLocallyConnective id G k` holds for every `k`. We show that then for every monomorphism `A ⟶ B`
with `B` finite each map `A ⟶ G(U)` extends to `B` near every point of `U`
(`exists_local_extension`).

The proof uses the stalk of `G` at the point. Finite simplicial sets are finitely presentable, so
the hypothesis says that the stalk has fillers for the boundaries of simplices, hence extensions
along all monomorphisms. An extension of the map `A ⟶ G_x` to `B` is defined over some neighborhood,
and over a smaller one it restricts to the given map on `A`.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SSet TopologicalSpace
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

variable {X : Type u} [TopologicalSpace X] {G : (Opens X)ᵒᵖ ⥤ SSet.{u}}

/-- **Local extension along finite monomorphisms.** Let `G` be a presheaf of simplicial sets on `X`
such that all maps from boundaries of simplices to sections of `G` extend locally to the simplex.
Let `i : A ⟶ B` be a monomorphism of simplicial sets with `B` finite. Then every map `A ⟶ G(U)`
extends to `B` over a neighborhood of each point of `U`. -/
theorem exists_local_extension (hG : ∀ n, IsLocallyConnective id G n) {A B : SSet.{u}} [B.Finite]
    (i : A ⟶ B) [Mono i] {U : Opens X} (g : A ⟶ G.obj (op U)) {x : X} (hx : x ∈ U) :
    ∃ (W : Opens X) (hWU : W ≤ U), x ∈ W ∧
      ∃ h : B ⟶ G.obj (op W), i ≫ h = g ≫ G.map (homOfLE hWU).op := by
  have : A.Finite := finite_of_mono i
  let N := {V : Opens X // x ∈ V}
  let : Nonempty N := ⟨⟨U, hx⟩⟩
  have : IsCodirectedOrder N := ⟨fun V W ↦
    ⟨⟨V.1 ⊓ W.1, V.2, W.2⟩, (inf_le_left : V.1 ⊓ W.1 ≤ V.1), (inf_le_right : V.1 ⊓ W.1 ≤ W.1)⟩⟩
  have : IsCofiltered N := inferInstance
  let D : Nᵒᵖ ⥤ SSet.{u} := (Subtype.mono_coe (x ∈ · : Opens X → Prop)).functor.op ⋙ G
  let c := colimit.cocone D
  have hc : IsColimit c := colimit.isColimit D
  have hI : modelCategoryQuillen.I.rlp (terminal.from c.pt) := by
    rintro _ _ _ ⟨k⟩
    refine ⟨fun {a b} sq ↦ ?_⟩
    obtain ⟨V, a', ha'⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc a
    obtain ⟨ι, W, hWV, hcov, hfill⟩ := hG k V.unop.1 k le_rfl a'
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 (hcov V.unop.2)
    obtain ⟨h, hh⟩ := hfill β
    let f : V ⟶ op ⟨W β, hβ⟩ := (homOfLE (hWV β)).op
    refine ⟨⟨h ≫ c.ι.app (op ⟨W β, hβ⟩), ?_, terminal.hom_ext _ _⟩⟩
    rw [reassoc_of% hh, ← ha', ← c.w f]
    rfl
  rw [← SSet.rlp_monomorphisms] at hI
  have sq : CommSq (g ≫ c.ι.app (op ⟨U, hx⟩)) i (terminal.from c.pt) (terminal.from B) :=
    ⟨terminal.hom_ext _ _⟩
  obtain ⟨l⟩ := ((hI i (monomorphisms.infer_property i)).sq_hasLift sq).exists_lift
  obtain ⟨V, b, hb⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc l.l
  obtain ⟨W, u, v, h⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hc (i := op ⟨U, hx⟩)
    (j := V) g (i ≫ b) (by rw [Category.assoc, hb, l.fac_left])
  exact ⟨W.unop.1, leOfHom u.unop, W.unop.2, b ≫ D.map v, by rw [← Category.assoc, ← h]; rfl⟩

end HigherToposTheory

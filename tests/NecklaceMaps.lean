import HigherToposTheory

/-!
Root-import regressions for maps between necklaces: the doubly pointed maps between necklaces
are the monotone maps on vertices that preserve the endpoints and send each bead into a single
bead (Dugger and Spivak, *Rigidification of quasi-categories*, §3). Run with
`lake env lean -DwarningAsError=true tests/NecklaceMaps.lean` after building the Book.

* The joints and beads of `Δ[1] ∨ Δ[1]` and of `Δ[2]`, and the simplices of `Δ[1] ∨ Δ[1]`.
* The spine inclusion `Δ[1] ∨ Δ[1] → Δ[2]` is a doubly pointed map of necklaces. It is the
  identity on vertices, a monomorphism, and the necklace inclusion into `Δ[2]`.
* There is no doubly pointed map `Δ[2] → Δ[1] ∨ Δ[1]`: the joint `1` of `Δ[1] ∨ Δ[1]` is not
  hit, and the edge `[0, 2]` of `Δ[2]` does not lie in a bead of `Δ[1] ∨ Δ[1]`. There is no
  doubly pointed map `Δ[1] → Δ[1] ∨ Δ[1]` either.
* Maps into a single bead: the two maps `Δ[1] ∨ Δ[1] → Δ[1]` collapse one bead each.
* The vertex functor and the naturality of the necklace inclusions, packaged as a natural
  transformation.
* `simp` computes the images of vertices, including the first and last vertices, under maps of
  necklaces, and `decide` decides whether a vertex is a joint.
-/

open CategoryTheory Limits SSet Opposite HigherToposTheory
open scoped Simplicial

universe u

namespace NecklaceMapsTests
noncomputable section

/-- The necklace `Δ[1] ∨ Δ[1]`. -/
abbrev spine : NecklaceShape.{u} :=
  NecklaceShape.cons 1 one_pos (NecklaceShape.bead 1 one_pos)

/-- The necklace `Δ[2]` with a single bead. -/
abbrev simplex : NecklaceShape.{u} :=
  NecklaceShape.bead 2 two_pos

/-- The necklace `Δ[1]` with a single bead. -/
abbrev edge : NecklaceShape.{u} :=
  NecklaceShape.bead 1 one_pos

example : spine.{u}.beads = [1, 1] ∧ spine.{u}.dim = 2 :=
  ⟨rfl, rfl⟩

/-! ### Joints and beads -/

-- The joints of `Δ[1] ∨ Δ[1]` are `0`, `1` and `2`.
theorem isNecklaceJoint_spine_one : IsNecklaceJoint [1, 1] 1 :=
  isNecklaceJoint_cons_add 1 (isNecklaceJoint_zero [1])

example : IsNecklaceJoint [1, 1] 0 ∧ IsNecklaceJoint [1, 1] 1 ∧ IsNecklaceJoint [1, 1] 2 :=
  ⟨isNecklaceJoint_zero _, isNecklaceJoint_spine_one, isNecklaceJoint_sum [1, 1]⟩

-- Being a joint is decidable.
example : IsNecklaceJoint [1, 1] 1 ∧ ¬ IsNecklaceJoint [2] 1 := by
  decide

example : IsNecklaceJoint [3, 2, 4] 5 ∧ IsNecklaceJoint [3, 2, 4] 9 ∧
    ¬ IsNecklaceJoint [3, 2, 4] 4 ∧ ¬ IsNecklaceJoint [3, 2, 4] 10 := by
  decide

-- The joints of `Δ[2]` are its first and last vertices only.
theorem isNecklaceJoint_simplex_iff (p : ℕ) : IsNecklaceJoint [2] p ↔ p = 0 ∨ p = 2 := by
  simp only [isNecklaceJoint_cons, isNecklaceJoint_nil]
  omega

-- The edge `[0, 2]` lies in the bead of `Δ[2]` but in no bead of `Δ[1] ∨ Δ[1]`.
example : InNecklaceBead [2] 0 2 :=
  inNecklaceBead_singleton 2 0 2 le_rfl

theorem not_inNecklaceBead_spine : ¬ InNecklaceBead [1, 1] 0 2 :=
  fun h ↦ h 1 isNecklaceJoint_spine_one (by omega)

-- The edges `[0, 1]` and `[1, 2]` lie in the beads of `Δ[1] ∨ Δ[1]`.
example : InNecklaceBead [1, 1] 0 1 ∧ InNecklaceBead [1, 1] 1 2 :=
  ⟨inNecklaceBead_succ _ 0, inNecklaceBead_succ _ 1⟩

-- The beads of `n :: L` are `[0, n]` and the translated beads of `L`.
example : InNecklaceBead [1, 1] 1 2 ↔ 2 ≤ 1 ∨ (1 ≤ 1 ∧ InNecklaceBead [1] (1 - 1) (2 - 1)) :=
  inNecklaceBead_cons_iff 1 [1] 1 2

-- Every edge of `Δ[1] ∨ Δ[1]` lies in a bead bounded by two joints.
example : ∃ a b, IsNecklaceJoint [1, 1] a ∧ IsNecklaceJoint [1, 1] b ∧ a ≤ 1 ∧ 1 < b ∧
    InNecklaceBead [1, 1] a b :=
  exists_isNecklaceJoint_inNecklaceBead [1, 1] (by decide)

/-! ### Simplices of necklaces lie in single beads -/

-- The nondegenerate 2-simplex of `Δ[2]` does not lie in `Δ[1] ∨ Δ[1]`.
example : (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌) : (Δ[[1, 1].sum] : SSet.{u}) _⦋2⦌) ∉
    (necklaceSubcomplex.{u} [1, 1]).obj (op ⦋2⦌) := by
  rw [mem_necklaceSubcomplex_iff]
  exact not_inNecklaceBead_spine

-- Every vertex of `Δ[2]` lies in `Δ[1] ∨ Δ[1]`.
example (i : Fin 3) :
    stdSimplex.obj₀Equiv.symm i ∈ (necklaceSubcomplex.{u} [1, 1]).obj (op ⦋0⦌) :=
  obj₀Equiv_symm_mem_necklaceSubcomplex [1, 1] i

/-! ### The spine inclusion `Δ[1] ∨ Δ[1] → Δ[2]` -/

/-- The spine inclusion `Δ[1] ∨ Δ[1] → Δ[2]`, the identity on vertices. -/
def spineInclusion : necklaceShape spine.{u} ⟶ necklaceShape simplex.{u} :=
  necklaceToBead spine (by decide)

-- Its vertex map is the identity.
example (i : Fin 3) : NecklaceVertexMap.ofHom spineInclusion.{u} i = i :=
  rfl

-- Followed by the inclusion of `Δ[2]`, it is the inclusion of `Δ[1] ∨ Δ[1]` into `Δ[2]`.
example : spineInclusion.{u}.hom ≫ (necklaceInclusion simplex).hom =
    (necklaceInclusion spine).hom :=
  necklaceToBead_hom_ι spine (by decide)

-- It is a monomorphism, since it is injective on vertices.
example : Mono spineInclusion.{u}.hom :=
  NecklaceVertexMap.mono_hom_of_injective_ofHom _ fun _ _ h ↦ h

-- It is the map given by the identity vertex map into a single bead.
example : spineInclusion.{u} =
    NecklaceVertexMap.toHom (NecklaceVertexMap.toBead 2 two_pos OrderHom.id rfl rfl) :=
  rfl

/-! ### No map `Δ[2] → Δ[1] ∨ Δ[1]` -/

-- The joint `1` of `Δ[1] ∨ Δ[1]` would have to be hit by a joint `0` or `2` of `Δ[2]`.
example : IsEmpty (necklaceShape simplex.{u} ⟶ necklaceShape spine.{u}) := by
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨p, hp, hfp⟩ :=
    NecklaceVertexMap.exists_isNecklaceJoint_ofHom_eq f (p' := 1) isNecklaceJoint_spine_one
  rcases (isNecklaceJoint_simplex_iff p).1 hp with hp | hp
  · rw [show p = 0 from Fin.ext hp, NecklaceVertexMap.apply_zero] at hfp
    exact absurd hfp (by decide)
  · rw [show p = Fin.last _ from Fin.ext hp, NecklaceVertexMap.apply_last] at hfp
    exact absurd hfp (by decide)

-- Equivalently, the edge `[0, 2]` of `Δ[2]` would have to lie in a bead of `Δ[1] ∨ Δ[1]`.
example (f : necklaceShape simplex.{u} ⟶ necklaceShape spine.{u}) : False := by
  have h := (NecklaceVertexMap.ofHom f).inNecklaceBead (i := 0) (j := Fin.last _)
    (Fin.zero_le _) (inNecklaceBead_singleton 2 0 2 le_rfl)
  rw [NecklaceVertexMap.apply_zero, NecklaceVertexMap.apply_last] at h
  exact not_inNecklaceBead_spine h

-- There is no doubly pointed map `Δ[1] → Δ[1] ∨ Δ[1]` either.
example : IsEmpty (necklaceShape edge.{u} ⟶ necklaceShape spine.{u}) := by
  refine ⟨fun f ↦ ?_⟩
  have h := (NecklaceVertexMap.ofHom f).inNecklaceBead (i := 0) (j := Fin.last _)
    (Fin.zero_le _) (inNecklaceBead_singleton 1 0 1 le_rfl)
  rw [NecklaceVertexMap.apply_zero, NecklaceVertexMap.apply_last] at h
  exact not_inNecklaceBead_spine h

/-! ### Maps into a single bead -/

/-- The map `Δ[1] ∨ Δ[1] → Δ[1]` collapsing the first bead. -/
def collapseFirst : necklaceShape spine.{u} ⟶ necklaceShape edge.{u} :=
  (necklaceShapeHomBeadEquiv spine 1 one_pos).symm
    ⟨⟨![0, 0, 1], by decide⟩, rfl, rfl⟩

/-- The map `Δ[1] ∨ Δ[1] → Δ[1]` collapsing the second bead. -/
def collapseSecond : necklaceShape spine.{u} ⟶ necklaceShape edge.{u} :=
  (necklaceShapeHomBeadEquiv spine 1 one_pos).symm
    ⟨⟨![0, 1, 1], by decide⟩, rfl, rfl⟩

example : NecklaceVertexMap.ofHom collapseFirst.{u} 1 = 0 :=
  rfl

example : NecklaceVertexMap.ofHom collapseSecond.{u} 1 = 1 :=
  rfl

example : collapseFirst.{u} ≠ collapseSecond.{u} := fun h ↦
  absurd (congrArg (fun f ↦ NecklaceVertexMap.ofHom f 1) h) (by decide)

-- Every map `Δ[1] ∨ Δ[1] → Δ[1]` is one of the two.
example (f : necklaceShape spine.{u} ⟶ necklaceShape edge.{u}) :
    f = collapseFirst ∨ f = collapseSecond := by
  have h₀ := (NecklaceVertexMap.ofHom f).apply_zero
  have h₂ := (NecklaceVertexMap.ofHom f).apply_last
  rcases Fin.exists_fin_two.1 ⟨NecklaceVertexMap.ofHom f 1, rfl⟩ with h₁ | h₁
  · refine Or.inl (NecklaceVertexMap.ofHom_injective ?_)
    ext i : 1
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  · refine Or.inr (NecklaceVertexMap.ofHom_injective ?_)
    ext i : 1
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂

-- Every endpoint-preserving monotone map is a vertex map into a single bead.
example (T : NecklaceShape.{u}) (n : ℕ) (hn : 0 < n) :
    (necklaceShape T ⟶ necklaceShape (NecklaceShape.bead n hn)) ≃
      {φ : Fin (T.dim + 1) →o Fin (n + 1) // φ 0 = 0 ∧ φ (Fin.last _) = Fin.last _} :=
  necklaceShapeHomBeadEquiv T n hn

/-! ### The classification and the vertex functor -/

example (T T' : NecklaceShape.{u}) :
    (necklaceShape T ⟶ necklaceShape T') ≃ NecklaceVertexMap T T' :=
  necklaceShapeHomEquiv T T'

-- Vertex maps compose.
example {T T' T'' : NecklaceShape.{u}} (f : necklaceShape T ⟶ necklaceShape T')
    (g : necklaceShape T' ⟶ necklaceShape T'') (i : Fin (T.dim + 1)) :
    NecklaceVertexMap.ofHom (f ≫ g) i = NecklaceVertexMap.ofHom g (NecklaceVertexMap.ofHom f i) :=
  by simp

example (T : NecklaceShape.{u}) (i : Fin (T.dim + 1)) :
    NecklaceVertexMap.ofHom (𝟙 (necklaceShape T)) i = i :=
  rfl

-- The vertex functor to the simplex category is faithful.
example : (necklaceVertexFunctor.{u}).Faithful :=
  inferInstance

example : necklaceVertexFunctor.{u}.obj spine = ⦋2⦌ :=
  rfl

-- The necklace inclusions are natural, and they are the identity on vertices.
example {T T' : NecklaceShape.{u}} (f : necklaceShape T ⟶ necklaceShape T') :
    f.hom ≫ (necklaceInclusion T').hom =
      (necklaceInclusion T).hom ≫
        stdSimplex.map (necklaceVertexFunctor.map (X := T) (Y := T') (InducedCategory.homMk f)) :=
  necklaceInclusion_hom_naturality f

example (T : NecklaceShape.{u}) : necklaceVertexHom (necklaceInclusion T).hom = OrderHom.id :=
  necklaceVertexHom_necklaceInclusion T

-- A map from a necklace to a simplex is the restriction of a map of simplices.
example (L : List ℕ) (N : ℕ) (g : (necklaceSubcomplex.{u} L : SSet.{u}) ⟶ Δ[N]) :
    (necklaceSubcomplex L).ι ≫ stdSimplex.map (SimplexCategory.mkHom (necklaceVertexHom g)) = g :=
  ι_comp_stdSimplex_map_necklaceVertexHom g

-- The inclusions form a natural transformation.
example : necklaceFunctor.{u} ⟶ necklaceVertexFunctor ⋙ stdSimplex :=
  necklaceInclusionNatTrans

example (T : InducedCategory DoublyPointedSSet.{u} necklaceShape) :
    necklaceInclusionNatTrans.app T = (necklaceInclusion T).hom :=
  rfl

example (T : InducedCategory DoublyPointedSSet.{u} necklaceShape) :
    necklaceFunctor.obj T = necklace T :=
  rfl

example {T T' : InducedCategory DoublyPointedSSet.{u} necklaceShape} (f : T ⟶ T') :
    f.hom.hom ≫ (necklaceInclusion T').hom =
      (necklaceInclusion T).hom ≫ stdSimplex.map (necklaceVertexFunctor.map f) :=
  necklaceInclusionNatTrans.naturality f

/-! ### `simp` normal forms -/

-- `simp` computes the image of a vertex under a map of necklaces.
example {T T' : NecklaceShape.{u}} (f : necklaceShape T ⟶ necklaceShape T') (i : Fin (T.dim + 1)) :
    f.hom.app _ (necklaceVertex T.beads i) =
      necklaceVertex T'.beads (NecklaceVertexMap.ofHom f i) := by
  simp

example {T T' : NecklaceShape.{u}} (φ : NecklaceVertexMap T T') (i : Fin (T.dim + 1)) :
    (NecklaceVertexMap.toHom φ).hom.app _ (necklaceVertex T.beads i) =
      necklaceVertex T'.beads (φ i) := by
  simp

-- The first and last vertices go to the first and last vertices.
example {T T' : NecklaceShape.{u}} (f : necklaceShape T ⟶ necklaceShape T') :
    f.hom.app _ (necklaceVertex T.beads 0) = necklaceVertex T'.beads 0 := by
  simp

example {T T' : NecklaceShape.{u}} (f : necklaceShape T ⟶ necklaceShape T') :
    f.hom.app _ (necklaceVertex T.beads (Fin.last _)) = necklaceVertex T'.beads (Fin.last _) := by
  simp

example {T T' : NecklaceShape.{u}} (f : necklaceShape T ⟶ necklaceShape T') :
    f.hom.app _ (necklaceSubcomplexSrc T.beads) = necklaceSubcomplexSrc T'.beads := by
  simp

example {T T' : NecklaceShape.{u}} (f : necklaceShape T ⟶ necklaceShape T') :
    f.hom.app _ (necklaceSubcomplexTgt T.beads) = necklaceSubcomplexTgt T'.beads := by
  simp

-- `simp` computes the map on vertices of the restriction of a map of simplices.
example (L : List ℕ) (N : ℕ) (φ : Fin (L.sum + 1) →o Fin (N + 1)) :
    necklaceVertexHom ((necklaceSubcomplex.{u} L).ι ≫ stdSimplex.map (SimplexCategory.mkHom φ)) =
      φ := by
  simp

-- The classification unfolds by `simp`.
example {T T' : NecklaceShape.{u}} (f : necklaceShape T ⟶ necklaceShape T') :
    necklaceShapeHomEquiv T T' f = NecklaceVertexMap.ofHom f := by
  simp

example {T T' : NecklaceShape.{u}} (φ : NecklaceVertexMap T T') :
    (necklaceShapeHomEquiv T T').symm φ = NecklaceVertexMap.toHom φ := by
  simp

-- Vertex maps are order homomorphisms.
example {T T' : NecklaceShape.{u}} (φ : NecklaceVertexMap T T') : Monotone φ :=
  OrderHomClass.mono φ

example {T T' : NecklaceShape.{u}} (φ : NecklaceVertexMap T T') (i : Fin (T.dim + 1)) :
    (φ : Fin (T.dim + 1) →o Fin (T'.dim + 1)) i = φ i :=
  rfl

end

end NecklaceMapsTests

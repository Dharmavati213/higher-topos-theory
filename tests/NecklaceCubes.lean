import HigherToposTheory

/-!
Root-import regressions for the cube model of the coherent homs of necklaces (Dugger and Spivak,
*Rigidification of quasi-categories*, Proposition 3.7 and Corollary 3.8). Run with
`lake env lean -DwarningAsError=true tests/NecklaceCubes.lean` after building the Book.

* For `Δ[1] ∨ Δ[1]` every vertex is a joint, so the joint sets have a single element and the
  coherent hom from the first to the last vertex is a point (a terminal simplicial set).
* For `Δ[2]` the joint sets are `{0, 2}` and `{0, 1, 2}`, so the coherent hom from the first to
  the last vertex is `Δ[1]`.
* For the spine inclusion `Δ[1] ∨ Δ[1] → Δ[2]` the map of coherent homs corresponds to the map of
  joint sets taking images. It sends the only joint set of `Δ[1] ∨ Δ[1]` to the top joint set
  `{0, 1, 2}` of `Δ[2]`.
* The coherent homs of necklaces are weakly contractible.
-/

open CategoryTheory Limits SSet Opposite HigherToposTheory
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHom realizedHomMap)
open scoped Simplicial Classical

universe u

namespace NecklaceCubesTests
noncomputable section

/-- The necklace `Δ[1] ∨ Δ[1]`. -/
abbrev spine : NecklaceShape.{u} :=
  NecklaceShape.cons 1 one_pos (NecklaceShape.bead 1 one_pos)

/-- The necklace `Δ[2]` with a single bead. -/
abbrev simplex : NecklaceShape.{u} :=
  NecklaceShape.bead 2 two_pos

/-! ### The spine `Δ[1] ∨ Δ[1]`: the coherent hom is a point -/

-- Every vertex of `Δ[1] ∨ Δ[1]` is a joint.
theorem isNecklaceJoint_spine (p : Fin (spine.{u}.dim + 1)) :
    IsNecklaceJoint spine.{u}.beads p := by
  change IsNecklaceJoint [1, 1] p
  have hp : (p : ℕ) < 3 := p.isLt
  simp only [isNecklaceJoint_cons, isNecklaceJoint_nil]
  omega

-- So its only joint set is the set of all vertices.
theorem jointSets_spine_eq_top (S : JointSets spine.{u}) : S = ⊤ :=
  JointSets.ext (Set.eq_univ_of_forall fun p ↦ S.joint_mem p (isNecklaceJoint_spine p))

instance : Unique (JointSets spine.{u}) where
  default := ⊤
  uniq := jointSets_spine_eq_top

/-- The nerve of a poset with a single element is terminal. -/
def isTerminalNerveOfUnique (J : Type u) [PartialOrder J] [Unique J] : IsTerminal (nerve J) :=
  CategoryTheory.Functor.isTerminal fun _ ↦ (Types.isTerminalEquivUnique _).symm
    { default := (CategoryTheory.Functor.const _).obj default
      uniq := fun _ ↦ nerve.ext_of_isThin (funext fun _ ↦ Subsingleton.elim _ _) }

-- The coherent hom of `Δ[1] ∨ Δ[1]` from its first to its last vertex is a point.
example : IsTerminal (realizedHom coherentRealization.{u} coherentRealizationObjectsIso
    (necklaceShape spine.{u}).src (necklaceShape spine.{u}).tgt) :=
  (isTerminalNerveOfUnique (JointSets spine.{u})).ofIso (necklaceJointSetsIso spine).symm

/-! ### The simplex `Δ[2]`: the coherent hom is `Δ[1]` -/

/-- The middle vertex of `Δ[2]`. -/
abbrev middle : Fin (simplex.{u}.dim + 1) :=
  1

-- The joints of `Δ[2]` are its first and last vertices.
theorem isNecklaceJoint_simplex_iff (p : Fin (simplex.{u}.dim + 1)) :
    IsNecklaceJoint simplex.{u}.beads p ↔ p ≠ middle := by
  change IsNecklaceJoint [2] p ↔ p ≠ middle
  have hp : (p : ℕ) < 3 := p.isLt
  have h₁ : (middle.{u} : ℕ) = 1 := rfl
  rw [ne_eq, Fin.ext_iff, h₁]
  simp only [isNecklaceJoint_cons, isNecklaceJoint_nil]
  omega

/-- The joint sets of `Δ[2]` are classified by whether they contain the vertex `1`. -/
def simplexJointSetsEquiv : JointSets simplex.{u} ≃o ULift.{u} (Fin 2) where
  toFun S := ⟨if middle ∈ S.carrier then 1 else 0⟩
  invFun i := ⟨{p | p ≠ middle ∨ i.down = 1}, fun p hp ↦
    Or.inl ((isNecklaceJoint_simplex_iff p).1 hp)⟩
  left_inv S := by
    refine JointSets.ext (Set.ext fun p ↦ ?_)
    change p ≠ middle ∨ (if middle ∈ S.carrier then (1 : Fin 2) else 0) = 1 ↔ p ∈ S.carrier
    by_cases hp : p = middle
    · subst hp
      by_cases h : middle.{u} ∈ S.carrier <;> simp [h]
    · simp only [hp, ne_eq, not_false_eq_true, true_or, true_iff]
      exact S.joint_mem p ((isNecklaceJoint_simplex_iff p).2 hp)
  right_inv i := by
    obtain ⟨i⟩ := i
    apply ULift.ext
    dsimp only
    fin_cases i <;> simp
  map_rel_iff' {S S'} := by
    change (if middle ∈ S.carrier then (1 : Fin 2) else 0) ≤
      (if middle ∈ S'.carrier then 1 else 0) ↔ S.carrier ⊆ S'.carrier
    constructor
    · intro h p hp
      by_cases hp₁ : p = middle
      · subst hp₁
        by_contra h'
        simp [hp, h'] at h
      · exact S'.joint_mem p ((isNecklaceJoint_simplex_iff p).2 hp₁)
    · intro h
      by_cases h₁ : middle.{u} ∈ S.carrier
      · simp [h₁, h h₁]
      · simp [h₁]

-- The isomorphism of nerves induced by an order isomorphism is the nerve of the functor.
example : (NecklaceCubes.nerveIsoOfOrderIso simplexJointSetsEquiv.{u}).hom =
    nerveMap simplexJointSetsEquiv.{u}.monotone.functor :=
  rfl

-- The coherent hom of `Δ[2]` from its first to its last vertex is `Δ[1]`.
example : realizedHom coherentRealization.{u} coherentRealizationObjectsIso
    (necklaceShape simplex.{u}).src (necklaceShape simplex.{u}).tgt ≅ Δ[1] :=
  necklaceJointSetsIso simplex ≪≫ NecklaceCubes.nerveIsoOfOrderIso simplexJointSetsEquiv ≪≫
    (stdSimplex.isoNerve 1).symm

/-! ### Naturality for the spine inclusion -/

/-- The spine inclusion `Δ[1] ∨ Δ[1] → Δ[2]`, the identity on vertices. -/
def spineInclusion : necklaceShape spine.{u} ⟶ necklaceShape simplex.{u} :=
  necklaceToBead spine (by decide)

-- On coherent homs, the spine inclusion corresponds to taking images of joint sets.
example : realizedHomMap coherentRealization coherentRealizationObjectsIso spineInclusion.{u}.hom
      spineInclusion.map_src spineInclusion.map_tgt ≫ (necklaceJointSetsIso simplex).hom =
    (necklaceJointSetsIso spine).hom ≫
      nerveMap (jointSetsMap (NecklaceVertexMap.ofHom spineInclusion)).monotone.functor :=
  necklaceJointSetsIso_naturality spineInclusion

-- The only joint set of `Δ[1] ∨ Δ[1]` goes to the top joint set `{0, 1, 2}` of `Δ[2]`.
example (S : JointSets spine.{u}) :
    jointSetsMap (NecklaceVertexMap.ofHom spineInclusion.{u}) S = ⊤ := by
  rw [jointSets_spine_eq_top S]
  exact JointSets.ext (Set.image_univ_of_surjective fun i ↦ ⟨i, rfl⟩)

-- On the necklace thickenings, the spine inclusion is the inclusion of a simplicial subcategory.
example : coherentRealization.map spineInclusion.{u}.hom ≫ (necklaceThickeningIso simplex).inv =
    (necklaceThickeningIso spine).inv ≫
      necklaceThickeningMap (NecklaceVertexMap.ofHom spineInclusion) :=
  necklaceThickeningIso_inv_naturality spineInclusion

/-! ### Contractibility -/

example (T : NecklaceShape.{u}) :
    IsWeaklyContractible (realizedHom coherentRealization coherentRealizationObjectsIso
      (necklaceShape T).src (necklaceShape T).tgt) :=
  isWeaklyContractible_realizedHom_necklace T

-- The coherent hom of `Δ[1] ∨ Δ[1]` from its first vertex to its middle joint is weakly
-- contractible.
example : IsWeaklyContractible (realizedHom coherentRealization coherentRealizationObjectsIso
    (necklaceVertex.{u} spine.{u}.beads 0) (necklaceVertex.{u} spine.{u}.beads 1)) :=
  isWeaklyContractible_realizedHom_necklace_of_le spine (Fin.zero_le _)

-- The top joint set is the set of all vertices.
example (T : NecklaceShape.{u}) : (⊤ : JointSets T).carrier = Set.univ :=
  rfl

end

end NecklaceCubesTests

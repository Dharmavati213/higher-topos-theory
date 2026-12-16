import HigherToposTheory

/-!
Root-import regressions for flagged necklaces and their flanked representatives (Dugger and
Spivak, *Rigidification of quasi-categories*, Lemma 4.5). Run with
`lake env lean -DwarningAsError=true tests/FlankedNecklaces.lean` after building the Book.

* **Control**, from the F1/F2 handoff by ochachacha on hub issue #1871. On the necklace `Δ[2]`
  with one bead, the flag of length zero whose only level is `{0, 1, 2}` is not flanked. Its
  flankification retains every vertex and makes the middle vertex a joint, so it is the spine
  `Δ[1] ∨ Δ[1]`.
* **A dropped vertex.** On `Δ[2]`, the flag of length zero whose only level is `{0, 2}` is not
  flanked either. Its flankification drops the middle vertex: it is `Δ[1]`, with `1 ↦ 2`.
* The flag `{0, 2} ⊆ {0, 1, 2}` on `Δ[2]` is already flanked, and its flankification is `Δ[2]`.
* On `Δ[3]`, the flankification of the flag `{0, 1, 3} ⊆ {0, 1, 2, 3}` is `Δ[1] ∨ Δ[2]`.
* **A flag arrow.** The spine inclusion `Δ[1] ∨ Δ[1] → Δ[2]` takes the only flag of length zero
  on the spine to the flag `{0, 1, 2}`. The source is flanked, so the arrow factors uniquely
  through the flankification of the target. It preserves the simplices of the coherent homs
  that the flags represent.
* **`simp` normal forms.** `simp` evaluates the inclusion of a flankification at the first and
  last vertices.
-/

open CategoryTheory HigherToposTheory
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHomMap)
open scoped Classical

universe u

namespace FlankedNecklacesTests
noncomputable section

/-- The necklace `Δ[1]`. -/
abbrev edge : NecklaceShape.{u} :=
  NecklaceShape.bead 1 one_pos

/-- The necklace `Δ[1] ∨ Δ[1]`. -/
abbrev spine : NecklaceShape.{u} :=
  NecklaceShape.cons 1 one_pos (NecklaceShape.bead 1 one_pos)

/-- The necklace `Δ[2]` with a single bead. -/
abbrev simplex : NecklaceShape.{u} :=
  NecklaceShape.bead 2 two_pos

/-- The necklace `Δ[1] ∨ Δ[2]`. -/
abbrev edgeTriangle : NecklaceShape.{u} :=
  NecklaceShape.cons 1 one_pos (NecklaceShape.bead 2 two_pos)

/-- The necklace `Δ[3]` with a single bead. -/
abbrev tetrahedron : NecklaceShape.{u} :=
  NecklaceShape.bead 3 three_pos

/-- Two shapes agree if their dimensions agree and their joints agree up to the dimension. -/
theorem shape_eq {S T : NecklaceShape.{u}} (hdim : S.dim = T.dim)
    (h : ∀ k : Fin (S.dim + 1), IsNecklaceJoint S.beads k ↔ IsNecklaceJoint T.beads k) :
    S = T := by
  refine NecklaceShape.ext_of_isNecklaceJoint hdim fun p ↦ ?_
  by_cases hp : p < S.dim + 1
  · exact h ⟨p, hp⟩
  · exact iff_of_false (fun h' ↦ hp (Nat.lt_succ_of_le h'.le_sum))
      (fun h' ↦ hp (Nat.lt_succ_of_le (hdim ▸ h'.le_sum)))

/-- A sub-necklace retaining every vertex is identified by its joints. -/
theorem subnecklace_top_eq {T S : NecklaceShape.{u}} (J : JointSets T) (hdim : T.dim = S.dim)
    (h : ∀ k : Fin (T.dim + 1), k ∈ J.carrier ↔ IsNecklaceJoint S.beads k) :
    subnecklace J ⊤ = S := by
  refine shape_eq (by simpa using hdim) fun k ↦ ?_
  rw [isNecklaceJoint_subnecklace_iff, h, subnecklaceVertex_top_val]

/-- The flag of length zero whose only level is the set of all vertices. -/
def topFlag (T : NecklaceShape.{u}) : FlaggedNecklace.{u} 0 :=
  ⟨T, ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl⟩⟩

/-- The flag of length zero whose only level is the set of joints. -/
def botFlag (T : NecklaceShape.{u}) : FlaggedNecklace.{u} 0 :=
  ⟨T, ⟨fun _ ↦ ⊥, fun _ _ _ ↦ le_rfl⟩⟩

/-- The flag `J ⊆ {0, …, n}` of length one. -/
def twoStepFlag (T : NecklaceShape.{u}) (J : JointSets T) : FlaggedNecklace.{u} 1 :=
  ⟨T, ⟨fun i ↦ if i = 0 then J else ⊤, fun i j h ↦ by
    dsimp only
    split_ifs with hi hj hj
    · exact le_rfl
    · exact le_top
    · subst hj
      exact absurd (le_antisymm h (Fin.zero_le i)) hi
    · exact le_rfl⟩⟩

@[simp]
theorem twoStepFlag_flag_zero (T : NecklaceShape.{u}) (J : JointSets T) :
    (twoStepFlag T J).flag 0 = J :=
  show (if (0 : Fin 2) = 0 then J else ⊤) = J by simp

@[simp]
theorem twoStepFlag_flag_last (T : NecklaceShape.{u}) (J : JointSets T) :
    (twoStepFlag T J).flag (Fin.last 1) = ⊤ :=
  show (if Fin.last 1 = 0 then J else ⊤) = ⊤ by simp

/-! ### The control: `Δ[2]` with the single level `{0, 1, 2}` -/

-- The middle vertex of `Δ[2]` is not a joint.
theorem not_isNecklaceJoint_simplex_one : ¬ IsNecklaceJoint simplex.{u}.beads 1 := by
  change ¬ IsNecklaceJoint [2] 1
  simp [isNecklaceJoint_cons]

-- So the flag is not flanked.
example : ¬ (topFlag simplex.{u}).IsFlanked := by
  rintro ⟨h, -⟩
  have h₁ : (1 : Fin 3) ∈ ((topFlag simplex.{u}).flag 0).carrier := Set.mem_univ _
  rw [h] at h₁
  exact not_isNecklaceJoint_simplex_one h₁

-- Its flankification is flanked.
example : (topFlag simplex.{u}).flankification.IsFlanked :=
  FlaggedNecklace.isFlanked_flankification _

-- Every vertex of `Δ[2]` is retained.
example : Function.Surjective (topFlag simplex.{u}).flankificationι.vertexMap := fun x ↦
  (Set.ext_iff.1 (topFlag simplex.{u}).range_flankificationι x).2 (Set.mem_univ _)

-- Every vertex of the flankification is a joint.
theorem isNecklaceJoint_topFlag_flankification (T : NecklaceShape.{u})
    (k : Fin ((topFlag T).flankification.shape.dim + 1)) :
    IsNecklaceJoint (topFlag T).flankification.shape.beads k :=
  ((topFlag T).isNecklaceJoint_flankification_iff k).2 (Set.mem_univ _)

-- The middle vertex becomes a joint, so the flankification of `Δ[2]` is the spine.
theorem flankification_topFlag_simplex : (topFlag simplex.{u}).flankification.shape = spine := by
  refine subnecklace_top_eq ⊤ rfl fun k ↦ iff_of_true (Set.mem_univ _) ?_
  have hk : (k : ℕ) < 3 := k.isLt
  change IsNecklaceJoint [1, 1] k
  simp only [isNecklaceJoint_cons, isNecklaceJoint_nil]
  omega

/-! ### A dropped vertex: `Δ[2]` with the single level `{0, 2}` -/

-- The joints of `Δ[2]` are `0` and `2`.
theorem vertices_bot_simplex : (⊥ : JointSets simplex.{u}).vertices = {0, 2} := by
  ext x
  rw [JointSets.mem_vertices, JointSets.mem_bot_carrier, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
  have hx : (x : ℕ) < 3 := x.isLt
  change IsNecklaceJoint [2] x ↔ (x : ℕ) = 0 ∨ (x : ℕ) = 2
  simp only [isNecklaceJoint_cons, isNecklaceJoint_nil]
  omega

-- The flag is not flanked, since its last level misses the vertex `1`.
example : ¬ (botFlag simplex.{u}).IsFlanked := by
  rintro ⟨-, h⟩
  have h₁ : (1 : Fin 3) ∈ ((botFlag simplex.{u}).flag (Fin.last 0)).carrier := by
    rw [h]
    exact Set.mem_univ _
  exact not_isNecklaceJoint_simplex_one h₁

-- The flankification drops the vertex `1`.
example : 1 ∉ Set.range (botFlag simplex.{u}).flankificationι.vertexMap := by
  rw [FlaggedNecklace.range_flankificationι]
  exact not_isNecklaceJoint_simplex_one

-- It is `Δ[1]`.
theorem flankification_botFlag_simplex : (botFlag simplex.{u}).flankification.shape = edge := by
  have hdim : (botFlag simplex.{u}).flankification.shape.dim = 1 := by
    rw [FlaggedNecklace.flankification_shape, dim_subnecklace]
    change JointSets.subdim (⊥ : JointSets simplex.{u}) = 1
    rw [JointSets.subdim, vertices_bot_simplex]
    rfl
  refine shape_eq (hdim.trans rfl) fun k ↦ iff_of_true
    (((botFlag simplex.{u}).isNecklaceJoint_flankification_iff k).2
      (subnecklaceVertex_mem _ _ k)) ?_
  have hk : (k : ℕ) < 2 := by
    have := k.isLt
    omega
  change IsNecklaceJoint [1] k
  simp only [isNecklaceJoint_cons, isNecklaceJoint_nil]
  omega

-- Its vertex `1` goes to the vertex `2` of `Δ[2]`.
example : (botFlag simplex.{u}).flankificationι.vertexMap 1 = 2 := by
  have hdim : (botFlag simplex.{u}).flankification.shape.dim = 1 := by
    rw [flankification_botFlag_simplex]
    rfl
  have h₁ : (1 : Fin ((botFlag simplex.{u}).flankification.shape.dim + 1)) = Fin.last _ :=
    Fin.ext (by simp [hdim])
  rw [h₁, NecklaceVertexMap.apply_last]
  rfl

/-! ### Flags of length one -/

-- On `Δ[2]`, the flag `{0, 2} ⊆ {0, 1, 2}` is flanked.
example : (twoStepFlag simplex.{u} ⊥).IsFlanked :=
  ⟨twoStepFlag_flag_zero _ _, twoStepFlag_flag_last _ _⟩

-- Its flankification is `Δ[2]` again.
example : (twoStepFlag simplex.{u} ⊥).flankification.shape = simplex := by
  rw [FlaggedNecklace.flankification_shape, twoStepFlag_flag_zero, twoStepFlag_flag_last]
  exact subnecklace_top_eq ⊥ rfl fun k ↦ Iff.rfl

/-- The joint set `{0, 1, 3}` of `Δ[3]`. -/
def joints013 : JointSets tetrahedron.{u} :=
  ⟨{x | (x : ℕ) ≠ 2}, fun p hp ↦ by
    change IsNecklaceJoint [3] p at hp
    simp only [isNecklaceJoint_cons, isNecklaceJoint_nil] at hp
    change (p : ℕ) ≠ 2
    omega⟩

-- On `Δ[3]`, the flankification of `{0, 1, 3} ⊆ {0, 1, 2, 3}` is `Δ[1] ∨ Δ[2]`.
example : (twoStepFlag tetrahedron.{u} joints013).flankification.shape = edgeTriangle := by
  rw [FlaggedNecklace.flankification_shape, twoStepFlag_flag_zero, twoStepFlag_flag_last]
  refine subnecklace_top_eq joints013 rfl fun k ↦ ?_
  have hk : (k : ℕ) < 4 := k.isLt
  change (k : ℕ) ≠ 2 ↔ IsNecklaceJoint [1, 2] k
  simp only [isNecklaceJoint_cons, isNecklaceJoint_nil]
  omega

/-! ### A flag arrow: the spine inclusion -/

-- Every vertex of the spine is a joint, so its only flag of length zero is flanked.
theorem isFlanked_topFlag_spine : (topFlag spine.{u}).IsFlanked := by
  refine ⟨JointSets.ext (Set.ext fun k ↦ iff_of_true (Set.mem_univ _) ?_), rfl⟩
  have hk : (k : ℕ) < 3 := k.isLt
  change IsNecklaceJoint [1, 1] k
  simp only [isNecklaceJoint_cons, isNecklaceJoint_nil]
  omega

/-- The spine inclusion `Δ[1] ∨ Δ[1] → Δ[2]`, the identity on vertices. -/
def spineInclusion : NecklaceVertexMap spine.{u} simplex.{u} :=
  NecklaceVertexMap.toBead 2 two_pos OrderHom.id rfl rfl

/-- The spine inclusion takes the top flag to the top flag. -/
def spineArrow : topFlag spine.{u} ⟶ topFlag simplex.{u} where
  vertexMap := spineInclusion
  map_flag _ := JointSets.ext (Set.eq_univ_of_forall fun k ↦ ⟨k, Set.mem_univ _, rfl⟩)

-- It factors uniquely through the flankification of the target.
example : ∃! ψ : topFlag spine.{u} ⟶ (topFlag simplex.{u}).flankification,
    ψ ≫ (topFlag simplex).flankificationι = spineArrow :=
  FlaggedNecklace.existsUnique_comp_flankificationι isFlanked_topFlag_spine spineArrow

-- Through the coreflection, as the adjunct of the arrow.
example : ((FlaggedNecklace.flankificationAdjunction 0).homEquiv
    ⟨topFlag spine.{u}, isFlanked_topFlag_spine⟩ (topFlag simplex.{u}) spineArrow).hom ≫
      (topFlag simplex).flankificationι = spineArrow := by
  rw [FlaggedNecklace.flankificationAdjunction_homEquiv_hom]
  exact FlaggedNecklace.liftOfIsFlanked_ι _ _

-- The restriction of the arrow to the flankifications.
example : FlaggedNecklace.flankificationMap spineArrow ≫ (topFlag simplex.{u}).flankificationι =
    (topFlag spine).flankificationι ≫ spineArrow :=
  FlaggedNecklace.flankificationMap_ι _

-- The spine inclusion takes the simplex of `C[Δ[1] ∨ Δ[1]](α, ω)` represented by the flag to the
-- simplex of `C[Δ[2]](α, ω)` represented by `{0, 1, 2}`.
example : (realizedHomMap coherentRealization coherentRealizationObjectsIso
    (NecklaceVertexMap.toHom spineInclusion.{u}).hom
    (NecklaceVertexMap.toHom spineInclusion).map_src
    (NecklaceVertexMap.toHom spineInclusion).map_tgt).app _ (topFlag spine).realizedSimplex =
      (topFlag simplex).realizedSimplex :=
  FlaggedNecklace.realizedHomMap_app_realizedSimplex spineArrow

/-! ### `simp` normal forms -/

-- `simp` evaluates the inclusion of a flankification at the first vertex.
example {r : ℕ} (X : FlaggedNecklace.{u} r) : X.flankificationι.vertexMap 0 = 0 := by
  simp

-- And at the last vertex.
example {r : ℕ} (X : FlaggedNecklace.{u} r) :
    X.flankificationι.vertexMap (Fin.last _) = Fin.last _ := by
  simp

end

end FlankedNecklacesTests

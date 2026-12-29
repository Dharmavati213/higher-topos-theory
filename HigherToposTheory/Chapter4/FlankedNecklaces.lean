module

public import HigherToposTheory.Chapter4.NecklaceCubes
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Flagged necklaces and flanked representatives

This module introduces flagged necklaces and their flanked representatives, after Dugger and
Spivak, *Rigidification of quasi-categories* (arXiv:0910.0814), §4 and the proof of their
Lemma 4.5. It is unit F1 of the Dugger–Spivak route to HTT Proposition 2.2.4.1 (hub issue #1925,
tracker hub issue #1871) and is not a statement of HTT. Like
`HigherToposTheory.Chapter4.NecklaceCubes` it is Book-local. The route, enumerating the last
level of a flag and lifting joints along a morphism of flags, is the F1/F2 handoff by ochachacha
on hub issue #1871. The same handoff identifies the arrows of the strict fibres with the
morphisms of flags and proposes the `Δ[2]` control below.

## Flags

A *flagged necklace* of length `r` (`FlaggedNecklace r`) is a necklace `T` with a monotone chain
`S₀ ⊆ ⋯ ⊆ Sᵣ` of joint sets, `Fin (r + 1) →o JointSets T`. The chain is an `r`-simplex of the
nerve of `JointSets T` (`FlaggedNecklace.toNerve`), and every `r`-simplex of this nerve comes from
exactly one flag on `T` (`toNerve_surjective`, `toNerve_injective`). Through the cube model
`necklaceJointSetsIso` it is an `r`-simplex of the coherent hom `C[T](α, ω)`
(`FlaggedNecklace.realizedSimplex`).

A morphism `(T, S) ⟶ (T', S')` is a vertex map `φ` with `φ(Sᵢ) = S'ᵢ` for every level `i`. On
nerves, `jointSetsMap φ` then takes one simplex to the other (`nerveMap_app_toNerve_eq_iff`). By
the naturality of the cube model, the condition holds exactly when the doubly pointed map of `φ`
takes the simplex of `C[T](α, ω)` represented by `S` to the one represented by `S'`
(`realizedHomMap_app_realizedSimplex_eq_iff`). These morphisms form a category, with a functor
`FlaggedNecklace.forget` to the doubly pointed necklaces.

## Sub-necklaces

`NecklaceShape.ofJoints m P` is the necklace on the vertices `0, …, m` whose joints are the two
ends and the inner vertices satisfying `P` (`NecklaceShape.isNecklaceJoint_ofJoints`). A shape is
determined by its dimension and its joints (`NecklaceShape.ext_of_isNecklaceJoint`).

For joint sets `J` and `V` of `T`, the vertices of `subnecklace J V` enumerate `V` increasingly
(`subnecklaceVertex`, by Mathlib's `Finset.orderEmbOfFin`). Its joints are the vertices sent into
`J` (`isNecklaceJoint_subnecklace_iff`). Both `J` and `V` contain the joints of `T`. So a joint of
`T` strictly inside the image of a bead would be a joint of the sub-necklace strictly inside that
bead, and the enumeration is a vertex map `subnecklaceInclusion J V`.

The main tool is `subnecklaceLift`. A vertex map `g : Y → T` factors through the sub-necklace if
its image lies in `V` and every vertex of `J` is the image of a joint of `Y`. Suppose a joint of
the sub-necklace fell strictly inside the image of a bead of `Y`. It would be the image of a joint
of `Y`, and by monotonicity that joint would lie strictly inside the bead.

## Flankification

A flag is *flanked* (`FlaggedNecklace.IsFlanked`) when `S₀` is the bottom joint set, the set of
joints, and `Sᵣ` is the set of all vertices. The *flankification* `T^S` of `(T, S)`
(`FlaggedNecklace.flankification`) is `subnecklace S₀ Sᵣ`. Its vertices enumerate `Sᵣ`, its joints
are the preimages of `S₀`, and its beads run between consecutive joints. The levels of the flag
restrict to their preimages, and the result is flanked (`isFlanked_flankification`). The
enumeration is a morphism `flankificationι : T^S ⟶ T` that retains exactly the vertices of `Sᵣ`
(`range_flankificationι`).

* *Functoriality* (`flankificationMap`). A morphism `φ : (T, S) ⟶ (T', S')` restricts to
  `T^S ⟶ T'^{S'}` by `subnecklaceLift`. Its image lies in `φ(Sᵣ) = S'ᵣ`. Every vertex of
  `S'₀ = φ(S₀)` is the image of a vertex of `S₀`, and this vertex is a joint of `T^S`.
* *Coreflection* (`flankificationAdjunction`). Let `(Y, R)` be flanked and `φ : (Y, R) ⟶ (T, S)`.
  Then the image of `φ` is `φ(Rᵣ) = Sᵣ`, and `S₀ = φ(R₀)` is the image of the joints of `Y`. So
  `φ` factors through `flankificationι` (`liftOfIsFlanked`). The factorization is unique because
  `flankificationι` is injective on vertices (`existsUnique_comp_flankificationι`). Hence the
  flankification functor is right adjoint to the inclusion of the flanked flagged necklaces, with
  counit `flankificationι`, and the inclusion is `Coreflective`. This follows the proof of
  Dugger–Spivak Lemma 4.5 and Proposition 4.10; the adjunction is a strengthening.

Dugger and Spivak use flankification in Lemma 4.5 and Remark 4.6 to replace every flagged
necklace by a flanked one. They characterize the sub-necklace by its joints and its vertices.
That uniqueness is not needed here.

As a control, from the same handoff, take the necklace `Δ[2]` with one bead and the flag of
length zero whose only level is `{0, 1, 2}`. Its flankification retains every vertex and makes
the vertex `1` a joint, so it splits the bead into the spine `Δ[1] ∨ Δ[1]`. If the only level is
`{0, 2}` instead, the flankification drops the vertex `1`: it is `Δ[1]`, with `1 ↦ 2`. Both are
checked in `Examples/FlankedNecklaces.lean`.

## Strict fibres, after unit D2

The strict-fibre form of the coreflection, item 4 of hub issue #1925, is carried out in unit F2
(hub issue #1933), in `HigherToposTheory.Chapter4.NecklaceStrictFibers`. It needs the canonical
cocone of unit D2 (hub issue #1923), which this module does not import. The argument is as
follows. Fix vertices `a` and `b` of a simplicial set `K`. Let `ι` be the cocone of D2 from the
diagram `x ↦ C[T_x](α, ω)` of unit D1, indexed by the necklaces `x : T_x ⟶ (K, a, b)`, to
`C[K](a, b)`. Let `z : Δ[r] ⟶ C[K](a, b)`. The strict fibre
`ComparisonFiber ι z` of `HigherToposTheory.Chapter4.GrothendieckSimplices` (Book PR #264) has as
objects the pairs `(x, s)` with `s : Δ[r] ⟶ C[T_x](α, ω)` and `s ≫ ι_x = z`. Its morphisms are
the maps `g : x ⟶ x'` over `K` with `s ≫ C[g] = s'`.

This is compatible with the premise `NecklaceStrictFibersContractible` of Book PR #268 (unit
H2, hub issue #1929), which concerns the cocone `shapedOverCocone necklaceShape P`. For
`P = ⟨K, a, b⟩`, the diagram `necklaceHomDiagram K a b` of D2 is `shapedOverHom necklaceShape P`,
and `ComparisonFiber (necklaceHomCocone K a b).ι z` is `ComparisonFiber (shapedOverCocone
necklaceShape P) z`. Both identities hold by `rfl` (`shapedOverHom_necklaceShape` and
`cocone_shapedOverCocone_necklaceShape` in unit F2).

The description of the strict fibre below uses only the legs of the cocone. The colimit property
of D2 enters separately, to show that the fibre is nonempty and that any two representatives are
connected (Dugger–Spivak, Corollary 4.8 and Proposition 4.10). In unit F2 this is
`FlaggedOver.isConnected`.

1. By the Yoneda lemma and `necklaceJointSetsIso`, each `s` is the `realizedSimplex` of a unique
   flag on `T_x`, since every `r`-simplex of the nerve of `JointSets T_x` is `toNerve` of exactly
   one flag (`toNerve_surjective`, `toNerve_injective`).
2. By `realizedHomMap_app_realizedSimplex_eq_iff`, a map `g` over `K` is a morphism of the strict
   fibre exactly when `NecklaceVertexMap.ofHom g` is a morphism of flagged necklaces. So the
   strict fibre is the category of elements of a presheaf on `FlaggedNecklace r`. It sends
   `(T, S)` to the doubly pointed maps `T ⟶ (K, a, b)` that take `realizedSimplex` to `z`.
   Precomposition with a morphism of flagged necklaces preserves this condition by
   `realizedHomMap_app_realizedSimplex` and the cocone identities `C[g] ≫ ι_{x'} = ι_x`.
   Here an arrow `(X, x) ⟶ (Y, y)` of the category of elements of a presheaf is a morphism
   `φ : X ⟶ Y` with `y ∘ φ = x`. This is the form of `CostructuredArrow`, and its arrows point
   the same way as those of the strict fibre. Mathlib's `Functor.Elements` reverses the arrows,
   and there the flanked part would be reflective rather than coreflective.
3. A coreflective subcategory lifts to the category of elements of any presheaf. The lift sends
   `(X, x)` to the flankification of `X` with `x ∘ flankificationι`, and its counit is
   `flankificationι`. Its universal property is `existsUnique_comp_flankificationι`, because a
   factorization of a map over `K` through `flankificationι` is again over `K`.

So the flanked objects form a coreflective subcategory of the strict fibre, and the two nerves
are homotopy equivalent. In unit F2 the strict fibre is `FlaggedOver P r z`
(`FlaggedOver.toComparisonFiber`), the coreflection is `FlaggedOver.flankificationAdjunction`,
and the comparison of nerves is `FlaggedOver.isWeaklyContractible_nerve_of_flanked`. Unit F2 also
shows that the flanked part has a terminal object (`FlaggedOver.exists_isTerminal_flanked` in
`HigherToposTheory.Chapter4.NecklaceNormalForm`).
-/

@[expose] public section

open CategoryTheory Opposite SSet
open scoped Classical

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Necklaces with prescribed joints -/

/-- Prepending an edge shifts the joints by one. -/
theorem isNecklaceJoint_one_cons_succ (L : List ℕ) (p : ℕ) :
    IsNecklaceJoint (1 :: L) (p + 1) ↔ IsNecklaceJoint L p := by
  rw [isNecklaceJoint_cons]
  simp

/-- Growing the first bead by one shifts the joints other than `0` by one. -/
theorem isNecklaceJoint_succ_cons_succ {n : ℕ} (hn : 0 < n) (L : List ℕ) (p : ℕ) :
    IsNecklaceJoint ((n + 1) :: L) (p + 1) ↔ IsNecklaceJoint (n :: L) p ∧ p ≠ 0 := by
  rw [isNecklaceJoint_cons, isNecklaceJoint_cons, Nat.add_sub_add_right]
  constructor
  · rintro (h | ⟨h₁, h₂⟩)
    · omega
    · exact ⟨Or.inr ⟨by omega, h₂⟩, by omega⟩
  · rintro ⟨h | ⟨h₁, h₂⟩, h₀⟩
    · omega
    · exact Or.inr ⟨by omega, h₂⟩

/-- A list of positive bead dimensions is determined by its sum and its joints: the first bead
ends at the least positive joint. -/
theorem eq_of_isNecklaceJoint_iff {L L' : List ℕ} (hL : ∀ n ∈ L, 0 < n) (hL' : ∀ n ∈ L', 0 < n)
    (hsum : L.sum = L'.sum) (h : ∀ p, IsNecklaceJoint L p ↔ IsNecklaceJoint L' p) : L = L' := by
  induction L generalizing L' with
  | nil =>
    cases L' with
    | nil => rfl
    | cons n L' =>
      have := hL' n List.mem_cons_self
      simp only [List.sum_nil, List.sum_cons] at hsum
      omega
  | cons n L ih =>
    cases L' with
    | nil =>
      have := hL n List.mem_cons_self
      simp only [List.sum_nil, List.sum_cons] at hsum
      omega
    | cons n' L' =>
      have hn := hL n List.mem_cons_self
      have hn' := hL' n' List.mem_cons_self
      have h₁ : IsNecklaceJoint (n' :: L') n :=
        (h n).1 (by simpa using isNecklaceJoint_cons_add n (isNecklaceJoint_zero L))
      have h₂ : IsNecklaceJoint (n :: L) n' :=
        (h n').2 (by simpa using isNecklaceJoint_cons_add n' (isNecklaceJoint_zero L'))
      have hnn : n = n' := by
        rcases h₁ with h₁ | ⟨h₁, -⟩
        · omega
        · rcases h₂ with h₂ | ⟨h₂, -⟩
          · omega
          · omega
      subst hnn
      congr 1
      refine ih (fun k hk ↦ hL k (List.mem_cons_of_mem _ hk))
        (fun k hk ↦ hL' k (List.mem_cons_of_mem _ hk)) (by simpa using hsum) fun q ↦ ?_
      have hq := h (n + q)
      simp only [isNecklaceJoint_cons, Nat.add_sub_cancel_left, Nat.le_add_right, true_and]
        at hq
      constructor
      · intro hq'
        rcases hq.1 (Or.inr hq') with hq'' | hq''
        · omega
        · exact hq''
      · intro hq'
        rcases hq.2 (Or.inr hq') with hq'' | hq''
        · omega
        · exact hq''

namespace NecklaceShape

/-- The bead dimensions of the necklace with vertices `0, …, m` whose joints are `0`, `m` and the
vertices `p` with `0 < p < m` and `P p`. The recursion looks at the vertex `1`: if it is a joint,
the first bead is the edge `[0, 1]`; otherwise the first bead of the necklace on `1, …, m` grows by
one. -/
def jointBeads : (ℕ → Bool) → ℕ → List ℕ
  | _, 0 => []
  | P, m + 1 =>
    match jointBeads (fun q ↦ P (q + 1)) m with
    | [] => [1]
    | n :: L => if P 1 then 1 :: n :: L else (n + 1) :: L

theorem jointBeads_zero (P : ℕ → Bool) : jointBeads P 0 = [] :=
  rfl

theorem jointBeads_succ (P : ℕ → Bool) (m : ℕ) :
    jointBeads P (m + 1) =
      match jointBeads (fun q ↦ P (q + 1)) m with
      | [] => [1]
      | n :: L => if P 1 then 1 :: n :: L else (n + 1) :: L :=
  rfl

theorem sum_jointBeads (P : ℕ → Bool) (m : ℕ) : (jointBeads P m).sum = m := by
  induction m generalizing P with
  | zero => rfl
  | succ m ih =>
    have h := ih (fun q ↦ P (q + 1))
    rw [jointBeads_succ]
    split
    · rename_i h'
      rw [h'] at h
      simp only [List.sum_nil] at h
      simp [← h]
    · rename_i n L h'
      rw [h', List.sum_cons] at h
      split <;> simp <;> omega

theorem pos_of_mem_jointBeads (P : ℕ → Bool) (m : ℕ) {n : ℕ} (hn : n ∈ jointBeads P m) :
    0 < n := by
  induction m generalizing P n with
  | zero => simp [jointBeads_zero] at hn
  | succ m ih =>
    have h := @ih (fun q ↦ P (q + 1))
    rw [jointBeads_succ] at hn
    split at hn
    · simp only [List.mem_singleton] at hn
      omega
    · rename_i a L h'
      rw [h'] at h
      have ha : 0 < a := h List.mem_cons_self
      split at hn <;> simp only [List.mem_cons] at hn
      · rcases hn with rfl | rfl | hn
        · exact one_pos
        · exact ha
        · exact h (List.mem_cons_of_mem _ hn)
      · rcases hn with rfl | hn
        · omega
        · exact h (List.mem_cons_of_mem _ hn)

/-- The joints of `jointBeads P m` are `0`, `m` and the vertices `p` with `0 < p < m` and
`P p`. -/
theorem isNecklaceJoint_jointBeads (P : ℕ → Bool) (m p : ℕ) :
    IsNecklaceJoint (jointBeads P m) p ↔ p = 0 ∨ p = m ∨ (0 < p ∧ p < m ∧ P p = true) := by
  induction m generalizing P p with
  | zero =>
    simp only [jointBeads_zero, isNecklaceJoint_nil]
    omega
  | succ m ih =>
    have hsum := sum_jointBeads (fun q ↦ P (q + 1)) m
    have hpos := fun n ↦ pos_of_mem_jointBeads (fun q ↦ P (q + 1)) m (n := n)
    have h := ih (fun q ↦ P (q + 1))
    rw [jointBeads_succ]
    split
    · rename_i h'
      rw [h'] at hsum
      simp only [List.sum_nil] at hsum
      subst hsum
      simp only [isNecklaceJoint_cons, isNecklaceJoint_nil]
      omega
    · rename_i n L h'
      rw [h'] at h hsum hpos
      have hn : 0 < n := hpos _ List.mem_cons_self
      rw [List.sum_cons] at hsum
      have hm : 0 < m := by omega
      split
      · rename_i hP
        rcases p with _ | p
        · exact iff_of_true (isNecklaceJoint_zero _) (Or.inl rfl)
        · rw [isNecklaceJoint_one_cons_succ, h p]
          constructor
          · rintro (h | h | ⟨h₁, h₂, h₃⟩)
            · subst h
              exact Or.inr (Or.inr ⟨by omega, by omega, hP⟩)
            · exact Or.inr (Or.inl (by omega))
            · exact Or.inr (Or.inr ⟨by omega, by omega, h₃⟩)
          · rintro (h | h | ⟨-, h₂, h₃⟩)
            · omega
            · exact Or.inr (Or.inl (by omega))
            · rcases p with _ | p
              · exact Or.inl rfl
              · exact Or.inr (Or.inr ⟨by omega, by omega, h₃⟩)
      · rename_i hP
        rcases p with _ | p
        · exact iff_of_true (isNecklaceJoint_zero _) (Or.inl rfl)
        · rw [isNecklaceJoint_succ_cons_succ hn, h p]
          constructor
          · rintro ⟨h | h | ⟨h₁, h₂, h₃⟩, h₀⟩
            · omega
            · exact Or.inr (Or.inl (by omega))
            · exact Or.inr (Or.inr ⟨by omega, by omega, h₃⟩)
          · rintro (h | h | ⟨-, h₂, h₃⟩)
            · omega
            · exact ⟨Or.inr (Or.inl (by omega)), by omega⟩
            · rcases p with _ | p
              · exact absurd h₃ hP
              · exact ⟨Or.inr (Or.inr ⟨by omega, by omega, h₃⟩), by omega⟩

/-- The necklace with vertices `0, …, m` whose joints are `0`, `m` and the vertices `p` with
`0 < p < m` and `P p`. -/
def ofJoints (m : ℕ) (P : ℕ → Bool) : NecklaceShape.{u} :=
  ⟨jointBeads P m, fun _ ↦ pos_of_mem_jointBeads P m⟩

@[simp]
theorem beads_ofJoints (m : ℕ) (P : ℕ → Bool) : (ofJoints.{u} m P).beads = jointBeads P m :=
  rfl

@[simp]
theorem dim_ofJoints (m : ℕ) (P : ℕ → Bool) : (ofJoints.{u} m P).dim = m :=
  sum_jointBeads P m

theorem isNecklaceJoint_ofJoints (m : ℕ) (P : ℕ → Bool) (p : ℕ) :
    IsNecklaceJoint (ofJoints.{u} m P).beads p ↔ p = 0 ∨ p = m ∨ (0 < p ∧ p < m ∧ P p = true) :=
  isNecklaceJoint_jointBeads P m p

/-- **A necklace shape is determined by its dimension and its joints.** -/
theorem ext_of_isNecklaceJoint {T T' : NecklaceShape.{u}} (hdim : T.dim = T'.dim)
    (h : ∀ p, IsNecklaceJoint T.beads p ↔ IsNecklaceJoint T'.beads p) : T = T' :=
  NecklaceShape.ext (eq_of_isNecklaceJoint_iff T.pos T'.pos hdim h)

end NecklaceShape


/-! ### Joint sets: bottom, vertices and enumeration -/

namespace JointSets

variable {T : NecklaceShape.{u}}

/-- The set of joints is the bottom joint set. -/
instance : OrderBot (JointSets T) where
  bot := ⟨{p | IsNecklaceJoint T.beads p}, fun _ h ↦ h⟩
  bot_le S := fun p hp ↦ S.joint_mem p hp

@[simp]
theorem mem_bot_carrier (p : Fin (T.dim + 1)) :
    p ∈ (⊥ : JointSets T).carrier ↔ IsNecklaceJoint T.beads p :=
  Iff.rfl

protected theorem zero_mem (S : JointSets T) : (0 : Fin (T.dim + 1)) ∈ S.carrier :=
  S.joint_mem 0 (by simpa using isNecklaceJoint_zero T.beads)

protected theorem last_mem (S : JointSets T) : Fin.last T.dim ∈ S.carrier :=
  S.joint_mem _ (isNecklaceJoint_sum T.beads)

/-- The vertices of a joint set, as a finset. -/
def vertices (S : JointSets T) : Finset (Fin (T.dim + 1)) :=
  Finset.univ.filter (· ∈ S.carrier)

@[simp]
theorem mem_vertices (S : JointSets T) (x : Fin (T.dim + 1)) :
    x ∈ S.vertices ↔ x ∈ S.carrier := by
  simp [vertices]

/-- The number of vertices of a joint set, minus one. It is the dimension of the sub-necklace
with these vertices. -/
def subdim (S : JointSets T) : ℕ :=
  S.vertices.card - 1

theorem card_vertices (S : JointSets T) : S.vertices.card = S.subdim + 1 := by
  have : 0 < S.vertices.card := Finset.card_pos.2 ⟨0, (S.mem_vertices 0).2 S.zero_mem⟩
  rw [subdim]
  omega

@[simp]
theorem subdim_top : (⊤ : JointSets T).subdim = T.dim := by
  have h := card_vertices (⊤ : JointSets T)
  have : (⊤ : JointSets T).vertices = Finset.univ := by
    ext x
    simp
  rw [this, Finset.card_univ, Fintype.card_fin] at h
  omega

/-- The increasing enumeration of the vertices of a joint set. -/
def enum (S : JointSets T) : Fin (S.subdim + 1) ↪o Fin (T.dim + 1) :=
  S.vertices.orderEmbOfFin S.card_vertices

end JointSets

/-! ### Sub-necklaces -/

section Subnecklace

variable {T : NecklaceShape.{u}} (J V : JointSets T)

/-- **The sub-necklace with vertex set `V` and joint set `J`.** Its vertices `0, …, m` enumerate
`V` increasingly. Its joints are the first and last vertices and the vertices whose image lies
in `J`. When `J ⊆ V`, its joints enumerate `J` (`isNecklaceJoint_subnecklace_iff`). -/
def subnecklace : NecklaceShape.{u} :=
  NecklaceShape.ofJoints V.subdim fun q ↦ decide (∃ h : q < V.subdim + 1, V.enum ⟨q, h⟩ ∈ J.carrier)

@[simp]
theorem dim_subnecklace : (subnecklace J V).dim = V.subdim :=
  NecklaceShape.dim_ofJoints _ _

/-- The vertices of the sub-necklace, as vertices of `T`. -/
def subnecklaceVertex : Fin ((subnecklace J V).dim + 1) ↪o Fin (T.dim + 1) :=
  V.vertices.orderEmbOfFin (by rw [V.card_vertices, dim_subnecklace])

theorem subnecklaceVertex_eq_enum (k : Fin ((subnecklace J V).dim + 1)) :
    subnecklaceVertex J V k = V.enum ⟨k, by simpa using k.isLt⟩ := by
  simp [subnecklaceVertex, JointSets.enum]

theorem subnecklaceVertex_mem (k : Fin ((subnecklace J V).dim + 1)) :
    subnecklaceVertex J V k ∈ V.carrier :=
  (V.mem_vertices _).1 (Finset.orderEmbOfFin_mem _ _ _)

theorem range_subnecklaceVertex : Set.range (subnecklaceVertex J V) = V.carrier := by
  ext x
  rw [subnecklaceVertex, Finset.range_orderEmbOfFin, Finset.mem_coe, JointSets.mem_vertices]

theorem exists_subnecklaceVertex_eq {x : Fin (T.dim + 1)} (hx : x ∈ V.carrier) :
    ∃ k, subnecklaceVertex J V k = x := by
  rw [← range_subnecklaceVertex J V] at hx
  exact hx

@[simp]
theorem subnecklaceVertex_zero : subnecklaceVertex J V 0 = 0 := by
  obtain ⟨k, hk⟩ := exists_subnecklaceVertex_eq J V V.zero_mem
  exact le_antisymm (hk ▸ (subnecklaceVertex J V).monotone (Fin.zero_le k)) (Fin.zero_le _)

@[simp]
theorem subnecklaceVertex_last : subnecklaceVertex J V (Fin.last _) = Fin.last _ := by
  obtain ⟨k, hk⟩ := exists_subnecklaceVertex_eq J V V.last_mem
  exact le_antisymm (Fin.le_last _) (hk ▸ (subnecklaceVertex J V).monotone (Fin.le_last k))

/-- When `V` contains every vertex, the sub-necklace has the same vertices as `T`. -/
theorem subnecklaceVertex_top_val (k : Fin ((subnecklace J (⊤ : JointSets T)).dim + 1)) :
    (subnecklaceVertex J ⊤ k : ℕ) = k := by
  have h : (subnecklace J (⊤ : JointSets T)).dim + 1 = T.dim + 1 := by simp
  have := Finset.orderEmbOfFin_unique
    (by rw [JointSets.card_vertices, dim_subnecklace] :
      (⊤ : JointSets T).vertices.card = (subnecklace J (⊤ : JointSets T)).dim + 1)
    (f := Fin.cast h) (fun x ↦ by simp) (Fin.cast_strictMono h)
  exact (congrArg (fun f ↦ (f k : ℕ)) this).symm

/-- **The joints of the sub-necklace** are the vertices whose image lies in `J`. -/
theorem isNecklaceJoint_subnecklace_iff (k : Fin ((subnecklace J V).dim + 1)) :
    IsNecklaceJoint (subnecklace J V).beads k ↔ subnecklaceVertex J V k ∈ J.carrier := by
  refine (NecklaceShape.isNecklaceJoint_ofJoints _ _ _).trans ?_
  have hk : (k : ℕ) < V.subdim + 1 := by simpa using k.isLt
  by_cases h₀ : (k : ℕ) = 0
  · have : k = 0 := Fin.ext h₀
    subst this
    simpa using J.zero_mem
  by_cases h₁ : (k : ℕ) = V.subdim
  · have : k = Fin.last _ := Fin.ext (by simpa using h₁)
    subst this
    simpa using J.last_mem
  simp only [h₀, h₁, false_or, decide_eq_true_eq, subnecklaceVertex_eq_enum]
  constructor
  · rintro ⟨-, -, hk', hJ⟩
    exact hJ
  · intro hJ
    exact ⟨by omega, by omega, hk, hJ⟩

/-- **The inclusion of the sub-necklace.** A bead of the sub-necklace has no joint of `T`
strictly inside: such a joint lies in `V` and in `J`, so it would be a joint of the sub-necklace
strictly inside the bead. -/
def subnecklaceInclusion : NecklaceVertexMap (subnecklace J V) T where
  toOrderHom := (subnecklaceVertex J V).toOrderHom
  map_zero := subnecklaceVertex_zero J V
  map_last := subnecklaceVertex_last J V
  map_bead i j _ h p hp hlt := by
    have hpN : p < T.dim + 1 := hlt.2.trans (subnecklaceVertex J V j).isLt
    obtain ⟨k, hk⟩ := exists_subnecklaceVertex_eq J V (V.joint_mem ⟨p, hpN⟩ hp)
    have hkJ : IsNecklaceJoint (subnecklace J V).beads k :=
      (isNecklaceJoint_subnecklace_iff J V k).2 (hk ▸ J.joint_mem _ hp)
    have h₁ : i < k := (subnecklaceVertex J V).lt_iff_lt.1 (by rw [hk, Fin.lt_def]; exact hlt.1)
    have h₂ : k < j := (subnecklaceVertex J V).lt_iff_lt.1 (by rw [hk, Fin.lt_def]; exact hlt.2)
    exact h k hkJ ⟨h₁, h₂⟩

@[simp]
theorem subnecklaceInclusion_apply (k : Fin ((subnecklace J V).dim + 1)) :
    subnecklaceInclusion J V k = subnecklaceVertex J V k :=
  rfl

theorem subnecklaceInclusion_injective : Function.Injective (subnecklaceInclusion J V) :=
  (subnecklaceVertex J V).injective

/-- Vertex maps into the sub-necklace are determined by their composites with the inclusion. -/
theorem subnecklaceInclusion_comp_injective {Y : NecklaceShape.{u}}
    {a b : NecklaceVertexMap Y (subnecklace J V)}
    (h : (subnecklaceInclusion J V).comp a = (subnecklaceInclusion J V).comp b) : a = b :=
  NecklaceVertexMap.ext fun k ↦ subnecklaceInclusion_injective J V
    (DFunLike.congr_fun h k)

/-- A left inverse of the vertices of the sub-necklace, used to factor maps through it. -/
def subnecklaceRetraction (x : Fin (T.dim + 1)) : Fin ((subnecklace J V).dim + 1) :=
  Function.invFun (subnecklaceVertex J V) x

theorem subnecklaceVertex_retraction {x : Fin (T.dim + 1)} (hx : x ∈ V.carrier) :
    subnecklaceVertex J V (subnecklaceRetraction J V x) = x :=
  Function.invFun_eq (exists_subnecklaceVertex_eq J V hx)

variable {J V} in
/-- **Factorization through a sub-necklace.** A vertex map `g : Y → T` whose image lies in `V`,
and which hits every vertex of `J` at a joint of `Y`, factors through the sub-necklace. The
factorization respects beads: a joint of the sub-necklace strictly inside the image of a bead of
`Y` would be the image of a joint of `Y`, which by monotonicity lies strictly inside the bead.
The map `g` itself need not respect the joints of `T`. -/
def subnecklaceLift {Y : NecklaceShape.{u}} (g : NecklaceVertexMap Y T)
    (hV : ∀ k, g k ∈ V.carrier)
    (hJ : ∀ x ∈ J.carrier, ∃ p : Fin (Y.dim + 1), IsNecklaceJoint Y.beads p ∧ g p = x) :
    NecklaceVertexMap Y (subnecklace J V) where
  toOrderHom := ⟨fun k ↦ subnecklaceRetraction J V (g k), fun i j hij ↦
    (subnecklaceVertex J V).le_iff_le.1 (by
      rw [subnecklaceVertex_retraction J V (hV i), subnecklaceVertex_retraction J V (hV j)]
      exact g.monotone hij)⟩
  map_zero := (subnecklaceVertex J V).injective (by
    change subnecklaceVertex J V (subnecklaceRetraction J V (g 0)) = _
    rw [subnecklaceVertex_retraction J V (hV 0), g.apply_zero, subnecklaceVertex_zero])
  map_last := (subnecklaceVertex J V).injective (by
    change subnecklaceVertex J V (subnecklaceRetraction J V (g (Fin.last _))) = _
    rw [subnecklaceVertex_retraction J V (hV _), g.apply_last, subnecklaceVertex_last])
  map_bead i j _ h k hk hlt := by
    change (subnecklaceRetraction J V (g i) : ℕ) < k ∧ k < subnecklaceRetraction J V (g j)
      at hlt
    have hkN : k < (subnecklace J V).dim + 1 :=
      hlt.2.trans (subnecklaceRetraction J V (g j)).isLt
    have hkJ := (isNecklaceJoint_subnecklace_iff J V ⟨k, hkN⟩).1 hk
    obtain ⟨p, hp, hpk⟩ := hJ _ hkJ
    have hi : g i < g p := by
      rw [hpk, ← subnecklaceVertex_retraction J V (hV i), (subnecklaceVertex J V).lt_iff_lt,
        Fin.lt_def]
      exact hlt.1
    have hj : g p < g j := by
      rw [hpk, ← subnecklaceVertex_retraction J V (hV j), (subnecklaceVertex J V).lt_iff_lt,
        Fin.lt_def]
      exact hlt.2
    exact h p hp ⟨Fin.lt_def.1 (lt_of_not_ge fun h' ↦ (hi.trans_le (g.monotone h')).false),
      Fin.lt_def.1 (lt_of_not_ge fun h' ↦ (hj.trans_le (g.monotone h')).false)⟩

@[simp]
theorem subnecklaceVertex_subnecklaceLift {Y : NecklaceShape.{u}}
    (g : NecklaceVertexMap Y T) (hV : ∀ k, g k ∈ V.carrier)
    (hJ : ∀ x ∈ J.carrier, ∃ p : Fin (Y.dim + 1), IsNecklaceJoint Y.beads p ∧ g p = x)
    (k : Fin (Y.dim + 1)) :
    subnecklaceVertex J V (subnecklaceLift g hV hJ k) = g k :=
  subnecklaceVertex_retraction J V (hV k)

theorem subnecklaceInclusion_subnecklaceLift {Y : NecklaceShape.{u}}
    (g : NecklaceVertexMap Y T) (hV : ∀ k, g k ∈ V.carrier)
    (hJ : ∀ x ∈ J.carrier, ∃ p : Fin (Y.dim + 1), IsNecklaceJoint Y.beads p ∧ g p = x)
    (k : Fin (Y.dim + 1)) :
    subnecklaceInclusion J V (subnecklaceLift g hV hJ k) = g k :=
  subnecklaceVertex_retraction J V (hV k)

theorem subnecklaceInclusion_comp_subnecklaceLift {Y : NecklaceShape.{u}}
    (g : NecklaceVertexMap Y T) (hV : ∀ k, g k ∈ V.carrier)
    (hJ : ∀ x ∈ J.carrier, ∃ p : Fin (Y.dim + 1), IsNecklaceJoint Y.beads p ∧ g p = x) :
    (subnecklaceInclusion J V).comp (subnecklaceLift g hV hJ) = g :=
  NecklaceVertexMap.ext (subnecklaceInclusion_subnecklaceLift J V g hV hJ)

/-- The trace on the sub-necklace of a joint set `S ⊇ J`: the vertices whose image lies in
`S`. -/
def subnecklaceJointSet (S : JointSets T) (h : J ≤ S) : JointSets (subnecklace J V) :=
  ⟨subnecklaceVertex J V ⁻¹' S.carrier, fun k hk ↦
    h ((isNecklaceJoint_subnecklace_iff J V k).1 hk)⟩

@[simp]
theorem subnecklaceJointSet_carrier (S : JointSets T) (h : J ≤ S) :
    (subnecklaceJointSet J V S h).carrier = subnecklaceVertex J V ⁻¹' S.carrier :=
  rfl

/-- The trace of `J` consists of the joints. -/
theorem subnecklaceJointSet_self : subnecklaceJointSet J V J le_rfl = ⊥ := by
  ext k
  exact (isNecklaceJoint_subnecklace_iff J V k).symm

/-- The trace of `V` consists of all vertices. -/
theorem subnecklaceJointSet_vertices (h : J ≤ V) : subnecklaceJointSet J V V h = ⊤ := by
  ext k
  simpa using subnecklaceVertex_mem J V k

/-- The inclusion takes the trace of a joint set `S` with `J ⊆ S ⊆ V` back onto `S`. -/
theorem jointSetsMap_subnecklaceInclusion (S : JointSets T) (h : J ≤ S) (hS : S ≤ V) :
    jointSetsMap (subnecklaceInclusion J V) (subnecklaceJointSet J V S h) = S := by
  ext x
  simp only [jointSetsMap_carrier, subnecklaceJointSet_carrier, Set.mem_image,
    Set.mem_preimage, subnecklaceInclusion_apply]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact hk
  · intro hx
    obtain ⟨k, rfl⟩ := exists_subnecklaceVertex_eq J V (hS hx)
    exact ⟨k, hx, rfl⟩

end Subnecklace

/-! ### Flagged necklaces -/

/-- **A flagged necklace of length `r`** (Dugger–Spivak §4): a necklace `T` with a flag
`S₀ ⊆ ⋯ ⊆ Sᵣ` of joint sets. The flag is an `r`-simplex of the nerve of `JointSets T`
(`FlaggedNecklace.toNerve`), which is the coherent hom of `T` from its first to its last vertex
(`necklaceJointSetsIso`). -/
structure FlaggedNecklace (r : ℕ) : Type u where
  /-- The necklace. -/
  shape : NecklaceShape.{u}
  /-- The flag `S₀ ⊆ ⋯ ⊆ Sᵣ`. -/
  flag : Fin (r + 1) →o JointSets shape

namespace FlaggedNecklace

variable {r : ℕ}

/-- **A morphism of flagged necklaces** (Dugger–Spivak §4): a vertex map `φ` with `φ(Sᵢ) = S'ᵢ`
for every level `i`. -/
@[ext]
structure Hom (X Y : FlaggedNecklace.{u} r) : Type u where
  /-- The vertex map. -/
  vertexMap : NecklaceVertexMap X.shape Y.shape
  /-- Each level of the flag goes onto the corresponding level. -/
  map_flag : ∀ i, jointSetsMap vertexMap (X.flag i) = Y.flag i

instance : Category (FlaggedNecklace.{u} r) where
  Hom := Hom
  id X := ⟨NecklaceVertexMap.id _, fun i ↦ by rw [jointSetsMap_id]; rfl⟩
  comp φ ψ := ⟨ψ.vertexMap.comp φ.vertexMap, fun i ↦ by
    rw [jointSetsMap_comp, OrderHom.comp_coe, Function.comp_apply, φ.map_flag, ψ.map_flag]⟩

@[ext]
theorem hom_ext {X Y : FlaggedNecklace.{u} r} {φ ψ : X ⟶ Y}
    (h : ∀ k, φ.vertexMap k = ψ.vertexMap k) : φ = ψ :=
  Hom.ext (NecklaceVertexMap.ext h)

@[simp]
theorem id_vertexMap (X : FlaggedNecklace.{u} r) :
    Hom.vertexMap (𝟙 X) = NecklaceVertexMap.id X.shape :=
  rfl

@[simp]
theorem comp_vertexMap {X Y Z : FlaggedNecklace.{u} r} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).vertexMap = ψ.vertexMap.comp φ.vertexMap :=
  rfl

/-- The underlying necklaces and their doubly pointed maps. -/
def forget (r : ℕ) : FlaggedNecklace.{u} r ⥤ InducedCategory DoublyPointedSSet necklaceShape where
  obj X := X.shape
  map φ := InducedCategory.homMk (NecklaceVertexMap.toHom φ.vertexMap)
  map_id X := InducedCategory.hom_ext (NecklaceVertexMap.toHom_id X.shape)
  map_comp φ ψ := InducedCategory.hom_ext (NecklaceVertexMap.toHom_comp φ.vertexMap ψ.vertexMap)

/-! #### Flags as simplices of the cube -/

section Nerve

open scoped Simplicial

/-- The flag as an `r`-simplex of the nerve of the joint sets. -/
def toNerve (X : FlaggedNecklace.{u} r) : (nerve (JointSets X.shape)) _⦋r⦌ :=
  X.flag.monotone.functor

@[simp]
theorem toNerve_obj (X : FlaggedNecklace.{u} r) (i : Fin (r + 1)) : X.toNerve.obj i = X.flag i :=
  rfl

/-- **Every `r`-simplex of the nerve of the joint sets is a flag.** -/
theorem toNerve_surjective (T : NecklaceShape.{u}) :
    Function.Surjective (β := (nerve (JointSets T)) _⦋r⦌)
      fun S : Fin (r + 1) →o JointSets T ↦ toNerve ⟨T, S⟩ :=
  fun x ↦ ⟨⟨fun i ↦ x.obj i, fun _ _ h ↦ (x.map (homOfLE h)).le⟩, nerve.ext_of_isThin rfl⟩

/-- A flag is determined by its simplex of the nerve of the joint sets. -/
theorem toNerve_injective (T : NecklaceShape.{u}) :
    Function.Injective (β := (nerve (JointSets T)) _⦋r⦌)
      fun S : Fin (r + 1) →o JointSets T ↦ toNerve ⟨T, S⟩ :=
  fun _ _ h ↦ OrderHom.ext _ _
    (funext fun i ↦ congrArg (fun x : (nerve (JointSets T)) _⦋r⦌ ↦ x.obj i) h)

/-- A vertex map is a morphism of flagged necklaces exactly when the map of nerves of joint
sets takes one flag to the other. -/
theorem nerveMap_app_toNerve_eq_iff {X Y : FlaggedNecklace.{u} r}
    (φ : NecklaceVertexMap X.shape Y.shape) :
    (nerveMap (jointSetsMap φ).monotone.functor).app _ X.toNerve = Y.toNerve ↔
      ∀ i, jointSetsMap φ (X.flag i) = Y.flag i :=
  ⟨fun h i ↦ congrArg (fun x : (nerve (JointSets Y.shape)) _⦋r⦌ ↦ x.obj i) h,
    fun h ↦ nerve.ext_of_isThin (funext h)⟩

theorem nerveMap_app_toNerve {X Y : FlaggedNecklace.{u} r} (φ : X ⟶ Y) :
    (nerveMap (jointSetsMap φ.vertexMap).monotone.functor).app _ X.toNerve = Y.toNerve :=
  (nerveMap_app_toNerve_eq_iff φ.vertexMap).2 φ.map_flag

open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHom realizedHomMap)

/-- **The simplex represented by a flagged necklace**: the `r`-simplex of the coherent hom
`C[T](α, ω)` that corresponds to the flag under the cube model `necklaceJointSetsIso`. -/
def realizedSimplex (X : FlaggedNecklace.{u} r) :
    (realizedHom coherentRealization coherentRealizationObjectsIso (necklaceShape X.shape).src
      (necklaceShape X.shape).tgt) _⦋r⦌ :=
  (necklaceJointSetsIso X.shape).inv.app _ X.toNerve

theorem necklaceJointSetsIso_hom_app_realizedSimplex (X : FlaggedNecklace.{u} r) :
    (necklaceJointSetsIso X.shape).hom.app _ X.realizedSimplex = X.toNerve :=
  Iso.inv_hom_id_app_apply _ _ _

/-- **Morphisms of flagged necklaces are the maps preserving the represented simplex.** A
doubly pointed map of necklaces takes the simplex represented by one flag to the simplex
represented by another exactly when its vertex map takes each level of the flag onto the
corresponding level. This is the arrow condition of the strict fibres of Dugger–Spivak
Corollary 4.4. The identification is from the F1/F2 handoff by ochachacha on hub issue #1871. -/
theorem realizedHomMap_app_realizedSimplex_eq_iff {X Y : FlaggedNecklace.{u} r}
    (f : necklaceShape X.shape ⟶ necklaceShape Y.shape) :
    (realizedHomMap coherentRealization coherentRealizationObjectsIso f.hom f.map_src
        f.map_tgt).app _ X.realizedSimplex = Y.realizedSimplex ↔
      ∀ i, jointSetsMap (NecklaceVertexMap.ofHom f) (X.flag i) = Y.flag i := by
  rw [← nerveMap_app_toNerve_eq_iff]
  have h : realizedHomMap coherentRealization coherentRealizationObjectsIso f.hom f.map_src
      f.map_tgt = (necklaceJointSetsIso X.shape).hom ≫
        nerveMap (jointSetsMap (NecklaceVertexMap.ofHom f)).monotone.functor ≫
          (necklaceJointSetsIso Y.shape).inv := by
    rw [← Category.assoc, ← necklaceJointSetsIso_naturality f, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [h]
  simp only [realizedSimplex, NatTrans.comp_app, ConcreteCategory.comp_apply,
    Iso.inv_hom_id_app_apply]
  constructor
  · intro e
    simpa only [Iso.inv_hom_id_app_apply] using
      congrArg ((necklaceJointSetsIso Y.shape).hom.app _) e
  · intro e
    rw [e]

theorem realizedHomMap_app_realizedSimplex {X Y : FlaggedNecklace.{u} r} (φ : X ⟶ Y) :
    (realizedHomMap coherentRealization coherentRealizationObjectsIso
        (NecklaceVertexMap.toHom φ.vertexMap).hom (NecklaceVertexMap.toHom φ.vertexMap).map_src
        (NecklaceVertexMap.toHom φ.vertexMap).map_tgt).app _ X.realizedSimplex =
      Y.realizedSimplex :=
  (realizedHomMap_app_realizedSimplex_eq_iff _).2 (by
    rw [NecklaceVertexMap.ofHom_toHom]
    exact φ.map_flag)

end Nerve

/-! #### Flanked flags and flankification -/

/-- **Flanked flags** (Dugger–Spivak §4): the first level is the set of joints and the last
level is the set of all vertices. -/
def IsFlanked (X : FlaggedNecklace.{u} r) : Prop :=
  X.flag 0 = ⊥ ∧ X.flag (Fin.last r) = ⊤

/-- The flanked flagged necklaces, as a property of objects. -/
abbrev flanked (r : ℕ) : ObjectProperty (FlaggedNecklace.{u} r) :=
  IsFlanked

/-- **The flankification** of a flagged necklace `(T, S₀ ⊆ ⋯ ⊆ Sᵣ)` (Dugger–Spivak, proof of
Lemma 4.5): the sub-necklace `T^f` whose vertices enumerate `Sᵣ` and whose joints are the
preimages of `S₀`, with the traces of the levels of the flag. -/
def flankification (X : FlaggedNecklace.{u} r) : FlaggedNecklace.{u} r where
  shape := subnecklace (X.flag 0) (X.flag (Fin.last r))
  flag :=
    { toFun i := subnecklaceJointSet (X.flag 0) (X.flag (Fin.last r)) (X.flag i)
        (X.flag.monotone (Fin.zero_le i))
      monotone' _ _ h := Set.preimage_mono (X.flag.monotone h) }

theorem flankification_shape (X : FlaggedNecklace.{u} r) :
    X.flankification.shape = subnecklace (X.flag 0) (X.flag (Fin.last r)) :=
  rfl

@[simp]
theorem flankification_flag_carrier (X : FlaggedNecklace.{u} r) (i : Fin (r + 1)) :
    (X.flankification.flag i).carrier =
      subnecklaceVertex (X.flag 0) (X.flag (Fin.last r)) ⁻¹' (X.flag i).carrier :=
  rfl

/-- The joints of the flankification are the preimages of the first level. -/
theorem isNecklaceJoint_flankification_iff (X : FlaggedNecklace.{u} r)
    (k : Fin (X.flankification.shape.dim + 1)) :
    IsNecklaceJoint X.flankification.shape.beads k ↔
      subnecklaceVertex (X.flag 0) (X.flag (Fin.last r)) k ∈ (X.flag 0).carrier :=
  isNecklaceJoint_subnecklace_iff _ _ k

/-- **The flankification is flanked** (Dugger–Spivak, proof of Lemma 4.5). -/
theorem isFlanked_flankification (X : FlaggedNecklace.{u} r) : X.flankification.IsFlanked :=
  ⟨subnecklaceJointSet_self _ _,
    subnecklaceJointSet_vertices _ _ (X.flag.monotone (Fin.zero_le _))⟩

/-- **The inclusion of the flankification** `T^f → T`, a morphism of flagged necklaces. -/
def flankificationι (X : FlaggedNecklace.{u} r) : X.flankification ⟶ X where
  vertexMap := subnecklaceInclusion (X.flag 0) (X.flag (Fin.last r))
  map_flag i := jointSetsMap_subnecklaceInclusion _ _ _ (X.flag.monotone (Fin.zero_le i))
    (X.flag.monotone (Fin.le_last i))

theorem flankificationι_vertexMap (X : FlaggedNecklace.{u} r) :
    X.flankificationι.vertexMap = subnecklaceInclusion (X.flag 0) (X.flag (Fin.last r)) :=
  rfl

/-- The inclusion of the flankification retains exactly the vertices of the last level. -/
theorem range_flankificationι (X : FlaggedNecklace.{u} r) :
    Set.range X.flankificationι.vertexMap = (X.flag (Fin.last r)).carrier :=
  range_subnecklaceVertex _ _

instance (X : FlaggedNecklace.{u} r) : Mono X.flankificationι where
  right_cancellation _ _ h := hom_ext fun k ↦ subnecklaceInclusion_injective _ _
    (congrArg (fun φ : _ ⟶ X ↦ φ.vertexMap k) h)

/-- **Factorization through the flankification.** A morphism `φ : Z ⟶ X` whose image lies in the
last level of `X`, and which hits every vertex of the first level at a joint of `Z`, factors
through the flankification. -/
def flankificationLift {Z X : FlaggedNecklace.{u} r} (φ : Z ⟶ X)
    (hV : ∀ k, φ.vertexMap k ∈ (X.flag (Fin.last r)).carrier)
    (hJ : ∀ x ∈ (X.flag 0).carrier,
      ∃ p : Fin (Z.shape.dim + 1), IsNecklaceJoint Z.shape.beads p ∧ φ.vertexMap p = x) :
    Z ⟶ X.flankification where
  vertexMap := subnecklaceLift φ.vertexMap hV hJ
  map_flag i := by
    ext k
    change k ∈ subnecklaceLift φ.vertexMap hV hJ '' (Z.flag i).carrier ↔
      subnecklaceVertex (X.flag 0) (X.flag (Fin.last r)) k ∈ (X.flag i).carrier
    rw [← φ.map_flag i, jointSetsMap_carrier]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (subnecklaceInclusion_subnecklaceLift _ _ _ hV hJ z).symm⟩
    · rintro ⟨z, hz, hzk⟩
      exact ⟨z, hz, subnecklaceInclusion_injective _ _
        ((subnecklaceInclusion_subnecklaceLift _ _ _ hV hJ z).trans hzk)⟩

@[reassoc (attr := simp)]
theorem flankificationLift_ι {Z X : FlaggedNecklace.{u} r} (φ : Z ⟶ X)
    (hV : ∀ k, φ.vertexMap k ∈ (X.flag (Fin.last r)).carrier)
    (hJ : ∀ x ∈ (X.flag 0).carrier,
      ∃ p : Fin (Z.shape.dim + 1), IsNecklaceJoint Z.shape.beads p ∧ φ.vertexMap p = x) :
    flankificationLift φ hV hJ ≫ X.flankificationι = φ :=
  hom_ext (subnecklaceInclusion_subnecklaceLift _ _ _ hV hJ)

/-- **Restriction to flankifications** (Dugger–Spivak, proof of Lemma 4.5). A morphism
`φ : (T, S) ⟶ (T', S')` restricts to `T^S ⟶ T'^{S'}`. A joint of `T'^{S'}` strictly inside the
image of a bead of `T^S` lies in `S'₀ = φ(S₀)`, so it is the image of a joint of `T^S`, which by
monotonicity would lie strictly inside the bead. -/
def flankificationMap {X Y : FlaggedNecklace.{u} r} (φ : X ⟶ Y) :
    X.flankification ⟶ Y.flankification :=
  flankificationLift (X.flankificationι ≫ φ)
    (fun k ↦ by
      rw [← φ.map_flag, jointSetsMap_carrier]
      exact ⟨_, subnecklaceVertex_mem _ _ k, rfl⟩)
    (fun x hx ↦ by
      rw [← φ.map_flag, jointSetsMap_carrier] at hx
      obtain ⟨s, hs, rfl⟩ := hx
      obtain ⟨p, rfl⟩ := exists_subnecklaceVertex_eq (X.flag 0) (X.flag (Fin.last r))
        (X.flag.monotone (Fin.zero_le _) hs)
      exact ⟨p, (isNecklaceJoint_flankification_iff X p).2 hs, rfl⟩)

@[reassoc (attr := simp)]
theorem flankificationMap_ι {X Y : FlaggedNecklace.{u} r} (φ : X ⟶ Y) :
    flankificationMap φ ≫ Y.flankificationι = X.flankificationι ≫ φ :=
  flankificationLift_ι _ _ _

@[simp]
theorem flankificationMap_id (X : FlaggedNecklace.{u} r) : flankificationMap (𝟙 X) = 𝟙 _ :=
  (cancel_mono X.flankificationι).1 (by simp)

@[simp]
theorem flankificationMap_comp {X Y Z : FlaggedNecklace.{u} r} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    flankificationMap (φ ≫ ψ) = flankificationMap φ ≫ flankificationMap ψ :=
  (cancel_mono Z.flankificationι).1 (by simp)

/-- **Arrows out of flanked flags factor through the flankification** (Dugger–Spivak, proof of
Lemma 4.5). If `Z` is flanked, then the image of `φ : Z ⟶ X` is the image of the last level of
`Z`, the last level of `X`, and the first level of `X` is the image of the joints of `Z`. -/
def liftOfIsFlanked {Z X : FlaggedNecklace.{u} r} (hZ : Z.IsFlanked) (φ : Z ⟶ X) :
    Z ⟶ X.flankification :=
  flankificationLift φ
    (fun k ↦ by
      rw [← φ.map_flag, jointSetsMap_carrier, hZ.2]
      exact ⟨k, Set.mem_univ _, rfl⟩)
    (fun x hx ↦ by
      rw [← φ.map_flag, jointSetsMap_carrier, hZ.1] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      exact ⟨p, hp, rfl⟩)

@[reassoc (attr := simp)]
theorem liftOfIsFlanked_ι {Z X : FlaggedNecklace.{u} r} (hZ : Z.IsFlanked) (φ : Z ⟶ X) :
    liftOfIsFlanked hZ φ ≫ X.flankificationι = φ :=
  flankificationLift_ι _ _ _

/-- **The factorization is unique.** -/
theorem existsUnique_comp_flankificationι {Z X : FlaggedNecklace.{u} r} (hZ : Z.IsFlanked)
    (φ : Z ⟶ X) : ∃! ψ : Z ⟶ X.flankification, ψ ≫ X.flankificationι = φ :=
  ⟨liftOfIsFlanked hZ φ, liftOfIsFlanked_ι hZ φ, fun _ hψ ↦
    (cancel_mono X.flankificationι).1 (hψ.trans (liftOfIsFlanked_ι hZ φ).symm)⟩

/-- The inclusion of the flankification of a flanked flagged necklace is an isomorphism. -/
theorem isIso_flankificationι {X : FlaggedNecklace.{u} r} (hX : X.IsFlanked) :
    IsIso X.flankificationι :=
  ⟨liftOfIsFlanked hX (𝟙 X), (cancel_mono X.flankificationι).1 (by simp), by simp⟩

theorem liftOfIsFlanked_comp {Z X Y : FlaggedNecklace.{u} r} (hZ : Z.IsFlanked) (φ : Z ⟶ X)
    (ψ : X ⟶ Y) : liftOfIsFlanked hZ (φ ≫ ψ) = liftOfIsFlanked hZ φ ≫ flankificationMap ψ :=
  (cancel_mono Y.flankificationι).1 (by simp)

variable (r) in
/-- **The flankification functor** into the flanked flagged necklaces. -/
def flankificationFunctor : FlaggedNecklace.{u} r ⥤ (flanked.{u} r).FullSubcategory where
  obj X := ⟨X.flankification, X.isFlanked_flankification⟩
  map φ := ObjectProperty.homMk (flankificationMap φ)
  map_id X := ObjectProperty.hom_ext _ (flankificationMap_id X)
  map_comp φ ψ := ObjectProperty.hom_ext _ (flankificationMap_comp φ ψ)

variable (r) in
/-- **Flanked flags are coreflective**, after the proof of Dugger–Spivak Lemma 4.5 and
Proposition 4.10; the adjunction is a strengthening. The flankification functor is right adjoint
to the inclusion of the flanked flagged necklaces. The counit is the inclusion `T^S ⟶ T`
(`flankificationAdjunction_counit_app`). -/
def flankificationAdjunction : (flanked.{u} r).ι ⊣ flankificationFunctor r :=
  Adjunction.mkOfHomEquiv
    { homEquiv Z X :=
        { toFun φ := ObjectProperty.homMk (liftOfIsFlanked Z.property φ)
          invFun ψ := ψ.hom ≫ X.flankificationι
          left_inv φ := liftOfIsFlanked_ι Z.property φ
          right_inv _ := ObjectProperty.hom_ext _
            ((cancel_mono X.flankificationι).1 (liftOfIsFlanked_ι Z.property _)) }
      homEquiv_naturality_left_symm f g := Category.assoc f.hom g.hom _
      homEquiv_naturality_right {Z _ _} f g :=
        ObjectProperty.hom_ext _ (liftOfIsFlanked_comp Z.property f g) }

@[simp]
theorem flankificationAdjunction_counit_app (X : FlaggedNecklace.{u} r) :
    (flankificationAdjunction r).counit.app X = X.flankificationι :=
  Category.id_comp _

/-- The adjunct of an arrow out of a flanked flagged necklace is its factorization through the
flankification. -/
theorem flankificationAdjunction_homEquiv_hom {Z : (flanked.{u} r).FullSubcategory}
    {X : FlaggedNecklace.{u} r} (φ : (flanked r).ι.obj Z ⟶ X) :
    ((flankificationAdjunction r).homEquiv Z X φ).hom = liftOfIsFlanked Z.property φ := by
  rw [flankificationAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

instance : Coreflective (flanked.{u} r).ι :=
  ⟨flankificationFunctor r, flankificationAdjunction r⟩

end FlaggedNecklace

end

end HigherToposTheory

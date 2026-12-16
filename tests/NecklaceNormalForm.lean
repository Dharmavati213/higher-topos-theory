import HigherToposTheory

/-!
Root-import regressions for the normal form of flanked necklaces and the contractibility of the
strict fibres of the necklace cocone (Dugger and Spivak, *Rigidification of quasi-categories*,
Proposition 4.7, Corollary 4.8 and Proposition 4.10). Run with
`lake env lean -DwarningAsError=true tests/NecklaceNormalForm.lean` after building the Book.

* **Control.** Over `P = Δ[2]`, pointed by `0` and `2`, the identity necklace with the single
  flag level `{0, 2}` represents the diagonal edge of `C[Δ[2]](0, 2)`. So does the edge
  `Δ[1] ⟶ Δ[2]` onto `{0, 2}` with the flag `{0, 1}`. The identity representative is not
  flanked, and it has no map to the edge over `Δ[2]`: such a map would factor the identity
  through a subcomplex omitting the vertex `1`. The edge maps to the identity representative, and
  it is flanked and totally nondegenerate, so it is the terminal object of the flanked part. This
  control is from the F1/F2 handoff by ochachacha on hub issue #1871.
* **Negative control.** The degenerate bead `Δ[2] ⟶ Δ[1]` with `0, 1, 2 ↦ 0, 1, 1` is not totally
  nondegenerate: it sends the bead to a degenerate simplex.
* **A small fibre.** The fibre of the diagonal edge is connected and has a weakly contractible
  nerve, by the main theorem.
* The premise of the HHR §6.2 square holds, and the printed comparison is a weak homotopy
  equivalence for every quasicategory.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open DoublyPointedSSet (realizedHomFunctor)
open SimplexCategory (subinterval)
open scoped Simplicial

universe u

namespace NecklaceNormalFormTests
noncomputable section

/-- The necklace `Δ[2]` with a single bead. -/
abbrev simplex : NecklaceShape.{u} :=
  NecklaceShape.bead 2 two_pos

/-- The necklace `Δ[1]` with a single bead. -/
abbrev edge : NecklaceShape.{u} :=
  NecklaceShape.bead 1 one_pos

/-- `Δ[2]`, pointed by its first and last vertices. -/
abbrev P : DoublyPointedSSet.{u} :=
  necklaceShape simplex

/-- The flag of length zero whose only level is the set of joints. -/
abbrev botFlag (T : NecklaceShape.{u}) : FlaggedNecklace.{u} 0 :=
  ⟨T, ⟨fun _ ↦ ⊥, fun _ _ _ ↦ le_rfl⟩⟩

/-- The edge `Δ[1] ⟶ Δ[2]` onto `{0, 2}`, as a vertex map. -/
def diagonal : NecklaceVertexMap edge.{u} simplex.{u} :=
  NecklaceVertexMap.toBead 2 two_pos
    ⟨fun i ↦ ⟨2 * i, by have := i.isLt; change (i : ℕ) < 2 at this; omega⟩,
      fun i j h ↦ by rw [Fin.le_def] at h ⊢; simp only; omega⟩ rfl rfl

theorem diagonal_apply (i : Fin (edge.{u}.dim + 1)) : (diagonal i : ℕ) = 2 * i :=
  rfl

/-- The joints of `Δ[2]` are `0` and `2`. -/
theorem isNecklaceJoint_simplex (k : ℕ) : IsNecklaceJoint simplex.{u}.beads k ↔ k = 0 ∨ k = 2 :=
  isNecklaceJoint_singleton_iff 2 k

/-- Both vertices of `Δ[1]` are joints. -/
theorem isNecklaceJoint_edge (k : Fin (edge.{u}.dim + 1)) : IsNecklaceJoint edge.{u}.beads k := by
  rw [show edge.{u}.beads = [1] from rfl, isNecklaceJoint_singleton_iff]
  have := k.isLt
  change (k : ℕ) < 2 at this
  omega

/-- The edge takes the joints of `Δ[1]` onto the joints of `Δ[2]`. -/
theorem jointSetsMap_diagonal_bot :
    jointSetsMap diagonal.{u} (⊥ : JointSets edge.{u}) = ⊥ := by
  ext x
  rw [jointSetsMap_carrier, JointSets.mem_bot_carrier, isNecklaceJoint_simplex]
  constructor
  · rintro ⟨i, -, rfl⟩
    have := i.isLt
    change (i : ℕ) < 2 at this
    rw [diagonal_apply]
    omega
  · intro hx
    have hx' : (x : ℕ) = 2 * ((x : ℕ) / 2) := by omega
    refine ⟨⟨(x : ℕ) / 2, by change _ < 2; omega⟩, isNecklaceJoint_edge _, Fin.ext ?_⟩
    rw [diagonal_apply]
    exact hx'.symm

/-- The edge as a morphism of flagged necklaces. -/
def diagonalHom : botFlag edge.{u} ⟶ botFlag simplex.{u} :=
  ⟨diagonal, fun _ ↦ jointSetsMap_diagonal_bot⟩

/-- The diagonal edge of `C[Δ[2]](0, 2)`, represented by the flag `{0, 2}` on `Δ[2]`. -/
abbrev z : (realizedHomFunctor.obj P.{u}) _⦋0⦌ :=
  (botFlag simplex).realizedSimplex

/-- The identity representative of the diagonal edge. -/
abbrev identityRep : FlaggedOver P.{u} 0 z where
  flagged := botFlag simplex
  arrow := 𝟙 _
  realizes := (ConcreteCategory.congr_hom
    (congrArg (fun f ↦ f.app (op ⦋0⦌)) (realizedHomFunctor.map_id (necklaceShape simplex))) _).trans
      rfl

/-- The edge representative of the diagonal edge. -/
abbrev edgeRep : FlaggedOver P.{u} 0 z where
  flagged := botFlag edge
  arrow := NecklaceVertexMap.toHom diagonal
  realizes := FlaggedNecklace.realizedHomFunctor_map_app_realizedSimplex diagonalHom

/-! ### The control -/

-- The identity representative is not flanked: the vertex `1` is not in its last level.
example : ¬ identityRep.{u}.flagged.IsFlanked := by
  rintro ⟨-, h⟩
  have h₁ : (1 : Fin 3) ∈ (identityRep.{u}.flagged.flag (Fin.last 0)).carrier := by
    rw [h]
    exact Set.mem_univ _
  change IsNecklaceJoint simplex.{u}.beads 1 at h₁
  rw [isNecklaceJoint_simplex] at h₁
  omega

-- The edge representative is flanked.
theorem isFlanked_edgeRep : edgeRep.{u}.flagged.IsFlanked :=
  ⟨rfl, JointSets.ext (Set.eq_univ_of_forall fun k ↦ isNecklaceJoint_edge k)⟩

-- **No map from the identity representative to the edge over `Δ[2]`.**
example : IsEmpty (identityRep.{u} ⟶ edgeRep) := by
  refine ⟨fun f ↦ ?_⟩
  let φ : NecklaceVertexMap simplex.{u} edge.{u} := f.hom.vertexMap
  have hw : NecklaceVertexMap.toHom (diagonal.comp φ) = 𝟙 (necklaceShape simplex) :=
    (NecklaceVertexMap.toHom_comp _ _).trans f.w
  have hw' : diagonal.comp φ = NecklaceVertexMap.id simplex := by
    have := congrArg NecklaceVertexMap.ofHom hw
    rwa [NecklaceVertexMap.ofHom_toHom, NecklaceVertexMap.ofHom_id] at this
  have h := congrArg Fin.val (DFunLike.congr_fun hw' ⟨1, by decide⟩)
  rw [NecklaceVertexMap.comp_apply, NecklaceVertexMap.id_apply, diagonal_apply] at h
  have h' : 2 * (φ ⟨1, by decide⟩ : ℕ) = 1 := h
  omega

-- The edge maps to the identity representative.
example : Nonempty (edgeRep.{u} ⟶ identityRep) :=
  ⟨⟨diagonalHom, Category.comp_id _⟩⟩

-- The edge representative is totally nondegenerate: its bead goes to the edge `{0, 2}`.
theorem isTotallyNondegenerate_edgeRep : IsTotallyNondegenerate edgeRep.{u}.arrow.hom := by
  intro c m hm hb hpos hc hd
  have hm' : c + m ≤ 1 := hm
  obtain rfl : c = 0 := by omega
  obtain rfl : m = 1 := by omega
  refine nonDegenerate_of_app_apply (necklaceSubcomplex simplex.{u}.beads).ι ?_
  change stdSimplex.objEquiv.symm
    (subinterval 0 1 hm ≫ SimplexCategory.mkHom diagonal.toOrderHom) ∈ _
  rw [stdSimplex.objEquiv_symm_mem_nonDegenerate_iff_mono, SimplexCategory.mono_iff_injective]
  intro i j hij
  have := congrArg Fin.val hij
  change (diagonal ((subinterval 0 1 hm).toOrderHom i) : ℕ) =
    (diagonal ((subinterval 0 1 hm).toOrderHom j) : ℕ) at this
  rw [diagonal_apply, diagonal_apply, subinterval_apply, subinterval_apply] at this
  exact Fin.ext (by omega)

-- So every flanked representative has at most one map to the edge representative.
example (Y : FlaggedOver P.{u} 0 z) (hY : Y.flagged.IsFlanked) : Subsingleton (Y ⟶ edgeRep) :=
  ⟨FlaggedOver.hom_ext_of_isTotallyNondegenerate hY isFlanked_edgeRep
    isTotallyNondegenerate_edgeRep⟩

-- In fact the edge representative is the terminal object of the flanked part.
example :
    IsTerminal (⟨edgeRep, isFlanked_edgeRep⟩ : (FlaggedOver.flanked P.{u} 0 z).FullSubcategory) :=
  FlaggedOver.isTerminalOfIsTotallyNondegenerate isTotallyNondegenerate_edgeRep

-- The flankification of the identity representative maps to it.
example : Nonempty (identityRep.{u}.flankification ⟶ edgeRep) :=
  FlaggedOver.nonempty_hom_of_isTotallyNondegenerate_of_isFlanked isFlanked_edgeRep
    isTotallyNondegenerate_edgeRep identityRep.isFlanked_flankification

/-! ### Negative control: a degenerate bead -/

/-- The degeneracy `Δ[2] ⟶ Δ[1]` with `0, 1, 2 ↦ 0, 1, 1`, as a vertex map. -/
def collapse : NecklaceVertexMap simplex.{u} edge.{u} :=
  NecklaceVertexMap.toBead 1 one_pos
    ⟨fun i ↦ ⟨min i 1, by omega⟩, fun i j h ↦ by rw [Fin.le_def] at h ⊢; simp only; omega⟩ rfl rfl

-- The bead of `Δ[2]` goes to a degenerate simplex, so the map is not totally nondegenerate.
example : ¬ IsTotallyNondegenerate (NecklaceVertexMap.toHom collapse.{u}).hom := by
  intro h
  have h₂ := (nonDegenerate_iff_of_mono (necklaceSubcomplex edge.{u}.beads).ι _).2
    (h 0 2 le_rfl (inNecklaceBead_singleton 2 0 2 le_rfl) two_pos
      ((isNecklaceJoint_simplex 0).2 (.inl rfl)) ((isNecklaceJoint_simplex 2).2 (.inr rfl)))
  change stdSimplex.objEquiv.symm
    (subinterval 0 2 le_rfl ≫ SimplexCategory.mkHom collapse.toOrderHom) ∈ _ at h₂
  rw [stdSimplex.objEquiv_symm_mem_nonDegenerate_iff_mono,
    SimplexCategory.mono_iff_injective] at h₂
  -- The vertices `1` and `2` of the bead both go to `1`.
  have := congrArg Fin.val (@h₂ 1 2 (Fin.ext rfl))
  exact absurd this (by decide)

/-! ### A small fibre -/

-- The fibre of the diagonal edge is connected.
example : IsConnected (FlaggedOver P.{u} 0 z) :=
  FlaggedOver.isConnected P z

-- Its flanked part has a terminal object.
example : ∃ t : (FlaggedOver.flanked P.{u} 0 z).FullSubcategory, Nonempty (IsTerminal t) :=
  FlaggedOver.exists_isTerminal_flanked P 0 z

-- It has a weakly contractible nerve.
example : IsWeaklyContractible (nerve (FlaggedOver P.{u} 0 z)) :=
  FlaggedOver.isWeaklyContractible_nerve P 0 z

-- So has the strict fibre of the necklace cocone over the diagonal edge.
example : IsWeaklyContractible
    (nerve (ComparisonFiber (shapedOverCocone necklaceShape P.{u}) (yonedaEquiv.symm z))) :=
  necklaceStrictFibersContractible _ _ _

/-! ### The premise and the printed comparison -/

example : NecklaceStrictFibersContractible.{u} :=
  necklaceStrictFibersContractible

example {S : SSet.{u}} [S.Quasicategory] (s t : S _⦋0⦌) :
    simplicialGeometricWeakEquivalences (rightMappingComparison s t) :=
  simplicialGeometricWeakEquivalences_rightMappingComparison s t

-- The hypothesis `H` on all quasicategories holds unconditionally.
example : ∀ (S : SSet.{u}) [S.Quasicategory] (a b : S _⦋0⦌),
    simplicialGeometricWeakEquivalences (rightMappingComparison a b) :=
  necklaceStrictFibersContractible.forall_simplicialGeometricWeakEquivalences_rightMappingComparison

end

end NecklaceNormalFormTests

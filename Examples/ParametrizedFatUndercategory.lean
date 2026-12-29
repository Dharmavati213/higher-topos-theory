import HigherToposTheory.Chapter4.ParametrizedFatUndercategoryFiber

/-! The fixed diagram selects the top of the interval over the first base
vertex. It cannot have a cone to the bottom over that vertex. Over the second
base vertex its fiber is empty, so a cone to the bottom exists. -/

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.ParametrizedFatUndercategory
open scoped Simplicial

namespace ParametrizedFatUndercategoryTests

noncomputable section

private abbrev I : SSet.{1} := Δ[1]
private abbrev point : SSet.{1} := Δ[0]
private def vertex (i : Fin 2) : point ⟶ I := SSet.const (stdSimplex.obj₀Equiv.symm i)
private abbrev probe (i : Fin 2) : Over I := Over.mk (vertex i)
private abbrev targetObject : Over I := Over.mk (fst I I)
private def target (i j : Fin 2) : probe i ⟶ targetObject :=
  Over.homMk (lift (vertex i) (vertex j)) (by simp)
private abbrev p := target 0 1

open RelativeFatJoin (pairs first second cylinder cylinderOver inlOver inrOver middle middleOver)

private def pairAtZero : point ⟶ pairs (probe 0) (probe 0) :=
  pullback.lift (𝟙 _) (𝟙 _) rfl

@[reassoc]
private theorem pairAtZero_first : pairAtZero ≫ first (probe 0) (probe 0) = 𝟙 point :=
  pullback.lift_fst _ _ _

@[reassoc]
private theorem pairAtZero_second : pairAtZero ≫ second (probe 0) (probe 0) = 𝟙 point :=
  pullback.lift_snd _ _ _

private def fiberEdge : I ⟶ cylinder (probe 0) (probe 0) :=
  lift (stdSimplex.isTerminalObj₀.from I ≫ pairAtZero) (𝟙 I)

private theorem edge_zero : stdSimplex.δ (1 : Fin 2) ≫ fiberEdge = pairAtZero ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [fiberEdge, ← Category.assoc]
    simp
  · simp [fiberEdge, stdSimplex.δ_one_eq_const, SSet.comp_const]

private theorem edge_one : stdSimplex.δ (0 : Fin 2) ≫ fiberEdge = pairAtZero ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [fiberEdge, ← Category.assoc]
    simp
  · simp [fiberEdge, stdSimplex.δ_zero_eq_const, SSet.comp_const]

private theorem noBackward (e : I ⟶ I)
    (h₀ : stdSimplex.δ (1 : Fin 2) ≫ e = stdSimplex.δ (0 : Fin 2))
    (h₁ : stdSimplex.δ (0 : Fin 2) ≫ e = stdSimplex.δ (1 : Fin 2)) : False := by
  let g := stdSimplex.preimage e
  have hg : stdSimplex.map g = e := stdSimplex.map_preimage e
  have g₀ : SimplexCategory.δ (1 : Fin 2) ≫ g = SimplexCategory.δ (0 : Fin 2) :=
    stdSimplex.{1}.map_injective (by rw [Functor.map_comp, hg]; exact h₀)
  have g₁ : SimplexCategory.δ (0 : Fin 2) ≫ g = SimplexCategory.δ (1 : Fin 2) :=
    stdSimplex.{1}.map_injective (by rw [Functor.map_comp, hg]; exact h₁)
  have zero : g.toOrderHom 0 = 1 := congrArg (fun i : ⦋0⦌ ⟶ ⦋1⦌ ↦ i.toOrderHom 0) g₀
  have one : g.toOrderHom 1 = 0 := congrArg (fun i : ⦋0⦌ ⟶ ⦋1⦌ ↦ i.toOrderHom 0) g₁
  have hmono := g.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  rw [zero, one] at hmono
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hmono

example : ¬ ∃ a : probe 0 ⟶ obj p, a ≫ projection p = target 0 0 := by
  rintro ⟨a, ha⟩
  let d := extend p a
  let e := fiberEdge ≫ middle (probe 0) (probe 0) ≫ d.left ≫ snd I I
  have hLeft : RelativeFatJoin.inl (probe 0) (probe 0) ≫ d.left = p.left := by
    simpa only [Over.comp_left, RelativeFatJoin.inlOver_left] using congrArg (·.left) (inl_extend p a)
  have hRight : RelativeFatJoin.inr (probe 0) (probe 0) ≫ d.left = (target 0 0).left := by
    simpa only [Over.comp_left, RelativeFatJoin.inrOver_left] using
      congrArg (·.left) ((inr_extend p a).trans ha)
  apply noBackward e
  · dsimp only [e]
    rw [← Category.assoc, edge_zero, Category.assoc, RelativeFatJoin.ι₀_middle_assoc, reassoc_of% hLeft]
    rw [pairAtZero_first_assoc]
    simp [target, vertex, stdSimplex.δ_zero_eq_const]
  · dsimp only [e]
    rw [← Category.assoc, edge_one, Category.assoc, RelativeFatJoin.ι₁_middle_assoc, reassoc_of% hRight]
    rw [pairAtZero_second_assoc]
    simp [target, vertex, stdSimplex.δ_one_eq_const]

private theorem noPairs (n : SimplexCategoryᵒᵖ) (z : (pairs (probe 0) (probe 1)).obj n) : False := by
  let w := (pairs (probe 0) (probe 1)).map (SimplexCategory.const ⦋0⦌ n.unop 0).op z
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (pullback.condition (f := vertex 0) (g := vertex 1)) (op ⦋0⦌)) w
  have h' := congrArg stdSimplex.obj₀Equiv h
  change (0 : Fin 2) = 1 at h'
  exact (by decide : (0 : Fin 2) ≠ 1) h'

private def emptyCylinderMap : cylinderOver (probe 0) (probe 1) ⟶ targetObject :=
  Over.homMk
    { app := fun n => ↾fun z => (noPairs n z.1).elim
      naturality := by intro n m f; ext z; exact (noPairs _ z.1).elim }
    (by ext n z; exact (noPairs n z.1).elim)

example : ∃ a : probe 1 ⟶ obj p, a ≫ projection p = target 1 0 := by
  let d := RelativeFatJoin.descOver (probe 0) (probe 1) p emptyCylinderMap (target 1 0)
    (by ext n z; exact (noPairs n z).elim) (by ext n z; exact (noPairs n z).elim)
  let wrapped : { d' : RelativeFatJoin.obj (probe 0) (probe 1) ⟶ targetObject //
      inlOver (probe 0) (probe 1) ≫ d' = p } := ⟨d, by simp [d]⟩
  let a := (homEquiv p (probe 1)).symm wrapped
  have eq : extend p a = d := by
    have h := congrArg Subtype.val ((homEquiv p (probe 1)).apply_symm_apply wrapped)
    rw [homEquiv_apply_val] at h
    exact h
  refine ⟨a, ?_⟩
  rw [← inr_extend, eq]
  simp [d]

end

end ParametrizedFatUndercategoryTests

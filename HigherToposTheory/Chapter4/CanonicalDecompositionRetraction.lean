module

public import HigherToposTheory.Chapter4.CategoryOfSimplicesComma
public import HigherToposTheory.Chapter4.DiagramDecomposition

/-!
# The retraction of the simplex-category decomposition

[HTT Lemma 4.2.3.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=272)
(printed p. 254) gives a retraction of the prefix inclusion for the diagram of
all standard simplices of `K` over `K`. We compare the general decomposition
of that diagram with the cut model in `DiagramDecompositionRetraction`.
The comparison keeps the cut, interprets the lift at the first suffix object
as an ordinal map, and commutes with both blocks of each simplicial operator.
It carries the two inclusions to the prefix and Book suffix of the cut model.
The latter identifies the retraction's restriction with the last-vertex map
used in the proof of HTT Proposition 4.2.3.14.
-/

public section

open CategoryTheory Opposite SimplexCategory
open scoped Simplicial
open HigherToposTheory.DiagramDecompositionRetraction.Assembly
  (KF Shape BlockOperator CutSimplex MixedSimplex SimplexOver fromBookSimplices
    toBookSimplices reindex)

namespace HigherToposTheory.DiagramDecomposition

universe u

noncomputable section

/-- The actual diagram of the Book category of simplices in the slice over `K`. -/
abbrev simplexDiagram (K : SSet.{u}) : CategoryOfSimplices K ⥤ Over K :=
  inducedFunctor _

private def chainEquiv (K : SSet.{u}) (l : ℕ) :
    ComposableArrows (CategoryOfSimplices K) l ≃ ComposableArrows (SimplexOver K) l where
  toFun c := c ⋙ CategoryOfSimplices.toComma K
  invFun c := c ⋙ CategoryOfSimplices.fromComma K
  left_inv c := by
    change c ⋙ (fromBookSimplices K ⋙ toBookSimplices K) = c
    rw [DiagramDecompositionRetraction.Assembly.fromBook_toBook, Functor.comp_id]
  right_inv c := by
    change c ⋙ (toBookSimplices K ⋙ fromBookSimplices K) = c
    rw [DiagramDecompositionRetraction.Assembly.toBook_fromBook, Functor.comp_id]

/-- In a mixed cut, identify the lift into the first standard simplex with its
ordinal map and the actual suffix with its costructured-arrow chain. -/
def canonicalMixedEquiv (K : SSet.{u}) (k l : ℕ) :
    MixedData (simplexDiagram K) k l ≃ MixedSimplex K k l :=
  (show MixedData (simplexDiagram K) k l ≃
      Σ c : ComposableArrows (CategoryOfSimplices K) l, (Δ[(c.obj 0).dim] : SSet.{u}) _⦋k⦌ from
    ⟨fun x ↦ ⟨x.chain, x.lift⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans
    ((Equiv.sigmaCongr
      (β₂ := fun c : ComposableArrows (SimplexOver K) l ↦ ⦋k⦌ ⟶ (c.obj 0).left)
      (chainEquiv K l) (fun _ ↦ SSet.stdSimplex.objEquiv)).trans
      (show (Σ c : ComposableArrows (SimplexOver K) l, ⦋k⦌ ⟶ (c.obj 0).left) ≃
          MixedSimplex K k l from
        ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.suffix, x.prefixLift⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩))

theorem canonicalMixedEquiv_apply {K : SSet.{u}} {k l : ℕ}
    (x : MixedData (simplexDiagram K) k l) :
    canonicalMixedEquiv K k l x =
      ⟨x.chain ⋙ CategoryOfSimplices.toComma K, SSet.stdSimplex.objEquiv x.lift⟩ := by rfl

/-- The two models have equivalent data at every cut. -/
private def canonicalDataEquiv (K : SSet.{u}) (s : Shape) :
    CutData (simplexDiagram K) s ≃ DiagramDecompositionRetraction.Assembly.CutData K s := by
  cases s with
  | leftOnly _ => exact SSet.yonedaEquiv.symm
  | rightOnly l => exact chainEquiv K l
  | mixed k l => exact canonicalMixedEquiv K k l

private theorem canonicalMixedEquiv_base {K : SSet.{u}} {k l : ℕ}
    (x : MixedData (simplexDiagram K) k l) :
    SSet.yonedaEquiv.symm x.base = (canonicalMixedEquiv K k l x).prefixSimplex := by
  change SSet.yonedaEquiv.symm ((x.chain.obj 0).simplex.app _ x.lift) =
    SSet.stdSimplex.map (SSet.stdSimplex.objEquiv x.lift) ≫ (x.chain.obj 0).simplex
  rw [← SSet.yonedaEquiv_symm_comp]
  congr 1

private theorem canonicalMixedEquiv_restrict {K : SSet.{u}} {k l k' l' : ℕ}
    (x : MixedData (simplexDiagram K) k l) (a : Fin (k' + 1) →o Fin (k + 1))
    (β : Fin (l' + 1) →o Fin (l + 1)) :
    canonicalMixedEquiv K k' l' (x.restrict a β) =
      (canonicalMixedEquiv K k l x).restrict (mkHom a) β := by
  let f := x.chain.map (homOfLE (Fin.zero_le (β 0)))
  let g : ⦋(x.chain.obj 0).dim⦌ ⟶ ⦋(x.chain.obj (β 0)).dim⦌ :=
    ((CategoryOfSimplices.toComma K).map f).left
  change MixedSimplex.mk (reindex x.chain β ⋙ CategoryOfSimplices.toComma K)
      (SSet.stdSimplex.objEquiv (f.hom.left.app _
        ((Δ[(x.chain.obj 0).dim] : SSet.{u}).map (mkHom a).op x.lift))) =
    MixedSimplex.mk (reindex x.chain β ⋙ CategoryOfSimplices.toComma K)
      (mkHom a ≫ SSet.stdSimplex.objEquiv x.lift ≫ g)
  apply congrArg (MixedSimplex.mk (reindex x.chain β ⋙ CategoryOfSimplices.toComma K))
  have hg : SSet.stdSimplex.map g = f.hom.left :=
    CategoryOfSimplices.stdSimplex_map_toComma_map_left f
  change SSet.stdSimplex.objEquiv (n := ⦋(x.chain.obj (β 0)).dim⦌)
      (f.hom.left.app _ ((Δ[(x.chain.obj 0).dim] : SSet.{u}).map (mkHom a).op x.lift)) =
    mkHom a ≫ SSet.stdSimplex.objEquiv x.lift ≫ g
  rw [← hg]
  rfl

private theorem canonicalDataEquiv_comm {K : SSet.{u}} {s t : Shape}
    (f : BlockOperator s t) (x : CutData (simplexDiagram K) t) :
    canonicalDataEquiv K s (cutAct f x) = f.act (canonicalDataEquiv K t x) := by
  cases s <;> cases t
  · exact (SSet.yonedaEquiv_symm_naturality_left _ _).symm
  · exact (f.front 0).elim0
  · exact (SSet.yonedaEquiv_symm_naturality_left _ _).symm.trans
      (congrArg (SSet.stdSimplex.map _ ≫ ·) (canonicalMixedEquiv_base x))
  · exact (f.back 0).elim0
  · rfl
  · rfl
  · exact (f.back 0).elim0
  · exact (f.front 0).elim0
  · exact canonicalMixedEquiv_restrict x f.front f.back

private def canonicalSimplexEquiv (K : SSet.{u}) (n : ℕ) :
    (cutFamily (simplexDiagram K)).Simplex n ≃ CutSimplex K n where
  toFun x := ⟨x.shape, x.size, canonicalDataEquiv K x.shape x.data⟩
  invFun x := ⟨x.shape, x.size, (canonicalDataEquiv K x.shape).symm x.data⟩
  left_inv := by
    rintro ⟨s, h, d⟩
    exact congrArg (CutFamily.Simplex.mk s h) ((canonicalDataEquiv K s).symm_apply_apply d)
  right_inv := by
    rintro ⟨s, h, d⟩
    exact congrArg (CutSimplex.mk s h) ((canonicalDataEquiv K s).apply_symm_apply d)

/-- The actual general decomposition of the simplex diagram agrees with the
canonical cut construction on all simplices. -/
def canonicalDecompositionIso (K : SSet.{u}) :
    decompositionSSet (simplexDiagram K) ≅ KF K :=
  NatIso.ofComponents (F := decompositionSSet (simplexDiagram K)) (G := KF K)
    (fun n ↦ (canonicalSimplexEquiv K n.unop.len).toIso)
    (fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      congrArg (CutSimplex.mk _ _) (canonicalDataEquiv_comm _ x.data))

/-- On a mixed simplex the comparison keeps the cut and converts exactly the chain and lift. -/
theorem canonicalDecompositionIso_hom_mixed {K : SSet.{u}} {k l n : ℕ}
    (h : (Shape.mixed k l).total = n + 1) (x : MixedData (simplexDiagram K) k l) :
    (canonicalDecompositionIso K).hom.app (op ⦋n⦌) ⟨.mixed k l, h, x⟩ =
      ⟨.mixed k l, h, canonicalMixedEquiv K k l x⟩ := by rfl

theorem prefixInclusion_canonicalDecompositionIso (K : SSet.{u}) :
    prefixInclusion (simplexDiagram K) ≫ (canonicalDecompositionIso K).hom =
      DiagramDecompositionRetraction.Assembly.kfIncludePrefix K := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  rfl

theorem nerveInclusion_canonicalDecompositionIso (K : SSet.{u}) :
    nerveInclusion (simplexDiagram K) ≫ (canonicalDecompositionIso K).hom =
      DiagramDecompositionRetraction.Assembly.kfIncludeBookSuffix K := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  rfl

/-- The retraction in HTT Lemma 4.2.3.13 on the general decomposition. -/
@[expose] def simplexDecompositionRetraction (K : SSet.{u}) :
    decompositionSSet (simplexDiagram K) ⟶ K :=
  (canonicalDecompositionIso K).hom ≫ DiagramDecompositionRetraction.Assembly.kfEvaluation K

@[reassoc (attr := simp)]
theorem prefixInclusion_simplexDecompositionRetraction (K : SSet.{u}) :
    prefixInclusion (simplexDiagram K) ≫ simplexDecompositionRetraction K = 𝟙 K := by
  rw [simplexDecompositionRetraction, ← Category.assoc, prefixInclusion_canonicalDecompositionIso]
  exact DiagramDecompositionRetraction.Assembly.kfIncludePrefix_evaluation K

@[reassoc]
theorem nerveInclusion_simplexDecompositionRetraction (K : SSet.{u}) :
    nerveInclusion (simplexDiagram K) ≫ simplexDecompositionRetraction K =
      categoryOfSimplicesLastVertex K := by
  rw [simplexDecompositionRetraction, ← Category.assoc, nerveInclusion_canonicalDecompositionIso]
  exact DiagramDecompositionRetraction.Assembly.kfIncludeBookSuffix_evaluation K

end

end HigherToposTheory.DiagramDecomposition

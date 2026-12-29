module

public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory

/-!
# Cofinality of the opposite semisimplex inclusion

[HTT Lemma 6.5.3.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=694),
April 2017, printed p. 676. A simplex over `[n]` is enlarged by prepending
a vertex over `0`. The original word and the constant word `[0] → [n]`
both include in this enlargement, naturally in injective restrictions.
This contracts the nerve of the costructured-arrow category. Its opposite
is equivalent to the structured-arrow category for the opposite inclusion.
-/

@[expose] public section

open CategoryTheory Opposite SemiSimplexCategory
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- Monotone maps into `[n]` and the injective maps between them over `[n]`. -/
abbrev SemiSimplexOver (n : SimplexCategory) :=
  CostructuredArrow SemiSimplexCategory.toSimplexCategory n

namespace SemiSimplexOver

variable {n : SimplexCategory}

/-- The smallest vertex of `[n]` as a word of length one. -/
def minimumWord (n : SimplexCategory) : SemiSimplexOver n :=
  .mk (Y := ⦋0⦌ₛ) (SimplexCategory.const ⦋0⦌ n 0)

/-- Prepend `0` to the ordinary monotone word. -/
def prependWord (x : SemiSimplexOver n) :
    ⦋x.left.len + 1⦌ ⟶ n :=
  SimplexCategory.mkHom
    { toFun := Fin.cases 0 x.hom.toOrderHom
      monotone' := by
        intro i j
        refine Fin.cases ?_ (fun a => ?_) i
        · intro _
          exact Fin.zero_le _
        · refine Fin.cases ?_ (fun b => ?_) j
          · intro h
            simp at h
          · intro h
            exact x.hom.toOrderHom.monotone (Fin.succ_le_succ_iff.mp h) }

/-- Extend an injective restriction by fixing the new minimum. -/
def prependEmbedding {x y : SemiSimplexOver n} (f : x ⟶ y) :
    ⦋x.left.len + 1⦌ₛ ⟶ ⦋y.left.len + 1⦌ₛ :=
  SemiSimplexCategory.homEquiv.symm
    (OrderEmbedding.ofStrictMono
      (Fin.cases 0 (fun i => (SemiSimplexCategory.homEquiv f.left i).succ)) (by
        intro i j
        refine Fin.cases ?_ (fun a => ?_) i
        · refine Fin.cases ?_ (fun _ => ?_) j
          · intro h
            simp at h
          · intro _
            exact Fin.succ_pos _
        · refine Fin.cases ?_ (fun b => ?_) j
          · intro h
            simp at h
          · intro h
            exact Fin.succ_lt_succ_iff.mpr
              ((SemiSimplexCategory.homEquiv f.left).strictMono (Fin.succ_lt_succ_iff.mp h))))

/-- Prepend a minimum vertex over `0`, and fix that vertex on maps. -/
def prependZero (n : SimplexCategory) : SemiSimplexOver n ⥤ SemiSimplexOver n where
  obj x := .mk (Y := ⦋x.left.len + 1⦌ₛ) (prependWord x)
  map f := CostructuredArrow.homMk (prependEmbedding f) (by
    ext i : 3
    refine Fin.cases rfl (fun j => ?_) i
    exact ConcreteCategory.congr_hom (CostructuredArrow.w f) j)
  map_id x := by
    apply CostructuredArrow.ext
    apply SemiSimplexCategory.hom_ext
    ext i
    exact Fin.cases rfl (fun _ => rfl) i
  map_comp f g := by
    apply CostructuredArrow.ext
    apply SemiSimplexCategory.hom_ext
    apply DFunLike.ext
    intro i
    simp only [CostructuredArrow.comp_left, CostructuredArrow.homMk_left,
      prependEmbedding, SemiSimplexCategory.homEquiv_comp, Equiv.apply_symm_apply]
    exact Fin.cases rfl (fun _ => rfl) i

@[simp]
theorem prependZero_obj_hom_zero (x : SemiSimplexOver n) :
    ((prependZero n).obj x).hom.toOrderHom 0 = 0 := rfl

@[simp]
theorem prependZero_obj_hom_succ (x : SemiSimplexOver n) (i : Fin (x.left.len + 1)) :
    ((prependZero n).obj x).hom.toOrderHom i.succ = x.hom.toOrderHom i := rfl

@[simp]
theorem prependZero_map_left_zero {x y : SemiSimplexOver n} (f : x ⟶ y) :
    SemiSimplexCategory.homEquiv ((prependZero n).map f).left 0 = 0 := rfl

@[simp]
theorem prependZero_map_left_succ {x y : SemiSimplexOver n} (f : x ⟶ y)
    (i : Fin (x.left.len + 1)) :
    SemiSimplexCategory.homEquiv ((prependZero n).map f).left i.succ =
      (SemiSimplexCategory.homEquiv f.left i).succ := rfl

/-- Include the original word at the successor vertices. -/
def inclusionToPrependZero (n : SimplexCategory) : 𝟭 (SemiSimplexOver n) ⟶ prependZero n where
  app x := CostructuredArrow.homMk (SemiSimplexCategory.homEquiv.symm (Fin.succOrderEmb _)) (by
    ext i : 3
    rfl)
  naturality x y f := by
    apply CostructuredArrow.ext
    apply SemiSimplexCategory.hom_ext
    apply DFunLike.ext
    intro i
    simp only [CostructuredArrow.comp_left, CostructuredArrow.homMk_left, Functor.id_map,
      SemiSimplexCategory.homEquiv_comp]
    rfl

/-- Include the constant word at the newly prepended vertex. -/
def minimumToPrependZero (n : SimplexCategory) :
    (Functor.const (SemiSimplexOver n)).obj (minimumWord n) ⟶ prependZero n where
  app x := CostructuredArrow.homMk (f := minimumWord n) (f' := (prependZero n).obj x)
    (SemiSimplexCategory.homEquiv.symm
      (OrderEmbedding.ofStrictMono (fun _ : Fin 1 => 0) (by
        intro i j hij
        exact False.elim (hij.ne (@Subsingleton.elim (Fin 1) inferInstance i j))))) (by
    ext i : 3
    rfl)
  naturality x y f := by
    apply CostructuredArrow.ext
    apply SemiSimplexCategory.hom_ext
    ext i
    rfl

/-- The two inclusions into the prepended word contract the nerve over `[n]`. -/
theorem isWeaklyContractible_nerve (n : SimplexCategory) :
    IsWeaklyContractible (nerve (SemiSimplexOver n)) :=
  isWeaklyContractible_nerve_of_zigzag_const (minimumWord n)
    ((Zigzag.of_hom (inclusionToPrependZero n)).trans
      (Zigzag.of_inv (minimumToPrependZero n)))

end SemiSimplexOver

/-- HTT Lemma 6.5.3.7. The inclusion of the opposite semisimplex nerve into
the opposite simplex nerve is cofinal. -/
theorem isCofinal_nerveMap_op_toSimplexCategory :
    IsCofinal (nerveMap SemiSimplexCategory.toSimplexCategory.op) := by
  apply (isCofinal_nerveMap_iff _).2
  intro d
  refine (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence
      (costructuredArrowOpEquivalence SemiSimplexCategory.toSimplexCategory d.unop).functor)).1 ?_
  exact (isWeaklyContractible_nerve_op_iff _).2
    (SemiSimplexOver.isWeaklyContractible_nerve d.unop)

/-- The same cofinality statement at the universe of the diagram, as in HTT
Variant 4.2.3.15. The two prepend-zero transformations contract the actual
lifted comma nerve by transport along categorical equivalences. -/
theorem isCofinal_nerveMap_asSmall_op_toSimplexCategory :
    IsCofinal (nerveMap
      (AsSmall.down ⋙ SemiSimplexCategory.toSimplexCategory.op ⋙ AsSmall.up :
        AsSmall.{u} SemiSimplexCategoryᵒᵖ ⥤ AsSmall.{u} SimplexCategoryᵒᵖ)) := by
  let F := SemiSimplexCategory.toSimplexCategory.op
  let down : AsSmall.{u} SemiSimplexCategoryᵒᵖ ⥤ SemiSimplexCategoryᵒᵖ := AsSmall.down
  let up : SimplexCategoryᵒᵖ ⥤ AsSmall.{u} SimplexCategoryᵒᵖ := AsSmall.up
  let : down.IsEquivalence := (AsSmall.equiv (C := SemiSimplexCategoryᵒᵖ)).isEquivalence_inverse
  let : up.IsEquivalence := (AsSmall.equiv (C := SimplexCategoryᵒᵖ)).isEquivalence_functor
  apply (isCofinal_nerveMap_iff (down ⋙ F ⋙ up)).2
  rintro ⟨d⟩
  let C := SemiSimplexOver d.unop
  let D := (StructuredArrow (up.obj d) (down ⋙ F ⋙ up))ᵒᵖ
  let e : C ≌ D := ((costructuredArrowOpEquivalence SemiSimplexCategory.toSimplexCategory d.unop).trans
    ((StructuredArrow.post d F up).asEquivalence.trans
      (StructuredArrow.pre (up.obj d) down (F ⋙ up)).asEquivalence.symm)).rightOp
  let lift : (C ⥤ C) ⥤ (D ⥤ D) := (Functor.whiskeringLeft D C C).obj e.inverse ⋙
    (Functor.whiskeringRight D C D).obj e.functor
  let c := SemiSimplexOver.minimumWord d.unop
  apply (isWeaklyContractible_nerve_op_iff (StructuredArrow (up.obj d) (down ⋙ F ⋙ up))).1
  refine isWeaklyContractible_nerve_of_zigzag_const (e.functor.obj c) ?_
  exact (Zigzag.of_inv e.counitIso.hom).trans <|
    (Zigzag.of_hom_inv (lift.map (SemiSimplexOver.inclusionToPrependZero d.unop))
      (lift.map (SemiSimplexOver.minimumToPrependZero d.unop))).trans <|
        Zigzag.of_hom (Functor.constComp D c e.functor).hom

end HigherToposTheory

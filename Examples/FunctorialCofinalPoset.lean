module

import HigherToposTheory.Chapter4.FunctorialCofinalPoset

/-! The cofinal poset approximation on the interval and its collapse to a point. -/

open CategoryTheory HigherToposTheory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.Examples.FunctorialCofinalPoset

noncomputable section

universe u

private abbrev interval := (Δ[1] : SSet.{u})
private abbrev point := (Δ[0] : SSet.{u})
private abbrev collapse : interval.{u} ⟶ point.{u} := stdSimplex.σ (0 : Fin 1)
private abbrev whole := CategoryOfSimplices.mk (𝟙 interval.{u})
private abbrev leftFace : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ (1 : Fin 2)
private abbrev rightFace : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ (0 : Fin 2)

private abbrev faceArrow := CategoryOfSimplices.restrictSimplexHom whole.{u} leftFace

private abbrev simplexCategoryEdge : CategoryOfSimplices (nerve (CategoryOfSimplices interval.{u})) :=
  CategoryOfSimplices.mk (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ faceArrow.{u}))

private abbrev simplexCategoryRight :=
  CategoryOfSimplices.restrictSimplex simplexCategoryEdge.{u} rightFace

private abbrev liftedEdgeSource :
    InjectiveSimplexCategory (nerve (CategoryOfSimplices interval.{u})) := ⟨simplexCategoryEdge.{u}⟩

private abbrev liftedEdgeTarget :
    InjectiveSimplexCategory (nerve (CategoryOfSimplices interval.{u})) := ⟨simplexCategoryRight.{u}⟩

private def liftedFace : liftedEdgeTarget.{u} ⟶ liftedEdgeSource.{u} :=
  ⟨CategoryOfSimplices.restrictSimplexHom simplexCategoryEdge.{u} rightFace, by
    change Mono (stdSimplex.fullyFaithful.{u}.preimage (stdSimplex.map rightFace))
    rw [Functor.FullyFaithful.preimage_map]
    exact inferInstanceAs (Mono (SimplexCategory.δ (0 : Fin 2)))⟩

private abbrev liftedEdge : (cofinalPosetShape interval.{u}) _⦋1⦌ :=
  ComposableArrows.mk₁ (liftedFace.{u}).op

private theorem liftedEdge_nonDegenerate :
    liftedEdge.{u} ∈ (cofinalPosetShape interval.{u}).nonDegenerate 1 := by
  rw [SSet.mem_nonDegenerate_iff_notMem_degenerate, SSet.degenerate_eq_iUnion_range_σ]
  rintro h
  obtain ⟨i, d, hd⟩ := Set.mem_iUnion.mp h
  have hi : i = 0 := Fin.eq_zero (i : Fin 1)
  subst i
  have h : (liftedEdge.{u}).obj 0 = (liftedEdge.{u}).obj 1 := by
    rw [← hd]
    rfl
  have hdim := congrArg (fun p ↦ p.unop.dim) h
  exact (by decide : (1 : ℕ) ≠ 0) hdim

private abbrev edgeFace : cofinalPoset interval.{u} :=
  SSet.N.mk liftedEdge.{u} liftedEdge_nonDegenerate.{u}

private abbrev initialFace : cofinalPoset interval.{u} :=
  SSet.N.mk (ComposableArrows.mk₀ (op liftedEdgeSource.{u}))
    (by rw [SSet.nonDegenerate_zero]; exact Set.mem_univ _)

private def facePosetEdge : (nerve (cofinalPoset interval.{u})) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE (show initialFace.{u} ≤ edgeFace.{u} from by
    have hm : Mono leftFace := inferInstanceAs (Mono (SimplexCategory.δ (1 : Fin 2)))
    exact SSet.N.le_iff_exists_mono.mpr ⟨leftFace, hm, ComposableArrows.ext₀ rfl⟩))

private theorem faceLastVertexAtVertex {X : SSet.{u}} [X.Nonsingular] (x : X _⦋0⦌) :
    (nonsingularFaceLastVertex X).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (SSet.N.mk x (by rw [SSet.nonDegenerate_zero]; exact Set.mem_univ _))) = x := by
  let p := SSet.N.mk x (by rw [SSet.nonDegenerate_zero]; exact Set.mem_univ _)
  let c := ComposableArrows.mk₀ ((nonsingularFaceFunctor X).obj p)
  change (categoryOfSimplicesLastVertex X).app (op ⦋0⦌)
    ((nerveMap (nonsingularFaceFunctor X)).app (op ⦋0⦌) (ComposableArrows.mk₀ p)) = x
  rw [nerveMap_app_mk₀]
  change (categoryOfSimplicesLastVertex X).app (op ⦋0⦌) c = x
  rw [categoryOfSimplicesLastVertex_app, CategoryOfSimplices.lastVertexSimplex]
  have h : SimplexCategory.mkHom (CategoryOfSimplices.chainLastVertices c) = 𝟙 ⦋0⦌ := by
    ext i : 3
    apply Subsingleton.elim (α := Fin 1)
  rw [h]
  change SSet.yonedaEquiv (SSet.stdSimplex.{u}.map (𝟙 ⦋0⦌) ≫ SSet.yonedaEquiv.symm x) = x
  have hid : SSet.stdSimplex.{u}.map (𝟙 ⦋0⦌) = 𝟙 point.{u} :=
    SSet.stdSimplex.{u}.map_id ⦋0⦌
  rw [hid, Category.id_comp, Equiv.apply_symm_apply]

private theorem lastVertexAtVertex {X : SSet.{u}} (x : CategoryOfSimplices X) :
    (categoryOfSimplicesLastVertex X).app (op ⦋0⦌) (ComposableArrows.mk₀ x) =
      X.map (SimplexCategory.const ⦋0⦌ ⦋x.dim⦌ (Fin.last _)).op (SSet.yonedaEquiv x.simplex) := by
  have h := categoryOfSimplicesLastVertex_app_vertex X 0 (ComposableArrows.mk₀ x) 0
  have h₀ : SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 _ := by
    ext i : 3
    apply Subsingleton.elim (α := Fin 1)
  have hid : X.map (𝟙 ⦋0⦌).op = 𝟙 (X.obj (op ⦋0⦌)) := X.map_id _
  simp only [h₀, hid, ConcreteCategory.id_apply] at h
  exact h

/-- The actual composite at a vertex can be computed by taking the first
object of the represented chain and then the last vertex of that simplex. -/
private theorem approximationAtVertex (p :
    (InjectiveSimplexCategory (nerve (CategoryOfSimplices interval.{u})))ᵒᵖ) :
    (cofinalPosetToSSet interval.{u}).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (SSet.N.mk (ComposableArrows.mk₀ p)
        (by rw [SSet.nonDegenerate_zero]; exact Set.mem_univ _))) =
    let x := (SSet.yonedaEquiv p.unop.obj.simplex :
      ComposableArrows (CategoryOfSimplices interval.{u}) p.unop.dim).obj 0
    interval.{u}.map (SimplexCategory.const ⦋0⦌ ⦋x.dim⦌ (Fin.last _)).op
      (SSet.yonedaEquiv x.simplex) := by
  let W := cofinalPosetShape interval.{u}
  let x : W _⦋0⦌ := ComposableArrows.mk₀ p
  let xFace := SSet.N.mk x (by rw [SSet.nonDegenerate_zero]; exact Set.mem_univ _)
  let b := wideSubcategoryInclusion (injectiveSimplexMaps (nerve (CategoryOfSimplices interval.{u})))
  let p₀ := simplexCategoryFirstVertex (CategoryOfSimplices interval.{u})
  change (categoryOfSimplicesLastVertex interval.{u}).app (op ⦋0⦌)
    ((nerveMap p₀).app (op ⦋0⦌)
      ((nerveMap b.op).app (op ⦋0⦌)
        ((nonsingularFaceLastVertex W).app (op ⦋0⦌) (ComposableArrows.mk₀ xFace)))) = _
  have hx : (nonsingularFaceLastVertex W).app (op ⦋0⦌) (ComposableArrows.mk₀ xFace) = x :=
    faceLastVertexAtVertex x
  rw [hx]
  change (categoryOfSimplicesLastVertex interval.{u}).app (op ⦋0⦌)
    ((nerveMap p₀).app (op ⦋0⦌) ((nerveMap b.op).app (op ⦋0⦌) (ComposableArrows.mk₀ p))) = _
  rw [nerveMap_app_mk₀, nerveMap_app_mk₀]
  change (categoryOfSimplicesLastVertex interval.{u}).app (op ⦋0⦌)
    (ComposableArrows.mk₀ ((simplexCategoryFirstVertex _).obj (op p.unop.obj))) = _
  rw [simplexCategoryFirstVertex_obj]
  exact lastVertexAtVertex _

/-- The vertex represented by the whole interval chain maps to its first
object, the simplex at the left endpoint of the original interval. -/
example :
    (cofinalPosetToSSet interval.{u}).app (op ⦋0⦌) (ComposableArrows.mk₀ initialFace.{u}) =
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) : point.{u} ⟶ interval.{u}) := by
  rw [approximationAtVertex]
  change interval.{u}.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1)).op
    (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ 𝟙 interval.{u})) = _
  have h₀ : SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 _ := by
    ext i : 3
    apply Subsingleton.elim (α := Fin 1)
  have hid : SSet.stdSimplex.{u}.map (𝟙 ⦋0⦌) = 𝟙 point.{u} :=
    SSet.stdSimplex.{u}.map_id ⦋0⦌
  rw [SSet.yonedaEquiv_naturality, h₀, hid, Category.id_comp, Category.comp_id]

/-- Collapsing the interval preserves the chosen nondegenerate face at the
iterated shape. Its dimension stays one. -/
example : ((cofinalPosetFunctor.map collapse.{u}) edgeFace.{u}).dim = 1 := rfl

/-- At the original interval the same collapse sends the actual identity
edge to the degeneracy of the unique vertex of the point. -/
example : collapse.{u}.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 interval.{u})) =
    point.{u}.σ (0 : Fin 1) (SSet.yonedaEquiv (𝟙 point.{u})) := by
  rw [← SSet.yonedaEquiv_comp, Category.id_comp]
  change SSet.yonedaEquiv collapse.{u} =
    point.{u}.map (SimplexCategory.σ (0 : Fin 1)).op (SSet.yonedaEquiv (𝟙 point.{u}))
  rw [SSet.yonedaEquiv_naturality, Category.comp_id]
  rfl

/-- The actual approximation of the collapsed face chain has the corresponding
collapsed image under the cofinal map. -/
example :
    (cofinalPosetToSSet point.{u}).app (op ⦋1⦌)
      ((cofinalPosetNerveFunctor.map collapse.{u}).app (op ⦋1⦌) facePosetEdge.{u}) =
    collapse.{u}.app (op ⦋1⦌) ((cofinalPosetToSSet interval.{u}).app (op ⦋1⦌) facePosetEdge.{u}) :=
  congrArg (fun g : nerve (cofinalPoset interval.{u}) ⟶ point.{u} ↦
    g.app (op ⦋1⦌) facePosetEdge.{u}) (cofinalPosetToSSet_naturality collapse.{u})

end

end HigherToposTheory.Examples.FunctorialCofinalPoset

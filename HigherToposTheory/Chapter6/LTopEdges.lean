module

public import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
public import HigherToposTheory.Chapter6.LTopPushouts
public import HigherToposTheory.Chapter7.PullbackSquareFibres
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter6.SelfProductSquares
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# Edges of `LTop`

An inverse image functor `f : X ⟶ Y` between ∞-topoi gives an edge `lTopEdge` of `LTop`.

- `isSquareWithSides_lTopSquare`: the sides of the square given by a commutative square of functors.
- `homMk_lTopEdge_comp`: composition in the homotopy category of `LTop` is composition of functors.
- `isIso_homMk_lTopEdge`: a functor `t` with a strict section is an equivalence of `LTop` if
  restriction along `t` is an equivalence of ∞-categories of inverse image functors.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

section Nerve

variable {C : Type u} [Category.{u} C] [SimplicialCategory C]

/-- A morphism `t` with a strict section `s` is an equivalence in the coherent nerve if composition
with `t` is a homotopy equivalence of mapping spaces to the source of `t`. -/
theorem isIso_homMk_simplicialNerveEdge_of_section {X Y : C} (t : X ⟶ Y) (s : Y ⟶ X)
    (hs : s ≫ t = 𝟙 Y)
    (h : HasSimplicialHomotopyInverse (eHomWhiskerRight SSet.{u} t X)) :
    IsIso (homMk (simplicialNerveEdge t)) := by
  obtain ⟨p, -, ⟨H⟩⟩ := h
  let x : (X ⟶[SSet.{u}] X) _⦋0⦌ := (eHomEquiv SSet.{u} (𝟙 X)).app (op ⦋0⦌) PUnit.unit
  let r : Y ⟶ X := (eHomEquiv SSet.{u}).symm ((SSet.unitHomEquiv _).symm (p.app (op ⦋0⦌) x))
  have hr : (eHomEquiv SSet.{u} r).app (op ⦋0⦌) PUnit.unit = p.app (op ⦋0⦌) x := by
    rw [Equiv.apply_symm_apply]
    exact (SSet.unitHomEquiv _).apply_symm_apply _
  have htr : (eHomEquiv SSet.{u} (t ≫ r)).app (op ⦋0⦌) PUnit.unit =
      (p ≫ eHomWhiskerRight SSet.{u} t X).app (op ⦋0⦌) x := by
    have h : eHomEquiv SSet.{u} (t ≫ r) = eHomEquiv SSet.{u} r ≫ eHomWhiskerRight SSet.{u} t X := by
      rw [eHomEquiv_comp, eHomWhiskerRight, leftUnitor_inv_naturality_assoc, tensorHom_def',
        Category.assoc]
    exact (ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) PUnit.unit).trans
      (congrArg ((eHomWhiskerRight SSet.{u} t X).app (op ⦋0⦌)) hr)
  have e : Edge ((eHomEquiv SSet.{u} (t ≫ r)).app (op ⦋0⦌) PUnit.unit)
      ((eHomEquiv SSet.{u} (𝟙 X)).app (op ⦋0⦌) PUnit.unit) := by
    refine Edge.ofEq ?_ htr.symm rfl
    exact SliceClassification.homEdge H x
  have h₁ : homMk (simplicialNerveEdge t) ≫ homMk (simplicialNerveEdge r) =
      𝟙 (HomotopyCategory.mk (simplicialNerveVertex X)) := by
    rw [homMk_simplicialNerveEdge_comp, homMk_simplicialNerveEdge_eq_of_edge e,
      simplicialNerveEdge_id, HomotopyCategory.homMk_id]
  have h₂ : homMk (simplicialNerveEdge s) ≫ homMk (simplicialNerveEdge t) =
      𝟙 (HomotopyCategory.mk (simplicialNerveVertex Y)) := by
    rw [homMk_simplicialNerveEdge_comp, hs, simplicialNerveEdge_id, HomotopyCategory.homMk_id]
  have h₃ : homMk (simplicialNerveEdge s) = homMk (simplicialNerveEdge r) := by
    rw [← Category.comp_id (homMk (simplicialNerveEdge s)), ← h₁, ← Category.assoc, h₂,
      Category.id_comp]
  exact ⟨homMk (simplicialNerveEdge r), h₁, h₃ ▸ h₂⟩

/-- The sides of the square in the coherent nerve given by a commutative square of morphisms. -/
theorem isSquareWithSides_commSquareDiagram {p a b s : C} {fst : p ⟶ a} {snd : p ⟶ b} {f : a ⟶ s}
    {g : b ⟶ s} (w : fst ≫ f = snd ≫ g) :
    IsSquareWithSides (squareIsoNerve.hom ≫ nerveMap (commSquareDiagram fst snd f g w) ≫
        ordinaryToSimplicialNerve C)
      (simplicialNerveEdge fst) (simplicialNerveEdge snd) (simplicialNerveEdge f)
      (simplicialNerveEdge g) := by
  have side {i j k l : Fin 2} (hik : i ≤ k) (hjl : j ≤ l)
      (t : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1])
      (ht : SSet.yonedaEquiv t = squareTensorEdge i j k l hik hjl)
      (φ : (⟨(i, j)⟩ : SquarePoset.{u}) ⟶ ⟨(k, l)⟩) {x y : C} (q : x ⟶ y)
      (hq : ComposableArrows.mk₁ φ ⋙ commSquareDiagram fst snd f g w = ComposableArrows.mk₁ q) :
      SSet.yonedaEquiv.symm (simplicialNerveEdge q).edge =
        t ≫ squareIsoNerve.hom ≫ nerveMap (commSquareDiagram fst snd f g w) ≫
          ordinaryToSimplicialNerve C := by
    rw [Equiv.symm_apply_eq, SSet.yonedaEquiv_comp, ht]
    refine congrArg ((ordinaryToSimplicialNerve C).app (op ⦋1⦌)) (hq.symm.trans ?_)
    refine congrArg (· ⋙ commSquareDiagram fst snd f g w) ?_
    exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
  have hdeg (i : Fin 2) : SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm i) :
      (Δ[1] : SSet.{u}) ⟶ Δ[1]) = stdSimplex.edge 1 i i le_rfl := by
    apply stdSimplex.objEquiv.injective
    ext k
    fin_cases i <;> fin_cases k <;> rfl
  have hid : SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) =
      stdSimplex.edge 1 0 1 (by decide) := by
    apply stdSimplex.objEquiv.injective
    ext k
    fin_cases k <;> rfl
  let φ₁ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 0)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let φ₂ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(0, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let φ₃ : (⟨(1, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let φ₄ : (⟨(0, 1)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  have id_eq {x y : C} (q : x ⟶ y) : q = eqToHom rfl ≫ q ≫ eqToHom rfl :=
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine ⟨side (i := 0) (j := 0) (k := 1) (l := 0) (by decide) (by decide) _ ?_ φ₁ fst ?_,
    side (i := 0) (j := 0) (k := 0) (l := 1) (by decide) (by decide) _ ?_ φ₂ snd ?_,
    side (i := 1) (j := 0) (k := 1) (l := 1) (by decide) (by decide) _ ?_ φ₃ f ?_,
    side (i := 0) (j := 1) (k := 1) (l := 1) (by decide) (by decide) _ ?_ φ₄ g ?_⟩
  · exact Prod.ext hid (hdeg 0)
  · exact ComposableArrows.ext₁ rfl rfl
      ((commSquareDiagram_map₁ fst snd f g w φ₁).trans (id_eq fst))
  · exact Prod.ext (hdeg 0) hid
  · exact ComposableArrows.ext₁ rfl rfl
      ((commSquareDiagram_map₂ fst snd f g w φ₂).trans (id_eq snd))
  · exact Prod.ext (hdeg 1) hid
  · exact ComposableArrows.ext₁ rfl rfl
      ((commSquareDiagram_map₃ fst snd f g w φ₃).trans (id_eq f))
  · exact Prod.ext hid (hdeg 1)
  · exact ComposableArrows.ext₁ rfl rfl
      ((commSquareDiagram_map₄ fst snd f g w φ₄).trans (id_eq g))

end Nerve

/-- The vertex of `LTop` given by an ∞-topos. -/
def lTopVertex (X : LTopStrict.{u}) : (LTop.{u} : SSet.{u + 2}) _⦋0⦌ :=
  lTopNerveIso.hom.app (op ⦋0⦌) (simplicialNerveVertex X)

/-- The edge of `LTop` given by an inverse image functor. -/
def lTopEdge {X Y : LTopStrict.{u}} {f : X.val.1 ⟶ Y.val.1} (hf : IsInverseImageFunctor f) :
    Edge (lTopVertex X) (lTopVertex Y) :=
  (simplicialNerveEdge (LTopStrict.hom hf)).map lTopNerveIso.hom

/-- The four sides of the square in `LTop` given by a strictly commutative square of functors. -/
theorem isSquareWithSides_lTopSquare {X Y M D : LTopStrict.{u}} {g : X.val.1 ⟶ Y.val.1}
    {i : X.val.1 ⟶ M.val.1} {r : Y.val.1 ⟶ D.val.1} {k : M.val.1 ⟶ D.val.1}
    (hg : IsInverseImageFunctor g) (hi : IsInverseImageFunctor i) (hr : IsInverseImageFunctor r)
    (hk : IsInverseImageFunctor k) (w : g ≫ r = i ≫ k) :
    IsSquareWithSides (lTopSquare hg hi hr hk w) (lTopEdge hg) (lTopEdge hi) (lTopEdge hr)
      (lTopEdge hk) := by
  have key {T A B : SSet.{u + 2}} {a b : A _⦋0⦌} {e : Edge a b} {t : (Δ[1] : SSet.{u + 2}) ⟶ T}
      {s : T ⟶ A} (h : SSet.yonedaEquiv.symm e.edge = t ≫ s) (F : A ⟶ B) :
      SSet.yonedaEquiv.symm (e.map F).edge = t ≫ s ≫ F := by
    rw [← Category.assoc, ← h, SSet.yonedaEquiv_symm_comp]
    rfl
  have h := isSquareWithSides_commSquareDiagram (C := LTopStrict.{u})
    (fst := LTopStrict.hom hg) (snd := LTopStrict.hom hi) (f := LTopStrict.hom hr)
    (g := LTopStrict.hom hk) (by
      rw [LTopStrict.hom_comp, LTopStrict.hom_comp]
      simp only [w])
  exact ⟨key h.left _, key h.top _, key h.bottom _, key h.right _⟩

theorem homMk_lTopEdge_comp {X Y Z : LTopStrict.{u}} {f : X.val.1 ⟶ Y.val.1}
    {g : Y.val.1 ⟶ Z.val.1} (hf : IsInverseImageFunctor f) (hg : IsInverseImageFunctor g) :
    homMk (lTopEdge hf) ≫ homMk (lTopEdge hg) =
      homMk (lTopEdge (X := X) (Y := Z) (hf.comp hg)) := by
  have h := congrArg (mapHomotopyCategory lTopNerveIso.{u}.hom).map
    (homMk_simplicialNerveEdge_comp (LTopStrict.hom hf) (LTopStrict.hom hg))
  rw [LTopStrict.hom_comp] at h
  exact (Functor.map_comp _ _ _).symm.trans h

private theorem categoricalEquivalences_of_isos {A B A' B' : SSet.{u}} {f : A ⟶ B} {f' : A' ⟶ B'}
    {a : A ≅ A'} {b : B ≅ B'} (h : f ≫ b.hom = a.hom ≫ f') (hf : categoricalEquivalences f') :
    categoricalEquivalences f := by
  rw [show f = a.hom ≫ f' ≫ b.inv by rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ hf (categoricalEquivalences.of_isIso _))

private theorem hasSimplicialHomotopyInverse_of_kanComplex {A B : SSet.{u}} (_ : A.KanComplex)
    (_ : B.KanComplex) {f : A ⟶ B} (hf : categoricalEquivalences f) :
    HasSimplicialHomotopyInverse f :=
  (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1 hf

/-- An inverse image functor `t` with a strict section is an equivalence of `LTop` if composition
with `t` is an equivalence of the ∞-categories of inverse image functors to the source of `t`. -/
theorem isIso_homMk_lTopEdge {X Y : LTopStrict.{u}} {t : X.val.1 ⟶ Y.val.1}
    (ht : IsInverseImageFunctor t) {s : Y.val.1 ⟶ X.val.1} (hs : IsInverseImageFunctor s)
    (hst : s ≫ t = 𝟙 _) (h : categoricalEquivalences (inverseImageRestriction ht X.val.1)) :
    IsIso (homMk (lTopEdge ht)) := by
  have := X.val.2
  have := quasicategory_inverseImageFunctors X.val.1 X.val.1
  have := quasicategory_inverseImageFunctors Y.val.1 X.val.1
  have := kanComplex_inverseImageCore X.val.1 X.val.1
  have := kanComplex_inverseImageCore Y.val.1 X.val.1
  have hcore : categoricalEquivalences (inverseImageCoreRestriction ht X.val.1) :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences h)
  have hc : categoricalEquivalences (eHomWhiskerRight SSet.{u + 2} (LTopStrict.hom ht) X) :=
    categoricalEquivalences_of_isos (LTopStrict.eHomWhiskerRight_hom ht X)
      (categoricalEquivalences_uliftFunctor_map hcore)
  have hst' : LTopStrict.hom hs ≫ LTopStrict.hom ht = 𝟙 Y := by
    rw [LTopStrict.hom_comp, ← LTopStrict.hom_id Y (hst ▸ hs.comp ht)]
    simp only [hst]
  have hi := isIso_homMk_simplicialNerveEdge_of_section _ _ hst'
    (hasSimplicialHomotopyInverse_of_kanComplex (kanComplex_lTopSimplicial_hom Y X)
      (kanComplex_lTopSimplicial_hom X X) hc)
  exact @Functor.map_isIso _ _ _ _ _ _ (mapHomotopyCategory lTopNerveIso.{u}.hom)
    (homMk (simplicialNerveEdge (LTopStrict.hom ht))) hi

end

end HigherToposTheory

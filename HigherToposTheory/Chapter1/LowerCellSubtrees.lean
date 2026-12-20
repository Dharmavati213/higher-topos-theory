module

public import HigherToposTheory.Chapter1.CellTreeSaturation

/-!
# Lower subtrees of cell trees

HTT Notation A.1.5.2 (April 9, 2017, printed p. 800,
[PDF p. 818](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=818)).
A lower subset inherits the cell tree over the same root. Its restricted
colimit is computed under that root, with canonical comparisons for the empty
and principal lower sets.
-/

public section

open CategoryTheory Limits

universe w v u

namespace HigherToposTheory.CellTree

variable {A : Type w} [PartialOrder A] {B : Set A}

/-- Every predecessor of a retained vertex still belongs to the lower set. -/
abbrev predecessorOrderIso (hB : IsLowerSet B) (a : B) :
    Set.Iio a ≃o Set.Iio a.1 where
  toFun b := ⟨b.1.1, b.2⟩
  invFun b := ⟨⟨b.1, hB b.2.le a.2⟩, b.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

section Predecessors

variable {D : Type u} [Category.{v} D] (F : A ⥤ D) (hB : IsLowerSet B) (a : B)

private def predecessorDiagramIso :
    restrict (restrict F B) (Set.Iio a) ≅
      (predecessorOrderIso hB a).equivalence.functor ⋙ restrict F (Set.Iio a.1) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro i j f
    change F.map (homOfLE (leOfHom f)) ≫ 𝟙 _ =
      𝟙 _ ≫ F.map (homOfLE (leOfHom f))
    simp)

variable [HasColimitsOfSize.{w,w} D]

private noncomputable def predecessorCocone :
    Cocone (restrict (restrict F B) (Set.Iio a)) :=
  (Cocone.precompose (predecessorDiagramIso F hB a).hom).obj
    ((colimit.cocone (restrict F (Set.Iio a.1))).whisker
      (predecessorOrderIso hB a).equivalence.functor)

private noncomputable def predecessorCoconeIsColimit :
    IsColimit (predecessorCocone F hB a) :=
  (IsColimit.precomposeHomEquiv (predecessorDiagramIso F hB a) _).symm
    ((colimit.isColimit _).whiskerEquivalence (predecessorOrderIso hB a).equivalence)

/-- The actual predecessor colimits agree via the reindexed colimit cocone. -/
noncomputable def predecessorColimitIso :
    colimit (restrict (restrict F B) (Set.Iio a)) ≅
      colimit (restrict F (Set.Iio a.1)) :=
  (colimit.isColimit _).coconePointUniqueUpToIso (predecessorCoconeIsColimit F hB a)

@[reassoc (attr := simp)]
theorem ι_predecessorColimitIso_hom (b : Set.Iio a) :
    colimit.ι (restrict (restrict F B) (Set.Iio a)) b ≫
      (predecessorColimitIso F hB a).hom =
        colimit.ι (restrict F (Set.Iio a.1)) (predecessorOrderIso hB a b) := by
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit _) (predecessorCoconeIsColimit F hB a) b
  exact h.trans (Category.id_comp
    (colimit.ι (restrict F (Set.Iio a.1)) (predecessorOrderIso hB a b)))

@[reassoc (attr := simp)]
theorem predecessorColimitIso_hom_latchingMap :
    (predecessorColimitIso F hB a).hom ≫ latchingMap F a.1 =
      latchingMap (restrict F B) a := by
  apply colimit.hom_ext
  intro b
  rw [ι_predecessorColimitIso_hom_assoc, ι_latchingMap, ι_latchingMap]
  rfl

end Predecessors

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w,w} C]
  [WellFoundedLT A] {S : MorphismProperty C} {X : C} (T : CellTree S X A)

/-- The restriction to a lower subset is a cell tree with the same root and the
same generating arrows at the retained vertices. -/
@[expose] noncomputable def lowerSubtree (hB : IsLowerSet B) : CellTree S X B where
  diagram := restrict T.diagram B
  cellSource a := T.cellSource a.1
  cellTarget a := T.cellTarget a.1
  cell a := T.cell a.1
  cell_mem a := T.cell_mem a.1
  attach a := T.attach a.1 ≫ (predecessorColimitIso T.diagram hB a).inv.right
  cellMap a := T.cellMap a.1
  isPushout a := by
    let e := (Under.forget X).mapIso (predecessorColimitIso T.diagram hB a)
    refine (T.isPushout a.1).of_iso' (Iso.refl _) (Iso.refl _) e (Iso.refl _)
      (by simp) ?_ (by simp) ?_
    · change 𝟙 _ ≫ T.attach a.1 = (T.attach a.1 ≫ e.inv) ≫ e.hom
      simp
    · simp only [Iso.refl_hom, Category.comp_id]
      exact congrArg (fun f ↦ f.right)
        (predecessorColimitIso_hom_latchingMap T.diagram hB a)

/-- The colimit of the empty restriction is the identity of the root in `Under X`. -/
noncomputable def emptyColimitIso :
    colimit (restrict T.diagram (∅ : Set A)) ≅ Under.mk (𝟙 X) :=
  ((isColimitEquivIsInitialOfIsEmpty _ _).toFun (colimit.isColimit _)).uniqueUpToIso
    Under.mkIdInitial

@[simp]
theorem emptyColimitIso_inv_right :
    T.emptyColimitIso.inv.right = (colimit (restrict T.diagram (∅ : Set A))).hom := by
  simpa using Under.w T.emptyColimitIso.inv

/-- The map from the empty restriction is the structure map under the root
after identifying the empty colimit with the identity. -/
@[simp]
theorem emptyColimitIso_inv_inclusion_right (B : Set A) :
    T.emptyColimitIso.inv.right ≫ (inclusion T.diagram (Set.empty_subset B)).right =
      (colimit (restrict T.diagram B)).hom := by
  rw [T.emptyColimitIso_inv_right]
  exact Under.w _

private def principalTerminal (a : A) : IsTerminal (⟨a, le_rfl⟩ : Set.Iic a) :=
  IsTerminal.ofUniqueHom (fun b ↦ homOfLE b.2) (fun _ _ ↦ Subsingleton.elim _ _)

/-- The colimit over the principal lower set is its terminal vertex in `Under X`. -/
noncomputable def principalColimitIso (a : A) :
    colimit (restrict T.diagram (Set.Iic a)) ≅ T.diagram.obj a :=
  (colimit.isColimit _).coconePointUniqueUpToIso
    (colimitOfDiagramTerminal (principalTerminal a) _)

@[reassoc (attr := simp)]
theorem ι_principalColimitIso_hom (a : A) (b : Set.Iic a) :
    colimit.ι (restrict T.diagram (Set.Iic a)) b ≫ (T.principalColimitIso a).hom =
      T.diagram.map (homOfLE b.2) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _)
    (colimitOfDiagramTerminal (principalTerminal a) (restrict T.diagram (Set.Iic a))) b

@[simp]
theorem principalColimitIso_inv (a : A) :
    (T.principalColimitIso a).inv = colimit.ι (restrict T.diagram (Set.Iic a)) ⟨a, le_rfl⟩ := by
  rfl

end HigherToposTheory.CellTree

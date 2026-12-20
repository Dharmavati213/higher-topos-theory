module

import HigherToposTheory

open CategoryTheory HigherToposTheory
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial

example : List Lean.Name :=
  [``discreteSimplicialFunctor, ``componentsToDiscreteSimplicial,
    ``componentsToDiscreteSimplicial_obj, ``componentsToDiscreteSimplicial_map_app,
    ``discreteSimplicialComponentValue, ``discreteSimplicialToComponents,
    ``discreteSimplicialToComponents_obj, ``discreteSimplicialToComponents_map_homMk,
    ``simplicialComponentHomEquiv, ``simplicialComponentHomEquiv_apply,
    ``simplicialComponentHomEquiv_symm_apply, ``simplicialComponentAdjunction,
    ``simplicialComponentAdjunction_homEquiv,
    ``cgDiscreteFunctor, ``not_isRightAdjoint_cgDiscreteFunctor,
    ``cgComponentsFunctor, ``cgComponentsFunctor_map_mk,
    ``not_isLeftAdjoint_cgComponentsFunctor, ``locallyPathConnectedCG,
    ``locallyPathConnectedDiscreteFunctor, ``locallyPathConnectedComponentsFunctor,
    ``locallyPathConnectedComponentsAdjunction,
    ``locallyPathConnectedComponentsAdjunction_homEquiv_apply,
    ``discreteTopologicalMap, ``discreteTopologicalFunctor,
    ``not_isRightAdjoint_discreteTopologicalFunctor]

-- The discrete inclusions are fully faithful through the root import.
example : discreteSimplicialFunctor.{0}.Full ∧ discreteSimplicialFunctor.{0}.Faithful :=
  ⟨inferInstance, inferInstance⟩

example : discreteTopologicalFunctor.{0, 1}.Full ∧ discreteTopologicalFunctor.{0, 1}.Faithful :=
  ⟨inferInstance, inferInstance⟩

-- The exposed transposes compute on vertices and objects across the module boundary.
example (C : SmallSimplicialCategory.{0}) (D : Cat.{0, 0})
    (F : C ⟶ discreteSimplicialCategory D) {x y : C} (v : (x ⟶[SSet.{0}] y) _⦋0⦌) :
    (discreteSimplicialToComponents F).map (homMk v) = (F.map x y).app (Opposite.op ⦋0⦌) v :=
  rfl

example (C : SmallSimplicialCategory.{0}) (D : Cat.{0, 0})
    (G : ComponentCategory.{0} C ⥤ D) (x : C) :
    (simplicialComponentHomEquiv C D G.toCatHom).obj x = G.obj (of x) :=
  rfl

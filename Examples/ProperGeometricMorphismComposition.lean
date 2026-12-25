module

import HigherToposTheory.Chapter7.ProperGeometricMorphismComposition

/-!
# Examples for Composites of Proper Geometric Morphisms

1. **Grids.** For geometric morphisms `p_* : X ⟶ Y` and `q_* : Y ⟶ Z`, every Cartesian rectangle
   in `RTop` over `q_* ∘ p_*` is the outer rectangle of a grid with Cartesian upper and lower
   rectangles over `p_*` and `q_*`.
2. **HTT Proposition 7.3.1.6(4).** A composite of proper geometric morphisms is proper.
3. **Threefold composites.** Applying clause (4) twice, a threefold composite of proper geometric
   morphisms is proper.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.ProperGeometricMorphisms
  HigherToposTheory.ProperGeometricMorphismComposition

namespace ProperGeometricMorphismCompositionExamples

universe u

/-- Every Cartesian rectangle over a composite extends to a grid. -/
example {X Y Z : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y Z) : HasCompositionGrids p q :=
  hasCompositionGrids p q

/-- A composite of proper geometric morphisms is proper. -/
example {X Y Z : SSet.{u + 1}} {p : GeometricMorphism.{u, u + 1} X Y}
    {q : GeometricMorphism.{u, u + 1} Y Z} (hp : IsProperGeometricMorphism p)
    (hq : IsProperGeometricMorphism q) : IsProperGeometricMorphism (p.comp q) :=
  isProperGeometricMorphism_comp hp hq

/-- A threefold composite of proper geometric morphisms is proper. -/
example {W X Y Z : SSet.{u + 1}} {p : GeometricMorphism.{u, u + 1} W X}
    {q : GeometricMorphism.{u, u + 1} X Y} {r : GeometricMorphism.{u, u + 1} Y Z}
    (hp : IsProperGeometricMorphism p) (hq : IsProperGeometricMorphism q)
    (hr : IsProperGeometricMorphism r) : IsProperGeometricMorphism ((p.comp q).comp r) :=
  isProperGeometricMorphism_comp (isProperGeometricMorphism_comp hp hq) hr

end ProperGeometricMorphismCompositionExamples

module

public import Mathlib.AlgebraicTopology.ModelCategory.BifibrantObjectHomotopy
public import Mathlib.CategoryTheory.Quotient.LocallySmall

/-!
# Local smallness of model-category localizations

[HTT Remark A.2.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=830)
uses the comparison with the category of bifibrant objects and homotopy
classes to show that localizing at the weak equivalences preserves local
smallness.
-/

public section

open CategoryTheory HomotopicalAlgebra

universe w u v u' v'

namespace HigherToposTheory

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {H : Type u'} [Category.{v'} H] (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)]

/-- The homotopy category built from bifibrant objects and homotopy classes
is equivalent to any localization of the model category at its weak equivalences. -/
noncomputable def bifibrantHomotopyCategoryEquivLocalization :
    BifibrantObject.HoCat C ≌ H :=
  Localization.uniq BifibrantObject.toHoCat (BifibrantObject.ι ⋙ L)
    (weakEquivalences (BifibrantObject C))

/-- The comparison sends each bifibrant object to its image in the localization,
compatibly with the map on morphisms. -/
noncomputable def bifibrantHomotopyCategoryEquivLocalizationIso :
    BifibrantObject.toHoCat ⋙ (bifibrantHomotopyCategoryEquivLocalization L).functor ≅
      BifibrantObject.ι ⋙ L :=
  Localization.compUniqFunctor BifibrantObject.toHoCat (BifibrantObject.ι ⋙ L)
    (weakEquivalences (BifibrantObject C))

/-- HTT Remark A.2.2.2. Localizing a locally small model category at its weak
equivalences preserves the universe bound on its morphism sets. -/
theorem locallySmall_of_modelCategoryLocalization (L : C ⥤ H)
    [L.IsLocalization (weakEquivalences C)] [LocallySmall.{w} C] :
    LocallySmall.{w} H := by
  let : LocallySmall.{w} (BifibrantObject C) :=
    locallySmall_of_faithful (BifibrantObject.ι (C := C))
  exact (locallySmall_congr (bifibrantHomotopyCategoryEquivLocalization L)).mp inferInstance

end HigherToposTheory

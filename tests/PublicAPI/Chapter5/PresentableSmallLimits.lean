module

import HigherToposTheory

open HigherToposTheory

-- Accessibility through a compact generator and through an Ind-presentation
example : List Lean.Name :=
  [``isKappaAccessibleQuasicategory_iff_inAmbient,
    ``isAccessibleQuasicategory_iff_isIndAccessibleQuasicategory, ``isAccessibleQuasicategory_ihom]

-- Small limits in presheaves and in their reflective localizations
example : List Lean.Name :=
  [``PresheafAmbient.exists_limitDiagram, ``PresheafAmbient.AdmitsSmallColimits.ulift,
    ``HasPresheafLocalization, ``HasPresheafLocalization.exists_limitDiagram,
    ``HasPresheafLocalization.exists_limitDiagram_empty, ``HasPresheafLocalization.exists_final,
    ``isFinal_apex_of_empty_limit]

-- Small limits in presentable quasicategories (HTT 5.5.1.1, 5.5.2.4)
example : List Lean.Name :=
  [``isPresentableQuasicategory_tfae, ``IsPresentableQuasicategory.exists_limitDiagram,
    ``IsPresentableQuasicategory.exists_final, ``isQuasicategoryLeftAdjoint_of_areHomotopic_id]

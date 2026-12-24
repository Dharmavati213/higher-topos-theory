module

import HigherToposTheory.Chapter7.RelativeSingularBasisSheaf

/-!
Import and exposure check for `HigherToposTheory.Chapter7.RelativeSingularBasisSheaf`.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace

universe u

example : List Lean.Name := [
  ``exists_sheaf_basisInclusion_comp_eq,
  ``sheafOfBasis,
  ``small_opens_ulift,
  ``basisInclusion_comp_sheafDiagram_sheafOfBasis,
  ``sheafValue_sheafOfBasis,
  ``sheafRestriction_sheafOfBasis_edge,
  ``relativeSingularVertexEquiv,
  ``relativeSingularHomEquiv,
  ``relativeSingularHomEquiv_comp_restrict,
  ``liftedParacompactOpensIso,
  ``isBasis_liftedParacompactOpens,
  ``isBasisSheaf_relativeSingularBasisDiagram,
  ``relativeSingularSheaf,
  ``sheafValue_relativeSingularSheaf,
  ``sheafSections_relativeSingularSheaf,
  ``sheafSectionsRestriction_relativeSingularSheaf,
  ``relativeSingularSheafSimplexEquiv,
  ``relativeSingularSheafHomEquiv,
  ``relativeSingularSheafHomEquiv_comp_restriction,
  ``nonempty_sheafSections_top_iff,
  ``extensionOver,
  ``extensionOverSectionEquiv]

variable {X : TopCat.{u}}

-- Families of open subsets of a lifted space are small, so `sheafOfBasis` applies to them.
example (B : Set (Opens (ULift.{u + 1} X))) : Small.{u} B := inferInstance

-- The basis on the lifted space is the preimage of the open Fσ subsets of `X`.
example (V : Opens (ULift.{u + 1} X)) :
    V ∈ liftedParacompactOpens X ↔
      ((Homeomorph.ulift.opensCongr V : Opens X) : Set X) ∈ paracompactOpenBasis X :=
  Iff.rfl

-- The diagram on the basis is the strict diagram of the relative singular presheaf.
example (p : Over X) :
    relativeSingularBasisDiagram p =
      strictPresheafDiagram (liftedParacompactOpensIso X)
        (relativeSingularBasisPresheaf (paracompactOpens X) p)
        (relativeSingularBasisPresheaf_kan p) :=
  rfl

-- The space of extensions lies over `X` by the first coordinate.
example (A : Set X) {Z : Type u} [TopologicalSpace Z] (f₀ : C(A, Z))
    (q : ExtensionSpace A f₀) : (extensionOver A f₀).hom q = q.1.1 :=
  rfl

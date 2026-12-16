module

import HigherToposTheory.Chapter4.NecklaceNormalForm

/-!
Narrow-import witnesses for the normal form of flanked necklaces and the contractible strict
fibres of the necklace cocone. Run with
`lake env lean -DwarningAsError=true tests/NecklaceNormalFormImports.lean` after building the
Book.

The module alone supplies Dugger–Spivak Proposition 4.7 for maps to totally nondegenerate
necklaces, the collapse of degenerate beads, the terminal object of the flanked part of each
strict fibre, the strict-fibre premise of the HHR §6.2 square and the unconditional comparison.
This file is itself a module, so it sees only what the module exports.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open DoublyPointedSSet (realizedHomFunctor)
open scoped Simplicial

universe u

namespace NecklaceNormalFormImportTests
noncomputable section

example {T T' : NecklaceShape.{u}} {K : SSet.{u}} (φ ψ : NecklaceVertexMap T T')
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ)
    (hφj : ∀ p : Fin (T.dim + 1), IsNecklaceJoint T.beads p → IsNecklaceJoint T'.beads (φ p))
    (hψj : ∀ p : Fin (T.dim + 1), IsNecklaceJoint T.beads p → IsNecklaceJoint T'.beads (ψ p))
    (q : (necklaceShape T').toSSet ⟶ K) (hq : IsTotallyNondegenerate q)
    (h : (NecklaceVertexMap.toHom φ).hom ≫ q = (NecklaceVertexMap.toHom ψ).hom ≫ q) :
    φ = ψ :=
  NecklaceVertexMap.eq_of_isTotallyNondegenerate φ ψ hφ hψ hφj hψj q hq h

example {P : DoublyPointedSSet.{u}} {T : NecklaceShape.{u}} (p : necklaceShape T ⟶ P)
    (c n : ℕ) (hn : 0 < n) (hcn : c + n ≤ T.dim) (hb : InNecklaceBead T.beads c (c + n))
    (hc : IsNecklaceJoint T.beads c) (hd : IsNecklaceJoint T.beads (c + n))
    (hdeg : p.hom.app _ (necklaceInterval T c n hcn hb) ∈ P.toSSet.degenerate n) :
    ∃ (T' : NecklaceShape.{u}) (κ : necklaceShape T ⟶ necklaceShape T')
      (p' : necklaceShape T' ⟶ P), κ ≫ p' = p ∧ T'.dim < T.dim :=
  exists_comp_eq_of_degenerate p c n hn hcn hb hc hd hdeg

example (P : DoublyPointedSSet.{u}) (r : ℕ) (z : (realizedHomFunctor.obj P) _⦋r⦌) :
    ∃ t : (FlaggedOver.flanked P r z).FullSubcategory, Nonempty (IsTerminal t) :=
  FlaggedOver.exists_isTerminal_flanked P r z

example : NecklaceStrictFibersContractible.{u} :=
  necklaceStrictFibersContractible

example {S : SSet.{u}} [S.Quasicategory] (s t : S _⦋0⦌) :
    simplicialGeometricWeakEquivalences (rightMappingComparison s t) :=
  simplicialGeometricWeakEquivalences_rightMappingComparison s t

end

end NecklaceNormalFormImportTests

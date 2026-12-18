module

import HigherToposTheory.Chapter4.NecklaceCubes

/-!
Narrow-import witnesses for the cube model of the coherent homs of necklaces. Run with
`lake env lean -DwarningAsError=true tests/NecklaceCubesImports.lean` after building the Book.

The module alone supplies the joint sets of a necklace, the necklace thickening, its isomorphism
with the coherent realization of the necklace, the resulting description of the coherent homs,
their naturality in maps of necklaces and their weak contractibility. This file is itself a module,
so it sees only what the module exports. The examples are the uses planned downstream: the
Dugger–Spivak description of all coherent homs by flagged necklaces (unit U2 of tracker hub issue
#1871) needs the hom of a necklace from its first to its last vertex as the nerve of its joint
sets, natural in maps of necklaces.
-/

open CategoryTheory Limits Opposite SSet EnrichedCategory HigherToposTheory
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHom realizedHomMap homMap)
open scoped Simplicial

universe u

namespace NecklaceCubesImportTests
noncomputable section

/-! ### Joint sets -/

example (T : NecklaceShape.{u}) (S S' : JointSets T) : S ≤ S' ↔ S.carrier ⊆ S'.carrier :=
  Iff.rfl

example (T : NecklaceShape.{u}) : (⊤ : JointSets T).carrier = Set.univ :=
  rfl

/-! ### The necklace thickening -/

-- Its homs are the nerves of the posets of paths through the joints.
example (T : NecklaceShape.{u}) (a b : ULift.{u} (Fin (T.dim + 1))) :
    ((⟨a⟩ : NecklaceCubes.Vertex T) ⟶[SSet.{u}] ⟨b⟩) = nerve (NecklaceCubes.NecklacePath T a b) :=
  rfl

example (T : NecklaceShape.{u}) (a b : ULift.{u} (Fin (T.dim + 1)))
    (P : NecklaceCubes.NecklacePath T a b) (p : ULift.{u} (Fin (T.dim + 1)))
    (hp : IsNecklaceJoint T.beads p.down) (ha : a < p) (hb : p < b) : p ∈ P.I :=
  P.joint_mem p hp ha hb

example (T : NecklaceShape.{u}) : necklaceThickening T ⟶ EndpointChain.Thick.{u} T.dim :=
  necklaceThickeningInclusion T

/-! ### The cube model -/

example (T : NecklaceShape.{u}) :
    necklaceThickening T ≅ coherentRealization.obj (necklace T) :=
  necklaceThickeningIso T

example (T : NecklaceShape.{u}) (a b : Fin (T.dim + 1)) :
    realizedHom coherentRealization coherentRealizationObjectsIso (necklaceVertex T.beads a)
        (necklaceVertex T.beads b) ≅
      nerve (NecklaceCubes.NecklacePath T ⟨a⟩ ⟨b⟩) :=
  necklaceRealizedHomIso T a b

example (T : NecklaceShape.{u}) :
    realizedHom coherentRealization coherentRealizationObjectsIso (necklaceShape T).src
        (necklaceShape T).tgt ≅ nerve (JointSets T) :=
  necklaceJointSetsIso T

/-! ### Naturality -/

-- Taking images is functorial.
example {T T' T'' : NecklaceShape.{u}} (φ : NecklaceVertexMap T T')
    (ψ : NecklaceVertexMap T' T'') :
    necklaceThickeningMap (ψ.comp φ) = necklaceThickeningMap φ ≫ necklaceThickeningMap ψ ∧
      necklaceThickeningMap (NecklaceVertexMap.id T) = 𝟙 (necklaceThickening T) :=
  ⟨necklaceThickeningMap_comp φ ψ, necklaceThickeningMap_id T⟩

example {T T' : NecklaceShape.{u}} (φ : NecklaceVertexMap T T') (S : JointSets T) :
    (jointSetsMap φ S).carrier = φ '' S.carrier :=
  rfl

example {T T' T'' : NecklaceShape.{u}} (φ : NecklaceVertexMap T T')
    (ψ : NecklaceVertexMap T' T'') :
    jointSetsMap (ψ.comp φ) = (jointSetsMap ψ).comp (jointSetsMap φ) ∧
      jointSetsMap (NecklaceVertexMap.id T) = OrderHom.id := by
  simp

/-! ### Contractibility -/

end

end NecklaceCubesImportTests

example : List Lean.Name := [
  ``HigherToposTheory.JointSets.joint_mem,
  ``HigherToposTheory.NecklaceCubes.necklaceThickeningIso_hom_obj,
  ``HigherToposTheory.NecklaceCubes.necklaceThickening_hom_ext,
  ``HigherToposTheory.NecklaceCubes.necklaceUnit_comp_descend,
  ``HigherToposTheory.necklaceThickeningIso_inv_naturality,
  ``HigherToposTheory.necklaceRealizedHomIso_naturality',
  ``HigherToposTheory.necklaceJointSetsIso_naturality,
  ``HigherToposTheory.isWeaklyContractible_realizedHom_necklace_of_le,
  ``HigherToposTheory.isWeaklyContractible_realizedHom_necklace]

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

example (T : NecklaceShape.{u}) (S : JointSets T) (p : Fin (T.dim + 1))
    (hp : IsNecklaceJoint T.beads p) : p ∈ S.carrier :=
  S.joint_mem p hp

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

example (T : NecklaceShape.{u}) (a : ULift.{u} (Fin (T.dim + 1))) :
    (necklaceThickeningIso T).hom.obj (⟨a⟩ : NecklaceCubes.Vertex T) =
      coherentRealizationObjectsIso.inv.app (necklace T) (necklaceVertex T.beads a.down) :=
  NecklaceCubes.necklaceThickeningIso_hom_obj a

example (T : NecklaceShape.{u}) (a b : Fin (T.dim + 1)) :
    realizedHom coherentRealization coherentRealizationObjectsIso (necklaceVertex T.beads a)
        (necklaceVertex T.beads b) ≅
      nerve (NecklaceCubes.NecklacePath T ⟨a⟩ ⟨b⟩) :=
  necklaceRealizedHomIso T a b

example (T : NecklaceShape.{u}) :
    realizedHom coherentRealization coherentRealizationObjectsIso (necklaceShape T).src
        (necklaceShape T).tgt ≅ nerve (JointSets T) :=
  necklaceJointSetsIso T

-- Simplicial functors out of the necklace thickening are determined by the unit.
example (T : NecklaceShape.{u}) {D : SmallSimplicialCategory.{u}}
    {F G : necklaceThickening T ⟶ D}
    (h : NecklaceCubes.necklaceUnit T ≫ simplicialNerveFunctor.map F =
      NecklaceCubes.necklaceUnit T ≫ simplicialNerveFunctor.map G) : F = G :=
  NecklaceCubes.necklaceThickening_hom_ext h

-- Every map from the necklace to a simplicial nerve descends.
example (T : NecklaceShape.{u}) {D : SmallSimplicialCategory.{u}}
    (θ : necklace T ⟶ simplicialNerveFunctor.obj D) :
    NecklaceCubes.necklaceUnit T ≫ simplicialNerveFunctor.map (NecklaceCubes.descend θ) = θ :=
  NecklaceCubes.necklaceUnit_comp_descend θ

/-! ### Naturality -/

example {T T' : NecklaceShape.{u}} (f : necklaceShape T ⟶ necklaceShape T') :
    coherentRealization.map f.hom ≫ (necklaceThickeningIso T').inv =
      (necklaceThickeningIso T).inv ≫ necklaceThickeningMap (NecklaceVertexMap.ofHom f) :=
  necklaceThickeningIso_inv_naturality f

-- The endpoints of the map of coherent homs are determined by the map of necklaces.
example {T T' : NecklaceShape.{u}} (f : necklaceShape T ⟶ necklaceShape T')
    {a b : Fin (T.dim + 1)} {s t : Fin (T'.dim + 1)}
    (hx : f.hom.app (op ⦋0⦌) (necklaceVertex T.beads a) = necklaceVertex T'.beads s)
    (hy : f.hom.app (op ⦋0⦌) (necklaceVertex T.beads b) = necklaceVertex T'.beads t) :
    realizedHomMap coherentRealization coherentRealizationObjectsIso f.hom hx hy ≫
        (necklaceRealizedHomIso T' s t).hom =
      (necklaceRealizedHomIso T a b).hom ≫
        homMap (necklaceThickeningMap (NecklaceVertexMap.ofHom f))
          (necklaceThickeningMap_ofHom_obj f hx) (necklaceThickeningMap_ofHom_obj f hy) :=
  necklaceRealizedHomIso_naturality' f hx hy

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

example {T T' : NecklaceShape.{u}} (f : necklaceShape T ⟶ necklaceShape T') :
    realizedHomMap coherentRealization coherentRealizationObjectsIso f.hom f.map_src f.map_tgt ≫
        (necklaceJointSetsIso T').hom =
      (necklaceJointSetsIso T).hom ≫
        nerveMap (jointSetsMap (NecklaceVertexMap.ofHom f)).monotone.functor :=
  necklaceJointSetsIso_naturality f

/-! ### Contractibility -/

example (T : NecklaceShape.{u}) {a b : Fin (T.dim + 1)} (h : a ≤ b) :
    IsWeaklyContractible (realizedHom coherentRealization coherentRealizationObjectsIso
      (necklaceVertex.{u} T.beads a) (necklaceVertex.{u} T.beads b)) :=
  isWeaklyContractible_realizedHom_necklace_of_le T h

example (T : NecklaceShape.{u}) :
    IsWeaklyContractible (realizedHom coherentRealization coherentRealizationObjectsIso
      (necklaceShape T).src (necklaceShape T).tgt) :=
  isWeaklyContractible_realizedHom_necklace T

end

end NecklaceCubesImportTests

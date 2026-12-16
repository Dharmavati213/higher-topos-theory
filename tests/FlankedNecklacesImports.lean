module

import HigherToposTheory.Chapter4.FlankedNecklaces

/-!
Narrow-import witnesses for flagged necklaces and their flanked representatives. Run with
`lake env lean -DwarningAsError=true tests/FlankedNecklacesImports.lean` after building the Book.

The module alone supplies necklaces with prescribed joints, sub-necklaces and the factorization
through them, the category of flagged necklaces with its link to the coherent homs, and the
coreflection onto the flanked flagged necklaces. This file is itself a module, so it sees only
what the module exports. The examples are the uses planned downstream: unit F2 of tracker hub
issue #1871 normalizes flanked representatives, and the strict fibres of the necklace cocone of
unit D2 are categories of elements over flagged necklaces.
-/

open CategoryTheory HigherToposTheory
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHomMap)

universe u

namespace FlankedNecklacesImportTests
noncomputable section

/-! ### Necklaces with prescribed joints -/

example (m : ℕ) (P : ℕ → Bool) : (NecklaceShape.ofJoints.{u} m P).dim = m :=
  NecklaceShape.dim_ofJoints m P

example (m : ℕ) (P : ℕ → Bool) (p : ℕ) :
    IsNecklaceJoint (NecklaceShape.ofJoints.{u} m P).beads p ↔
      p = 0 ∨ p = m ∨ (0 < p ∧ p < m ∧ P p = true) :=
  NecklaceShape.isNecklaceJoint_ofJoints m P p

example {T T' : NecklaceShape.{u}} (hdim : T.dim = T'.dim)
    (h : ∀ p, IsNecklaceJoint T.beads p ↔ IsNecklaceJoint T'.beads p) : T = T' :=
  NecklaceShape.ext_of_isNecklaceJoint hdim h

/-! ### Sub-necklaces -/

example (T : NecklaceShape.{u}) :
    (⊥ : JointSets T).carrier = {p : Fin (T.dim + 1) | IsNecklaceJoint T.beads p} :=
  rfl

example {T : NecklaceShape.{u}} (J V : JointSets T) :
    Set.range (subnecklaceVertex J V) = V.carrier :=
  range_subnecklaceVertex J V

example {T : NecklaceShape.{u}} (J V : JointSets T) (k : Fin ((subnecklace J V).dim + 1)) :
    IsNecklaceJoint (subnecklace J V).beads k ↔ subnecklaceVertex J V k ∈ J.carrier :=
  isNecklaceJoint_subnecklace_iff J V k

-- A vertex map into the vertices of `V` that hits `J` at joints factors through the sub-necklace.
example {T Y : NecklaceShape.{u}} (J V : JointSets T) (g : NecklaceVertexMap Y T)
    (hV : ∀ k, g k ∈ V.carrier)
    (hJ : ∀ x ∈ J.carrier, ∃ p : Fin (Y.dim + 1), IsNecklaceJoint Y.beads p ∧ g p = x) :
    (subnecklaceInclusion J V).comp (subnecklaceLift g hV hJ) = g :=
  subnecklaceInclusion_comp_subnecklaceLift J V g hV hJ

/-! ### Flagged necklaces -/

example (r : ℕ) : SmallCategory (FlaggedNecklace.{u} r) :=
  inferInstance

example {r : ℕ} {X Y : FlaggedNecklace.{u} r} (φ : X ⟶ Y) (i : Fin (r + 1)) :
    jointSetsMap φ.vertexMap (X.flag i) = Y.flag i :=
  φ.map_flag i

example {r : ℕ} {X Y : FlaggedNecklace.{u} r} (φ : X ⟶ Y) :
    (nerveMap (jointSetsMap φ.vertexMap).monotone.functor).app _ X.toNerve = Y.toNerve :=
  FlaggedNecklace.nerveMap_app_toNerve φ

-- Every simplex of the nerve of the joint sets is the simplex of exactly one flag.
open scoped Simplicial in
example {r : ℕ} (T : NecklaceShape.{u}) :
    Function.Bijective (β := (nerve (JointSets T)) _⦋r⦌)
      fun S : Fin (r + 1) →o JointSets T ↦ FlaggedNecklace.toNerve ⟨T, S⟩ :=
  ⟨FlaggedNecklace.toNerve_injective T, FlaggedNecklace.toNerve_surjective T⟩

-- The arrow condition of the strict fibres.
example {r : ℕ} {X Y : FlaggedNecklace.{u} r}
    (f : necklaceShape X.shape ⟶ necklaceShape Y.shape) :
    (realizedHomMap coherentRealization coherentRealizationObjectsIso f.hom f.map_src
        f.map_tgt).app _ X.realizedSimplex = Y.realizedSimplex ↔
      ∀ i, jointSetsMap (NecklaceVertexMap.ofHom f) (X.flag i) = Y.flag i :=
  FlaggedNecklace.realizedHomMap_app_realizedSimplex_eq_iff f

/-! ### Flankification -/

example {r : ℕ} (X : FlaggedNecklace.{u} r) : X.flankification.IsFlanked :=
  X.isFlanked_flankification

example {r : ℕ} (X : FlaggedNecklace.{u} r) :
    Set.range X.flankificationι.vertexMap = (X.flag (Fin.last r)).carrier :=
  X.range_flankificationι

example {r : ℕ} {X Y : FlaggedNecklace.{u} r} (φ : X ⟶ Y) :
    FlaggedNecklace.flankificationMap φ ≫ Y.flankificationι = X.flankificationι ≫ φ :=
  FlaggedNecklace.flankificationMap_ι φ

example {r : ℕ} {Z X : FlaggedNecklace.{u} r} (hZ : Z.IsFlanked) (φ : Z ⟶ X) :
    ∃! ψ : Z ⟶ X.flankification, ψ ≫ X.flankificationι = φ :=
  FlaggedNecklace.existsUnique_comp_flankificationι hZ φ

example {r : ℕ} {X : FlaggedNecklace.{u} r} (hX : X.IsFlanked) : IsIso X.flankificationι :=
  FlaggedNecklace.isIso_flankificationι hX

-- The flanked flagged necklaces are coreflective, with counit the inclusion.
example (r : ℕ) : Coreflective (FlaggedNecklace.flanked.{u} r).ι :=
  inferInstance

example (r : ℕ) (X : FlaggedNecklace.{u} r) :
    (FlaggedNecklace.flankificationAdjunction r).counit.app X = X.flankificationι :=
  FlaggedNecklace.flankificationAdjunction_counit_app X

end

end FlankedNecklacesImportTests

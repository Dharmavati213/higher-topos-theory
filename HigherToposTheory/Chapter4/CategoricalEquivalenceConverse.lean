module

public import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import LeanFormalizations.Quasicategories.CategoricalBrownFactorization
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite

/-!
# The converse of HTT Proposition 2.2.5.8, from the isofibration kernel

[HTT Proposition 2.2.5.8, printed p. 94](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=112)
says that the categorical equivalences of
[HTT Definition 1.1.5.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=43)
(`SimplicialMap.IsCategoricalEquivalence`) are exactly Joyal's weak categorical equivalences,
here the shared `SSet.categoricalEquivalences`. The inclusion of the shared class in the Book's
is `SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences`. This module proves the
other inclusion, and so the whole proposition, **from one explicit premise**,
`IsofibrationKernel`. The premise is not proved in the Book or in the shared library at the
Book's pin (hub issue #1864). The theorems that take it live in the namespace
`IsofibrationKernel`, so that their unconditional forms can take the plain names once the premise
is discharged.

## The premise

`IsofibrationKernel` is the case of isofibrations of Joyal's criterion for equivalences of
quasicategories, cited on hub #1864 as Cisinski, *Higher categories and homotopical algebra*,
[Theorem
3.9.7](https://people.math.rochester.edu/faculty/doug/otherpapers/cisinski-HCHA.pdf#page=149).
Its statement is that of ochachacha's probe on hub #1864 (2026-12-16, 10:32Z), which proves it
outside the shared library. Let `p : X ⟶ Y` be a quasicategory isofibration whose target `Y` is a
quasicategory. Suppose that `p` is essentially surjective on homotopy categories, and that every
induced map of shared right mapping spaces has a simplicial homotopy inverse. Then `p` has the
right lifting property against every monomorphism. The predicates are the shared ones,
`SSet.quasicategoryIsofibrations`, `SSet.mapHomotopyCategory` and
`Quasicategories.rightMappingSpaceMap`, so that a shared proof of this statement discharges the
premise by a single application.

## The route

The source deduces this direction from
[HTT Proposition 1.2.7.3, printed p. 39](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=57),
whose proof uses
[HTT Theorem 2.4.6.1, printed p. 136](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=154)
(Remark 2.2.5.9). That route is not formalized. Here, instead:

* **Full faithfulness through right mapping spaces.** For a map of quasicategories, full
  faithfulness in the sense of HTT Definition 1.2.10.1 holds exactly when every induced map of
  Book right mapping spaces has a simplicial homotopy inverse. Proposition 2.2.4.1 (proved in
  the Book by a non-source route) compares the coherent Homs with the Q-realized right mapping
  spaces. The projection of Proposition 2.2.2.7 compares those with the right mapping spaces
  themselves. Both comparisons are natural, and right mapping spaces are Kan complexes.
* **Reduction to an isofibration.** Quasicategory replacement reduces the claim to a map `g`
  between quasicategories. The shared factorization writes `g` as a categorical anodyne map
  followed by a quasicategory isofibration `q`. The first factor is a shared equivalence, hence
  a Book equivalence, so by two-out-of-three `q` is a Book equivalence. It is therefore
  essentially surjective and fully faithful. Full faithfulness gives the homotopy inverses the
  premise asks for, after transport to the shared right mapping spaces along
  `rightMappingSpaceIso`. The premise makes `q` a trivial fibration, hence a shared equivalence.

As Yonoha observed on hub #1864, the isofibration case of the criterion suffices: the version
for arbitrary maps tracked there is not needed. Yonoha's reduction replaces only the target. Here
both ends are replaced, since `isCategoricalEquivalence_iff_quasicategoryReplacement_map`
already transports the Book notion along that replacement.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- **The isofibration kernel of Joyal's criterion, an open premise (hub #1864).** Let
`p : X ⟶ Y` be a shared quasicategory isofibration whose target `Y` is a quasicategory, so that
`X` is one as well. If `p` is essentially surjective on homotopy categories and every induced
map `Quasicategories.rightMappingSpaceMap p x y` of shared right mapping spaces has a simplicial
homotopy inverse, then `p` has the right lifting property against all monomorphisms.

This is the case of isofibrations of Joyal's criterion (hub #1864 cites Cisinski,
Theorem 3.9.7), in the form of ochachacha's probe on hub #1864. The probe has not been moved into
the shared library, and the statement is **not proved** in the Book or in the shared library at
the Book's pin. It is a named `Prop`, not an axiom: the theorems in the namespace
`IsofibrationKernel` take it as an explicit argument. The essential surjectivity is written with
`mapHomotopyCategory p`, which is definitionally `(hoFunctor.map p).toFunctor`. -/
@[expose]
def IsofibrationKernel : Prop :=
  ∀ ⦃X Y : SSet.{u}⦄ [Y.Quasicategory] (p : X ⟶ Y), quasicategoryIsofibrations p →
    (mapHomotopyCategory p).EssSurj →
    (∀ x y : X _⦋0⦌,
      Quasicategories.HasSimplicialHomotopyInverse (Quasicategories.rightMappingSpaceMap p x y)) →
    (monomorphisms SSet.{u}).rlp p

namespace SimplicialMap

/-- **Full faithfulness through right mapping spaces.** A map `p` between quasicategories is
fully faithful in the sense of HTT Definition 1.2.10.1 exactly when every induced map
`rightMappingSpaceMap p x y` of Book right mapping spaces has a simplicial homotopy inverse.
The proof compares the coherent Homs with the right mapping spaces through the map of HTT
Proposition 2.2.4.1 and the projection of Proposition 2.2.2.7, both natural in `p`. -/
theorem isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (p : X ⟶ Y) :
    IsFullyFaithful p ↔ ∀ x y : X _⦋0⦌,
      Quasicategories.HasSimplicialHomotopyInverse (rightMappingSpaceMap p x y) := by
  rw [isFullyFaithful_iff Quasicategories.toKanHomotopyCategory]
  refine forall₂_congr fun x y ↦ ?_
  let K := Quasicategories.toKanHomotopyCategory.{u}
  have iso {A B : SSet.{u}} {f : A ⟶ B} (hf : simplicialGeometricWeakEquivalences f) :
      IsIso (K.map f) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1 hf
  have := iso (forall_simplicialGeometricWeakEquivalences_rightMappingComparison X x y)
  have := iso (forall_simplicialGeometricWeakEquivalences_rightMappingComparison Y
    (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y))
  have := iso (coherentRightMappingProjection_geometricWeakEquivalence (rightMappingSpace x y))
  have := iso (coherentRightMappingProjection_geometricWeakEquivalence
    (rightMappingSpace (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)))
  have := rightMappingSpace_kanComplex x y
  have := rightMappingSpace_kanComplex (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)
  rw [← Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan,
    ← isIso_comp_left_iff (K.map (rightMappingComparison x y)), ← K.map_comp,
    ← rightMappingComparison_naturality, K.map_comp, isIso_comp_right_iff,
    ← isIso_comp_right_iff _ (K.map (coherentRightMappingProjection.app _)), ← K.map_comp,
    coherentRightMappingProjection.naturality, K.map_comp, isIso_comp_left_iff]
  rfl

end SimplicialMap

namespace IsofibrationKernel

variable (hK : IsofibrationKernel.{u})
include hK

/-- **The converse of HTT Proposition 2.2.5.8, from the isofibration kernel.** Assuming
`IsofibrationKernel`, every categorical equivalence in the sense of HTT Definition 1.1.5.14 is a
weak categorical equivalence, that is, lies in the shared `SSet.categoricalEquivalences`. The
route is not the source's: see the module docstring. -/
theorem categoricalEquivalences_of_isCategoricalEquivalence {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : SimplicialMap.IsCategoricalEquivalence f) : categoricalEquivalences f := by
  rw [SimplicialMap.isCategoricalEquivalence_iff_quasicategoryReplacement_map] at hf
  rw [← categoricalEquivalences_quasicategoryReplacement_map_iff]
  generalize quasicategoryReplacement.map f = g at hf ⊢
  let d := factorizationData quasicategoryIsofibrations.llp quasicategoryIsofibrations g
  have hi : categoricalEquivalences d.i :=
    (quasicategoryIsofibrations_llp_le_categoricalAnodyneExtensions _ d.hi).2
  have hp : SimplicialMap.IsCategoricalEquivalence d.p :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hi).of_precomp
      (by rw [d.fac]; exact hf)
  let : InnerFibration d.p := ((quasicategoryIsofibrations_iff d.p).1 d.hp).1
  let : d.Z.Quasicategory := quasicategory_of_innerFibration d.p
  obtain ⟨hFF, hES⟩ := (SimplicialMap.isGeometricEquivalence_iff d.p).1 hp
  have hrlp : (monomorphisms SSet.{u}).rlp d.p := hK d.p d.hp hES fun x y ↦ by
    have := rightMappingSpace_kanComplex x y
    have := rightMappingSpace_kanComplex (d.p.app (op ⦋0⦌) x) (d.p.app (op ⦋0⦌) y)
    have := Quasicategories.rightMappingSpace_kanComplex x y
    have := Quasicategories.rightMappingSpace_kanComplex (d.p.app (op ⦋0⦌) x)
      (d.p.app (op ⦋0⦌) y)
    exact Quasicategories.hasSimplicialHomotopyInverse_of_iso_square _ _ _ _
      (rightMappingSpaceIso_naturality d.p x y)
      ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
        d.p).1 hFF x y)
  rw [← categoricalFibrations_inf_categoricalEquivalences] at hrlp
  rw [← d.fac]
  exact categoricalEquivalences.comp_mem _ _ hi hrlp.2

/-- **HTT Proposition 2.2.5.8, from the isofibration kernel.** Assuming `IsofibrationKernel`, a
map of simplicial sets is a categorical equivalence in the sense of HTT Definition 1.1.5.14
exactly when it is a weak categorical equivalence, that is, lies in the shared
`SSet.categoricalEquivalences`. Only the implication from Definition 1.1.5.14 uses the
premise. -/
theorem isCategoricalEquivalence_iff_categoricalEquivalences {X Y : SSet.{u}} (f : X ⟶ Y) :
    SimplicialMap.IsCategoricalEquivalence f ↔ categoricalEquivalences f :=
  ⟨hK.categoricalEquivalences_of_isCategoricalEquivalence f,
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences f⟩

end IsofibrationKernel

end HigherToposTheory

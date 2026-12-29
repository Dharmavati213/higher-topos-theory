module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

import HigherToposTheory.Chapter1.TypesPushouts
import LeanFormalizations.Quasicategories.SubcomplexRangePushout

/-!
# Attaching the terminal face of a simplicial mapping cylinder

In [HTT Proposition 3.1.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=174),
the mapping cylinder is a pushout along the time-zero face of the prism. Its
opposite face is still embedded when the attaching map identifies simplices
of the source. Gluing the inverse image of the base boundary to the full
terminal face gives the attaching subcomplex, with both maps into the cylinder.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- In the mapping cylinder of an arbitrary simplicial map, the time-one face
is a monomorphism. In each degree it is disjoint from the glued time-zero face. -/
theorem mono_terminalFace_of_isPushout
    {X Y Z : SSet.{u}} {f : X ⟶ Y} {prism : X ⊗ Δ[1] ⟶ Z} {target : Y ⟶ Z}
    (sq : IsPushout SSet.ι₀ f prism target) : Mono (SSet.ι₁ ≫ prism) := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨⟨n⟩⟩
  rw [mono_iff_injective]
  intro x y hxy
  have hdisjoint : SSet.ι₁.app (op ⦋n⦌) x ∉ Set.range (SSet.ι₀.app (op ⦋n⦌)) := by
    rintro ⟨w, hw⟩
    have htime := congrArg (fun s : (X ⊗ (Δ[1] : SSet.{u})) _⦋n⦌ ↦ s.2 0) hw
    change (0 : Fin 2) = 1 at htime
    exact Fin.zero_ne_one htime
  have hdegree := sq.map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋n⦌))
  have h := eq_of_isPushout_of_notMem_range hdegree hdisjoint hxy
  exact congrArg Prod.fst h

namespace SimplicialCylinderAttachment

variable {X Z S : SSet.{u}} (q : Z ⟶ S) (D : S.Subcomplex) (t : X ⟶ Z)

/-- The attaching subcomplex obtained by adjoining the time-one face to the
inverse image of the boundary in the cylinder. -/
abbrev attachingSubcomplex : Z.Subcomplex := D.preimage q ⊔ Subcomplex.range t

/-- The boundary of the time-one face lies in the restriction of the cylinder. -/
def restrictedTerminalFace : (D.preimage (t ≫ q) : SSet.{u}) ⟶ (D.preimage q : SSet.{u}) :=
  (D.preimage q).lift ((D.preimage (t ≫ q)).ι ≫ t) (by
    rw [← Subcomplex.image_eq_range, Subcomplex.preimage_comp]
    exact (D.preimage q).image_preimage_le t)

@[reassoc (attr := simp)]
theorem restrictedTerminalFace_ι :
    restrictedTerminalFace q D t ≫ (D.preimage q).ι = (D.preimage (t ≫ q)).ι ≫ t :=
  Subcomplex.lift_ι _ _

/-- The inclusion of the boundary-restricted cylinder into the attaching subcomplex. -/
def boundaryIn : (D.preimage q : SSet.{u}) ⟶ (attachingSubcomplex q D t : SSet.{u}) :=
  Subcomplex.homOfLE le_sup_left

/-- The inclusion of the whole time-one face into the attaching subcomplex. -/
def terminalFaceIn : X ⟶ (attachingSubcomplex q D t : SSet.{u}) :=
  (attachingSubcomplex q D t).lift t le_sup_right

@[reassoc (attr := simp)]
theorem boundaryIn_ι : boundaryIn q D t ≫ (attachingSubcomplex q D t).ι = (D.preimage q).ι :=
  Subcomplex.homOfLE_ι le_sup_left

@[reassoc (attr := simp)]
theorem terminalFaceIn_ι : terminalFaceIn q D t ≫ (attachingSubcomplex q D t).ι = t :=
  Subcomplex.lift_ι _ _

/-- For an embedded terminal face, the attaching subcomplex is the pushout of
the boundary-restricted cylinder and the full terminal face over their common
boundary. The map from this union to the cylinder is its subcomplex inclusion. -/
theorem isPushout_attachingSubcomplex [Mono t] :
    IsPushout (restrictedTerminalFace q D t) (D.preimage (t ≫ q)).ι
      (boundaryIn q D t) (terminalFaceIn q D t) := by
  have sq : CommSq (restrictedTerminalFace q D t) (D.preimage (t ≫ q)).ι
      (D.preimage q).ι t := ⟨restrictedTerminalFace_ι q D t⟩
  have hsup : Subcomplex.range (D.preimage q).ι ⊔ Subcomplex.range t =
      attachingSubcomplex q D t := by simp
  have hinf : Subcomplex.range (D.preimage q).ι ⊓ Subcomplex.range t =
      Subcomplex.range (restrictedTerminalFace q D t ≫ (D.preimage q).ι) := by
    rw [show Subcomplex.range (D.preimage q).ι = D.preimage q from Subfunctor.range_ι _,
      restrictedTerminalFace_ι]
    ext n z
    constructor
    · rintro ⟨hz, y, rfl⟩
      exact ⟨⟨y, hz⟩, rfl⟩
    · rintro ⟨⟨y, hy⟩, rfl⟩
      exact ⟨hy, y, rfl⟩
  let : Mono (restrictedTerminalFace q D t ≫ (D.preimage q).ι) := by
    rw [restrictedTerminalFace_ι]
    infer_instance
  have h := Subcomplex.isPushout_of_range_sup_inf sq hsup hinf
  convert h using 1 <;> apply (cancel_mono (attachingSubcomplex q D t).ι).1 <;> simp

end SimplicialCylinderAttachment

end HigherToposTheory

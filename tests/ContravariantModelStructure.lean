import HigherToposTheory
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.Isofibrations

/-!
Witnesses for the contravariant classes of HTT Remark 2.1.4.12 and the duals of Lemma 2.1.4.6 and
Proposition 2.1.4.9. Run with
`lake env lean -DwarningAsError=true tests/ContravariantModelStructure.lean`
after building the Book.

* The right horn `Λ[2, 2] ⊆ Δ[2]`, placed over `S` through an arbitrary 2-simplex of `S`, is a
  contravariant cofibration and a contravariant equivalence. Its reversal is left anodyne.
* A contravariant fibration fills right horns.
* The walking coherent isomorphism over the point is contravariantly fibrant, since the reversal
  of its structure map lifts against all monomorphisms, and its structure map is a right
  fibration.
-/

open CategoryTheory Limits MorphismProperty
open HigherToposTheory
open scoped Simplicial

universe u

namespace ContravariantModelStructureTests

noncomputable section

theorem isRightAnodyne_horn_two_two : IsRightAnodyne (SSet.horn.{u} 2 2).ι :=
  fun _ _ _ hp ↦ hp 1 2 (by decide)

/-- The horn `Λ[2, 2] ⊆ Δ[2]` over `S` through an arbitrary 2-simplex `σ` of `S`. -/
def rightHornOver {S : SSet.{u}} (σ : (Δ[2] : SSet.{u}) ⟶ S) :
    Over.mk ((SSet.horn.{u} 2 2).ι ≫ σ) ⟶ Over.mk σ :=
  Over.homMk (SSet.horn.{u} 2 2).ι rfl

-- The reversal of the right horn is left anodyne.
example : IsLeftAnodyne (SSet.opFunctor.map (SSet.horn.{u} 2 2).ι) :=
  isLeftAnodyne_op_of_isRightAnodyne isRightAnodyne_horn_two_two

/-! ### Dual of Lemma 2.1.4.6 and Proposition 2.1.4.9 (1) -/

example {S : SSet.{u}} (σ : (Δ[2] : SSet.{u}) ⟶ S) :
    contravariantHEquivalences S (rightHornOver σ) :=
  contravariantHEquivalences_of_isRightAnodyne _ isRightAnodyne_horn_two_two

example {S : SSet.{u}} (σ : (Δ[2] : SSet.{u}) ⟶ S) :
    (contravariantCofibrations S ⊓ contravariantHEquivalences S) (rightHornOver σ) :=
  contravariantCofibrations_inf_contravariantHEquivalences_of_isRightAnodyne _
    isRightAnodyne_horn_two_two

-- The reversed horn over `Sᵒᵖ` is a covariant cofibration and a covariant equivalence.
example {S : SSet.{u}} (σ : (Δ[2] : SSet.{u}) ⟶ S) :
    covariantCofibrations S.op ((overOpFunctor S).map (rightHornOver σ)) ∧
      covariantHEquivalences S.op ((overOpFunctor S).map (rightHornOver σ)) :=
  ⟨(contravariantCofibrations_iff_op _).1 ((contravariantCofibrations_iff _).2
      (inferInstanceAs (Mono (SSet.horn.{u} 2 2).ι))),
    (contravariantHEquivalences_iff _).1
      (contravariantHEquivalences_of_isRightAnodyne _ isRightAnodyne_horn_two_two)⟩

/-! ### Dual of Proposition 2.1.4.9 (2) and (3) -/

-- A contravariant fibration fills the right horns `Λ[2, 2]` and `Λ[3, 2]`.
example {S : SSet.{u}} {X Y : Over S} (p : X ⟶ Y) (hp : contravariantHFibrations S p) :
    HasLiftingProperty (SSet.horn.{u} 2 2).ι p.left :=
  isRightFibration_of_contravariantHFibrations hp 1 2 (by decide)

example {S : SSet.{u}} {X Y : Over S} (p : X ⟶ Y) (hp : contravariantHFibrations S p) :
    HasLiftingProperty (SSet.horn.{u} 3 2).ι p.left :=
  isRightFibration_of_contravariantHFibrations hp 2 2 (by decide)

/-- A map over `S` whose underlying map lifts against all monomorphisms is a contravariant
fibration: so does its reversal, and covariant cofibrations over `Sᵒᵖ` are monomorphisms. -/
theorem contravariantHFibrations_of_rlp_monomorphisms {S : SSet.{u}} {X Y : Over S}
    {p : X ⟶ Y} (hp : (monomorphisms SSet.{u}).rlp p.left) : contravariantHFibrations S p := by
  have hp' := (LeanFormalizations.Quasicategories.rlp_monomorphisms_op_iff p.left).2 hp
  refine (contravariantHFibrations_iff p).2 ((covariantHFibrations_iff _).2 fun _ _ i hi _ ↦ ?_)
  have : HasLiftingProperty i.left ((overOpFunctor S).map p).left :=
    hp' i.left ((covariantCofibrations_iff i).1 hi)
  exact HasLiftingProperty.over i _

/-- The walking coherent isomorphism over the point. -/
abbrev coherentIsoOver : Over (⊤_ SSet.{u}) :=
  Over.mk (terminal.from SSet.coherentIso.{u})

theorem contravariantHFibrations_coherentIsoToTerminal :
    contravariantHFibrations (⊤_ SSet.{u}) (Over.mkIdTerminal.from coherentIsoOver.{u}) :=
  contravariantHFibrations_of_rlp_monomorphisms (by
    rw [show (Over.mkIdTerminal.from coherentIsoOver.{u}).left =
      terminal.from SSet.coherentIso.{u} from terminal.hom_ext _ _]
    exact SSet.coherentIso.rlp_terminal_from)

-- The contravariantly fibrant object has a right fibration as structure map.
example : IsRightFibration coherentIsoOver.{u}.hom :=
  isRightFibration_hom_of_contravariantHFibrations _
    contravariantHFibrations_coherentIsoToTerminal

end

end ContravariantModelStructureTests

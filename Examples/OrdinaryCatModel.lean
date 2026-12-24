module

import HigherToposTheory.Chapter3.OrdinaryCatModel
import Mathlib.Logic.Equiv.Bool

open CategoryTheory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.OrdinaryCat

private def OneLabel := InducedCategory (Type) (fun _ : Unit => Bool)
private def TwoLabels := InducedCategory (Type) (fun _ : Bool => Bool)

private instance : Category OneLabel := inferInstanceAs
  (Category (InducedCategory (Type) (fun _ : Unit => Bool)))

private instance : Category TwoLabels := inferInstanceAs
  (Category (InducedCategory (Type) (fun _ : Bool => Bool)))

private def one : OneLabel := ()
private def first : TwoLabels := false
private def second : TwoLabels := true

private theorem first_ne_second : first ≠ second := Bool.false_ne_true

private def flip : first ≅ second := InducedCategory.isoMk (Equiv.boolNot.toIso)

private def includeFirst : OneLabel ⥤ TwoLabels where
  obj _ := first
  map k := InducedCategory.homMk k.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor with image the first label is an equivalence but cannot lift the
isomorphism from the first label to the second. -/
example : equivalences includeFirst.toCatHom ∧ ¬ isofibrations includeFirst.toCatHom := by
  let ff : includeFirst.FullyFaithful := { preimage := fun k => InducedCategory.homMk k.hom }
  refine ⟨{ full := ff.full, faithful := ff.faithful, essSurj := ⟨fun y =>
    ⟨one, ⟨InducedCategory.isoMk (Iso.refl Bool)⟩⟩⟩ }, ?_⟩
  intro h
  obtain ⟨_, endpoint, _, _⟩ := h one second flip
  exact first_ne_second endpoint

private noncomputable def pathFactor :=
  factorizationData (objectInjections ⊓ equivalences) isofibrations includeFirst.toCatHom

/-- The fibrational factor lifts the Boolean negation arrow to a distinct object.
The transported image of the lifted arrow still sends false to true. -/
example :
    let p := pathFactor.p.toFunctor
    let x := pathFactor.i.toFunctor.obj one
    ∃ (y : pathFactor.Z) (h : p.obj y = second) (e : x ≅ y),
      x ≠ y ∧ ((p.map e.hom ≫ eqToHom h).hom : Bool → Bool) false = true := by
  dsimp only
  have start : pathFactor.p.toFunctor.obj (pathFactor.i.toFunctor.obj one) = first :=
    Functor.congr_obj (congrArg Cat.Hom.toFunctor pathFactor.fac) one
  obtain ⟨y, hy, e, he⟩ := pathFactor.hp _ second (eqToIso start ≪≫ flip)
  refine ⟨y, hy, e, fun hxy => first_ne_second (start.symm.trans ((congrArg _ hxy).trans hy)), ?_⟩
  rw [he]
  have h : eqToHom start = InducedCategory.homMk (𝟙 Bool) := by
    apply InducedCategory.hom_ext
    exact eqToHom_map (inducedFunctor (fun _ : Bool => Bool)) start
  rw [Iso.trans_hom, eqToIso.hom, h]
  rfl

end HigherToposTheory.OrdinaryCat

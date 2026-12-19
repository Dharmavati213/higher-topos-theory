module

public import HigherToposTheory.Chapter1.SimplicialNerve
public import LeanFormalizations.Quasicategories.EnrichedJoinTransport
public import LeanFormalizations.Quasicategories.FilteredUniverse
public import LeanFormalizations.Quasicategories.SimplicialNerve.OrdinalThickeningUniverse

/-!
# Enriched ordinal thickenings across universe lift

The Hom isomorphisms for the lifted standard ordinal preserve identities and
composition of paths, so they give an enriched comparison natural in the
standard simplex. This supplies the ordinal comparison for transporting the
simplicial nerve and the counit of
[HTT Theorem 2.2.0.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=90)
(April 9, 2017, printed p. 72) to a common universe.
-/

@[expose] public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Opposite
open Functor.LaxMonoidal (μ)
open LeanFormalizations.Quasicategories (enrichedFunctorTransport)
open scoped Simplicial

universe u v

namespace HigherToposTheory

open SimplicialThickening

private abbrev ordinalObject (n : ℕ) (i : Fin (n + 1)) :
    SimplicialThickening (ULift.{u} (Fin (n + 1))) := ⟨⟨i⟩⟩

private theorem uliftTensor_app {X Y : SSet.{u}} (d : SimplexCategoryᵒᵖ)
    (a : ((SSet.uliftFunctor.{v, u}).obj X).obj d)
    (b : ((SSet.uliftFunctor.{v, u}).obj Y).obj d) :
    (μ SSet.uliftFunctor.{v, u} X Y).app d ⟨a, b⟩ = ⟨⟨a.down, b.down⟩⟩ := by
  apply ULift.ext
  apply Prod.ext
  · exact congrArg ULift.down
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (Functor.Monoidal.μ_fst SSet.uliftFunctor.{v, u} X Y) d) ⟨a, b⟩)
  · exact congrArg ULift.down
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (Functor.Monoidal.μ_snd SSet.uliftFunctor.{v, u} X Y) d) ⟨a, b⟩)

set_option backward.isDefEq.respectTransparency false in
private theorem uliftOrdinalHomIso_comp (n : ℕ) (i j k : Fin (n + 1)) :
    μ SSet.uliftFunctor.{v, u}
        (ordinalObject.{u} n i ⟶[SSet.{u}] ordinalObject.{u} n j)
        (ordinalObject.{u} n j ⟶[SSet.{u}] ordinalObject.{u} n k) ≫
      SSet.uliftFunctor.{v, u}.map
        (eComp SSet.{u} (ordinalObject n i) (ordinalObject n j) (ordinalObject n k)) ≫
      (uliftOrdinalHomIso.{u, v} n i k).hom =
    ((uliftOrdinalHomIso.{u, v} n i j).hom ⊗ₘ (uliftOrdinalHomIso.{u, v} n j k).hom) ≫
      eComp SSet.{max u v} (ordinalObject n i) (ordinalObject n j) (ordinalObject n k) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨a, b⟩
  change (uliftOrdinalHomIso.{u, v} n i k).hom.app d
      ((SSet.uliftFunctor.{v, u}.map
        (eComp SSet.{u} (ordinalObject n i) (ordinalObject n j) (ordinalObject n k))).app d
        ((μ SSet.uliftFunctor.{v, u} _ _).app d ⟨a, b⟩)) = _
  rw [uliftTensor_app]
  apply nerve.ext_of_isThin (C := Path (ULift.up.{max u v} i) (ULift.up.{max u v} k))
    (n := d)
  funext l
  apply Path.ext
  change (((uliftOrdinalHomIso.{u, v} n i k).hom.app d
      ⟨a.down.prod' b.down ⋙ compFunctor (ordinalObject n i) (ordinalObject n j)
        (ordinalObject n k)⟩).obj l).I =
    (((uliftOrdinalHomIso.{u, v} n i j).hom.app d a).obj l).I ∪
      (((uliftOrdinalHomIso.{u, v} n j k).hom.app d b).obj l).I
  rw [uliftOrdinalHomIso_hom_app_obj_I, uliftOrdinalHomIso_hom_app_obj_I,
    uliftOrdinalHomIso_hom_app_obj_I]
  exact Set.image_union _ _ _

/-- The enrichment lift of the standard ordinal thickening maps to the thickening in
the common universe by relabeling vertices and using the actual ordinal Hom isomorphisms. -/
noncomputable def uliftOrdinalEnrichedFunctor (n : ℕ) :
    EnrichedFunctor SSet.{max u v}
      (TransportEnrichment SSet.uliftFunctor.{v, u} (SimplicialThickening (ULift.{u} (Fin (n + 1)))))
      (SimplicialThickening (ULift.{max u v} (Fin (n + 1)))) where
  obj x := ⟨⟨(show SimplicialThickening (ULift.{u} (Fin (n + 1))) from x).as.down⟩⟩
  map x y :=
    (uliftOrdinalHomIso.{u, v} n
      (show SimplicialThickening (ULift.{u} (Fin (n + 1))) from x).as.down
      (show SimplicialThickening (ULift.{u} (Fin (n + 1))) from y).as.down).hom
  map_id x := by
    change SimplicialThickening (ULift.{u} (Fin (n + 1))) at x
    obtain ⟨⟨i⟩⟩ := x
    exact hom_ext_of_subsingleton _ _
  map_comp x y z := by
    change SimplicialThickening (ULift.{u} (Fin (n + 1))) at x y z
    obtain ⟨⟨i⟩⟩ := x
    obtain ⟨⟨j⟩⟩ := y
    obtain ⟨⟨k⟩⟩ := z
    exact (Category.assoc _ _ _).trans (uliftOrdinalHomIso_comp n i j k)

/-- The comparison is natural in every standard simplex operator. -/
theorem uliftOrdinalEnrichedFunctor_naturality {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    (enrichedFunctorTransport SSet.uliftFunctor.{v, u} (functor f.toOrderHom.uliftMap)).comp
        SSet.{max u v} (uliftOrdinalEnrichedFunctor.{u, v} m) =
      (uliftOrdinalEnrichedFunctor.{u, v} n).comp SSet.{max u v}
        (functor f.toOrderHom.uliftMap) := by
  refine EnrichedFunctor.ext SSet.{max u v} (fun _ ↦ rfl) fun x y ↦ ?_
  change SimplicialThickening (ULift.{u} (Fin (n + 1))) at x y
  obtain ⟨⟨i⟩⟩ := x
  obtain ⟨⟨j⟩⟩ := y
  exact uliftOrdinalHomIso_naturality.{u, v} f i j

end HigherToposTheory

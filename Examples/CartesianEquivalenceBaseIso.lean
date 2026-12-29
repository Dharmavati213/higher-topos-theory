import HigherToposTheory.Chapter3.CartesianEquivalenceBaseIso
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure

/-! The transport in HTT Remark 3.1.4.6 applies to a nonterminal base and a noninvertible
slice map, with the underlying vertex inclusion retained by postcomposition. -/

open CategoryTheory MonoidalCategory HigherToposTheory HigherToposTheory.MarkedSSet SSet
open scoped Simplicial

universe u

namespace CartesianEquivalenceBaseIsoExamples

private abbrev B : SSet.{u} := Δ[1] ⊗ 𝟙_ SSet.{u}

private abbrev e : B.{u} ≅ Δ[1] := ρ_ (Δ[1] : SSet.{u})

private abbrev interval : MarkedSSetOver B.{u} :=
  MarkedSSetOver.mk (flat.obj Δ[1]) e.inv

private abbrev vertex : MarkedSSetOver B.{u} :=
  MarkedSSetOver.mk (flat.obj Δ[0]) (stdSimplex.δ 1 ≫ e.inv)

private def inclusion : vertex.{u} ⟶ interval.{u} :=
  Over.homMk (flat.map (stdSimplex.δ 1)) (hom_ext rfl)

example : (((Over.map (sharp.map e.hom)).map inclusion).left).hom =
    (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := rfl

example : ¬ IsIso inclusion.{u} := by
  intro h
  exact SimplicialMap.not_isCategoricalEquivalence_stdSimplex_δ_one
    (.of_isIso ((Over.forget (sharp.obj B) ⋙ MarkedSSet.forget).map inclusion))

example :
    IsCartesianEquivalence ((Over.map (sharp.map e.hom)).map inclusion.{u}) ↔
      IsCartesianEquivalence inclusion.{u} :=
  isCartesianEquivalence_map_baseIso_iff e inclusion

example (Z : MarkedSSetOver B.{u}) :
    (flatMapOverBaseIso e interval Z).hom ≫
        flatMapOverPrecomp ((Over.map (sharp.map e.hom)).map inclusion)
          ((Over.map (sharp.map e.hom)).obj Z) =
      flatMapOverPrecomp inclusion Z ≫ (flatMapOverBaseIso e vertex Z).hom :=
  flatMapOverBaseIso_naturality e inclusion Z

-- The identity test over the old base becomes the natural marking of the unitor.
example :
    (Over.map (sharp.map e.hom)).obj
        (MarkedSSetOver.mk (natural (𝟙 B) (isCartesianFibration_of_isIso (𝟙 B))) (𝟙 B)) =
      MarkedSSetOver.mk (natural e.hom (isCartesianFibration_of_isIso e.hom)) e.hom :=
  map_baseIso_natural e _ _ (Category.id_comp _)

end CartesianEquivalenceBaseIsoExamples

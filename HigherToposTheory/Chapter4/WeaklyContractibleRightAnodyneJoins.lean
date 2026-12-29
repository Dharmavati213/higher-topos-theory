module

public import HigherToposTheory.Chapter4.RightAnodyneJoins
import HigherToposTheory.Chapter5.FilteredContractible
import LeanFormalizations.Quasicategories.KanQuillenCriterion

/-!
# Right anodyne joins with a weakly contractible right factor

[HTT Lemma 4.2.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=269)
(April 2017, printed p. 251) follows from the point case and the weak
equivalence of the chosen vertex inclusion. The Kan–Quillen criterion
supplies the anodyne vertex hypothesis of the existing join theorem.
-/

public section

open CategoryTheory Limits
open LeanFormalizations.Quasicategories
  (toKanHomotopyCategory anodyneExtensions_of_mono_of_isIso_toKanHomotopyCategory_map)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

/-- Every vertex inclusion in a geometrically weakly contractible simplicial
set is Kan anodyne. -/
theorem anodyneExtensions_vertex_of_isWeaklyContractible {B : SSet.{u}}
    (b : (Δ[0] : SSet.{u}) ⟶ B) (hB : IsWeaklyContractible B) :
    SSet.anodyneExtensions b := by
  let terminalMap := SSet.stdSimplex.isTerminalObj₀.from B
  have hbt : b ≫ terminalMap = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  let : Mono b := mono_of_mono_fac hbt
  let G := toKanHomotopyCategory.{u}
  let : IsIso (G.map terminalMap) :=
    (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map B).1 hB
  let : IsIso (G.map b ≫ G.map terminalMap) := by
    rw [← CategoryTheory.Functor.map_comp, hbt, CategoryTheory.Functor.map_id]
    infer_instance
  exact anodyneExtensions_of_mono_of_isIso_toKanHomotopyCategory_map b
    (IsIso.of_isIso_comp_right (G.map b) (G.map terminalMap))

/-- HTT Lemma 4.2.3.6. Joining a monomorphism on the right with a weakly
contractible simplicial set gives a right anodyne map. -/
theorem isRightAnodyne_simplicialJoin_map_of_weaklyContractible
    {A₀ A B : SSet.{u}} (f : A₀ ⟶ A) [Mono f] (hB : IsWeaklyContractible B) :
    IsRightAnodyne (simplicialJoinBifunctor.map (f ×ₘ 𝟙 B)) := by
  obtain ⟨x⟩ := hB.nonempty
  let b := SSet.yonedaEquiv.symm x
  exact isRightAnodyne_simplicialJoin_map_of_anodyne_vertex f b
    (anodyneExtensions_vertex_of_isWeaklyContractible b hB)

end HigherToposTheory

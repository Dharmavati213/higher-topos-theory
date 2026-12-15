module

public import HigherToposTheory.Chapter4.Cofinality
public import LeanFormalizations.Quasicategories.CofinalComposition
import LeanFormalizations.Quasicategories.RightAnodyneCartesianProduct
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Composition of cofinal maps

HTT Proposition 4.1.1.3(2), Corollary 4.1.1.13 and Corollary 4.1.2.2
(April 9, 2017, printed pp. 223, 228 and 229,
[PDF pp. 241–247](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=241)).

Assertion (2) of Proposition 4.1.1.3 is the shared composition and one-sided
cancellation theorem `LeanFormalizations.Quasicategories.isRightCofinal_comp_iff`,
transported along `isCofinal_iff_isRightCofinal`.

Corollary 4.1.1.13 follows the source. Factor a cofinal map as a right anodyne
map followed by a trivial Kan fibration (Corollary 4.1.1.12). Both classes are
stable under the product `K ⊗ -` with a simplicial set `K`, which is the
pointwise Cartesian product `K × -` of HTT. The two products then compose by
assertion (2).

HTT deduces Corollary 4.1.2.2 from the contravariant model structure of §2.1.4
through Proposition 4.1.2.1, which is not formalized. Here it follows instead
from assertions (2) and (4) of Proposition 4.1.1.3. The hypothesis that `j` is
a cofibration is the hypothesis that it is a monomorphism.

All simplicial sets lie in one universe `u`, as in `HigherToposTheory.IsCofinal`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty
open LeanFormalizations.Quasicategories
  (isRightCofinal_comp_iff rightAnodyneExtensions_cartesianPushoutProduct)

universe u

namespace HigherToposTheory

open SSet

/-- HTT Proposition 4.1.1.3(2). If `f` is cofinal, then `g` is cofinal if and
only if `f ≫ g` is cofinal. -/
theorem isCofinal_comp_iff {K K' K'' : SSet.{u}} {f : K ⟶ K'} (hf : IsCofinal f)
    (g : K' ⟶ K'') : IsCofinal (f ≫ g) ↔ IsCofinal g := by
  rw [isCofinal_iff_isRightCofinal, isCofinal_iff_isRightCofinal]
  exact isRightCofinal_comp_iff ((isCofinal_iff_isRightCofinal f).1 hf) g

/-- Cofinal maps compose (one direction of HTT Proposition 4.1.1.3(2)). -/
theorem IsCofinal.comp {K K' K'' : SSet.{u}} {f : K ⟶ K'} {g : K' ⟶ K''}
    (hf : IsCofinal f) (hg : IsCofinal g) : IsCofinal (f ≫ g) :=
  (isCofinal_comp_iff hf g).2 hg

/-- The product `K ⊗ i` of a simplicial set with a right anodyne map is right
anodyne. This is the pushout-product with the monomorphism `∅ ⟶ K`. -/
theorem IsRightAnodyne.whiskerLeft {S S' : SSet.{u}} {i : S ⟶ S'} (hi : IsRightAnodyne i)
    (K : SSet.{u}) : IsRightAnodyne (K ◁ i) := by
  rw [isRightAnodyne_iff_rightAnodyneExtensions] at hi ⊢
  exact rightAnodyneExtensions_cartesianPushoutProduct hi
    (Functor.PushoutObjObj.ofIsInitialLeft (curriedTensor SSet) (initial.to K) i
      initialIsInitial)

/-- If `g` has the right lifting property with respect to `i`, then so does its
product `K ⊗ g` with any object `K`. -/
theorem hasLiftingProperty_whiskerLeft {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {A B Y Z : C} (i : A ⟶ B) (g : Y ⟶ Z) [HasLiftingProperty i g] (K : C) :
    HasLiftingProperty i (K ◁ g) where
  sq_hasLift {t b} sq := by
    have sq' : CommSq (t ≫ snd K Y) i g (b ≫ snd K Z) :=
      ⟨by rw [Category.assoc, ← whiskerLeft_snd, ← Category.assoc, sq.w, Category.assoc]⟩
    refine ⟨⟨{ l := lift (b ≫ fst K Z) sq'.lift, fac_left := ?_, fac_right := ?_ }⟩⟩
    · ext
      · rw [Category.assoc, lift_fst, ← Category.assoc, ← sq.w, Category.assoc,
          whiskerLeft_fst]
      · rw [Category.assoc, lift_snd, sq'.fac_left]
    · ext
      · rw [Category.assoc, whiskerLeft_fst, lift_fst]
      · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, lift_snd, sq'.fac_right]

/-- The product `K ⊗ g` of a simplicial set with a trivial Kan fibration is a
trivial Kan fibration. -/
theorem trivialKanFibrations_whiskerLeft {Y Z : SSet.{u}} {g : Y ⟶ Z}
    (hg : trivialKanFibrations g) (K : SSet.{u}) : trivialKanFibrations (K ◁ g) :=
  fun _ _ i hi ↦ by
    have := hg i hi
    exact hasLiftingProperty_whiskerLeft i g K

/-- HTT Corollary 4.1.1.13. If `p : S ⟶ S'` is cofinal, then for every
simplicial set `K` the product map `K ⊗ S ⟶ K ⊗ S'` is cofinal. -/
theorem IsCofinal.whiskerLeft {S S' : SSet.{u}} {p : S ⟶ S'} (hp : IsCofinal p)
    (K : SSet.{u}) : IsCofinal (K ◁ p) := by
  obtain ⟨Y, i, g, hi, hg, rfl⟩ :=
    (isCofinal_iff_exists_isRightAnodyne_trivialKanFibrations p).1 hp
  rw [MonoidalCategory.whiskerLeft_comp]
  exact (isCofinal_of_isRightAnodyne (hi.whiskerLeft K)).comp
    (isCofinal_of_trivialKanFibrations (trivialKanFibrations_whiskerLeft hg K))

/-- HTT Corollary 4.1.2.2. Let `i : A ⟶ B` and `j : B ⟶ C` be maps of
simplicial sets. If `i` and `i ≫ j` are right anodyne and `j` is a
monomorphism, then `j` is right anodyne. -/
theorem isRightAnodyne_of_comp {A B C : SSet.{u}} {i : A ⟶ B} {j : B ⟶ C} [Mono j]
    (hi : IsRightAnodyne i) (hij : IsRightAnodyne (i ≫ j)) : IsRightAnodyne j := by
  rw [← isCofinal_iff_isRightAnodyne_of_mono]
  exact (isCofinal_comp_iff (isCofinal_of_isRightAnodyne hi) j).1
    (isCofinal_of_isRightAnodyne hij)

end HigherToposTheory

import HigherToposTheory.Chapter2.ArrowBifibrations

/-!
Narrow-import regressions for HTT Proposition 2.4.7.10 and Corollaries 2.4.7.11 and 2.4.7.12. Run
with `lake env lean -DwarningAsError=true tests/ArrowBifibrationsImports.lean` after building the
Book.
-/

open CategoryTheory Limits HigherToposTheory SSet CartesianMonoidalCategory MonoidalCategory
open LeanFormalizations.Quasicategories (arrowEndpoint sectionSpace)
open scoped Simplicial

universe u

namespace ArrowBifibrationsImportTests

noncomputable section

open SSet.HomotopyCategory (homMk)

/-! The relative prisms. -/

-- A last outer horn by `∂Δ^{n+1}` lifts along an inner fibration over an ∞-category when its
-- corner edge `(m, n + 1) ⟶ (m + 1, n + 1)` is an equivalence.
example {X Y : SSet.{u}} [Y.Quasicategory] (q : X ⟶ Y) [InnerFibration q] (m n : ℕ)
    {f : ((horn (m + 1) (Fin.last (m + 1))).unionProd (boundary (n + 1)) : SSet.{u}) ⟶ X}
    {g : (Δ[m + 1] : SSet.{u}) ⊗ Δ[n + 1] ⟶ Y}
    (sq : CommSq f ((horn (m + 1) (Fin.last (m + 1))).unionProd (boundary (n + 1))).ι q g)
    (hf : Nonempty (Edge.mk' (f.app (Opposite.op ⦋1⦌) (lastOuterHornPrismCorner m n))).InvStruct) :
    sq.HasLift :=
  hasLift_lastOuterHornPrism_of_invStruct q m n sq hf

example (m n : ℕ) : ((lastOuterHornPrismCorner.{u} m n).1 : (Δ[m + 1] ⊗ Δ[n + 1] : SSet.{u}) _⦋1⦌) =
    (stdSimplex.objEquiv.symm
      (SimplexCategory.mkOfLe (Fin.last m).castSucc (Fin.last (m + 1)) (Fin.le_last _)),
      stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋n + 1⦌ (Fin.last (n + 1)))) :=
  rfl

/-! Proposition 2.4.7.10. -/

example {M : SSet.{u}} (q : M ⟶ Δ[1]) :
    correspondenceSections q = sectionSpace q (𝟙 Δ[1]) := rfl

example {M : SSet.{u}} (q : M ⟶ Δ[1]) (i : Fin 2) :
    correspondenceFiber q i =
      pullback q (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := rfl

-- Evaluation at a vertex restricts the cylinder of a family of sections to that vertex.
example {M K : SSet.{u}} {q : M ⟶ Δ[1]} (a : K ⟶ correspondenceSections q) (i : Fin 2) :
    a ≫ correspondenceEvaluation q i ≫ pullback.fst _ _ =
      lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ sectionsCylinder a :=
  comp_correspondenceEvaluation_fst a i

example {M K : SSet.{u}} {q : M ⟶ Δ[1]} (a : K ⟶ correspondenceSections q) :
    sectionsCylinder a ≫ q = snd K Δ[1] :=
  sectionsCylinder_comp a

-- The target comes first.
example {M : SSet.{u}} (q : M ⟶ Δ[1]) :
    correspondenceEndpoints q =
      lift (correspondenceEvaluation q 1) (correspondenceEvaluation q 0) := rfl

example {M : SSet.{u}} (q : M ⟶ Δ[1]) [InnerFibration q] :
    IsBifibration (correspondenceEndpoints q) :=
  isBifibration_correspondenceEndpoints q

/-! Base change. -/

example {X S T X' S' T' : SSet.{u}} {p : X ⟶ S ⊗ T} (hp : IsBifibration p)
    {p' : X' ⟶ S' ⊗ T'} {g : X' ⟶ X} {a : S' ⟶ S} {b : T' ⟶ T}
    (h : IsPullback g p' p (a ⊗ₘ b)) : IsBifibration p' :=
  hp.of_isPullback h

/-! Corollary 2.4.7.11. -/

example (C : SSet.{u}) [C.Quasicategory] :
    IsBifibration (lift (arrowEndpoint C 1) (arrowEndpoint C 0)) :=
  isBifibration_arrowEndpoint C

example (C : SSet.{u}) : (ihom (Δ[1] : SSet.{u})).obj C ≅ correspondenceSections (snd C Δ[1]) :=
  arrowSectionsIso C

example (C : SSet.{u}) (i : Fin 2) : C ≅ correspondenceFiber (snd C Δ[1]) i :=
  productFiberIso C i

/-! Corollary 2.4.7.12. -/

example {C D : SSet.{u}} (f : C ⟶ D) :
    arrowTargetPullbackSource f = pullback.fst (arrowEndpoint D 1) f ≫ arrowEndpoint D 0 := rfl

example {C D : SSet.{u}} (f : C ⟶ D) [D.Quasicategory] :
    IsBifibration (arrowTargetPullbackProj f) :=
  isBifibration_arrowTargetPullbackProj f

example {C D : SSet.{u}} (f : C ⟶ D) [C.Quasicategory] [D.Quasicategory] :
    IsCartesianFibration (arrowTargetPullbackSource f) :=
  isCartesianFibration_arrowTargetPullbackSource f

example {C D : SSet.{u}} (f : C ⟶ D) [C.Quasicategory] [D.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ arrowTargetPullback f) :
    IsCartesianEdge (arrowTargetPullbackSource f) e ↔
      IsIso (homMk (Edge.mk' (yonedaEquiv (e ≫ pullback.snd _ _)))) :=
  isCartesianEdge_arrowTargetPullbackSource_iff f e

example {C D : SSet.{u}} (f : C ⟶ D) [C.Quasicategory] [D.Quasicategory]
    {x y : (arrowTargetPullback f) _⦋0⦌} (e : Edge x y) :
    IsCartesianEdge (arrowTargetPullbackSource f) (yonedaEquiv.symm e.edge) ↔
      IsIso (homMk (e.map (pullback.snd _ _))) :=
  isCartesianEdge_arrowTargetPullbackSource_iff_isIso f e

end

end ArrowBifibrationsImportTests

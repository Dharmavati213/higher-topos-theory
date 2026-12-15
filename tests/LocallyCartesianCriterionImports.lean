import HigherToposTheory.Chapter2.LocallyCartesianCriterion

/-!
Narrow-import regressions for HTT Lemma 2.4.2.7 and Proposition 2.4.2.8. Run with
`lake env lean -DwarningAsError=true tests/LocallyCartesianCriterionImports.lean` after building
the Book.
-/

open CategoryTheory Limits MorphismProperty Opposite HigherToposTheory SSet
open scoped Simplicial

universe u

namespace LocallyCartesianCriterionImportTests

noncomputable section

/-! Lemma 2.4.2.7, all three conditions, for a locally Cartesian fibration. -/

example {X S : SSet.{u}} {p : X ⟶ S} (hp : IsLocallyCartesianFibration p)
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    List.TFAE [IsCartesianEdge p f,
      ∀ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 0 ≫ σ = f →
        (IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ σ) ↔
          IsLocallyCartesianEdge p (stdSimplex.δ 1 ≫ σ)),
      ∀ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 0 ≫ σ = f →
        IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ σ) →
          IsLocallyCartesianEdge p (stdSimplex.δ 1 ≫ σ)] :=
  hp.isCartesianEdge_tfae f

-- (3) ⇒ (1) on its own.
example {X S : SSet.{u}} {p : X ⟶ S} (hp : IsLocallyCartesianFibration p)
    {f : (Δ[1] : SSet.{u}) ⟶ X}
    (h : ∀ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 0 ≫ σ = f →
      IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ σ) →
        IsLocallyCartesianEdge p (stdSimplex.δ 1 ≫ σ)) :
    IsCartesianEdge p f :=
  hp.isCartesianEdge_of_forall_long_of_first h

-- (3) ⇒ (1) over a standard simplex, with `f` over the final edge.
example {Y : SSet.{u}} {n : ℕ} (q : Y ⟶ Δ[0 + n + 2]) (hq : IsLocallyCartesianFibration q)
    {f : (Δ[1] : SSet.{u}) ⟶ Y} (hf : f ≫ q = stdSimplexLastEdge n)
    (h : ∀ σ : (Δ[2] : SSet.{u}) ⟶ Y, stdSimplex.δ 0 ≫ σ = f →
      IsLocallyCartesianEdge q (stdSimplex.δ 2 ≫ σ) →
        IsLocallyCartesianEdge q (stdSimplex.δ 1 ≫ σ)) :
    IsCartesianEdge q f :=
  isCartesianEdge_of_forall_long_of_first_stdSimplex q hq hf h

/-! Proposition 2.4.2.8. -/

example {X S : SSet.{u}} {p : X ⟶ S} (hp : IsLocallyCartesianFibration p) :
    List.TFAE [IsCartesianFibration p,
      ∀ σ : (Δ[2] : SSet.{u}) ⟶ X, IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ σ) →
        IsLocallyCartesianEdge p (stdSimplex.δ 0 ≫ σ) →
          IsLocallyCartesianEdge p (stdSimplex.δ 1 ≫ σ),
      ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsLocallyCartesianEdge p e → IsCartesianEdge p e] :=
  hp.isCartesianFibration_tfae

-- (2) ⇒ (3) on its own.
example {X S : SSet.{u}} {p : X ⟶ S} (hp : IsLocallyCartesianFibration p)
    (h2 : ∀ σ : (Δ[2] : SSet.{u}) ⟶ X, IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ σ) →
      IsLocallyCartesianEdge p (stdSimplex.δ 0 ≫ σ) →
        IsLocallyCartesianEdge p (stdSimplex.δ 1 ≫ σ))
    {e : (Δ[1] : SSet.{u}) ⟶ X} (he : IsLocallyCartesianEdge p e) : IsCartesianEdge p e :=
  hp.isCartesianEdge_of_isLocallyCartesianEdge_of_forall_long h2 he

/-! Base change. -/

example {X' X S' S : SSet.{u}} {a : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S}
    (pb : IsPullback a p' p g) (hp : IsLocallyCartesianFibration p) :
    IsLocallyCartesianFibration p' :=
  hp.of_isPullback pb

example {X' X S' S : SSet.{u}} {a : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S}
    (pb : IsPullback a p' p g) {f : (Δ[1] : SSet.{u}) ⟶ X'}
    (h : ∀ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 0 ≫ σ = f ≫ a →
      IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ σ) →
        IsLocallyCartesianEdge p (stdSimplex.δ 1 ≫ σ)) :
    ∀ σ : (Δ[2] : SSet.{u}) ⟶ X', stdSimplex.δ 0 ≫ σ = f →
      IsLocallyCartesianEdge p' (stdSimplex.δ 2 ≫ σ) →
        IsLocallyCartesianEdge p' (stdSimplex.δ 1 ≫ σ) :=
  forall_long_of_first_of_isPullback pb h

/-! Strict overcategory fibers. -/

example {l m : ℕ} (r : (Δ[l] : SSet.{u}) ⟶ Δ[m]) (v : (Δ[0] : SSet.{u}) ⟶ Δ[m]) (n : ℕ) :
    Subsingleton ((simplicialOvercategoryFiber r v) _⦋n⦌) :=
  subsingleton_simplicialOvercategoryFiber_stdSimplex r v n

example {l m : ℕ} (r : (Δ[l] : SSet.{u}) ⟶ Δ[m]) (v : (Δ[0] : SSet.{u}) ⟶ Δ[m]) :
    Nonempty ((simplicialOvercategoryFiber r v) _⦋0⦌) ↔
      SSet.yonedaEquiv v 0 ≤ SSet.yonedaEquiv r 0 :=
  ⟨fun ⟨x⟩ ↦ le_of_simplicialOvercategoryFiber_stdSimplex r v x,
    nonempty_simplicialOvercategoryFiber_stdSimplex r v⟩

example {K P X T S : SSet.{u}} {a : P ⟶ X} {b : P ⟶ T} {p : X ⟶ S} {k : T ⟶ S}
    (h : IsPullback a b p k) (r : K ⟶ P) (z : (Δ[0] : SSet.{u}) ⟶ P) :
    IsPullback (simplicialOvercategoryFiberChange r (𝟙 K) a (r := r ≫ a) (by simp) z)
      (simplicialOvercategoryFiberChange r (𝟙 K) b (r := r ≫ b) (by simp) z)
      (simplicialOvercategoryFiberChange (r ≫ a) (𝟙 K) p (r := r ≫ a ≫ p) (by simp) (z ≫ a))
      (simplicialOvercategoryFiberChange (r ≫ b) (𝟙 K) k (r := r ≫ a ≫ p) (by simp [h.w])
          (z ≫ b) ≫
        (simplicialOvercategoryFiberCongr rfl
          (by rw [Category.assoc, Category.assoc, h.w])).hom) :=
  isPullback_simplicialOvercategoryFiberChange h r _ _ _ _ z

/-! Restriction to the target over a vertex. -/

example {C D : SSet.{u}} (p : C ⟶ D) (f : (Δ[1] : SSet.{u}) ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C)
    [IsIso (cartesianEdgeFiberSquareBottom p f x)] :
    trivialKanFibrations (cartesianEdgeFiberSquareTop f x) ↔
      trivialKanFibrations (cartesianEdgeFiberComparison p f x) :=
  trivialKanFibrations_cartesianEdgeFiberSquareTop_iff p f x

example {C : SSet.{u}} [C.Quasicategory] (σ : (Δ[2] : SSet.{u}) ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C)
    (h₂ : trivialKanFibrations (cartesianEdgeFiberSquareTop (stdSimplex.δ 2 ≫ σ) x))
    (h₁ : trivialKanFibrations (cartesianEdgeFiberSquareTop (stdSimplex.δ 1 ≫ σ) x)) :
    trivialKanFibrations (cartesianEdgeFiberSquareTop (stdSimplex.δ 0 ≫ σ) x) :=
  trivialKanFibrations_cartesianEdgeFiberSquareTop_of_triangle σ x h₂ h₁

example {Y : SSet.{u}} {m : ℕ} (q : Y ⟶ Δ[m]) {e : (Δ[1] : SSet.{u}) ⟶ Y}
    (he : IsLocallyCartesianEdge q e) (z : (Δ[0] : SSet.{u}) ⟶ Y)
    (hz : z ≫ q = stdSimplex.δ (1 : Fin 2) ≫ e ≫ q) :
    trivialKanFibrations (cartesianEdgeFiberSquareTop e z) :=
  trivialKanFibrations_cartesianEdgeFiberSquareTop_of_isLocallyCartesianEdge q he z hz

end

end LocallyCartesianCriterionImportTests

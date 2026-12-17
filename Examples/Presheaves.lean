import HigherToposTheory.Chapter5.Presheaves

/-!
Examples for HTT Definition 5.1.0.1 and Remark 5.1.0.2.
-/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u

namespace PresheavesTests
noncomputable section

-- Definition 5.1.0.1: presheaves on `Δ[1]` and on `Δ[0]` form quasicategories in `SSet.{u + 1}`.
example : SSet.{u + 1} := presheaves (Δ[1] : SSet.{u})
example : Quasicategory (presheaves (Δ[1] : SSet.{u})) := inferInstance
example : Quasicategory (presheaves (Δ[0] : SSet.{u})) := inferInstance
example (S : SSet.{u}) : Quasicategory (presheaves S) := presheaves.quasicategory S

-- The constant presheaf at a Kan complex is the constant map at its vertex of `spaces`.
private abbrev point : KanCat.{u} := KanCat.of ((SimplicialObject.const (Type u)).obj PUnit)

example : (presheaves (Δ[1] : SSet.{u})) _⦋0⦌ := presheaves.const _ point
example (S : SSet.{u}) (X : KanCat.{u}) :
    presheaves.vertexEquiv S (presheaves.const S X) = SSet.const (spaces.ofKan X) := by
  simp

-- Remark 5.1.0.2: presheaves are the `spaces`-valued presheaves.
example (S : SSet.{u}) : presheaves S = presheavesWith.{u + 1} spaces.{u} S :=
  presheaves_eq_presheavesWith S

-- `P(Δ⁰)` is isomorphic to `spaces`, compatibly with the constant presheaves.
example : presheaves (Δ[0] : SSet.{u}) ≅ spaces.{u} := presheaves.pointIso
example (X : KanCat.{u}) :
    presheaves.pointIso.hom.app _ (presheaves.const Δ[0] X) = spaces.ofKan X := by
  rw [presheaves.pointIso_hom_app, presheaves.pointVertexEquiv_const]

end
end PresheavesTests

open CategoryTheory Limits HigherToposTheory

universe v

namespace PresheavesImportTests
noncomputable section

-- `P(S)` is a quasicategory, e.g. for `S = Δ[1]`, `Δ[0]`, a horn and a nerve.
example : (presheaves (Δ[1] : SSet.{u})).Quasicategory := inferInstance
example : (presheaves (Δ[0] : SSet.{u})).Quasicategory := inferInstance
example : (presheaves (Λ[2, 1] : SSet.{u})).Quasicategory := inferInstance
example : (presheaves (nerve (ULift.{u} (Fin 3)))).Quasicategory := inferInstance

-- Constant presheaves, at the point and at the empty Kan complex.
private abbrev point : KanCat.{u} := KanCat.of ((SimplicialObject.const (Type u)).obj PUnit)
private abbrev empty : KanCat.{u} := KanCat.of ((SimplicialObject.const (Type u)).obj PEmpty)

example (S : SSet.{u}) : (presheaves S) _⦋0⦌ := presheaves.const S point

example (S : SSet.{u}) : (presheavesWith (nerve (ULift.{u} (Fin 2))) S).Quasicategory :=
  inferInstance

/-! ### The point -/

example : IsTerminal ((SSet.uliftFunctor.{v, u}).obj (Δ[0] : SSet.{u}).op) :=
  isTerminalUliftOpPoint
example : presheaves (Δ[0] : SSet.{u}) ≅ spaces.{u} := presheaves.pointIso
example : (presheaves (Δ[0] : SSet.{u})) _⦋0⦌ ≃ spaces.{u} _⦋0⦌ := presheaves.pointVertexEquiv
example (X : KanCat.{u}) : presheaves.pointVertexEquiv (presheaves.const Δ[0] X) = spaces.ofKan X :=
  presheaves.pointVertexEquiv_const X
example (x : (presheaves (Δ[0] : SSet.{u})) _⦋0⦌) :
    presheaves.pointIso.hom.app _ x = presheaves.pointVertexEquiv x :=
  presheaves.pointIso_hom_app x

-- Distinct Kan complexes give distinct constant presheaves on `Δ[0]`.
example : presheaves.const (Δ[0] : SSet.{u}) point ≠ presheaves.const Δ[0] empty := by
  intro h
  have hne : Nonempty ((spaces.vertexEquiv (spaces.ofKan point.{u})).obj _⦋0⦌) := ⟨PUnit.unit⟩
  rw [← presheaves.pointVertexEquiv_const, h, presheaves.pointVertexEquiv_const] at hne
  exact hne.elim fun x ↦ x.elim

end
end PresheavesImportTests

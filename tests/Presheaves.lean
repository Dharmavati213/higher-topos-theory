import HigherToposTheory

/-!
Root-import regressions for HTT Definition 5.1.0.1 and Remark 5.1.0.2.
Run with `lake env lean -DwarningAsError=true tests/Presheaves.lean`
after building the Book.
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

import HigherToposTheory.Chapter5.Presheaves

/-!
Narrow-import witnesses for HTT Definition 5.1.0.1 and Remark 5.1.0.2.
Run with `lake env lean -DwarningAsError=true tests/PresheavesImports.lean`
after building the Book.
-/

open CategoryTheory Limits HigherToposTheory
open scoped Simplicial

universe u v

namespace PresheavesImportTests
noncomputable section

/-! ### Definition 5.1.0.1 and universes -/

-- `P(S)` is the functor simplicial set from the lifted opposite of `S` to `spaces`.
example (S : SSet.{u}) : SSet.{u + 1} := presheaves S
example (S : SSet.{u}) :
    presheaves S = functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj S.op) spaces.{u} :=
  rfl

-- Lifting and passing to the opposite commute by definition.
example (S : SSet.{u}) :
    (SSet.uliftFunctor.{v, u}).obj S.op = ((SSet.uliftFunctor.{v, u}).obj S).op :=
  rfl

-- Mathlib's opposite reverses the faces, as in HTT §1.2.1.
example (S : SSet.{u}) (n : ℕ) (i : Fin (n + 2)) (x : S.op _⦋n + 1⦌) :
    S.op.δ i x = SSet.opObjEquiv.symm (S.δ i.rev (SSet.opObjEquiv x)) :=
  SSet.op_δ S i x

-- Likewise it reverses the degeneracies.
example (S : SSet.{u}) (n : ℕ) (i : Fin (n + 1)) (x : S.op _⦋n⦌) :
    S.op.σ i x = SSet.opObjEquiv.symm (S.σ i.rev (SSet.opObjEquiv x)) :=
  SSet.op_σ S i x

-- `P(S)` is a quasicategory, e.g. for `S = Δ[1]`, `Δ[0]`, a horn and a nerve.
example : (presheaves (Δ[1] : SSet.{u})).Quasicategory := inferInstance
example : (presheaves (Δ[0] : SSet.{u})).Quasicategory := inferInstance
example : (presheaves (Λ[2, 1] : SSet.{u})).Quasicategory := inferInstance
example : (presheaves (nerve (ULift.{u} (Fin 3)))).Quasicategory := inferInstance

-- Its vertices are maps from the lifted opposite of `S` to `spaces`.
example (S : SSet.{u}) :
    (presheaves S) _⦋0⦌ ≃ ((SSet.uliftFunctor.{u + 1, u}).obj S.op ⟶ spaces.{u}) :=
  presheaves.vertexEquiv S

-- Constant presheaves, at the point and at the empty Kan complex.
private abbrev point : KanCat.{u} := KanCat.of ((SimplicialObject.const (Type u)).obj PUnit)
private abbrev empty : KanCat.{u} := KanCat.of ((SimplicialObject.const (Type u)).obj PEmpty)

example (S : SSet.{u}) : (presheaves S) _⦋0⦌ := presheaves.const S point
example (S : SSet.{u}) (X : KanCat.{u}) :
    presheaves.vertexEquiv S (presheaves.const S X) =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.yonedaEquiv.symm (spaces.ofKan X) :=
  (presheaves.vertexEquiv S).apply_symm_apply _

/-! ### Remark 5.1.0.2 -/

-- `C`-valued presheaves on `S` form a quasicategory for every quasicategory `C`.
example (C : SSet.{u}) [C.Quasicategory] (S : SSet.{u}) :
    (presheavesWith C S).Quasicategory := inferInstance
example (S : SSet.{u}) : (presheavesWith (nerve (ULift.{u} (Fin 2))) S).Quasicategory :=
  inferInstance
example (S : SSet.{u}) : (presheavesWith.{u + 1} spaces.{u} S).Quasicategory := inferInstance

-- Presheaves are the `spaces`-valued presheaves.
example (S : SSet.{u}) : presheaves S = presheavesWith.{u + 1} spaces.{u} S :=
  presheaves_eq_presheavesWith S

-- In a single universe no lift is needed, up to isomorphism.
example (C S : SSet.{u}) :
    presheavesWith.{u, u} C S ≅ functorSimplicialSet S.op C :=
  presheavesWithIsoFunctorSimplicialSet C S

-- A simplicial set in `SSet.{u + 1}` has presheaves of small spaces as well.
example (S : SSet.{u + 1}) : (presheavesWith.{u + 1, u + 1} spaces.{u} S).Quasicategory :=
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

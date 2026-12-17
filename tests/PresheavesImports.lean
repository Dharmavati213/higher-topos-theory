import HigherToposTheory.Chapter5.Presheaves

/-!
Import checks for HTT Definition 5.1.0.1 and Remark 5.1.0.2.
See `Examples/Presheaves.lean` for witnesses.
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

-- Its vertices are maps from the lifted opposite of `S` to `spaces`.
example (S : SSet.{u}) :
    (presheaves S) _⦋0⦌ ≃ ((SSet.uliftFunctor.{u + 1, u}).obj S.op ⟶ spaces.{u}) :=
  presheaves.vertexEquiv S

example (S : SSet.{u}) (X : KanCat.{u}) :
    presheaves.vertexEquiv S (presheaves.const S X) =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.yonedaEquiv.symm (spaces.ofKan X) :=
  (presheaves.vertexEquiv S).apply_symm_apply _

/-! ### Remark 5.1.0.2 -/

-- `C`-valued presheaves on `S` form a quasicategory for every quasicategory `C`.
example (C : SSet.{u}) [C.Quasicategory] (S : SSet.{u}) :
    (presheavesWith C S).Quasicategory := inferInstance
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

end
end PresheavesImportTests

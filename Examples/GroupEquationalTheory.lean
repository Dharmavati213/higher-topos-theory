module

import HigherToposTheory.Chapter5.EquationalTheoryIndCategories
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# Groups as an equational theory

Groups are the models of the equational theory with a binary operation, a constant and a unary
operation, and with associativity, the left unit law and the left inverse law as equations. The
category of models is equivalent to Mathlib's category of groups, and a group is finitely presented
in the usual sense if and only if the corresponding model is finitely presented. So the case of
groups in HTT Example 5.3.0.1 is an instance of the statement for equational theories.
-/

open CategoryTheory FirstOrder Language HigherToposTheory

universe u

namespace GroupEquationalTheory

/-- The operations of a group. -/
inductive Operation : ℕ → Type u
  | mul : Operation 2
  | one : Operation 0
  | inv : Operation 1

/-- The signature of groups. -/
def signature : Language.{u, 0} := ⟨Operation, fun _ ↦ Empty⟩

private abbrev mulOp : signature.{u}.Functions 2 := Operation.mul
private abbrev oneOp : signature.{u}.Functions 0 := Operation.one
private abbrev invOp : signature.{u}.Functions 1 := Operation.inv

/-- The equations `(xy)z = x(yz)`, `1x = x` and `x⁻¹x = 1`. -/
inductive Axiom : (n : ℕ) → signature.{u}.Term (Fin n) × signature.{u}.Term (Fin n) → Prop
  | assoc : Axiom 3
      (mulOp.apply₂ (mulOp.apply₂ (.var 0) (.var 1)) (.var 2),
        mulOp.apply₂ (.var 0) (mulOp.apply₂ (.var 1) (.var 2)))
  | one_mul : Axiom 1 (mulOp.apply₂ (Constants.term oneOp) (.var 0), .var 0)
  | inv_mul : Axiom 1 (mulOp.apply₂ (invOp.apply₁ (.var 0)) (.var 0), Constants.term oneOp)

/-- The equational theory of groups. -/
def theory : EquationalTheory.{u} where
  signature := signature
  isAlgebraic _ := inferInstanceAs (IsEmpty Empty)
  equations n := {e | Axiom n e}

private def mulT : theory.{u}.signature.Functions 2 := Operation.mul
private def oneT : theory.{u}.signature.Functions 0 := Operation.one
private def invT : theory.{u}.signature.Functions 1 := Operation.inv

/-- The operations of a group as a structure for the signature. -/
@[reducible] def groupStructure (G : Type u) [Group G] : theory.{u}.signature.Structure G where
  funMap {n} (o : Operation n) := match o with
    | .mul => fun x ↦ x 0 * x 1
    | .one => fun _ ↦ 1
    | .inv => fun x ↦ (x 0)⁻¹
  RelMap r := isEmptyElim r

/-- The model given by a group. -/
def ofGroup (G : Type u) [Group G] : theory.{u}.Model where
  carrier := G
  str := groupStructure G
  realize_eq he v := by
    cases he with
    | assoc => exact mul_assoc (v 0) (v 1) (v 2)
    | one_mul => exact one_mul (v 0)
    | inv_mul => exact inv_mul_cancel (v 0)

/-- The group structure on a model. -/
@[reducible] def groupOfModel (M : theory.{u}.Model) : Group M :=
  letI : Mul M := ⟨fun a b ↦ Structure.funMap mulT ![a, b]⟩
  letI : Inv M := ⟨fun a ↦ Structure.funMap invT ![a]⟩
  letI : One M := ⟨Structure.funMap oneT default⟩
  Group.ofLeftAxioms
    (fun a b c ↦ by
      have h := M.realize_eq (T := theory) Axiom.assoc ![a, b, c]
      change (mulT.apply₂ (mulT.apply₂ (.var 0) (.var 1)) (.var 2)).realize _ =
        (mulT.apply₂ (.var 0) (mulT.apply₂ (.var 1) (.var 2))).realize _ at h
      simp only [Term.realize_functions_apply₂] at h
      exact h)
    (fun a ↦ by
      have h := M.realize_eq (T := theory) Axiom.one_mul ![a]
      change (mulT.apply₂ (Constants.term oneT) (.var 0)).realize _ = Term.realize _ (.var 0) at h
      simp only [Term.realize_functions_apply₂, Term.realize_constants] at h
      exact h)
    (fun a ↦ by
      have h := M.realize_eq (T := theory) Axiom.inv_mul ![a]
      change (mulT.apply₂ (invT.apply₁ (.var 0)) (.var 0)).realize _ =
        (Constants.term oneT).realize _ at h
      simp only [Term.realize_functions_apply₂, Term.realize_functions_apply₁,
        Term.realize_constants] at h
      exact h)

/-- Groups as models of the theory. -/
def groupsToModels : GrpCat.{u} ⥤ theory.{u}.Model where
  obj G := ofGroup G
  map {G H} f := EquationalTheory.Model.ofHom (M := ofGroup G) (N := ofGroup H)
    { toFun := f
      map_fun' := by
        intro n o x
        change Operation n at o
        cases o with
        | mul => exact MonoidHom.map_mul f.hom (x 0 : G) (x 1 : G)
        | one => exact MonoidHom.map_one f.hom
        | inv => exact MonoidHom.map_inv f.hom (x 0 : G)
      map_rel' := fun r ↦ isEmptyElim r }

instance : groupsToModels.{u}.IsEquivalence where
  faithful := ⟨fun {G H f g} h ↦ by
    ext x
    exact ConcreteCategory.congr_hom h x⟩
  full := ⟨fun {G H} φ ↦
    ⟨GrpCat.ofHom (MonoidHom.mk' (fun x : G ↦ (φ x : H)) fun a b ↦
      EquationalTheory.Model.map_funMap φ mulT ![a, b]), rfl⟩⟩
  essSurj := ⟨fun M ↦ by
    let := groupOfModel M
    let f : ofGroup M ⟶ M := EquationalTheory.Model.ofHom (M := ofGroup M)
      { toFun := id
        map_fun' := by
          intro n o x
          change Operation n at o
          cases o with
          | mul => exact congrArg (Structure.funMap (M := M) mulT) (show ![x 0, x 1] = x by
              funext i; fin_cases i <;> rfl)
          | one => exact congrArg (Structure.funMap (M := M) oneT) (Subsingleton.elim _ _)
          | inv => exact congrArg (Structure.funMap (M := M) invT) (show ![x 0] = x by
              funext i; fin_cases i; rfl)
        map_rel' := fun r ↦ isEmptyElim r }
    have : IsIso f := EquationalTheory.Model.isIso_of_bijective f
      (Function.bijective_id (α := M.carrier))
    let e : ofGroup M ≅ M := asIso f
    exact ⟨GrpCat.of M, ⟨e⟩⟩⟩

/-- The two notions of finite presentation agree. Both characterize the finitely presentable
objects. -/
theorem isFinitelyPresented_iff (G : GrpCat.{u}) :
    EquationalTheory.IsFinitelyPresented (groupsToModels.obj G) ↔ Group.IsFinitelyPresented G := by
  have : Fact (Cardinal.aleph0.{u}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  rw [← EquationalTheory.isFinitelyPresentable_iff,
    ← isFinitelyPresentable_iff_finitelyPresentedGroup]
  exact isCardinalPresentable_iff_of_isEquivalence G Cardinal.aleph0.{u} groupsToModels

end GroupEquationalTheory

module

public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import HigherToposTheory.Chapter3.MarkedTriangleRestrictions

import HigherToposTheory.Chapter3.MarkedPushoutProducts

/-!
# Extending a marked family along a factorization at the final vertex

The first step of [HTT Proposition 3.2.2.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=202)
extends a marked family over a standard simplex after a cofibration–trivial Kan
fibration factorization on the final fiber. The marked final-vertex inclusion
is a retract of the product of the simplex and the marked terminal endpoint.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

/-- The final vertex of a fully marked standard simplex. -/
abbrev markedFinalVertex (n : ℕ) : flat.obj (Δ[0] : SSet.{u}) ⟶ sharp.obj Δ[n] :=
  (flatHomEquiv _ _).symm (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)))

private def finalVertexIndicator (n : ℕ) : Fin (n + 1) →o Fin 2 where
  toFun a := if a = Fin.last n then 1 else 0
  monotone' a b hab := by
    by_cases ha : a = Fin.last n
    · have hb : b = Fin.last n := le_antisymm (Fin.le_last b) (ha ▸ hab)
      simp [ha, hb]
    · simp [ha]

private def finalVertexFold (n : ℕ) : Fin (n + 1) × Fin 2 →o Fin (n + 1) where
  toFun a := if a.2 = 1 then Fin.last n else a.1
  monotone' a b hab := by
    by_cases hb : b.2 = 1
    · simp [hb, Fin.le_last]
    · have ha : a.2 ≠ 1 := fun ha ↦ hb (le_antisymm (Fin.le_last _) (ha ▸ hab.2))
      simpa [ha, hb] using hab.1

/-- The final vertex inclusion into a fully marked standard simplex is marked anodyne. -/
theorem markedAnodyne_markedFinalVertex (n : ℕ) : markedAnodyne (markedFinalVertex.{u} n) := by
  let T := flat.obj (Δ[0] : SSet.{u})
  let S := sharp.obj (Δ[n] : SSet.{u})
  let I := sharp.obj (Δ[1] : SSet.{u})
  let j := markedFinalVertex.{u} n
  let e := markedFinalVertex.{u} 1
  let s : S ⟶ S ⊗ I := ⟨HornPrism.section_ (finalVertexIndicator n), fun _ ↦ ⟨trivial, trivial⟩⟩
  let r : S ⊗ I ⟶ S := (sharpHomEquiv _ _).symm (HornPrism.retraction (finalVertexFold n))
  have he : markedAnodyne e := by
    have hEnd : (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1)) :
        (Δ[0] : SSet.{u}) ⟶ Δ[1]) = stdSimplex.δ 0 := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro k
      fin_cases k
      rfl
    change markedAnodyne ((flatHomEquiv _ _).symm _)
    rw [hEnd]
    exact markedAnodyne_terminalVertexToSharpEdge
  have hs : j ≫ s = lift j (𝟙 T) ≫ (S ◁ e) := by
    apply hom_ext
    apply SSet.yonedaEquiv.injective
    apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k
    · rfl
    · change (if Fin.last n = Fin.last n then (1 : Fin 2) else 0) = 1
      simp
  have hr : (S ◁ e) ≫ r = snd S T ≫ j := by
    apply hom_ext
    ext d : 1
    apply ConcreteCategory.hom_ext
    intro x
    apply stdSimplex.ext
    intro k
    rfl
  have hsr : s ≫ r = 𝟙 S := by
    apply hom_ext
    exact HornPrism.section_retraction fun a ↦ by
      change (if (if a = Fin.last n then (1 : Fin 2) else 0) = 1 then Fin.last n else a) = a
      split_ifs <;> simp_all
  let retract : RetractArrow j (S ◁ e) :=
    { i := Arrow.homMk (lift j (𝟙 T)) s hs.symm
      r := Arrow.homMk (snd S T) r hr.symm
      retract := Arrow.hom_ext _ _ (lift_snd _ _) hsr }
  exact markedAnodyne.of_retract retract (markedAnodyne_whiskerLeft he S)

/-- Evaluate a marked parameter family at a specified marked vertex. -/
noncomputable def atMarkedVertex (A : SSet.{u}) {S : MarkedSSet.{u}}
    (j : flat.obj (Δ[0] : SSet.{u}) ⟶ S) : flat.obj A ⟶ flat.obj A ⊗ S :=
  lift (𝟙 _) (isTerminalFlatStdSimplexZero.from _ ≫ j)

@[reassoc (attr := simp)]
theorem atMarkedVertex_fst (A : SSet.{u}) {S : MarkedSSet.{u}}
    (j : flat.obj (Δ[0] : SSet.{u}) ⟶ S) :
    atMarkedVertex A j ≫ fst _ _ = 𝟙 (flat.obj A) := lift_fst _ _

@[reassoc (attr := simp)]
theorem atMarkedVertex_snd (A : SSet.{u}) {S : MarkedSSet.{u}}
    (j : flat.obj (Δ[0] : SSet.{u}) ⟶ S) :
    atMarkedVertex A j ≫ snd _ _ = isTerminalFlatStdSimplexZero.from _ ≫ j :=
  lift_snd _ _

private theorem fst_atMarkedVertex (A : SSet.{u}) {S : MarkedSSet.{u}}
    (j : flat.obj (Δ[0] : SSet.{u}) ⟶ S) :
    fst (flat.obj A) (flat.obj Δ[0]) ≫ atMarkedVertex A j = flat.obj A ◁ j := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [atMarkedVertex, whiskerLeft_fst]
  · simp only [Category.assoc, atMarkedVertex, lift_snd, whiskerLeft_snd]
    rw [← Category.assoc, isTerminalFlatStdSimplexZero.hom_ext (fst _ _ ≫ _) (snd _ _)]

/-- Restrict a marked family to the actual simplicial pullback at the given vertex. -/
noncomputable def markedFamilyVertexMap {A : SSet.{u}} {V S : MarkedSSet.{u}}
    (q : V ⟶ S) (j : flat.obj (Δ[0] : SSet.{u}) ⟶ S)
    (s : flat.obj A ⊗ S ⟶ V) (hs : s ≫ q = snd _ _) : A ⟶ pullback q.hom j.hom :=
  pullback.lift ((atMarkedVertex A j).hom ≫ s.hom) (stdSimplex.isTerminalObj₀.from A) (by
    have h := congrArg Hom.hom hs
    change s.hom ≫ q.hom = (snd (flat.obj A) S).hom at h
    calc
      ((atMarkedVertex A j).hom ≫ s.hom) ≫ q.hom =
          (atMarkedVertex A j).hom ≫ (s.hom ≫ q.hom) := Category.assoc _ _ _
      _ = (atMarkedVertex A j ≫ snd _ _).hom := congrArg ((atMarkedVertex A j).hom ≫ ·) h
      _ = _ := congrArg Hom.hom (atMarkedVertex_snd A j))

@[reassoc (attr := simp)]
theorem markedFamilyVertexMap_fst {A : SSet.{u}} {V S : MarkedSSet.{u}}
    (q : V ⟶ S) (j : flat.obj (Δ[0] : SSet.{u}) ⟶ S)
    (s : flat.obj A ⊗ S ⟶ V) (hs : s ≫ q = snd _ _) :
    markedFamilyVertexMap q j s hs ≫ pullback.fst q.hom j.hom =
      (atMarkedVertex A j).hom ≫ s.hom := pullback.lift_fst _ _ _

/-- Factor at the chosen vertex and extend the family using the prescribed
lifting property for the product of an arbitrary parameter monomorphism with
that vertex inclusion. This gives the common extension argument for the
Cartesian final vertex and the coCartesian initial vertex. -/
theorem exists_markedFamilyExtension_atVertex
    {A : SSet.{u}} {V S : MarkedSSet.{u}} (q : V ⟶ S)
    (j : flat.obj (Δ[0] : SSet.{u}) ⟶ S)
    (hLift : ∀ {C D : SSet.{u}} (i : C ⟶ D) [Mono i],
      HasLiftingProperty
        (Functor.PushoutObjObj.ofHasPushout (curriedTensor MarkedSSet.{u}) (flat.map i) j).ι q)
    (s : flat.obj A ⊗ S ⟶ V) (hs : s ≫ q = snd _ _) :
    ∃ (F : MapFactorizationData (monomorphisms SSet.{u}) trivialKanFibrations
        (markedFamilyVertexMap q j s hs))
      (s' : flat.obj F.Z ⊗ S ⟶ V) (hs' : s' ≫ q = snd _ _),
      (flat.map F.i ▷ S) ≫ s' = s ∧ markedFamilyVertexMap q j s' hs' = F.p := by
  let F := factorizationData (monomorphisms SSet.{u}) trivialKanFibrations (markedFamilyVertexMap q j s hs)
  let T := flat.obj (Δ[0] : SSet.{u})
  let bOnVertex : flat.obj F.Z ⟶ V :=
    (flatHomEquiv _ _).symm (F.p ≫ pullback.fst q.hom j.hom)
  let b : flat.obj F.Z ⊗ T ⟶ V := fst _ _ ≫ bOnVertex
  have hb : b ≫ q = snd _ _ ≫ j := by
    apply hom_ext
    simp only [b, comp_hom, fst_hom, snd_hom, Category.assoc]
    change fst F.Z Δ[0] ≫ F.p ≫ pullback.fst q.hom j.hom ≫ q.hom = snd F.Z Δ[0] ≫ j.hom
    rw [pullback.condition]
    simp only [← Category.assoc]
    exact congrArg (· ≫ j.hom) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have overlap : (flat.map F.i ▷ T) ≫ b = (flat.obj A ◁ j) ≫ s := by
    rw [← fst_atMarkedVertex A j]
    apply hom_ext
    simp only [b, comp_hom, fst_hom, Category.assoc, whiskerRight_fst_assoc]
    change fst A Δ[0] ≫ F.i ≫ F.p ≫ pullback.fst q.hom j.hom =
      fst A Δ[0] ≫ (atMarkedVertex A j).hom ≫ s.hom
    rw [← Category.assoc F.i F.p, F.fac, markedFamilyVertexMap_fst]
  let pushout := Functor.PushoutObjObj.ofHasPushout (curriedTensor MarkedSSet.{u}) (flat.map F.i) j
  let glued := pushout.isPushout.desc b s overlap
  have hSquare : CommSq glued pushout.ι q (snd (flat.obj F.Z) S) := by
    constructor
    apply pushout.hom_ext
    · rw [← Category.assoc, pushout.isPushout.inl_desc, hb, ← Category.assoc, pushout.inl_ι]
      exact (whiskerLeft_snd _ _).symm
    · rw [← Category.assoc, pushout.isPushout.inr_desc, hs, ← Category.assoc, pushout.inr_ι]
      exact (whiskerRight_snd _ _).symm
  let : Mono F.i := F.hi
  obtain ⟨L⟩ := ((hLift F.i).sq_hasLift hSquare).exists_lift
  refine ⟨F, L.l, L.fac_right, ?_, ?_⟩
  · change ((curriedTensor MarkedSSet.{u}).map (flat.map F.i)).app S ≫ L.l = s
    rw [← pushout.inr_ι, Category.assoc, L.fac_left, pushout.isPushout.inr_desc]
  · apply pullback.hom_ext
    · rw [markedFamilyVertexMap_fst]
      have hVertex : (flat.obj F.Z ◁ j) ≫ L.l = b := by
        change ((curriedTensor MarkedSSet.{u}).obj (flat.obj F.Z)).map j ≫ L.l = b
        rw [← pushout.inl_ι, Category.assoc, L.fac_left, pushout.isPushout.inl_desc]
      let a : flat.obj F.Z ⟶ flat.obj F.Z ⊗ T :=
        lift (𝟙 _) (isTerminalFlatStdSimplexZero.from _)
      have ha : a ≫ (flat.obj F.Z ◁ j) = atMarkedVertex F.Z j :=
        lift_whiskerLeft _ _ _
      have hRestriction : atMarkedVertex F.Z j ≫ L.l = bOnVertex := by
        calc
          atMarkedVertex F.Z j ≫ L.l = a ≫ ((flat.obj F.Z ◁ j) ≫ L.l) :=
            (congrArg (· ≫ L.l) ha.symm).trans (Category.assoc _ _ _)
          _ = a ≫ b := congrArg (a ≫ ·) hVertex
          _ = bOnVertex := (lift_fst_assoc _ _ _).trans (Category.id_comp _)
      exact congrArg Hom.hom hRestriction
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Include the final vertex in the second coordinate of a marked family. -/
noncomputable def atFinalVertex (A : SSet.{u}) (n : ℕ) :
    flat.obj A ⟶ flat.obj A ⊗ sharp.obj Δ[n] := atMarkedVertex A (markedFinalVertex n)

/-- Evaluating at the final vertex leaves the parameter coordinate unchanged. -/
@[reassoc (attr := simp)]
theorem atFinalVertex_fst (A : SSet.{u}) (n : ℕ) :
    atFinalVertex A n ≫ fst _ _ = 𝟙 (flat.obj A) := atMarkedVertex_fst A _

/-- Restrict a marked family over `Δ[n]` to the actual pullback over its final vertex. -/
noncomputable def markedFamilyFinalFiberMap {n : ℕ} {A X : SSet.{u}} {p : X ⟶ Δ[n]}
    {hp : IsCartesianFibration p} (s : flat.obj A ⊗ sharp.obj Δ[n] ⟶ natural p hp)
    (hs : s ≫ naturalHom p hp = snd _ _) : A ⟶ pullback p (markedFinalVertex n).hom :=
  markedFamilyVertexMap (naturalHom p hp) (markedFinalVertex n) s hs

/-- The first projection of the final-fiber restriction evaluates the family at the final vertex. -/
@[reassoc (attr := simp)]
theorem markedFamilyFinalFiberMap_fst {n : ℕ} {A X : SSet.{u}} {p : X ⟶ Δ[n]}
    {hp : IsCartesianFibration p} (s : flat.obj A ⊗ sharp.obj Δ[n] ⟶ natural p hp)
    (hs : s ≫ naturalHom p hp = snd _ _) :
    markedFamilyFinalFiberMap s hs ≫ pullback.fst p (markedFinalVertex n).hom =
      (atFinalVertex A n).hom ≫ s.hom := markedFamilyVertexMap_fst _ _ s hs

/-- Extending the marked family preserves its monomorphism–trivial Kan fibration
factorization at the final vertex. -/
theorem exists_markedFamilyExtension_finalFiber {n : ℕ} {A X : SSet.{u}} {p : X ⟶ Δ[n]}
    (hp : IsCartesianFibration p) (s : flat.obj A ⊗ sharp.obj Δ[n] ⟶ natural p hp)
    (hs : s ≫ naturalHom p hp = snd _ _) :
    ∃ (F : MapFactorizationData (monomorphisms SSet.{u}) trivialKanFibrations
        (markedFamilyFinalFiberMap s hs))
      (s' : flat.obj F.Z ⊗ sharp.obj Δ[n] ⟶ natural p hp)
      (hs' : s' ≫ naturalHom p hp = snd _ _),
      (flat.map F.i ▷ sharp.obj Δ[n]) ≫ s' = s ∧ markedFamilyFinalFiberMap s' hs' = F.p := by
  apply exists_markedFamilyExtension_atVertex (naturalHom p hp) (markedFinalVertex n) _ s hs
  intro C D i hm
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor MarkedSSet.{u}) (flat.map i) (markedFinalVertex n)
  exact rlp_markedAnodyne_naturalHom hp P.ι
    ((markedAnodyne_pushoutProduct_iff P).1 <| (markedAnodyne_pushoutProduct_comm).1
      (markedAnodyne_pushoutProduct (markedAnodyne_markedFinalVertex n)
        ((cofibrations_iff _).2 hm)))

end HigherToposTheory.MarkedSSet

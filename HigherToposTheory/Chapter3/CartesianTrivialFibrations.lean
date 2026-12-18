module

public import HigherToposTheory.Chapter3.CartesianEquivalences
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts

/-!
# Maps lifting against marked cofibrations

Part (3) of the proof of
[HTT Proposition 3.1.3.7, printed p. 160](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=178)
shows that a map over a
simplicial set with the right lifting property against all marked cofibrations
is a Cartesian equivalence.
-/

public section

open CategoryTheory Limits MorphismProperty CartesianMonoidalCategory MonoidalCategory SSet Simplicial
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory.MarkedSSet

/-- The cofibrations of marked simplicial sets over a fixed base. -/
abbrev cofibrationsOver (S : SSet.{u}) : MorphismProperty (MarkedSSetOver S) :=
  cofibrations.inverseImage (Over.forget (sharp.obj S))

variable {S : SSet.{u}} {X Y : MarkedSSetOver S}

/-- A lifting problem for a cofibration against the left component of a slice map
can be placed over the base using the bottom map of the square. -/
private theorem hasLiftingProperty_left {p : X ⟶ Y} (hp : (cofibrationsOver S).rlp p)
    {A B : MarkedSSet.{u}} (i : A ⟶ B) (hi : cofibrations i) :
    HasLiftingProperty i p.left := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  let g := b ≫ Y.hom
  have ha : a ≫ X.hom = i ≫ g := by
    rw [← Over.w p, reassoc_of% sq.w]
  let i' : Over.mk (i ≫ g) ⟶ Over.mk g := Over.homMk i rfl
  let a' : Over.mk (i ≫ g) ⟶ X := Over.homMk a ha
  let b' : Over.mk g ⟶ Y := Over.homMk b rfl
  have sq' : CommSq a' i' p b' := ⟨Over.OverMorphism.ext sq.w⟩
  have := hp i' hi
  exact ⟨⟨{ l := sq'.lift.left
            fac_left := congrArg CommaMorphism.left sq'.fac_left
            fac_right := congrArg CommaMorphism.left sq'.fac_right }⟩⟩

/-- The lifting property in the marked slice is equivalent to the underlying trivial
Kan lifting property together with reflection of marked edges. -/
theorem rlp_cofibrationsOver_iff (p : X ⟶ Y) :
    (cofibrationsOver S).rlp p ↔
      (monomorphisms SSet.{u}).rlp p.left.hom ∧
        ∀ e : (Δ[1] : SSet.{u}) ⟶ X.left.obj,
          e ≫ p.left.hom ∈ Y.left.marked → e ∈ X.left.marked := by
  constructor
  · intro hp
    refine ⟨?_, ?_⟩
    · intro A B i hi
      exact (hasLiftingProperty_flat_map_iff p.left i).1
        (hasLiftingProperty_left hp (flat.map i) ((cofibrations_iff _).2 hi))
    · intro e he
      let E : Set ((Δ[1] : SSet.{u}) ⟶ Δ[1]) := {𝟙 _}
      let i : flat.obj (Δ[1] : SSet.{u}) ⟶ ofEdges Δ[1] E :=
        ⟨𝟙 _, fun {k} hk ↦ by rw [Category.comp_id]; exact Or.inr hk⟩
      let a := (flatHomEquiv (Δ[1] : SSet.{u}) X.left).symm e
      let b := ofEdgesLift E Y.left (e ≫ p.left.hom) (by
        rintro _ rfl
        simpa only [Category.id_comp] using he)
      have sq : CommSq a i p.left b := ⟨hom_ext (Category.id_comp _).symm⟩
      have := hasLiftingProperty_left hp i ((cofibrations_iff _).2
        (show Mono (𝟙 (Δ[1] : SSet.{u})) from inferInstance))
      have hh : sq.lift.hom = e :=
        (Category.id_comp _).symm.trans (congrArg Hom.hom sq.fac_left)
      have he' := sq.lift.map_mem (show 𝟙 _ ∈ (ofEdges Δ[1] E).marked from Or.inl rfl)
      simpa only [hh, Category.id_comp] using he'
  · rintro ⟨hp, hrefl⟩ A B i hi
    refine ⟨fun {a b} sq ↦ ?_⟩
    have sq₀ : CommSq a.left.hom i.left.hom p.left.hom b.left.hom :=
      ⟨congrArg Hom.hom (congrArg CommaMorphism.left sq.w)⟩
    have := hp i.left.hom ((cofibrations_iff _).1 hi)
    let l : B.left ⟶ X.left :=
      ⟨sq₀.lift, fun {e} he ↦ hrefl _ (by
        rw [Category.assoc, sq₀.fac_right]
        exact b.left.map_mem he)⟩
    have hl : l ≫ p.left = b.left := hom_ext sq₀.fac_right
    have hw : l ≫ X.hom = B.hom := by
      rw [← Over.w p, ← Category.assoc, hl, Over.w b]
    exact ⟨⟨{ l := Over.homMk l hw
              fac_left := Over.OverMorphism.ext (hom_ext sq₀.fac_left)
              fac_right := Over.OverMorphism.ext hl }⟩⟩

private theorem markedMapOverPrecomp_comp {W : MarkedSSetOver S}
    (f : X ⟶ Y) (g : Y ⟶ W) (Z : MarkedSSetOver S) :
    markedMapOverPrecomp (f ≫ g) Z =
      markedMapOverPrecomp g Z ≫ markedMapOverPrecomp f Z := by
  apply (markedMapOverEquiv X Z _).injective
  apply Subtype.ext
  rw [← Category.id_comp (markedMapOverPrecomp (f ≫ g) Z), markedMapOverEquiv_comp_precomp,
    markedMapOverEquiv_comp_precomp, ← Category.id_comp (markedMapOverPrecomp g Z),
    markedMapOverEquiv_comp_precomp, Over.comp_left, comp_whiskerRight, Category.assoc]

private theorem markedMapOverPrecomp_id (Z : MarkedSSetOver S) :
    markedMapOverPrecomp (𝟙 X) Z = 𝟙 _ := by
  apply (markedMapOverEquiv X Z _).injective
  apply Subtype.ext
  rw [← Category.id_comp (markedMapOverPrecomp (𝟙 X) Z), markedMapOverEquiv_comp_precomp,
    Over.id_left, id_whiskerRight, Category.id_comp]

private def markedCoherentEndpoint (M : MarkedSSet.{u}) (v : coherentIso.{u} _⦋0⦌) :
    M ⟶ M ⊗ sharp.obj coherentIso.{u} :=
  lift (𝟙 M) ⟨SSet.const v, fun _ ↦ trivial⟩

@[simp]
private theorem markedCoherentEndpoint_fst (M : MarkedSSet.{u}) (v : coherentIso.{u} _⦋0⦌) :
    markedCoherentEndpoint M v ≫ fst _ _ = 𝟙 _ :=
  lift_fst _ _

@[simp]
private theorem markedCoherentEndpoint_hom (M : MarkedSSet.{u}) (v : coherentIso.{u} _⦋0⦌) :
    (markedCoherentEndpoint M v).hom = lift (𝟙 M.obj) (SSet.const v) :=
  lift_hom _ _

/-- A marked coherent cylinder over the base induces a coherent cylinder between the
two precomposition maps on the underlying mapping quasicategory. -/
private theorem functionSpaceIsoClass_eq_precomp_of_cylinder (Z : MarkedSSetOver S)
    (hZ : markedAnodyne.rlp Z.hom) {a b : X ⟶ X}
    (H : X.left ⊗ sharp.obj coherentIso.{u} ⟶ X.left)
    (hH : H ≫ X.hom = fst _ _ ≫ X.hom)
    (h₀ : markedCoherentEndpoint X.left coherentIso.x₀ ≫ H = a.left)
    (h₁ : markedCoherentEndpoint X.left coherentIso.x₁ ≫ H = b.left) :
    functionSpaceIsoClass (flatMapOverPrecomp a Z) =
      functionSpaceIsoClass (flatMapOverPrecomp b Z) := by
  let J := sharp.obj coherentIso.{u}
  let M := markedMapOver X Z
  let chart := markedMapOverEquiv X Z M (𝟙 M)
  -- On a triple (x, f, j), first apply the cylinder to (x, j), then evaluate f.
  let P : X.left ⊗ (M ⊗ J) ⟶ X.left ⊗ J := lift (fst _ _) (snd _ _ ≫ snd _ _)
  let Q : X.left ⊗ (M ⊗ J) ⟶ X.left ⊗ M := lift (P ≫ H) (snd _ _ ≫ fst _ _)
  have hQ : (Q ≫ chart.1) ≫ Z.hom = fst _ _ ≫ X.hom := by
    rw [Category.assoc, chart.2, lift_fst_assoc, Category.assoc, hH, lift_fst_assoc]
  let L := (markedMapOverEquiv X Z (M ⊗ J)).symm ⟨Q ≫ chart.1, hQ⟩
  have endpoint (v : coherentIso.{u} _⦋0⦌) (f : X ⟶ X)
      (hf : markedCoherentEndpoint X.left v ≫ H = f.left) :
      markedCoherentEndpoint M v ≫ L = markedMapOverPrecomp f Z := by
    apply (markedMapOverEquiv X Z M).injective
    apply Subtype.ext
    rw [markedMapOverEquiv_comp, Equiv.apply_symm_apply,
      ← Category.id_comp (markedMapOverPrecomp f Z), markedMapOverEquiv_comp_precomp]
    change (X.left ◁ markedCoherentEndpoint M v) ≫ Q ≫ chart.1 =
      f.left ▷ M ≫ chart.1
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc, whiskerRight_fst]
      have hp : (X.left ◁ markedCoherentEndpoint M v) ≫ P =
          fst X.left M ≫ markedCoherentEndpoint X.left v := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, whiskerLeft_fst, Category.assoc,
            markedCoherentEndpoint_fst, Category.comp_id]
        · rw [Category.assoc, lift_snd, whiskerLeft_snd_assoc, ← Category.assoc (snd _ _)]
          simp only [Category.assoc, markedCoherentEndpoint, lift_snd]
          apply hom_ext
          rfl
      rw [hp, Category.assoc, hf]
    · rw [Category.assoc, lift_snd, whiskerLeft_snd_assoc,
        markedCoherentEndpoint_fst, Category.comp_id, whiskerRight_snd]
  let : (flatMapOver X Z : SSet.{u}).Quasicategory := quasicategory_flatMapOver X hZ
  refine functionSpaceIsoClass_eq_of_coherentCylinder L.hom ?_ ?_
  · have h := congrArg Hom.hom (endpoint coherentIso.x₀ a h₀)
    rw [comp_hom, markedCoherentEndpoint_hom] at h
    exact h
  · have h := congrArg Hom.hom (endpoint coherentIso.x₁ b h₁)
    rw [comp_hom, markedCoherentEndpoint_hom] at h
    exact h

/-- Part (3) of the proof of HTT Proposition 3.1.3.7. A map over the base
which lifts against every marked cofibration is a Cartesian equivalence. -/
theorem isCartesianEquivalence_of_rlp_cofibrationsOver (p : X ⟶ Y)
    (hp : (cofibrationsOver S).rlp p) : IsCartesianEquivalence p := by
  obtain ⟨hp₀, hrefl⟩ := (rlp_cofibrationsOver_iff p).1 hp
  let A : Y.left.obj.Subcomplex := ⊥
  have sq : CommSq (Subcomplex.isInitialBot.to X.left.obj) A.ι p.left.hom (𝟙 Y.left.obj) :=
    ⟨Subsingleton.elim _ _⟩
  have := hp₀ A.ι (monomorphisms.infer_property A.ι)
  let t : Y.left ⟶ X.left := ⟨sq.lift, fun {e} he ↦ hrefl _ (by
    rw [Category.assoc, sq.fac_right, Category.comp_id]
    exact he)⟩
  have ht : t ≫ p.left = 𝟙 Y.left := hom_ext sq.fac_right
  have hw : t ≫ X.hom = Y.hom := by
    rw [← Over.w p, ← Category.assoc, ht, Category.id_comp]
  let s : Y ⟶ X := Over.homMk t hw
  have hs : s ≫ p = 𝟙 Y := Over.OverMorphism.ext ht
  obtain ⟨H, h₀, h₁, hH⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms hp₀
    (f := (p ≫ s).left.hom) (g := 𝟙 X.left.obj) (b := p.left.hom)
    (by change (p.left.hom ≫ sq.lift) ≫ p.left.hom = p.left.hom
        rw [Category.assoc, sq.fac_right, Category.comp_id]) (Category.id_comp _)
  let G : X.left ⊗ sharp.obj coherentIso.{u} ⟶ X.left :=
    ⟨H, fun {e} he ↦ hrefl _ (by
      let e' : (Δ[1] : SSet.{u}) ⟶ X.left.obj ⊗ coherentIso.{u} := e
      change (e' ≫ H) ≫ p.left.hom ∈ Y.left.marked
      rw [Category.assoc, hH, ← Category.assoc]
      exact p.left.map_mem ((mem_tensorObj_marked_iff _ _ _).1 he).1)⟩
  have hGp : G ≫ p.left = fst _ _ ≫ p.left := hom_ext hH
  have hG : G ≫ X.hom = fst _ _ ≫ X.hom := by
    rw [← Over.w p, ← Category.assoc, hGp, Category.assoc]
  intro Z q hq
  let Z' := MarkedSSetOver.mk (natural q hq) q
  have hZ : markedAnodyne.rlp Z'.hom := rlp_markedAnodyne_naturalHom hq
  let : (flatMapOver X Z' : SSet.{u}).Quasicategory := quasicategory_flatMapOver X hZ
  let : (flatMapOver Y Z' : SSet.{u}).Quasicategory := quasicategory_flatMapOver Y hZ
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  apply (categoricalEquivalences_iff_exists_inverse _).2
  refine ⟨flatMapOverPrecomp s Z', ?_, ?_⟩
  · have h : markedMapOverPrecomp p Z' ≫ markedMapOverPrecomp s Z' = 𝟙 _ := by
      rw [← markedMapOverPrecomp_comp, hs, markedMapOverPrecomp_id]
    exact congrArg functionSpaceIsoClass (congrArg Hom.hom h)
  · have h₀' : markedCoherentEndpoint X.left coherentIso.x₀ ≫ G = (p ≫ s).left :=
      hom_ext (by rw [comp_hom, markedCoherentEndpoint_hom]; exact h₀)
    have h₁' : markedCoherentEndpoint X.left coherentIso.x₁ ≫ G = (𝟙 X : X ⟶ X).left :=
      hom_ext (by rw [comp_hom, markedCoherentEndpoint_hom]; exact h₁)
    have h := functionSpaceIsoClass_eq_precomp_of_cylinder Z' hZ G hG h₀' h₁'
    have hLeft : flatMapOverPrecomp (p ≫ s) Z' =
        flatMapOverPrecomp s Z' ≫ flatMapOverPrecomp p Z' :=
      congrArg Hom.hom (markedMapOverPrecomp_comp p s Z')
    have hRight : flatMapOverPrecomp (𝟙 X) Z' = 𝟙 _ :=
      congrArg Hom.hom (markedMapOverPrecomp_id Z' (X := X))
    rw [hLeft, hRight] at h
    exact h

end HigherToposTheory.MarkedSSet

import HigherToposTheory

/-! Limits, colimits, products and cofibrations of marked simplicial sets, through the public
import. Run with `lake env lean -DwarningAsError=true tests/MarkedLimits.lean` after building the
Book.

The witnesses are the chosen pushout `(Λ²₁)♯ ⊔_{(Λ²₁)♭} (Δ²)♭`, whose marked edges of `Δ²` are
the degenerate edges and the edges of the horn, the product `(Δ¹)♯ × (Δ¹)♭`, whose diagonal is
not marked, and the cofibration `(Δ¹)♭ ⟶ (Δ¹)♯`. -/

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory
  HigherToposTheory HigherToposTheory.MarkedSSet SSet
open scoped Simplicial

universe u

namespace MarkedLimitsTests

noncomputable section

-- A degenerate edge of `Δ²` has equal endpoints, unlike `Δ^{0,2}`.
theorem const_ne_δ_one (x : (Δ[2] : SSet.{u}) _⦋0⦌) :
    (SSet.const x : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≠ stdSimplex.δ 1 := by
  intro h
  have h₀ := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[2] ↦ SSet.yonedaEquiv f 0) h
  have h₁ := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[2] ↦ SSet.yonedaEquiv f 1) h
  have h₀₁ : SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ Δ[2]) 0 =
      SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ Δ[2]) 1 := rfl
  have : (0 : Fin 3) = 2 := h₀.symm.trans (h₀₁.trans h₁)
  exact absurd this (by decide)

-- The nondegenerate edge `𝟙 Δ[1]` of `Δ¹` is not degenerate.
theorem const_ne_id (x : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (SSet.const x : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≠ 𝟙 _ := by
  intro h
  have h₀ := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv f 0) h
  have h₁ := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv f 1) h
  have h₀₁ : SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ Δ[1]) 0 =
      SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ Δ[1]) 1 := rfl
  have : (0 : Fin 2) = 1 := h₀.symm.trans (h₀₁.trans h₁)
  exact absurd this (by decide)

/-! ### Small limits and colimits -/

example : HasColimits MarkedSSet.{u} := inferInstance

example : HasLimits MarkedSSet.{u} := inferInstance

example : PreservesColimits forget.{u} := inferInstance

example : PreservesLimits forget.{u} := inferInstance

/-! ### A pushout -/

/-- The chosen pushout `(Λ²₁)♯ ⊔_{(Λ²₁)♭} (Δ²)♭` of Definition 3.1.1.1 (3). -/
abbrev hornPushout : MarkedSSet.{u} :=
  pushout (flatToSharp.app (Λ[2, 1] : SSet.{u})) (flat.map Λ[2, 1].ι)

/-- The map `(Δ²)♭ ⟶ (Λ²₁)♯ ⊔_{(Λ²₁)♭} (Δ²)♭`. -/
abbrev hornPushoutInr : flat.obj Δ[2] ⟶ hornPushout.{u} :=
  pushout.inr _ _

-- An edge of `Δ²` is marked in the pushout exactly when it lies in the horn or is degenerate.
theorem mem_hornPushout_marked_iff (e : (Δ[1] : SSet.{u}) ⟶ Δ[2]) :
    e ≫ hornPushoutInr.hom ∈ hornPushout.{u}.marked ↔
      (∃ e' : (Δ[1] : SSet.{u}) ⟶ (Λ[2, 1] : SSet.{u}), e' ≫ Λ[2, 1].ι = e) ∨
        ∃ x, SSet.const x = e := by
  let h := isPushout_markSubcomplex.{u} Λ[2, 1]
  have hinv : hornPushoutInr.hom ≫ h.isoPushout.inv.hom = 𝟙 _ :=
    congrArg Hom.hom h.inr_isoPushout_inv
  have hhom : h.isoPushout.hom.hom = hornPushoutInr.hom :=
    (Category.id_comp _).symm.trans (congrArg Hom.hom h.inr_isoPushout_hom)
  constructor
  · intro he
    have := h.isoPushout.inv.map_mem he
    rwa [Category.assoc, hinv, Category.comp_id] at this
  · intro he
    rw [← hhom]
    exact h.isoPushout.hom.map_mem he

-- The marking of the pushout through the general description of pushout markings.
example (e : (Δ[1] : SSet.{u}) ⟶ Δ[2]) :
    e ∈ (markSubcomplex Λ[2, 1]).marked ↔
      (∃ e' ∈ (sharp.obj (Λ[2, 1] : SSet.{u})).marked, e' ≫ Λ[2, 1].ι = e) ∨
        (∃ e' ∈ (flat.obj Δ[2]).marked, e' ≫ 𝟙 _ = e) ∨ ∃ x, SSet.const x = e :=
  mem_marked_iff_of_isPushout (isPushout_markSubcomplex Λ[2, 1]) e

-- The edge `Δ^{0,1}` lies in the horn, so it is marked in the pushout, although it is not
-- marked in `(Δ²)♭`.
example : stdSimplex.δ 2 ≫ hornPushoutInr.{u}.hom ∈ hornPushout.{u}.marked :=
  (mem_hornPushout_marked_iff _).2 (Or.inl ⟨horn.ι 1 2 (by decide), horn.ι_ι _ _ _⟩)

-- The edge `Δ^{0,2}` is not in the horn and is not degenerate, so it is not marked.
example : stdSimplex.δ 1 ≫ hornPushoutInr.{u}.hom ∉ hornPushout.{u}.marked := by
  rw [mem_hornPushout_marked_iff]
  rintro (⟨e', he'⟩ | ⟨x, hx⟩)
  · have hmem : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ∈
        Λ[2, 1].obj _ := by
      rw [← he', SSet.yonedaEquiv_comp]
      exact (SSet.yonedaEquiv e').2
    exact (objEquiv_symm_δ_notMem_horn_iff (n := 1) 1 1).2 rfl hmem
  · exact const_ne_δ_one x hx

/-! ### Products -/

-- In `(Δ¹)♯ × (Δ¹)♭` an edge is marked exactly when its second projection is degenerate.
example (e : (Δ[1] : SSet.{u}) ⟶ (sharp.obj (Δ[1] : SSet.{u}) ⊗ flat.obj Δ[1]).obj) :
    e ∈ (sharp.obj (Δ[1] : SSet.{u}) ⊗ flat.obj Δ[1]).marked ↔
      ∃ x, SSet.const x = e ≫ snd (Δ[1] : SSet.{u}) Δ[1] :=
  (mem_tensorObj_marked_iff _ _ e).trans ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩

-- The diagonal of `(Δ¹)♯ × (Δ¹)♭` is not marked; the diagonal of `(Δ¹)♯ × (Δ¹)♯` is.
example : lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 Δ[1]) ∉
    (sharp.obj (Δ[1] : SSet.{u}) ⊗ flat.obj Δ[1]).marked := by
  rintro ⟨-, x, hx⟩
  rw [lift_snd] at hx
  exact const_ne_id x hx

example : lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 Δ[1]) ∈
    (sharp.obj (Δ[1] : SSet.{u}) ⊗ sharp.obj Δ[1]).marked :=
  ⟨trivial, trivial⟩

-- The underlying maps of the monoidal structure are those of simplicial sets.
example {X₁ X₂ Y₁ Y₂ : MarkedSSet.{u}} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    (f ⊗ₘ g).hom = f.hom ⊗ₘ g.hom :=
  tensorHom_hom f g

-- Binary products from `HasLimits` have the same marking.
example (X Y : MarkedSSet.{u}) (e : (Δ[1] : SSet.{u}) ⟶ (X ⨯ Y).obj) :
    e ∈ (X ⨯ Y).marked ↔
      ∀ k, e ≫ ((limit.cone (pair X Y)).π.app k).hom ∈ ((pair X Y).obj k).marked :=
  mem_marked_iff_of_isLimit _ (limit.isLimit _) e

/-! ### Definition 3.1.2.2 -/

-- `(Δ¹)♭ ⟶ (Δ¹)♯` is a cofibration but not an isomorphism.
example : cofibrations (flatToSharp.app (Δ[1] : SSet.{u})) :=
  (cofibrations_iff _).2 (inferInstanceAs (Mono (𝟙 _)))

example : ¬ IsIso (flatToSharp.app (Δ[1] : SSet.{u})) := by
  intro h
  have hm := comp_mem (inv (flatToSharp.app (Δ[1] : SSet.{u})))
    (show 𝟙 (Δ[1] : SSet.{u}) ∈ (sharp.obj (Δ[1] : SSet.{u})).marked from trivial)
  have hinv : (inv (flatToSharp.app (Δ[1] : SSet.{u}))).hom = 𝟙 _ := by
    have := congrArg Hom.hom (IsIso.hom_inv_id (flatToSharp.app (Δ[1] : SSet.{u})))
    exact (Category.id_comp _).symm.trans this
  rw [hinv, Category.comp_id] at hm
  obtain ⟨x, hx⟩ := hm
  exact const_ne_id x hx

-- `(Δ¹)♯ ⟶ (Δ⁰)♯` is not a cofibration: it identifies the two vertices.
example : ¬ cofibrations (sharp.map (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))) := by
  intro h
  rw [cofibrations_iff] at h
  have hδ : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) = stdSimplex.δ 1 :=
    (cancel_mono (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))).1
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv f 0) hδ
  exact absurd this (by decide)

-- Cofibrations are the monomorphisms, and marked anodyne maps are cofibrations.
example : cofibrations.{u} = monomorphisms MarkedSSet.{u} := cofibrations_eq_monomorphisms

example {X Y : MarkedSSet.{u}} (f : X ⟶ Y) (hf : markedAnodyne f) : Mono f := by
  have := markedAnodyne_le_cofibrations f hf
  rwa [cofibrations_eq_monomorphisms] at this

example : markedAnodyne.{u} (flat.map Λ[2, 1].ι) ∧ cofibrations.{u} (flat.map Λ[2, 1].ι) :=
  have h := markedAnodyne_flat_map_horn_ι (n := 2) (i := 1) (by decide) (by decide)
  ⟨h, markedAnodyne_le_cofibrations _ h⟩

/-! ### Weak saturation as in HTT Definition A.1.2.2 -/

example {C : Type*} [Category C] [HasCoproducts.{u} C] (W : MorphismProperty C)
    [W.IsStableUnderCobaseChange] [W.IsStableUnderTransfiniteComposition.{u}] :
    IsStableUnderCoproducts.{u} W :=
  isStableUnderCoproducts_of_isStableUnderTransfiniteComposition W

example (W : MorphismProperty MarkedSSet.{u}) [W.IsStableUnderCobaseChange]
    [W.IsStableUnderTransfiniteComposition.{u}] [W.IsStableUnderRetracts] :
    IsWeaklySaturated.{u} W :=
  (isWeaklySaturated_iff_of_hasCoproducts W).2 ⟨inferInstance, inferInstance, inferInstance⟩

-- `markedAnodyne` is the class of Definition 3.1.1.1 with the weak saturation of A.1.2.2.
example {X Y : MarkedSSet.{u}} (f : X ⟶ Y) :
    markedAnodyne f ↔ ∀ W : MorphismProperty MarkedSSet.{u}, W.IsStableUnderCobaseChange →
      W.IsStableUnderTransfiniteComposition.{u} → W.IsStableUnderRetracts →
      markedAnodyneGenerators ≤ W → W f :=
  markedAnodyne_iff f

end

end MarkedLimitsTests

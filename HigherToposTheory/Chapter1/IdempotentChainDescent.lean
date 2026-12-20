module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Presentable.Basic

/-!
# Sequential descent of an idempotent

This is the categorical step in the proof of HTT A.1.5.8 (April 2017, printed
pp. 802–803). Compactness produces lifts in successively larger stages.
Two adjacent squares ensure that these lifts induce an idempotent on the
colimit of the chosen sequence.
-/

@[expose] public section

open CategoryTheory Limits

namespace HigherToposTheory

universe w v₁ u₁ v₂ u₂

variable {J : Type u₁} [Category.{v₁} J] {C : Type u₂} [Category.{v₂} C]
  {F : J ⥤ C} {c : Cocone F}

private structure DescentStep (e : c.pt ⟶ c.pt) (i : J) where
  target : J
  next : i ⟶ target
  lift : F.obj i ⟶ F.obj target
  fac : lift ≫ c.ι.app target = c.ι.app i ≫ e

private structure DescentExtension {e : c.pt ⟶ c.pt} {i : J}
    (step : DescentStep e i) where
  step' : DescentStep e step.target
  naturality : F.map step.next ≫ step'.lift = step.lift ≫ F.map step'.next
  idempotence : step.lift ≫ step'.lift = step.lift ≫ F.map step'.next

variable (κ : Cardinal.{w}) [Fact κ.IsRegular] [EssentiallySmall.{w} J]
  [IsCardinalFiltered J κ] (hc : IsColimit c) (hf : ∀ i, IsCardinalPresentable (F.obj i) κ)

private noncomputable def firstDescentStep (e : c.pt ⟶ c.pt) (i : J) :
    DescentStep e i := Classical.choice <| by
  let := hf i
  obtain ⟨j, a, b, hb⟩ :=
    IsCardinalPresentable.exists_hom_above_of_isColimit κ hc (c.ι.app i ≫ e) i
  exact ⟨⟨j, a, b, hb⟩⟩

private noncomputable def extendDescentStep {e : c.pt ⟶ c.pt} (he : e ≫ e = e)
    {i : J} (step : DescentStep e i) : DescentExtension step :=
  Classical.choice <| by
    let := hf i
    let := hf step.target
    obtain ⟨j, a, b, hab, hfac⟩ := IsCardinalPresentable.exists_of_square κ hc
      (F.map step.next) (c.ι.app step.target ≫ e) step.lift
      (by rw [← Category.assoc, c.w, step.fac])
    have heq : (step.lift ≫ b) ≫ c.ι.app j =
        (step.lift ≫ F.map a) ≫ c.ι.app j := by
      calc
        (step.lift ≫ b) ≫ c.ι.app j = c.ι.app i ≫ e := by
          rw [Category.assoc, ← hfac, reassoc_of% step.fac, he]
        _ = (step.lift ≫ F.map a) ≫ c.ι.app j := by
          rw [Category.assoc, c.w, step.fac]
    obtain ⟨k, d, hd⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hc
      (step.lift ≫ b) (step.lift ≫ F.map a) heq
    refine ⟨⟨⟨k, a ≫ d, b ≫ F.map d, ?_⟩, ?_, ?_⟩⟩
    · simp [← hfac]
    · simpa only [Functor.map_comp, Category.assoc] using
        congrArg (fun f ↦ f ≫ F.map d) hab
    · simpa only [Functor.map_comp, Category.assoc] using hd

private noncomputable def descentSteps {e : c.pt ⟶ c.pt} (he : e ≫ e = e)
    (i : J) : ℕ → (j : J) × DescentStep e j
  | 0 => ⟨i, firstDescentStep κ hc hf e i⟩
  | n + 1 =>
      let previous := descentSteps he i n
      ⟨previous.2.target, (extendDescentStep κ hc hf he previous.2).step'⟩

include κ hc hf in
/-- An idempotent on the colimit of a `κ`-filtered diagram of
`κ`-presentable objects descends to the colimit of a sequence of stages
beginning at any specified index. The comparison is induced by the original
cocone. -/
theorem exists_sequential_idempotent_descent [HasColimitsOfShape ℕ C]
    {e : c.pt ⟶ c.pt} (he : e ≫ e = e) (i : J) :
    ∃ (u : ℕ ⥤ J), u.obj 0 = i ∧
      ∃ t : colimit (u ⋙ F) ⟶ colimit (u ⋙ F),
        t ≫ t = t ∧
        t ≫ colimit.desc (u ⋙ F) (c.whisker u) =
          colimit.desc (u ⋙ F) (c.whisker u) ≫ e := by
  let steps := descentSteps κ hc hf he i
  let u : ℕ ⥤ J := Functor.ofSequence (fun n ↦ (steps n).2.next)
  let G := u ⋙ F
  have map_succ (n : ℕ) : G.map (homOfLE (n.le_add_right 1)) =
      F.map (steps n).2.next :=
    congrArg F.map (Functor.ofSequence_map_homOfLE_succ _ n)
  let lift (n : ℕ) : G.obj n ⟶ G.obj (n + 1) := (steps n).2.lift
  have hnat (n : ℕ) : G.map (homOfLE (n.le_add_right 1)) ≫ lift (n + 1) =
      lift n ≫ G.map (homOfLE ((n + 1).le_add_right 1)) := by
    rw [map_succ n, map_succ (n + 1)]
    exact (extendDescentStep κ hc hf he (steps n).2).naturality
  have hIdem (n : ℕ) : lift n ≫ lift (n + 1) =
      lift n ≫ G.map (homOfLE ((n + 1).le_add_right 1)) := by
    rw [map_succ (n + 1)]
    exact (extendDescentStep κ hc hf he (steps n).2).idempotence
  let tCocone : Cocone G :=
    ⟨colimit G, NatTrans.ofSequence (fun n ↦ lift n ≫ colimit.ι G (n + 1)) (by
      intro n
      rw [← Category.assoc, hnat, Category.assoc, colimit.w, Functor.const_obj_map]
      exact (Category.comp_id _).symm)⟩
  let t := colimit.desc G tCocone
  have ht (n : ℕ) : colimit.ι G n ≫ t = lift n ≫ colimit.ι G (n + 1) :=
    colimit.ι_desc tCocone n
  refine ⟨u, rfl, t, ?_, ?_⟩
  · apply colimit.hom_ext
    intro n
    rw [← Category.assoc, ht, Category.assoc, ht, ← Category.assoc, hIdem,
      Category.assoc, colimit.w]
  · let a := colimit.desc G (c.whisker u)
    change t ≫ a = a ≫ e
    apply colimit.hom_ext
    intro n
    simp only [← Category.assoc, ht]
    change (lift n ≫ colimit.ι G (n + 1)) ≫ colimit.desc G (c.whisker u) =
      (colimit.ι G n ≫ colimit.desc G (c.whisker u)) ≫ e
    rw [Category.assoc, colimit.ι_desc, colimit.ι_desc]
    exact (steps n).2.fac

end HigherToposTheory

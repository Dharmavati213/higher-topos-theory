module

public import HigherToposTheory.Chapter3.MarkedCofibrations
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import HigherToposTheory.Chapter3.ForgetMarkedBaseChange
public import HigherToposTheory.Chapter3.MarkedSliceAdjunctions
import LeanFormalizations.Quasicategories.SimplicialDependentProduct
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

/-!
# Pullbacks and colimits of marked simplicial sets

Pullback in the slice of marked simplicial sets preserves colimits. A marked edge
of a pullback of a colimit is already the image of a marked edge from a stage.
The slice test transfers weak saturation through a colimit-preserving functor
while allowing the codomain map into the base to vary.
-/

public section

section

open CategoryTheory Limits MorphismProperty

universe w u v u' v'

set_option backward.isDefEq.respectTransparency false

namespace HigherToposTheory

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- Test a map after lifting it to the slice along every map from its codomain to the base. -/
@[expose] def overTest (S : C) (F : Over S ⥤ D) (W : MorphismProperty D) : MorphismProperty C :=
  fun _ _ f ↦ ∀ b, W (F.map (Over.homMk f : Over.mk (f ≫ b) ⟶ Over.mk b))

private noncomputable def transfiniteCompositionOver
    {S A B : C} {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    [HasColimitsOfSize.{w,w} C] {f : A ⟶ B}
    (t : TransfiniteCompositionOfShape J f) (b : B ⟶ S) :
    TransfiniteCompositionOfShape J
      (Over.homMk f : Over.mk (f ≫ b) ⟶ Over.mk b) where
  F := Over.lift t.F (t.incl ≫ (Functor.const J).map b)
  isoBot := Over.isoMk t.isoBot (by
    change t.isoBot.hom ≫ (f ≫ b) = t.incl.app ⊥ ≫ b
    calc
      _ = t.isoBot.hom ≫ (t.isoBot.inv ≫ t.incl.app ⊥) ≫ b :=
        congrArg (fun x ↦ t.isoBot.hom ≫ x ≫ b) t.fac.symm
      _ = _ := by
        rw [← Category.assoc t.isoBot.hom, Iso.hom_inv_id_assoc])
  isWellOrderContinuous := ⟨fun m hm ↦ ⟨by
    apply isColimitOfReflects (Over.forget S)
    exact t.F.isColimitOfIsWellOrderContinuous m hm⟩⟩
  incl := {
    app j := Over.homMk (t.incl.app j)
    naturality j k m := Over.OverMorphism.ext (by
      change t.F.map m ≫ t.incl.app k = t.incl.app j ≫ 𝟙 B
      exact t.incl.naturality m) }
  isColimit := isColimitOfReflects (Over.forget S) t.isColimit
  fac := Over.OverMorphism.ext t.fac

/-- A colimit-preserving functor from a slice transports weak saturation to tests over the base. -/
theorem isWeaklySaturated_overTest [HasColimitsOfSize.{w,w} C] [HasPushouts C]
    {S : C} (F : Over S ⥤ D) [PreservesColimitsOfSize.{w,w} F]
    [PreservesColimitsOfShape WalkingSpan F]
    (W : MorphismProperty D) [IsWeaklySaturated.{w} W] :
    IsWeaklySaturated.{w} (overTest S F W) := by
  refine (isWeaklySaturated_iff_of_hasCoproducts _).2 ⟨?_, ?_, ?_⟩
  · constructor
    intro A B X Y f g i j sq hf b
    let ff : Over.mk (f ≫ (j ≫ b)) ⟶ Over.mk (j ≫ b) := Over.homMk f
    let gg : Over.mk (f ≫ (j ≫ b)) ⟶ Over.mk (i ≫ b) :=
      Over.homMk g (by
        change g ≫ i ≫ b = f ≫ j ≫ b
        rw [← Category.assoc, ← Category.assoc, sq.w])
    let ii : Over.mk (i ≫ b) ⟶ Over.mk b := Over.homMk i
    let jj : Over.mk (j ≫ b) ⟶ Over.mk b := Over.homMk j
    have s : IsPushout gg ff ii jj := IsPushout.of_map (Over.forget S)
      (Over.OverMorphism.ext sq.w) sq
    exact W.of_isPushout (s.map F) (hf (j ≫ b))
  · constructor
    intro J _ _ _ _
    rw [isStableUnderTransfiniteCompositionOfShape_iff]
    rintro A B f ⟨t⟩ b
    let : PreservesWellOrderContinuousOfShape J F := ⟨fun _ _ ↦ inferInstance⟩
    let e := transfiniteCompositionOver t.toTransfiniteCompositionOfShape b
    apply W.transfiniteCompositionsOfShape_le J
    refine ⟨{ toTransfiniteCompositionOfShape := e.map F, map_mem := fun j hj ↦ ?_ }⟩
    let l := t.toTransfiniteCompositionOfShape.incl
    let g := t.F.map (homOfLE (Order.le_succ j))
    let b' := l.app (Order.succ j) ≫ b
    have h : g ≫ b' = l.app j ≫ b := by
      rw [← Category.assoc]
      have hn : g ≫ l.app (Order.succ j) = l.app j ≫ 𝟙 B := l.naturality _
      rw [hn]
      exact congrArg (fun v ↦ v ≫ b) (Category.comp_id (l.app j))
    let e' : Over.mk (l.app j ≫ b) ≅ Over.mk (g ≫ b') :=
      Over.isoMk (Iso.refl _) (by change (𝟙 _) ≫ (g ≫ b') = l.app j ≫ b; rw [Category.id_comp, h])
    have e'' : Arrow.mk (e.F.map (homOfLE (Order.le_succ j))) ≅
        Arrow.mk (Over.homMk g : Over.mk (g ≫ b') ⟶ Over.mk b') :=
      Arrow.isoMk e' (Iso.refl _) (Over.OverMorphism.ext (by
        change (𝟙 _) ≫ g = g ≫ (𝟙 _)
        simp))
    exact (W.arrow_iso_iff (F.mapArrow.mapIso e'')).2 (t.map_mem j hj b')
  · constructor
    intro X Y A B f g h hg b
    let b' := h.r.right ≫ b
    let f' : Over.mk (f ≫ b) ⟶ Over.mk b := Over.homMk f
    let g' : Over.mk (g ≫ b') ⟶ Over.mk b' := Over.homMk g
    have hi₁ : h.i.left ≫ (g ≫ b') = f ≫ b := by
      rw [← Category.assoc, h.i_w, Category.assoc, ← Category.assoc h.i.right, h.retract_right]
      simp
    have hi₂ : h.i.right ≫ b' = b := by simp [b']
    have hr₁ : h.r.left ≫ (f ≫ b) = g ≫ b' := by
      rw [← Category.assoc, h.r_w, Category.assoc]
    let k : RetractArrow f' g' := {
      i := Arrow.homMk (Over.homMk _ hi₁) (Over.homMk _ hi₂) (Over.OverMorphism.ext h.i_w)
      r := Arrow.homMk (Over.homMk _ hr₁) (Over.homMk h.r.right) (Over.OverMorphism.ext h.r_w)
      retract := by
        apply Arrow.hom_ext
        · apply Over.OverMorphism.ext
          exact h.retract_left
        · apply Over.OverMorphism.ext
          exact h.retract_right }
    exact W.of_retract (k.map F) (hg b')

end HigherToposTheory

end

section

open CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

set_option backward.isDefEq.respectTransparency false

namespace HigherToposTheory.MarkedSSet

variable {J : Type v} [Category.{w} J] [HasColimitsOfShape J (Type u)]

private theorem exists_simplex_over_colimit {F : J ⥤ SSet.{u}} {c : Cocone F}
    (hc : IsColimit c) {n : ℕ} (e : (Δ[n] : SSet.{u}) ⟶ c.pt) :
    ∃ j : J, ∃ s : (Δ[n] : SSet.{u}) ⟶ F.obj j, s ≫ c.ι.app j = e := by
  obtain ⟨j, t, ht⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((SSet.evaluation).obj (Opposite.op ⦋n⦌)) hc) (SSet.yonedaEquiv e)
  refine ⟨j, SSet.yonedaEquiv.symm t, SSet.yonedaEquiv.injective ?_⟩
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact ht

private theorem exists_markedEdge_over_colimit {F : J ⥤ MarkedSSet.{u}} {c : Cocone F}
    (hc : IsColimit c) {e : (Δ[1] : SSet.{u}) ⟶ c.pt.obj} (he : e ∈ c.pt.marked) :
    ∃ j : J, ∃ s : (Δ[1] : SSet.{u}) ⟶ (F.obj j).obj,
      s ∈ (F.obj j).marked ∧ s ≫ (c.ι.app j).hom = e := by
  rcases (mem_marked_iff_of_isColimit F hc e).1 he with h | ⟨x, rfl⟩
  · exact h
  · obtain ⟨j, s, hs⟩ := exists_simplex_over_colimit (isColimitOfPreserves forget hc)
      (SSet.const (X := Δ[0]) x)
    let v : (F.obj j).obj _⦋0⦌ := SSet.yonedaEquiv s
    have hv : (c.ι.app j).hom.app _ v = x := by
      have h := congrArg SSet.yonedaEquiv hs
      change SSet.yonedaEquiv (s ≫ (c.ι.app j).hom) =
        SSet.yonedaEquiv (SSet.const (X := Δ[0]) x) at h
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
      exact h
    refine ⟨j, SSet.const v, (F.obj j).const_mem _, (SSet.const_comp v _).trans ?_⟩
    exact congrArg (SSet.const (X := Δ[1])) hv

private noncomputable def isColimit_of_markedEdges {F : J ⥤ MarkedSSet.{u}} {c : Cocone F}
    (hc : IsColimit (forget.mapCocone c))
    (h : ∀ e : (Δ[1] : SSet.{u}) ⟶ c.pt.obj, e ∈ c.pt.marked →
      ∃ k : J, ∃ e' : (Δ[1] : SSet.{u}) ⟶ (F.obj k).obj, e' ∈ (F.obj k).marked ∧
        e' ≫ (c.ι.app k).hom = e) : IsColimit c where
  desc t := ⟨hc.desc (forget.mapCocone t), fun {e} he ↦ by
    obtain ⟨k, e', he', rfl⟩ := h e he
    have hfac : (c.ι.app k).hom ≫ hc.desc (forget.mapCocone t) = (t.ι.app k).hom :=
      hc.fac (forget.mapCocone t) k
    have hh : (e' ≫ (c.ι.app k).hom) ≫ hc.desc (forget.mapCocone t) =
        e' ≫ (t.ι.app k).hom :=
      (Category.assoc _ _ _).trans (congrArg (e' ≫ ·) hfac)
    exact hh.symm ▸ (t.ι.app k).map_mem he'⟩
  fac t k := hom_ext (hc.fac (forget.mapCocone t) k)
  uniq t m hm := hom_ext (hc.uniq (forget.mapCocone t) m.hom
    (fun k ↦ congrArg Hom.hom (hm k)))

private noncomputable def forgetPullbackIso {E B : MarkedSSet.{u}} (p : E ⟶ B) :
    Over.pullback p ⋙ Over.post (X := E) forget ≅
      Over.post (X := B) forget ⋙ Over.pullback p.hom := by
  refine NatIso.ofComponents (fun X ↦ Over.isoMk
    (PreservesPullback.iso forget X.hom p) (PreservesPullback.iso_hom_snd forget X.hom p)) ?_
  intro X Y f
  let θ (Z : Over B) := (PreservesPullback.iso forget Z.hom p).hom
  let a := ((Over.pullback p).map f).left
  let b := ((Over.pullback p.hom).map ((Over.post forget).map f)).left
  have ha₁ : a ≫ pullback.fst Y.hom p = pullback.fst X.hom p ≫ f.left := pullback.lift_fst _ _ _
  have ha₂ : a ≫ pullback.snd Y.hom p = pullback.snd X.hom p := pullback.lift_snd _ _ _
  have hb₁ : b ≫ pullback.fst (forget.map Y.hom) (forget.map p) =
      pullback.fst (forget.map X.hom) (forget.map p) ≫ forget.map f.left := pullback.lift_fst _ _ _
  have hb₂ : b ≫ pullback.snd (forget.map Y.hom) (forget.map p) =
      pullback.snd (forget.map X.hom) (forget.map p) := pullback.lift_snd _ _ _
  apply Over.OverMorphism.ext
  change forget.map a ≫ θ Y = θ X ≫ b
  apply pullback.hom_ext
  · simp only [θ, Category.assoc, hb₁, PreservesPullback.iso_hom_fst,
      PreservesPullback.iso_hom_fst_assoc, ← forget.map_comp, ha₁]
  · simp only [θ, Category.assoc, hb₂, PreservesPullback.iso_hom_snd, ← forget.map_comp, ha₂]

private theorem markedEdge_lifts_stage_of_pullback {B E : MarkedSSet.{u}}
    (p : E ⟶ B) {F : J ⥤ Over B} {c : Cocone F} (hc : IsColimit c)
    (a : (Δ[1] : SSet.{u}) ⟶ (pullback c.pt.hom p).obj)
    (ha : a ∈ (pullback c.pt.hom p).marked) :
    ∃ k : J, ∃ b : (Δ[1] : SSet.{u}) ⟶ (pullback (F.obj k).hom p).obj,
      b ∈ (pullback (F.obj k).hom p).marked ∧
        b ≫ ((Over.pullback p).map (c.ι.app k)).left.hom = a := by
  let f := pullback.fst c.pt.hom p
  let g := pullback.snd c.pt.hom p
  obtain ⟨hf, hg⟩ := (mem_marked_iff_of_isPullback (IsPullback.of_hasPullback c.pt.hom p) a).1 ha
  obtain ⟨k, x, hx, hxf⟩ := exists_markedEdge_over_colimit
    (isColimitOfPreserves (Over.forget B) hc) hf
  change x ≫ (c.ι.app k).left.hom = a ≫ f.hom at hxf
  let sq := (IsPullback.of_hasPullback (F.obj k).hom p).map forget
  have hcomm : x ≫ (F.obj k).hom.hom = (a ≫ g.hom) ≫ p.hom := by
    have h := congrArg Hom.hom (Over.w (c.ι.app k))
    change (c.ι.app k).left.hom ≫ c.pt.hom.hom = (F.obj k).hom.hom at h
    rw [← h, ← Category.assoc, hxf, Category.assoc, ← comp_hom,
      pullback.condition, comp_hom, ← Category.assoc]
  let b := sq.lift x (a ≫ g.hom) hcomm
  have h₁ : b ≫ (pullback.fst (F.obj k).hom p).hom = x := sq.lift_fst _ _ _
  have h₂ : b ≫ (pullback.snd (F.obj k).hom p).hom = a ≫ g.hom := sq.lift_snd _ _ _
  refine ⟨k, b, (mem_marked_iff_of_isPullback (IsPullback.of_hasPullback (F.obj k).hom p) b).2
    ⟨h₁.symm ▸ hx, h₂.symm ▸ hg⟩, ?_⟩
  let m := ((Over.pullback p).map (c.ι.app k)).left
  have hm₁ : m ≫ f = pullback.fst (F.obj k).hom p ≫ (c.ι.app k).left := pullback.lift_fst _ _ _
  have hm₂ : m ≫ g = pullback.snd (F.obj k).hom p := pullback.lift_snd _ _ _
  apply ((IsPullback.of_hasPullback c.pt.hom p).map forget).hom_ext
  · change (b ≫ m.hom) ≫ f.hom = a ≫ f.hom
    rw [Category.assoc, ← comp_hom, hm₁, comp_hom, ← Category.assoc, h₁, hxf]
  · change (b ≫ m.hom) ≫ g.hom = a ≫ g.hom
    rw [Category.assoc, ← comp_hom, hm₂, h₂]

/-- Marked pullback preserves colimits whenever the corresponding colimits of types exist. -/
instance markedPullback_preservesColimitsOfShape {E B : MarkedSSet.{u}} (p : E ⟶ B) :
    PreservesColimitsOfShape J (Over.pullback p) where
  preservesColimit {F} := ⟨fun {c} hc ↦ ⟨by
    apply isColimitOfReflects (Over.forget E)
    apply isColimit_of_markedEdges
    · let : PreservesColimitsOfShape J (Over.post (X := B) forget) := by
        have : PreservesColimitsOfShape J (Over.post (X := B) forget ⋙ Over.forget B.obj) :=
          inferInstanceAs (PreservesColimitsOfShape J (Over.forget B ⋙ forget))
        exact preservesColimitsOfShape_of_reflects_of_preserves _ (Over.forget B.obj)
      let : (Over.pullback p.hom).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint p.hom
      let : PreservesColimitsOfShape J (Over.post (X := B) forget ⋙ Over.pullback p.hom) := inferInstance
      let : PreservesColimitsOfShape J (Over.pullback p ⋙ Over.post (X := E) forget) :=
        preservesColimitsOfShape_of_natIso (forgetPullbackIso p).symm
      exact isColimitOfPreserves (Over.forget E.obj)
        (isColimitOfPreserves (Over.pullback p ⋙ Over.post (X := E) forget) hc)
    · intro e he
      exact markedEdge_lifts_stage_of_pullback p hc e he⟩⟩

end HigherToposTheory.MarkedSSet

end

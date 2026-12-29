module

import HigherToposTheory.Chapter3.MarkedSmallObject
import HigherToposTheory.Chapter3.CountableKanGenerators
import HigherToposTheory.Chapter5.FilteredStageUnion
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Limits.Over

open CategoryTheory Limits Opposite SSet
open scoped Simplicial Cardinal

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

local instance : Fact (Cardinal.aleph.{u} 1).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩

private def countableMarkedSimplices : ObjectProperty MarkedSSet.{u} :=
  fun X ↦ Countable X.obj.S

private def comapIso (M : MarkedSSet.{u}) {A : SSet.{u}} (e : A ≅ M.obj) :
    M.comap e.hom ≅ M where
  hom := comapHom M e.hom
  inv :=
    { hom := e.inv
      map_mem {a} ha := by
        change (a ≫ e.inv) ≫ e.hom ∈ M.marked
        rwa [Category.assoc, e.inv_hom_id, Category.comp_id] }
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

private theorem essentiallySmall_countableMarkedSimplices :
    ObjectProperty.EssentiallySmall.{u} countableMarkedSimplices.{u} := by
  obtain ⟨Q, _, hQ, hC⟩ := ObjectProperty.EssentiallySmall.exists_small_le countableSimplices.{u}
  obtain ⟨ι, K, rfl⟩ := ObjectProperty.Small.exists_eq_ofObj Q
  let A (i : ι) := {E : Set ((Δ[1] : SSet.{u}) ⟶ K i) // ∀ v, SSet.const v ∈ E}
  let Z (i : Σ i, A i) : MarkedSSet.{u} := ⟨K i.1, i.2.val, i.2.property⟩
  refine ⟨⟨ObjectProperty.ofObj Z, inferInstance, ?_⟩⟩
  intro X hX
  obtain ⟨_, hY, ⟨e⟩⟩ := hC X.obj hX
  obtain ⟨i, rfl⟩ := (ObjectProperty.ofObj_iff K _).1 hY
  let M := X.comap e.inv
  exact ⟨M, ObjectProperty.ofObj_apply Z ⟨i, M.marked, M.const_mem⟩, ⟨(comapIso X e.symm).symm⟩⟩

private abbrev countableSubcomplex (X : MarkedSSet.{u}) :=
  {A : X.obj.Subcomplex // Countable A.toSSet.S}

private theorem countable_iSup_subcomplex {X : SSet.{u}} {J : Type u} [Countable J]
    (A : J → X.Subcomplex) (hA : ∀ j, Countable (A j).toSSet.S) :
    Countable (⨆ j, A j : X.Subcomplex).toSSet.S := by
  apply (countable_S_subcomplex_iff _).2
  intro n
  rw [Subfunctor.iSup_obj]
  exact Set.countable_iUnion fun j ↦ (countable_S_subcomplex_iff _).1 (hA j) n

private theorem isCardinalFiltered_countableSubcomplex (X : MarkedSSet.{u}) :
    IsCardinalFiltered (countableSubcomplex X) (Cardinal.aleph.{u} 1) := by
  constructor
  intro J _ F hF
  let A := fun j ↦ (F.obj j).val
  have hJ : Countable J := by
    have h := hasCardinalLT_of_hasCardinalLT_arrow hF
    rwa [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.lt_aleph_one_iff,
      Cardinal.mk_le_aleph0_iff] at h
  exact ⟨{ pt := ⟨⨆ j, A j, countable_iSup_subcomplex A fun j ↦ (F.obj j).property⟩
           ι.app j := homOfLE (le_iSup A j) }⟩

private theorem countable_range_simplex {X : SSet.{u}} {n : ℕ} (e : (Δ[n] : SSet.{u}) ⟶ X) :
    Countable (Subcomplex.range e).toSSet.S := by
  rw [Subcomplex.range_eq_ofSimplex]
  exact (countable_S_subcomplex_iff _).2 fun i ↦ countable_ofSimplex_obj _ _

private theorem iSup_countableSubcomplex_eq_top (X : MarkedSSet.{u}) :
    (⨆ A : countableSubcomplex X, A.val) = ⊤ := by
  rw [eq_top_iff, ← SSet.N.iSup_subcomplex_eq_top X.obj]
  refine iSup_le fun a ↦ ?_
  let e := SSet.yonedaEquiv.symm a.simplex
  have he : Subcomplex.range e = a.subcomplex := by
    rw [Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply]
  rw [← he]
  exact le_iSup (fun B : countableSubcomplex X ↦ B.val) ⟨_, countable_range_simplex e⟩

private def countableSubcomplexDiagram (X : MarkedSSet.{u}) :
    countableSubcomplex X ⥤ MarkedSSet.{u} where
  obj A := X.comap A.val.ι
  map {A B} h :=
    { hom := SSet.Subcomplex.homOfLE (leOfHom h)
      map_mem {e} he := by
        change (e ≫ SSet.Subcomplex.homOfLE (leOfHom h)) ≫ B.val.ι ∈ X.marked
        rwa [Category.assoc, SSet.Subcomplex.homOfLE_ι] }
  map_id A := hom_ext (SSet.Subcomplex.homOfLE_refl A.val)
  map_comp f g := hom_ext (SSet.Subcomplex.homOfLE_comp (leOfHom f) (leOfHom g)).symm

private def countableSubcomplexCocone (X : MarkedSSet.{u}) :
    Cocone (countableSubcomplexDiagram X) where
  pt := X
  ι :=
    { app A := by
        change X.comap A.val.ι ⟶ X
        exact comapHom X A.val.ι
      naturality A B h := by
        apply hom_ext
        change Subcomplex.homOfLE (leOfHom h) ≫ B.val.ι = A.val.ι ≫ 𝟙 X.obj
        rw [Category.comp_id]
        exact Subcomplex.homOfLE_ι _ }

private def isColimit_countableSubcomplexCocone (X : MarkedSSet.{u}) :
    IsColimit (countableSubcomplexCocone X) := by
  let : IsCardinalFiltered (countableSubcomplex X) (Cardinal.aleph.{u} 1) :=
    isCardinalFiltered_countableSubcomplex X
  let : CategoryTheory.IsFiltered (countableSubcomplex X) :=
    isFiltered_of_isCardinalFiltered _ (Cardinal.aleph.{u} 1)
  let hA : Monotone (fun A : countableSubcomplex X ↦ A.val) := fun _ _ h ↦ h
  let hc : IsColimit (forget.mapCocone (countableSubcomplexCocone X)) :=
    isColimit_subcomplexUnionCocone hA (iSup_countableSubcomplex_eq_top X)
  refine { desc := fun c ↦ ⟨hc.desc (forget.mapCocone c), ?_⟩
           fac := fun c A ↦ hom_ext (hc.fac (forget.mapCocone c) A)
           uniq := fun c f hf ↦ hom_ext (hc.uniq (forget.mapCocone c) f.hom
             fun A ↦ congrArg Hom.hom (hf A)) }
  intro e he
  let A : countableSubcomplex X := ⟨Subcomplex.range e, countable_range_simplex e⟩
  let g := Subcomplex.toRange e
  have hg : g ≫ A.val.ι = e := Subcomplex.toRange_ι e
  have hm : g ∈ (X.comap A.val.ι).marked := by
    change g ≫ A.val.ι ∈ X.marked
    exact hg.symm ▸ he
  have h := hc.fac (forget.mapCocone c) A
  change A.val.ι ≫ hc.desc (forget.mapCocone c) = (c.ι.app A).hom at h
  have hcomp : e ≫ hc.desc (forget.mapCocone c) = g ≫ (c.ι.app A).hom :=
    (congrArg (· ≫ hc.desc (forget.mapCocone c)) hg.symm).trans
      ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) h))
  exact hcomp.symm ▸ (c.ι.app A).map_mem hm

/-- Marked simplicial sets are locally presentable, using countable marked
subcomplexes with their induced markings. -/
theorem isLocallyPresentable : IsLocallyPresentable.{u} MarkedSSet.{u} := by
  let : ObjectProperty.EssentiallySmall.{u} countableMarkedSimplices.{u} :=
    essentiallySmall_countableMarkedSimplices
  have h : countableMarkedSimplices.{u}.IsCardinalFilteredGenerator (Cardinal.aleph.{u} 1) :=
    { le_isCardinalPresentable := fun X hX ↦ by
        let : Countable X.obj.S := hX
        exact isCardinalPresentable_of_countable _ X Cardinal.aleph0_lt_aleph_one
      exists_colimitsOfShape := fun X ↦
        ⟨countableSubcomplex X, inferInstance, isCardinalFiltered_countableSubcomplex X,
          ⟨{ diag := countableSubcomplexDiagram X
             ι := (countableSubcomplexCocone X).ι
             isColimit := isColimit_countableSubcomplexCocone X
             prop_diag_obj := fun A ↦ A.property }⟩⟩ }
  let : HasCardinalFilteredGenerator MarkedSSet.{u} (Cardinal.aleph.{u} 1) :=
    h.hasCardinalFilteredGenerator
  have hp : IsCardinalLocallyPresentable MarkedSSet.{u} (Cardinal.aleph.{u} 1) := {}
  exact ⟨_, inferInstance, hp⟩

private theorem isCardinalPresentable_over_of_left {T : MarkedSSet.{u}} (X : Over T)
    [IsCardinalPresentable X.left (Cardinal.aleph.{u} 1)] :
    IsCardinalPresentable X (Cardinal.aleph.{u} 1) := by
  let F := Over.forget T
  let : IsCardinalPresentable (F.obj X) (Cardinal.aleph.{u} 1) :=
    inferInstanceAs (IsCardinalPresentable X.left (Cardinal.aleph.{u} 1))
  refine IsCardinalPresentable.mk fun J _ _ D c hc ↦ ⟨?_, ?_⟩
  · intro g
    obtain ⟨j, f, hf⟩ := IsCardinalPresentable.exists_hom_of_isColimit (Cardinal.aleph.{u} 1)
      (isColimitOfPreserves F hc) (F.map g)
    have hf' : f ≫ (c.ι.app j).left = g.left := hf
    have hw : f ≫ (D.obj j).hom = X.hom :=
      calc
        _ = f ≫ ((c.ι.app j).left ≫ c.pt.hom) :=
          congrArg (f ≫ ·) (Over.w (c.ι.app j)).symm
        _ = g.left ≫ c.pt.hom := by rw [← Category.assoc, hf']
        _ = _ := Over.w g
    exact ⟨j, Over.homMk f hw, Over.OverMorphism.ext hf'⟩
  · intro j f g h
    obtain ⟨k, a, ha⟩ := IsCardinalPresentable.exists_eq_of_isColimit' (Cardinal.aleph.{u} 1)
      (isColimitOfPreserves F hc) (F.map f) (F.map g)
      (congrArg CommaMorphism.left h)
    exact ⟨k, a, Over.OverMorphism.ext ha⟩

private def countableObjectsOver (T : MarkedSSet.{u}) : ObjectProperty (Over T) :=
  fun X ↦ countableMarkedSimplices X.left

private theorem essentiallySmall_countableObjectsOver (T : MarkedSSet.{u}) :
    ObjectProperty.EssentiallySmall.{u} (countableObjectsOver T) := by
  let : ObjectProperty.EssentiallySmall.{u} countableMarkedSimplices.{u} :=
    essentiallySmall_countableMarkedSimplices
  obtain ⟨Q, _, _, hQ⟩ :=
    ObjectProperty.EssentiallySmall.exists_small_le countableMarkedSimplices.{u}
  obtain ⟨ι, Z, rfl⟩ := ObjectProperty.Small.exists_eq_ofObj Q
  let G (i : Σ i, Z i ⟶ T) := Over.mk i.2
  refine ⟨⟨ObjectProperty.ofObj G, inferInstance, ?_⟩⟩
  intro X hX
  obtain ⟨_, hY, ⟨e⟩⟩ := hQ X.left hX
  obtain ⟨i, rfl⟩ := (ObjectProperty.ofObj_iff Z _).1 hY
  let f := e.inv ≫ X.hom
  exact ⟨G ⟨i, f⟩, ObjectProperty.ofObj_apply G ⟨i, f⟩,
    ⟨Over.isoMk e (e.hom_inv_id_assoc X.hom)⟩⟩

/-- Every slice of the marked simplicial sets is locally ℵ₁-presentable. -/
theorem isCardinalLocallyPresentable_over (T : MarkedSSet.{u}) :
    IsCardinalLocallyPresentable (Over T) (Cardinal.aleph.{u} 1) := by
  let : ObjectProperty.EssentiallySmall.{u} (countableObjectsOver T) :=
    essentiallySmall_countableObjectsOver T
  have h : (countableObjectsOver T).IsCardinalFilteredGenerator (Cardinal.aleph.{u} 1) :=
    { le_isCardinalPresentable := fun X hX ↦ by
        let : Countable X.left.obj.S := hX
        let : IsCardinalPresentable X.left (Cardinal.aleph.{u} 1) :=
          isCardinalPresentable_of_countable _ _ Cardinal.aleph0_lt_aleph_one
        exact isCardinalPresentable_over_of_left X
      exists_colimitsOfShape := fun X ↦ by
        obtain ⟨_, f, rfl⟩ := Over.mk_surjective X
        let c := countableSubcomplexCocone (Over.mk f).left
        let hc := isColimit_countableSubcomplexCocone (Over.mk f).left
        let c' := Over.liftCocone c f
        exact ⟨_, inferInstance, isCardinalFiltered_countableSubcomplex (Over.mk f).left,
          ⟨{ diag := _
             ι := c'.ι
             isColimit := Over.isColimitLiftCocone c f hc
             prop_diag_obj := fun A ↦ A.property }⟩⟩ }
  let : HasCardinalFilteredGenerator (Over T) (Cardinal.aleph.{u} 1) :=
    h.hasCardinalFilteredGenerator
  exact {}

/-- Every slice of the marked simplicial sets is locally presentable. -/
theorem isLocallyPresentable_over (T : MarkedSSet.{u}) :
    IsLocallyPresentable.{u} (Over T) :=
  ⟨_, inferInstance, isCardinalLocallyPresentable_over T⟩

end

end HigherToposTheory.MarkedSSet

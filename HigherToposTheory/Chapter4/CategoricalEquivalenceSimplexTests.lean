module

import all HigherToposTheory.Chapter4.SmoothMaps
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.CategoricalEquivalenceSequential
import LeanFormalizations.Quasicategories.CategoricalPushoutSpanEquivalences
import LeanFormalizations.Quasicategories.SimplicialDependentProduct

/-!
# Categorical equivalences detected on simplex pullbacks

Categorical equivalences over a simplicial base can be detected after pullback along each simplex.
The comparison is assembled by attaching the nondegenerate simplices at each skeleton.
-/

section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial
open LeanFormalizations.Quasicategories (simplicialSlicePullback_isLeftAdjoint)

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {S : SSet.{u}} {A B : Over S} (f : A ⟶ B)

private abbrev sliceTotal (E : Over S) := Over.pullback E.hom ⋙ Over.forget E.left

private def pullbackComparison : sliceTotal A ⟶ sliceTotal B where
  app Z := pullback.lift (pullback.fst Z.hom A.hom) (pullback.snd Z.hom A.hom ≫ f.left)
    (by rw [Category.assoc, Over.w, pullback.condition])
  naturality {U V} l := by
    apply pullback.hom_ext
    · simp only [sliceTotal, Functor.comp_map, Over.forget_map, Over.pullback_map_left, Category.assoc,
        pullback.lift_fst, pullback.lift_fst_assoc]
    · simp only [sliceTotal, Functor.comp_map, Over.forget_map, Over.pullback_map_left, Category.assoc,
        pullback.lift_snd, pullback.lift_snd_assoc]

private theorem pullbackComparison_opposite (Z : Over S) :
    (pullbackComparison f).app Z ≫ (pullbackSymmetry Z.hom B.hom).hom =
      (pullbackSymmetry Z.hom A.hom).hom ≫ ((Over.pullback Z.hom).map f).left := by
  apply pullback.hom_ext
  · simp [pullbackComparison, Over.pullback_map_left, Category.assoc]
  · simp [pullbackComparison, Over.pullback_map_left, Category.assoc]

private theorem pullbackComparison_iff (Z : Over S) :
    categoricalEquivalences ((pullbackComparison f).app Z) ↔
      categoricalEquivalences (((Over.pullback Z.hom).map f).left) := by
  rw [← categoricalEquivalences.cancel_right_of_respectsIso _ (pullbackSymmetry Z.hom B.hom).hom,
    pullbackComparison_opposite, categoricalEquivalences.cancel_left_of_respectsIso]

private def discreteCoproductCocone {I : Type u} (D : Discrete I ⥤ SSet.{u}) : Cocone D :=
  ⟨∐ (fun i : I ↦ D.obj ⟨i⟩), Discrete.natTrans (fun i ↦ Sigma.ι (fun j : I ↦ D.obj ⟨j⟩) i.as)⟩

private def discreteCoproductIsColimit {I : Type u} (D : Discrete I ⥤ SSet.{u}) :
    IsColimit (discreteCoproductCocone D) where
  desc s := Sigma.desc (fun i ↦ s.ι.app ⟨i⟩)
  fac s i := Sigma.ι_comp_desc _ i.as
  uniq s m hm := by
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc]
    exact hm ⟨i⟩

private theorem categoricalEquivalences_discreteCoconeMap {I : Type u}
    {D E : Discrete I ⥤ SSet.{u}} {c : Cocone D} {d : Cocone E}
    (hc : IsColimit c) (hd : IsColimit d) (α : D ⟶ E) (a : c.pt ⟶ d.pt)
    (w : ∀ i, c.ι.app i ≫ a = α.app i ≫ d.ι.app i)
    (h : ∀ i, categoricalEquivalences (α.app i)) : categoricalEquivalences a := by
  let eC := hc.coconePointUniqueUpToIso (discreteCoproductIsColimit D)
  let eD := (discreteCoproductIsColimit E).coconePointUniqueUpToIso hd
  have hMap : a = eC.hom ≫ Limits.Sigma.map (fun i : I ↦ α.app ⟨i⟩) ≫ eD.hom := by
    apply hc.hom_ext
    intro i
    have heC := hc.comp_coconePointUniqueUpToIso_hom (discreteCoproductIsColimit D) i
    have heD := (discreteCoproductIsColimit E).comp_coconePointUniqueUpToIso_hom hd i
    change c.ι.app i ≫ eC.hom = Sigma.ι (fun j : I ↦ D.obj ⟨j⟩) i.as at heC
    change Sigma.ι (fun j : I ↦ E.obj ⟨j⟩) i.as ≫ eD.hom = d.ι.app i at heD
    rw [w, reassoc_of% heC, Limits.Sigma.ι_map_assoc, heD]
  rw [hMap]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_sigmaMap _ (fun i ↦ h ⟨i⟩))
      (categoricalEquivalences.of_isIso _))

private theorem categoricalEquivalences_pullback_coproduct {I : Type u} {F : I → SSet.{u}}
    (g : (∐ F) ⟶ S)
    (h : ∀ i, categoricalEquivalences ((pullbackComparison f).app (Over.mk (Sigma.ι F i ≫ g)))) :
    categoricalEquivalences ((pullbackComparison f).app (Over.mk g)) := by
  let : (Over.pullback A.hom).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint A.hom
  let : (Over.pullback B.hom).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint B.hom
  let Dbase : Discrete I ⥤ Over S := Discrete.functor (fun i ↦ Over.mk (Sigma.ι F i ≫ g))
  let cBase : Cocone Dbase :=
    { pt := Over.mk g
      ι := Discrete.natTrans (fun i ↦ Over.homMk (Sigma.ι F i.as) rfl) }
  have hcBase : IsColimit cBase :=
    { desc := fun s ↦ Over.homMk (Sigma.desc (fun i ↦ (s.ι.app ⟨i⟩).left)) (by
        apply Sigma.hom_ext
        intro i
        rw [Sigma.ι_comp_desc_assoc]
        exact Over.w (s.ι.app ⟨i⟩))
      fac := fun s ⟨i⟩ ↦ Over.OverMorphism.ext (Sigma.ι_comp_desc _ i)
      uniq := fun s m hm ↦ Over.OverMorphism.ext (by
        apply Sigma.hom_ext
        intro i
        change Sigma.ι F i ≫ m.left = Sigma.ι F i ≫ Sigma.desc (fun i ↦ (s.ι.app ⟨i⟩).left)
        rw [Sigma.ι_comp_desc]
        exact congrArg Over.Hom.left (hm ⟨i⟩)) }
  exact categoricalEquivalences_discreteCoconeMap (isColimitOfPreserves (sliceTotal A) hcBase)
    (isColimitOfPreserves (sliceTotal B) hcBase) (Functor.whiskerLeft Dbase (pullbackComparison f))
    ((pullbackComparison f).app (Over.mk g))
    (fun i ↦ (pullbackComparison f).naturality (cBase.ι.app i)) (fun i ↦ h i.as)

private theorem categoricalEquivalences_pushoutComparison {K L N P K' L' N' P' : SSet.{u}}
    {i : K ⟶ L} {u : K ⟶ N} {v : L ⟶ P} {j : N ⟶ P}
    {i' : K' ⟶ L'} {u' : K' ⟶ N'} {v' : L' ⟶ P'} {j' : N' ⟶ P'}
    [Mono i] [Mono i'] (h : IsPushout i u v j) (h' : IsPushout i' u' v' j')
    {a : K ⟶ K'} {b : L ⟶ L'} {c : N ⟶ N'} {d : P ⟶ P'}
    (h₁ : i ≫ b = a ≫ i') (h₂ : u ≫ c = a ≫ u')
    (h₃ : v ≫ d = b ≫ v') (h₄ : j ≫ d = c ≫ j')
    (ha : categoricalEquivalences a) (hb : categoricalEquivalences b) (hc : categoricalEquivalences c) :
    categoricalEquivalences d := by
  have hm := categoricalEquivalences_pushout_map_of_mono_left i u i' u' a b c h₁ h₂ ha hb hc
  have hd : d = h.isoPushout.hom ≫ pushout.map i u i' u' b c a h₁ h₂ ≫ h'.isoPushout.inv := by
    apply h.hom_ext
    · rw [h₃, ← Category.assoc _ h.isoPushout.hom, h.inl_isoPushout_hom, pushout.inl_desc_assoc,
        Category.assoc, h'.inl_isoPushout_inv]
    · rw [h₄, ← Category.assoc _ h.isoPushout.hom, h.inr_isoPushout_hom, pushout.inr_desc_assoc,
        Category.assoc, h'.inr_isoPushout_inv]
  rw [hd]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ hm (categoricalEquivalences.of_isIso _))

private theorem categoricalEquivalences_app_iso {U V : Over S} (e : U ≅ V)
    (h : categoricalEquivalences ((pullbackComparison f).app U)) :
    categoricalEquivalences ((pullbackComparison f).app V) := by
  have h₁ := (pullbackComparison f).naturality e.hom
  have h₂ : categoricalEquivalences ((sliceTotal A).map e.hom ≫ (pullbackComparison f).app V) :=
    h₁.symm ▸ categoricalEquivalences.comp_mem _ _ h (categoricalEquivalences.of_isIso _)
  exact categoricalEquivalences.of_precomp _ _ (categoricalEquivalences.of_isIso _) h₂

private theorem categoricalEquivalences_pullback_skeleton
    (hSimp : ∀ (n : ℕ) (σ : (Δ[n] : SSet.{u}) ⟶ S),
      categoricalEquivalences ((pullbackComparison f).app (Over.mk σ)))
    (n : ℕ) (T : Over S) : categoricalEquivalences ((pullbackComparison f).app
      (Over.mk ((SSet.skeletonOfMono (Subcomplex.ι (⊥ : T.left.Subcomplex)) n).ι ≫ T.hom))) := by
  let : (Over.pullback A.hom).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint A.hom
  let : (Over.pullback B.hom).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint B.hom
  induction n generalizing T with
  | zero =>
    have hInit : IsInitial
        ((SSet.skeletonOfMono
          (Subcomplex.ι (⊥ : T.left.Subcomplex)) 0 : T.left.Subcomplex) : SSet.{u}) :=
      Subcomplex.isInitialBot.ofIso (SSet.relativeCellComplex T.left).isoBot.symm
    let Z : Over S := Over.mk ((SSet.skeletonOfMono
        (Subcomplex.ι (⊥ : T.left.Subcomplex)) 0).ι ≫ T.hom)
    have hOverInit : IsInitial Z := IsInitial.ofUniqueHom
      (fun Y ↦ Over.homMk (hInit.to Y.left) (hInit.hom_ext _ _))
      (fun Y a ↦ Over.OverMorphism.ext (hInit.hom_ext _ _))
    let : IsIso ((pullbackComparison f).app Z) := isIso_of_isInitial
      (hOverInit.isInitialObj (sliceTotal A)) (hOverInit.isInitialObj (sliceTotal B)) _
    exact categoricalEquivalences.of_isIso ((pullbackComparison f).app Z)
  | succ n ih =>
    let k := Subcomplex.ι (⊥ : T.left.Subcomplex)
    let D := (∂Δ[n] : SSet.{u})
    have hBoundary : ∀ (τ : D ⟶ S), categoricalEquivalences
        ((pullbackComparison f).app (Over.mk τ)) := fun τ ↦ by
      have ht : SSet.skeletonOfMono (Subcomplex.ι (⊥ : D.Subcomplex)) n = ⊤ := by
        apply (Subcomplex.eq_top_iff_of_hasDimensionLT _ n).2
        intro d hd a _
        rw [SSet.skeletonOfMono_obj_eq_top _ hd]
        exact Set.mem_univ a
      let e : (SSet.skeletonOfMono (Subcomplex.ι (⊥ : D.Subcomplex)) n : SSet.{u}) ≅ D :=
        Subcomplex.eqToIso ht ≪≫ Subcomplex.topIso D
      have he : e.hom ≫ τ = (SSet.skeletonOfMono (Subcomplex.ι (⊥ : D.Subcomplex)) n).ι ≫ τ := by
        simp only [e, Iso.trans_hom, Subcomplex.eqToIso_hom, Subcomplex.topIso_hom,
          Subcomplex.homOfLE_ι]
      exact categoricalEquivalences_app_iso f (Over.isoMk e he) (ih (Over.mk τ))
    let po := SSet.relativeCellComplexOfMono.isPushout k n
    let Cell := SSet.relativeCellComplexOfMono.Cell k n
    let K := ∐ (fun _ : Cell ↦ D)
    let L := ∐ (fun _ : Cell ↦ (Δ[n] : SSet.{u}))
    let skN := (SSet.skeletonOfMono k n : SSet.{u})
    let skS := (SSet.skeletonOfMono k (n + 1) : SSet.{u})
    let gS : skS ⟶ S := (SSet.skeletonOfMono k (n + 1)).ι ≫ T.hom
    let gN : skN ⟶ S := (SSet.skeletonOfMono k n).ι ≫ T.hom
    let gL : L ⟶ S := SSet.relativeCellComplexOfMono.b k n ≫ gS
    let gK : K ⟶ S := SSet.relativeCellComplexOfMono.l k n ≫ gL
    have hNK : SSet.relativeCellComplexOfMono.t k n ≫ gN = gK := by
      dsimp only [gK, gL, gN, gS]
      rw [← Category.assoc, ← Category.assoc,
        show SSet.relativeCellComplexOfMono.t k n ≫ (SSet.skeletonOfMono k n).ι =
          (SSet.relativeCellComplexOfMono.t k n ≫ SSet.relativeCellComplexOfMono.r k n) ≫
            (SSet.skeletonOfMono k (n + 1)).ι from by rw [Category.assoc]; congr 1,
        po.w, Category.assoc]
    have hNS : SSet.relativeCellComplexOfMono.r k n ≫ gS = gN := by
      dsimp only [gN, gS]
      rw [← Category.assoc]
      rfl
    let poA := (isPushout_pullback_of_isPushout po gK gN gL gS hNK rfl hNS rfl A.hom).flip
    let poB := (isPushout_pullback_of_isPushout po gK gN gL gS hNK rfl hNS rfl B.hom).flip
    let lOver : Over.mk gK ⟶ Over.mk gL := Over.homMk (SSet.relativeCellComplexOfMono.l k n) rfl
    let tOver : Over.mk gK ⟶ Over.mk gN := Over.homMk (SSet.relativeCellComplexOfMono.t k n) hNK
    let bOver : Over.mk gL ⟶ Over.mk gS := Over.homMk (SSet.relativeCellComplexOfMono.b k n) rfl
    let rOver : Over.mk gN ⟶ Over.mk gS := Over.homMk (SSet.relativeCellComplexOfMono.r k n) hNS
    have hMonoL : Mono lOver.left :=
      inferInstanceAs (Mono (Limits.Sigma.map (fun _ : Cell ↦ (∂Δ[n]).ι)))
    have : Mono (((Over.pullback A.hom).map lOver).left) := mono_pullback_map_left A.hom lOver hMonoL
    have : Mono (((Over.pullback B.hom).map lOver).left) := mono_pullback_map_left B.hom lOver hMonoL
    exact categoricalEquivalences_pushoutComparison poA poB
      ((pullbackComparison f).naturality lOver)
      ((pullbackComparison f).naturality tOver)
      ((pullbackComparison f).naturality bOver)
      ((pullbackComparison f).naturality rOver)
      (categoricalEquivalences_pullback_coproduct f gK (fun _ ↦ hBoundary _))
      (categoricalEquivalences_pullback_coproduct f gL (fun _ ↦ hSimp n _)) (ih T)

private def overSkeletonDiagram (T : Over S) : ℕ ⥤ Over S where
  obj n := Over.mk ((SSet.relativeCellComplex T.left).incl.app n ≫ T.hom)
  map {m n} a := Over.homMk ((SSet.relativeCellComplex T.left).F.map a) (by
    change (SSet.relativeCellComplex T.left).F.map a ≫
      (SSet.relativeCellComplex T.left).incl.app n ≫ T.hom =
      (SSet.relativeCellComplex T.left).incl.app m ≫ T.hom
    rw [← Category.assoc, (SSet.relativeCellComplex T.left).incl.naturality]
    change ((SSet.relativeCellComplex T.left).incl.app m ≫ 𝟙 _) ≫ T.hom = _
    rw [Category.comp_id])
  map_id n := Over.OverMorphism.ext ((SSet.relativeCellComplex T.left).F.map_id n)
  map_comp a b := Over.OverMorphism.ext ((SSet.relativeCellComplex T.left).F.map_comp a b)

private def overSkeletonCocone (T : Over S) : Cocone (overSkeletonDiagram T) :=
  { pt := T
    ι :=
      { app := fun n ↦ Over.homMk ((SSet.relativeCellComplex T.left).incl.app n) rfl
        naturality := fun m n a ↦ Over.OverMorphism.ext (by
          change (SSet.relativeCellComplex T.left).F.map a ≫
            (SSet.relativeCellComplex T.left).incl.app n =
            (SSet.relativeCellComplex T.left).incl.app m ≫ 𝟙 _
          rw [Category.comp_id, (SSet.relativeCellComplex T.left).incl.naturality]
          change (SSet.relativeCellComplex T.left).incl.app m ≫ 𝟙 _ = _
          rw [Category.comp_id]) } }

private def overSkeletonCocone_isColimit (T : Over S) : IsColimit (overSkeletonCocone T) := by
  let R := SSet.relativeCellComplex T.left
  let unwrap (s : Cocone (overSkeletonDiagram T)) : Cocone R.F :=
    { pt := s.pt.left
      ι :=
        { app := fun n ↦ (s.ι.app n).left
          naturality := fun _ _ a ↦ congrArg Over.Hom.left (s.ι.naturality a) } }
  refine
    { desc := fun s ↦ Over.homMk (R.isColimit.desc (unwrap s))
        (R.isColimit.hom_ext (fun n ↦ by
          change R.incl.app n ≫ R.isColimit.desc (unwrap s) ≫ s.pt.hom =
            R.incl.app n ≫ T.hom
          rw [R.isColimit.fac_assoc]
          exact Over.w (s.ι.app n)))
      fac := fun s n ↦ Over.OverMorphism.ext (R.isColimit.fac (unwrap s) n)
      uniq := fun s m hm ↦ Over.OverMorphism.ext
        (R.isColimit.uniq (unwrap s) m.left (fun n ↦ congrArg Over.Hom.left (hm n))) }

private theorem categoricalEquivalences_app_of_simplex
    (hSimp : ∀ (n : ℕ) (σ : (Δ[n] : SSet.{u}) ⟶ S),
      categoricalEquivalences ((pullbackComparison f).app (Over.mk σ))) (T : Over S) :
    categoricalEquivalences ((pullbackComparison f).app T) := by
  let : (Over.pullback A.hom).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint A.hom
  let : (Over.pullback B.hom).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint B.hom
  let c := overSkeletonCocone T
  let α := Functor.whiskerLeft (overSkeletonDiagram T) (pullbackComparison f)
  have hHyp : ∀ n, categoricalEquivalences (α.app n) :=
    fun n ↦ categoricalEquivalences_pullback_skeleton f hSimp n T
  have hMap := categoricalEquivalences_colimMap_of_sequence α hHyp
  let hc := overSkeletonCocone_isColimit T
  let hA := isColimitOfPreserves (sliceTotal A) hc
  let hB := isColimitOfPreserves (sliceTotal B) hc
  let eA := hA.coconePointUniqueUpToIso (colimit.isColimit _)
  let eB := (colimit.isColimit _).coconePointUniqueUpToIso hB
  have eq : (pullbackComparison f).app T = eA.hom ≫ colimMap α ≫ eB.hom := by
    apply hA.hom_ext
    intro n
    have h₁ : (sliceTotal A).map (c.ι.app n) ≫ (pullbackComparison f).app T =
        α.app n ≫ (sliceTotal B).map (c.ι.app n) :=
      (pullbackComparison f).naturality (c.ι.app n)
    have h₂ : (sliceTotal A).map (c.ι.app n) ≫ eA.hom =
        colimit.ι (overSkeletonDiagram T ⋙ sliceTotal A) n :=
      hA.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) n
    have h₃ : colimit.ι (overSkeletonDiagram T ⋙ sliceTotal B) n ≫ eB.hom =
        (sliceTotal B).map (c.ι.app n) :=
      (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom hB n
    change (sliceTotal A).map (c.ι.app n) ≫ (pullbackComparison f).app T =
      (sliceTotal A).map (c.ι.app n) ≫ eA.hom ≫ colimMap α ≫ eB.hom
    calc
      (sliceTotal A).map (c.ι.app n) ≫ (pullbackComparison f).app T =
          α.app n ≫ (sliceTotal B).map (c.ι.app n) := h₁
      _ = α.app n ≫ colimit.ι (overSkeletonDiagram T ⋙ sliceTotal B) n ≫ eB.hom :=
        congrArg (α.app n ≫ ·) h₃.symm
      _ = colimit.ι (overSkeletonDiagram T ⋙ sliceTotal A) n ≫ colimMap α ≫ eB.hom := by
        rw [ι_colimMap_assoc]
      _ = ((sliceTotal A).map (c.ι.app n) ≫ eA.hom) ≫ colimMap α ≫ eB.hom :=
        congrArg (· ≫ colimMap α ≫ eB.hom) h₂.symm
      _ = _ := Category.assoc _ _ _
  rw [eq]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ hMap (categoricalEquivalences.of_isIso _))

private theorem categoricalEquivalences_of_simplexPullback
    (h : ∀ (n : ℕ) (σ : (Δ[n] : SSet.{u}) ⟶ S),
      categoricalEquivalences (((Over.pullback σ).map f).left)) :
    categoricalEquivalences f.left := by
  have ha := categoricalEquivalences_app_of_simplex f
    (fun n σ ↦ (pullbackComparison_iff f (Over.mk σ)).2 (h n σ)) (Over.mk (𝟙 S))
  have heq : (pullbackComparison f).app (Over.mk (𝟙 S)) ≫ pullback.snd (𝟙 S) B.hom =
      pullback.snd (𝟙 S) A.hom ≫ f.left := pullback.lift_snd _ _ _
  apply (categoricalEquivalences.cancel_left_of_respectsIso (pullback.snd (𝟙 S) A.hom) _).1
  rw [← heq, categoricalEquivalences.cancel_right_of_respectsIso]
  exact ha


end
end HigherToposTheory

end

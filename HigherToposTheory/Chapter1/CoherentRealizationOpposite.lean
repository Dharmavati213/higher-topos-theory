module

public import HigherToposTheory.Chapter1.CoherentRealization
public import Mathlib.CategoryTheory.Enriched.Opposite
public import LeanFormalizations.Quasicategories.SimplicialNerve.OrdinalThickening
import LeanFormalizations.Quasicategories.OvercategoryOpposite

/-!
# Coherent realization and opposite simplicial categories

The actual coherent realization of the simplicial opposite is naturally
isomorphic to the enriched opposite of the actual coherent realization.
On the ordinal thickening of [HTT §1.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=38),
`Fin.rev` reverses the endpoints of each path and sends its subset to
its image under reversal. It does not change the simplicial degree of
an enriched Hom. Direct images preserve union and intertwine arbitrary
reversed ordinal operators.

The comparison extends from representables by the Book's colimit
description of coherent realization, without a fibrancy hypothesis.
This is a prerequisite for transferring the covariant forward-Hom
calculation to the Cartesian direction in [HTT 3.2.2.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=202).
It does not assert the necessary compatibility with marked edges or
the mapping-space comparison of the proposition.
-/

@[expose] public section

open CategoryTheory Limits EnrichedCategory MonoidalCategory BraidedCategory Opposite SSet
open LeanFormalizations.Quasicategories (stdSimplex_opIso_inv_naturality)
open scoped Simplicial

universe u
namespace HigherToposTheory.NativeCoherentOpposite
open SimplicialThickening
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Small simplicial categories have strict enriched opposite, acting covariantly on enriched functors. -/
abbrev O (C : SmallSimplicialCategory.{u}) :=
  EnrichedCat.of SSet.{u} Cᵒᵖ

def opHom {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D) : O C ⟶ O D where
  obj x := Opposite.op (F.obj x.unop)
  map x y := F.map y.unop x.unop
  map_id x := F.map_id x.unop
  map_comp x y z := by
    change eComp SSet.{u} (x : Cᵒᵖ) y z ≫ F.map z.unop x.unop =
      (F.map y.unop x.unop ⊗ₘ F.map z.unop y.unop) ≫
        eComp SSet.{u} (Opposite.op (F.obj x.unop) : Dᵒᵖ)
          (Opposite.op (F.obj y.unop)) (Opposite.op (F.obj z.unop))
    rw [eComp_op_eq, eComp_op_eq, Category.assoc, F.map_comp]
    exact (braiding_naturality_assoc _ _ _).symm

def enrichedOp : SmallSimplicialCategory.{u} ⥤ SmallSimplicialCategory.{u} where
  obj := O
  map := opHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Each component has the actual double-opposite object function and identity maps on Homs. -/
def opOpHom (C : SmallSimplicialCategory.{u}) : O (O C) ⟶ C where
  obj x := x.unop.unop
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    change eComp SSet.{u} (x : Cᵒᵖᵒᵖ) y z ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} x.unop.unop y.unop.unop z.unop.unop
    rw [eComp_op_eq, eComp_op_eq]
    simp only [Category.comp_id, tensorHom_id]
    let A := (x.unop.unop ⟶[SSet.{u}] y.unop.unop)
    let B := (y.unop.unop ⟶[SSet.{u}] z.unop.unop)
    change (β_ A B).hom ≫ (β_ B A).hom ≫ _ = _
    exact SymmetricCategory.symmetry_assoc _ _ _

def toOpOpHom (C : SmallSimplicialCategory.{u}) : C ⟶ O (O C) where
  obj x := Opposite.op (Opposite.op x)
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    change eComp SSet.{u} x y z ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} (Opposite.op (Opposite.op x) : Cᵒᵖᵒᵖ)
        (Opposite.op (Opposite.op y)) (Opposite.op (Opposite.op z))
    rw [eComp_op_eq, eComp_op_eq]
    simp only [Category.comp_id, tensorHom_id]
    change _ = (β_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z)).hom ≫
      (β_ (y ⟶[SSet.{u}] z) (x ⟶[SSet.{u}] y)).hom ≫ _
    exact (SymmetricCategory.symmetry_assoc _ _ _).symm

def involution : enrichedOp.{u} ⋙ enrichedOp ≅ 𝟭 _ :=
  NatIso.ofComponents (fun C ↦ {
    hom := opOpHom C
    inv := toOpOpHom C
    hom_inv_id := by
      refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ ?_)
      change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
      simp only [Category.comp_id]
    inv_hom_id := by
      refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ ?_)
      change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
      simp only [Category.comp_id]
    }) (fun f ↦ by
      refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
      change (f.map x.unop.unop y.unop.unop ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ f.map x.unop.unop y.unop.unop
      simp only [Category.comp_id, Category.id_comp])

def opEquiv : SmallSimplicialCategory.{u} ≌ SmallSimplicialCategory.{u} where
  functor := enrichedOp
  inverse := enrichedOp
  unitIso := involution.symm
  counitIso := involution
  functor_unitIso_comp C := by
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ ?_)
    change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
    simp only [Category.comp_id]

instance : enrichedOp.{u}.IsEquivalence := opEquiv.isEquivalence_functor

abbrev I (d : SimplexCategory) := ULift.{u} (Fin (d.len+1))
abbrev rev {d : SimplexCategory} (x : I.{u} d) : I.{u} d := ULift.up x.down.rev


def revPath {d : SimplexCategory} {i j : I d} (p : Path i j) : Path (rev j) (rev i) where
  I := rev '' p.I
  left := Set.mem_image_of_mem rev p.right
  right := Set.mem_image_of_mem rev p.left
  left_le := by rintro _ ⟨k,h,rfl⟩; exact Fin.rev_le_rev.mpr (p.le_right k h)
  le_right := by rintro _ ⟨k,h,rfl⟩; exact Fin.rev_le_rev.mpr (p.left_le k h)

def revPaths {d : SimplexCategory} (i j : I d) : Path i j ⥤ Path (rev j) (rev i) where
  obj := revPath
  map f := ⟨⟨⟨Set.image_mono f.1.1.1⟩⟩⟩

def revForward (d : SimplexCategory) :
    cosimplicialThickening.obj d ⟶ O (cosimplicialThickening.obj d) :=
  show EnrichedFunctor SSet.{u} (SimplicialThickening (I d)) (SimplicialThickening (I d))ᵒᵖ from {
  obj x := Opposite.op (SimplicialThickening.mk (rev x.as))
  map x y := nerveMap (revPaths x.as y.as)
  map_id x := by
    apply NatTrans.ext
    funext s
    apply ConcreteCategory.hom_ext
    intro p
    apply nerve.ext_of_isThin (C := Path (rev x.as) (rev x.as))
    funext t
    apply Path.ext
    exact Set.image_singleton
  map_comp x y z := by
    apply NatTrans.ext
    funext s
    apply ConcreteCategory.hom_ext
    intro p
    apply nerve.ext_of_isThin (C := Path (rev z.as) (rev x.as))
    funext t
    apply Path.ext
    change rev '' ((p.1.obj t).I ∪ (p.2.obj t).I) =
      rev '' (p.2.obj t).I ∪ rev '' (p.1.obj t).I
    rw [Set.image_union, Set.union_comm] }

def revBack (d : SimplexCategory) :
    O (cosimplicialThickening.obj d) ⟶ cosimplicialThickening.obj d :=
  enrichedOp.map (revForward d) ≫ opOpHom _

theorem revrev {d : SimplexCategory} (x : I d) : rev (rev x) = x := by
  cases x with | up x => simp [rev]

theorem doubleRevPath_I {d : SimplexCategory} {i j : I d} (p : Path i j) :
    (revPath (revPath p)).I = p.I := by
  change rev '' (rev '' p.I) = p.I
  rw [Set.image_image]
  ext x
  simp [revrev]

/-- Proof of compatibility with all ordinal operators is just reversal of a direct image. -/
theorem rev_comm {d e : SimplexCategory} (f : d ⟶ e) (i : I d) :
    rev (f.toOrderHom.uliftMap i) =
      (SimplexCategory.rev.map f).toOrderHom.uliftMap (rev i) := by
  apply ULift.ext
  change (f.toOrderHom i.down).rev = (f.toOrderHom i.down.rev.rev).rev
  rw [Fin.rev_rev]

theorem revForward_map_obj {d : SimplexCategory} (a b : cosimplicialThickening.{u}.obj d)
    {s : SimplexCategoryᵒᵖ} (p : (nerve (Path a.as b.as)).obj s) (i : Fin (s.unop.len+1)) :
    (((revForward d).map a b).app s p).obj i = revPath (p.obj i) := rfl

theorem revBack_map_obj {d : SimplexCategory} (a b : O (cosimplicialThickening.{u}.obj d))
    {s : SimplexCategoryᵒᵖ} (p : (nerve (Path b.unop.as a.unop.as)).obj s) (i : Fin (s.unop.len+1)) :
    (((revBack d).map a b).app s p).obj i = revPath (p.obj i) := rfl

theorem pathCast_I {d : SimplexCategory} {a b c e : I.{u} d} (h₁ : a = c) (h₂ : b = e)
    {s : SimplexCategoryᵒᵖ} (p : (nerve (Path a b)).obj s) (i : Fin (s.unop.len+1)) :
    (((eqToHom (by rw [h₁,h₂]) : nerve (Path a b) ⟶ nerve (Path c e)).app s p).obj i).I =
      (p.obj i).I := by
  subst c e
  rfl

theorem rev_inv_obj {d : SimplexCategory} (a : cosimplicialThickening.{u}.obj d) :
    (revBack d).obj ((revForward d).obj a) = a :=
  congrArg SimplicialThickening.mk (revrev a.as)

theorem rev_hom_obj {d : SimplexCategory} (a : O (cosimplicialThickening.{u}.obj d)) :
    (revForward d).obj ((revBack d).obj a) = a :=
  congrArg (Opposite.op ∘ SimplicialThickening.mk) (revrev a.unop.as)

def stdOppositeIso (d : SimplexCategory) :
    cosimplicialThickening.{u}.obj d ≅ O (cosimplicialThickening.{u}.obj d) where
  hom := revForward d
  inv := revBack d
  hom_inv_id := by
    refine EnrichedFunctor.ext _ (rev_inv_obj (d := d)) (fun a b ↦ ?_)
    apply NatTrans.ext
    funext s
    apply ConcreteCategory.hom_ext
    intro p
    apply nerve.ext_of_isThin (C := Path a.as b.as)
    funext i
    apply Path.ext
    let q := ((revBack d).map ((revForward d).obj a) ((revForward d).obj b)).app s
      (((revForward d).map a b).app s p)
    change (((eqToHom (by rw [revrev,revrev]) :
      nerve (Path (rev (rev a.as)) (rev (rev b.as))) ⟶ nerve (Path a.as b.as)).app s q).obj i).I =
      (p.obj i).I
    rw [pathCast_I (revrev a.as) (revrev b.as)]
    change (q.obj i).I = (p.obj i).I
    simp only [q, revBack_map_obj, revForward_map_obj, doubleRevPath_I]
  inv_hom_id := by
    refine EnrichedFunctor.ext _ (rev_hom_obj (d := d)) (fun a b ↦ ?_)
    apply NatTrans.ext
    funext s
    apply ConcreteCategory.hom_ext
    intro p
    apply nerve.ext_of_isThin (C := Path b.unop.as a.unop.as)
    funext i
    apply Path.ext
    let q := ((revForward d).map ((revBack d).obj a) ((revBack d).obj b)).app s
      (((revBack d).map a b).app s p)
    change (((eqToHom (by rw [revrev,revrev]) :
      nerve (Path (rev (rev b.unop.as)) (rev (rev a.unop.as))) ⟶
        nerve (Path b.unop.as a.unop.as)).app s q).obj i).I = (p.obj i).I
    rw [pathCast_I (revrev b.unop.as) (revrev a.unop.as)]
    change (q.obj i).I = (p.obj i).I
    simp only [q, revForward_map_obj, revBack_map_obj, doubleRevPath_I]

theorem rev_map_twisted {d e : SimplexCategory} (f : d ⟶ e) (a : I.{u} d) :
    rev ((SimplexCategory.rev.map f).toOrderHom.uliftMap a) =
      f.toOrderHom.uliftMap (rev a) := by
  apply ULift.ext
  change (f.toOrderHom a.down.rev).rev.rev = f.toOrderHom a.down.rev
  rw [Fin.rev_rev]

theorem stdOpposite_natural {d e : SimplexCategory} (f : d ⟶ e) :
    cosimplicialThickening.{u}.map (SimplexCategory.rev.map f) ≫ revForward e =
      revForward d ≫ enrichedOp.map (cosimplicialThickening.map f) := by
  refine EnrichedFunctor.ext _
    (fun a ↦ congrArg (Opposite.op ∘ SimplicialThickening.mk) (rev_map_twisted f a.as)) (fun a b ↦ ?_)
  apply NatTrans.ext
  funext s
  apply ConcreteCategory.hom_ext
  intro p
  apply nerve.ext_of_isThin (C := Path (f.toOrderHom.uliftMap (rev b.as))
    (f.toOrderHom.uliftMap (rev a.as)))
  funext i
  apply Path.ext
  let g := (SimplexCategory.rev.map f).toOrderHom.uliftMap
  let F := f.toOrderHom.uliftMap
  let P : (nerve (Path (rev (g b.as)) (rev (g a.as)))).obj s :=
    ((revForward e).map ((cosimplicialThickening.map (SimplexCategory.rev.map f)).obj a)
      ((cosimplicialThickening.map (SimplexCategory.rev.map f)).obj b)).app s
      (((cosimplicialThickening.map (SimplexCategory.rev.map f)).map a b).app s p)
  change (((eqToHom (by rw [rev_map_twisted,rev_map_twisted]) :
      nerve (Path (rev (g b.as)) (rev (g a.as))) ⟶
        nerve (Path (F (rev b.as)) (F (rev a.as)))).app s P).obj i).I =
    F '' (rev '' (p.obj i).I)
  rw [pathCast_I (rev_map_twisted f b.as) (rev_map_twisted f a.as)]
  change rev '' (g '' (p.obj i).I) = F '' (rev '' (p.obj i).I)
  rw [Set.image_image, Set.image_image]
  congr 1
  funext j
  exact rev_map_twisted f j

def stdOpOrdinal : SimplexCategory.rev ⋙ cosimplicialThickening.{u} ≅
    cosimplicialThickening ⋙ enrichedOp :=
  NatIso.ofComponents stdOppositeIso (fun f ↦ stdOpposite_natural f)

abbrev std := (uliftYoneda.{u} : SimplexCategory ⥤ SSet.{u})

def simplexOppositeIso : std.{u} ⋙ SSet.opFunctor ≅ SimplexCategory.rev ⋙ std :=
  (NatIso.ofComponents (fun d ↦ (SSet.stdSimplex.opIso d).symm) (fun f ↦ by
    change std.map (SimplexCategory.rev.map f) ≫ (SSet.stdSimplex.opIso _).inv =
      (SSet.stdSimplex.opIso _).inv ≫ SSet.opFunctor.map (std.map f)
    have h := stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.rev.map f)
    rw [SimplexCategory.rev_map_rev_map] at h
    exact h)).symm

abbrev L := SSet.opFunctor.{u} ⋙ coherentRealization.{u}
abbrev M := coherentRealization.{u} ⋙ enrichedOp.{u}

def Lstd : std.{u} ⋙ L.{u} ≅ SimplexCategory.rev ⋙ cosimplicialThickening.{u} :=
  (CategoryTheory.Functor.associator _ _ _).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight simplexOppositeIso _ ≪≫
    CategoryTheory.Functor.associator _ _ _ ≪≫
    CategoryTheory.Functor.isoWhiskerLeft _ coherentRealizationStdSimplexIso

def Mstd : std.{u} ⋙ M.{u} ≅ cosimplicialThickening.{u} ⋙ enrichedOp.{u} :=
  (CategoryTheory.Functor.associator _ _ _).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight coherentRealizationStdSimplexIso _

private theorem extensionExists (A : SimplexCategory ⥤ SmallSimplicialCategory.{u}) :
    std.{u}.HasPointwiseLeftKanExtension A := by
  intro X
  let K := CostructuredArrow std.{u} X
  let e : K ≌ ULiftHom.{u} K := ULiftHom.equiv
  change HasColimit (CostructuredArrow.proj std.{u} X ⋙ A)
  exact hasColimit_of_equivalence_comp e.symm

private theorem sizeZeroHom {C : Type*} {D : Type*} [Category C] [Category D]
    (F : C ⥤ D) [PreservesColimitsOfSize.{u,u} F] : PreservesColimitsOfSize.{0,u} F where
  preservesColimitsOfShape {J} _ :=
    preservesColimitsOfShape_of_equiv (show J ≌ ULiftHom.{u} J from ULiftHom.equiv).symm F

/-- Coherent realization of the simplicial opposite is naturally the enriched opposite
of the coherent realization. This uses Mathlib's Yoneda extension rather than a replacement
simplicial-category model. -/
@[no_expose]
def coherentRealizationOpIso : L.{u} ≅ M.{u} := by
  letI : PreservesColimits enrichedOp.{u} := opEquiv.{u}.toAdjunction.leftAdjoint_preservesColimits
  letI : PreservesColimits SSet.opFunctor.{u} := SSet.opEquivalence.{u}.toAdjunction.leftAdjoint_preservesColimits
  letI := extensionExists (SimplexCategory.rev ⋙ cosimplicialThickening.{u})
  letI := extensionExists (cosimplicialThickening.{u} ⋙ enrichedOp.{u})
  letI : PreservesColimitsOfSize.{0,u} L.{u} := sizeZeroHom L.{u}
  letI : PreservesColimitsOfSize.{0,u} M.{u} := sizeZeroHom M.{u}
  letI : L.{u}.IsLeftKanExtension Lstd.{u}.inv :=
    Presheaf.isLeftKanExtension_along_uliftYoneda_of_preservesColimits.{0} Lstd.{u}
  letI : M.{u}.IsLeftKanExtension Mstd.{u}.inv :=
    Presheaf.isLeftKanExtension_along_uliftYoneda_of_preservesColimits.{0} Mstd.{u}
  exact CategoryTheory.Functor.leftKanExtensionUniqueOfIso _ Lstd.{u}.inv stdOpOrdinal.{u} _ Mstd.{u}.inv

end
end HigherToposTheory.NativeCoherentOpposite

module

public import HigherToposTheory.Chapter1.SimplicialNerve

import LeanFormalizations.Quasicategories.SimplicialEnrichedCollageProduct

/-!
# Binary products of small simplicial categories

The objects are pairs of objects and each Hom is a product of simplicial
sets. The two projections determine the product in the Book's category of
small simplicial categories, as used in HTT Corollary 2.2.5.6.
-/

open CategoryTheory CategoryTheory.EnrichedCategory Limits MonoidalCategory
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)

public section

universe u

namespace HigherToposTheory

namespace SimplicialCategoryProduct

abbrev productHom (C D : SmallSimplicialCategory.{u}) (x y : C × D) : SSet.{u} :=
  (x.1 ⟶[SSet.{u}] y.1) ⊗ (x.2 ⟶[SSet.{u}] y.2)

@[expose]
def productId (C D : SmallSimplicialCategory.{u}) (x : C × D) :
    𝟙_ SSet.{u} ⟶ productHom C D x x :=
  lift (eId SSet.{u} x.1) (eId SSet.{u} x.2)

@[expose]
def productComp (C D : SmallSimplicialCategory.{u}) (x y z : C × D) :
    productHom C D x y ⊗ productHom C D y z ⟶ productHom C D x z :=
  lift ((fst _ _ ⊗ₘ fst _ _) ≫ eComp SSet.{u} x.1 y.1 z.1)
    ((snd _ _ ⊗ₘ snd _ _) ≫ eComp SSet.{u} x.2 y.2 z.2)

/-- The product enrichment on the pair of object types. -/
@[expose, instance_reducible]
def productEnrichment (C D : SmallSimplicialCategory.{u}) :
    EnrichedCategory SSet.{u} (C × D) where
  Hom := productHom C D
  id := productId C D
  comp := productComp C D
  id_comp x y := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro p
    apply Prod.ext
    · exact congr($(e_id_comp SSet.{u} x.1 y.1).app n p.1)
    · exact congr($(e_id_comp SSet.{u} x.2 y.2).app n p.2)
  comp_id x y := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro p
    apply Prod.ext
    · exact congr($(e_comp_id SSet.{u} x.1 y.1).app n p.1)
    · exact congr($(e_comp_id SSet.{u} x.2 y.2).app n p.2)
  assoc w x y z := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro p
    apply Prod.ext
    · exact congr($(e_assoc SSet.{u} w.1 x.1 y.1 z.1).app n (p.1.1, p.2.1.1, p.2.2.1))
    · exact congr($(e_assoc SSet.{u} w.2 x.2 y.2 z.2).app n (p.1.2, p.2.1.2, p.2.2.2))

/-- The simplicial category with pairs of objects and products of homs. -/
@[expose]
noncomputable def obj (C D : SmallSimplicialCategory.{u}) : SmallSimplicialCategory.{u} :=
  letI := productEnrichment C D
  EnrichedCat.of SSet.{u} (C × D)

/-- The first projection takes the first object and Hom coordinates. -/
@[expose]
noncomputable def π₁ (C D : SmallSimplicialCategory.{u}) : obj C D ⟶ C where
  obj := Prod.fst
  map _ _ := fst _ _
  map_id x := by
    change productId C D x ≫ fst _ _ = _
    exact lift_fst _ _
  map_comp x y z := by
    change productComp C D x y z ≫ fst _ _ = _
    exact lift_fst _ _

/-- The second projection takes the second object and Hom coordinates. -/
@[expose]
noncomputable def π₂ (C D : SmallSimplicialCategory.{u}) : obj C D ⟶ D where
  obj := Prod.snd
  map _ _ := snd _ _
  map_id x := by
    change productId C D x ≫ snd _ _ = _
    exact lift_snd _ _
  map_comp x y z := by
    change productComp C D x y z ≫ snd _ _ = _
    exact lift_snd _ _

variable {E C D : SmallSimplicialCategory.{u}}

/-- Pair enriched functors by pairing their object functions and each Hom map. -/
@[expose]
noncomputable def pair (F : E ⟶ C) (G : E ⟶ D) : E ⟶ obj C D where
  obj x := (F.obj x, G.obj x)
  map x y := lift (F.map x y) (G.map x y)
  map_id x := by
    change eId _ x ≫ lift (F.map x x) (G.map x x) = productId C D (F.obj x, G.obj x)
    apply CartesianMonoidalCategory.hom_ext <;> simp [productId]
  map_comp x y z := by
    change eComp _ x y z ≫ lift (F.map x z) (G.map x z) =
      (lift (F.map x y) (G.map x y) ⊗ₘ lift (F.map y z) (G.map y z)) ≫
        productComp C D (F.obj x, G.obj x) (F.obj y, G.obj y) (F.obj z, G.obj z)
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [productComp, tensorHom_comp_tensorHom_assoc]

@[reassoc (attr := simp)]
theorem pair_π₁ (F : E ⟶ C) (G : E ⟶ D) : pair F G ≫ π₁ C D = F :=
  EnrichedFunctor.ext _ (fun _ => rfl) fun _ _ => (Category.comp_id _).trans (lift_fst _ _)

@[reassoc (attr := simp)]
theorem pair_π₂ (F : E ⟶ C) (G : E ⟶ D) : pair F G ≫ π₂ C D = G :=
  EnrichedFunctor.ext _ (fun _ => rfl) fun _ _ => (Category.comp_id _).trans (lift_snd _ _)

/-- The projections exhibit the chosen simplicial category as a binary product. -/
noncomputable def isLimit (C D : SmallSimplicialCategory.{u}) :
    IsLimit (BinaryFan.mk (π₁ C D) (π₂ C D)) :=
  BinaryFan.IsLimit.mk _ pair pair_π₁ pair_π₂ (fun F G M h₁ h₂ => by
    have hObj : Function.Bijective (fun z : obj C D => ((π₁ C D).obj z, (π₂ C D).obj z)) :=
      Function.bijective_id
    have hHom (x y : obj C D) : IsLimit (BinaryFan.mk ((π₁ C D).map x y) ((π₂ C D).map x y)) :=
      CartesianMonoidalCategory.tensorProductIsBinaryProduct _ _
    obtain ⟨p, _, hp⟩ := LeanFormalizations.Quasicategories.existsUnique_enrichedProductLift
      (π₁ C D) (π₂ C D) hObj hHom F G
    exact (hp M ⟨h₁, h₂⟩).trans (hp _ ⟨pair_π₁ _ _, pair_π₂ _ _⟩).symm)

/-- Apply the two enriched functors coordinatewise. -/
@[expose]
noncomputable def map {C' D' : SmallSimplicialCategory.{u}} (F : C ⟶ C') (G : D ⟶ D') :
    obj C D ⟶ obj C' D' :=
  pair (π₁ C D ≫ F) (π₂ C D ≫ G)

@[reassoc (attr := simp)]
theorem map_π₁ {C' D' : SmallSimplicialCategory.{u}} (F : C ⟶ C') (G : D ⟶ D') :
    map F G ≫ π₁ C' D' = π₁ C D ≫ F :=
  pair_π₁ _ _

@[reassoc (attr := simp)]
theorem map_π₂ {C' D' : SmallSimplicialCategory.{u}} (F : C ⟶ C') (G : D ⟶ D') :
    map F G ≫ π₂ C' D' = π₂ C D ≫ G :=
  pair_π₂ _ _

/-- On each Hom the product functor uses the two actual component maps. -/
theorem map_hom {C' D' : SmallSimplicialCategory.{u}} (F : C ⟶ C') (G : D ⟶ D')
    (x y : obj C D) :
    (map F G).map x y = F.map x.1 y.1 ⊗ₘ G.map x.2 y.2 := by
  change lift (fst _ _ ≫ F.map x.1 y.1) (snd _ _ ≫ G.map x.2 y.2) = _
  exact CartesianMonoidalCategory.lift_fst_comp_snd_comp _ _

end SimplicialCategoryProduct

end HigherToposTheory

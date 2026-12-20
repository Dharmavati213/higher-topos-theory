module

public import HigherToposTheory.Chapter1.CoherentRealization
public import HigherToposTheory.Chapter1.SimplicialGeometricEquivalenceCriterion
public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import LeanFormalizations.Quasicategories.RightMappingComparison
public import Mathlib.CategoryTheory.Filtered.Final

import HigherToposTheory.Chapter1.FilteredOrdinaryNerve
import HigherToposTheory.Chapter5.FilteredGeometricWeakEquivalences
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Mapping spaces in filtered colimits of simplicial categories

The ordinary nerve in each simplicial degree computes filtered colimits pointwise.
Its vertices recover the objects and its edges recover all hom simplices with their
two endpoints. Keeping the endpoints fixed over a tail computes the actual hom
object in the colimit, including diagrams whose functors identify objects.
This supplies the filtered-colimit assertion of HTT Remark A.3.2.3 for simplicial
enrichment.
-/

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits Opposite
open LeanFormalizations.Quasicategories LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial

universe u

namespace HigherToposTheory.SimplicialCategoryFilteredHoms

noncomputable section

/-- The ordinary nerve in the given simplicial degree. -/
abbrev degreeNerve (d : SimplexCategoryᵒᵖ) : SmallSimplicialCategory.{u} ⥤ SSet.{u} :=
  (degreewiseCategories ⋙ (evaluation _ _).obj d) ⋙ nerveFunctor

/-- The ordinary nerve in every simplicial degree preserves small filtered colimits. -/
theorem preservesColimitsOfShape_degreeNerve {J : Type u} [SmallCategory J] [IsFiltered J]
    (d : SimplexCategoryᵒᵖ) : PreservesColimitsOfShape J (degreeNerve.{u} d) := by
  let := preservesColimitsOfShape_ordinaryNerve (J := J)
  refine ⟨fun {K} ↦ ?_⟩
  have hc := colimit.isColimit K
  have hD := isColimitOfPreserves degreewiseCategories hc
  have hd := isColimitOfPreserves ((evaluation _ _).obj d) hD
  exact preservesColimit_of_preserves_colimit_cocone hc (isColimitOfPreserves nerveFunctor hd)

/-- The object functor is the vertex set of a degreewise nerve. -/
def degreeNerveVerticesIso (d : SimplexCategoryᵒᵖ) :
    degreeNerve.{u} d ⋙ (evaluation _ _).obj (op ⦋0⦌) ≅ simplicialCategoryObjects :=
  NatIso.ofComponents
    (fun C ↦ (nerveEquiv : (nerve (degreeCat C d)) _⦋0⦌ ≃ C).toIso)
    (by intro C D f; rfl)

variable {J : Type u} [SmallCategory J] (F : J ⥤ SmallSimplicialCategory.{u})

/-- Object sets compute filtered colimits. -/
theorem preservesColimitsOfShape_objects [IsFiltered J] :
    PreservesColimitsOfShape J (simplicialCategoryObjects.{u}) := by
  let := preservesColimitsOfShape_degreeNerve (J := J) (op ⦋0⦌)
  exact preservesColimitsOfShape_of_natIso (degreeNerveVerticesIso (op ⦋0⦌))

/-- A pair of colimit objects has representatives in a common stage. -/
theorem exists_stage_pair [IsFiltered J] {c : Cocone F} (hc : IsColimit c) (x y : c.pt) :
    ∃ (i : J) (a b : F.obj i), (c.ι.app i).obj a = x ∧ (c.ι.app i).obj b = y := by
  let := preservesColimitsOfShape_objects (J := J)
  exact Types.FilteredColimit.jointly_surjective_of_isColimit₂
    (isColimitOfPreserves simplicialCategoryObjects hc) x y

variable {F} {i : J}

/-- The images of an object of stage `i` on its undercategory. -/
abbrev tailObject (x : F.obj i) (j : Under i) : F.obj j.right :=
  (F.map j.hom).obj x

private theorem tailObject_map (x : F.obj i) {j k : Under i} (f : j ⟶ k) :
    (F.map f.right).obj (tailObject x j) = tailObject x k :=
  congrArg (fun p : F.obj i ⟶ F.obj k.right ↦ p.obj x)
    ((F.map_comp j.hom f.right).symm.trans (congrArg F.map (Under.w f)))

private theorem homMap_eq_id {A : SmallSimplicialCategory.{u}} {f : A ⟶ A} (h : f = 𝟙 A)
    {x y : A} (hx : f.obj x = x) (hy : f.obj y = y) : homMap f hx hy = 𝟙 _ := by
  subst f
  exact Category.comp_id _

/-- The hom diagram of a fixed pair over the tail of its stage. -/
def tailHoms (x y : F.obj i) : Under i ⥤ SSet.{u} where
  obj j := tailObject x j ⟶[SSet.{u}] tailObject y j
  map f := homMap (F.map f.right) (tailObject_map x f) (tailObject_map y f)
  map_id j := by
    refine homMap_eq_id (F.map_id j.right) _ _
  map_comp {j k l} f g := by
    change homMap (F.map (f.right ≫ g.right)) _ _ =
      homMap (F.map f.right) _ _ ≫ homMap (F.map g.right) _ _
    exact (homMap_comp (F.map_comp f.right g.right).symm
      (tailObject_map x f) (tailObject_map y f)
      (tailObject_map x g) (tailObject_map y g)
      (tailObject_map x (f ≫ g)) (tailObject_map y (f ≫ g))).symm

private theorem tailObject_ι (c : Cocone F) (x : F.obj i) (j : Under i) :
    (c.ι.app j.right).obj (tailObject x j) = (c.ι.app i).obj x :=
  congrArg (fun p : F.obj i ⟶ c.pt ↦ p.obj x) (c.w j.hom)

/-- The tail cocone takes values in the actual hom of the given cocone. -/
def tailHomCocone (c : Cocone F) (x y : F.obj i) : Cocone (tailHoms x y) where
  pt := (c.ι.app i).obj x ⟶[SSet.{u}] (c.ι.app i).obj y
  ι :=
    { app j := homMap (c.ι.app j.right) (tailObject_ι c x j) (tailObject_ι c y j)
      naturality j k f := by
        change homMap (F.map f.right) (tailObject_map x f) (tailObject_map y f) ≫
          homMap (c.ι.app k.right) (tailObject_ι c x k) (tailObject_ι c y k) =
          𝟙 _ ≫ homMap (c.ι.app j.right) (tailObject_ι c x j) (tailObject_ι c y j)
        rw [Category.id_comp]
        exact homMap_comp (c.w f.right) _ _ _ _ _ _ }

/-- All hom simplices in one degree, together with their object endpoints. -/
@[expose] def degreeArrows (d : SimplexCategoryᵒᵖ) : SmallSimplicialCategory.{u} ⥤ Type u where
  obj C := Arrow (degreeCat C d)
  map f := ↾(degreeFunctor f d).mapArrow.obj
  map_id C := by
    ext ⟨x, y, f⟩
    rfl
  map_comp f g := rfl

/-- Edges of the ordinary degreewise nerve are the total set of hom simplices. -/
def degreeNerveEdgesIso (d : SimplexCategoryᵒᵖ) :
    degreeNerve.{u} d ⋙ (evaluation _ _).obj (op ⦋1⦌) ≅ degreeArrows d :=
  NatIso.ofComponents (fun C ↦
    (ComposableArrows.arrowEquiv :
      (nerve (degreeCat C d)) _⦋1⦌ ≃ Arrow (degreeCat C d)).toIso)
    (by intro C D f; rfl)

/-- The total set of hom simplices preserves small filtered colimits. -/
theorem preservesColimitsOfShape_degreeArrows [IsFiltered J] (d : SimplexCategoryᵒᵖ) :
    PreservesColimitsOfShape J (degreeArrows.{u} d) := by
  let := preservesColimitsOfShape_degreeNerve (J := J) d
  exact preservesColimitsOfShape_of_natIso (degreeNerveEdgesIso d)

theorem arrow_mk_homMap {A B : SmallSimplicialCategory.{u}} (f : A ⟶ B)
    {a b : A} {x y : B} (hx : f.obj a = x) (hy : f.obj b = y)
    (d : SimplexCategoryᵒᵖ) (t : (a ⟶[SSet.{u}] b).obj d) :
    @Arrow.mk (degreeCat B d) _ x y ((homMap f hx hy).app d t) =
      (degreeArrows d).map f (@Arrow.mk (degreeCat A d) _ a b t) := by
  subst x y
  simp only [homMap, eqToHom_refl, Category.comp_id]
  rfl

private theorem exists_tail_eq [IsFiltered J] {c : Cocone F} (hc : IsColimit c)
    {j : Under i} (a b x y : F.obj j.right)
    (hx : (c.ι.app j.right).obj a = (c.ι.app j.right).obj x)
    (hy : (c.ι.app j.right).obj b = (c.ι.app j.right).obj y) :
    ∃ (k : Under i) (f : j ⟶ k), (F.map f.right).obj a = (F.map f.right).obj x ∧
      (F.map f.right).obj b = (F.map f.right).obj y := by
  let := preservesColimitsOfShape_objects (J := Under i)
  let h := isColimitOfPreserves simplicialCategoryObjects
    ((Functor.Final.isColimitWhiskerEquiv (Under.forget i) c).symm hc)
  obtain ⟨k, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' h a x).mp hx
  have hy' : (c.ι.app k.right).obj ((F.map f.right).obj b) =
      (c.ι.app k.right).obj ((F.map f.right).obj y) := by
    have h (t : F.obj j.right) :=
      congrArg (fun p : F.obj j.right ⟶ c.pt ↦ p.obj t) (c.w f.right)
    exact (h b).trans (hy.trans (h y).symm)
  obtain ⟨l, g, hg⟩ := (Types.FilteredColimit.isColimit_eq_iff' h
    ((F.map f.right).obj b) ((F.map f.right).obj y)).mp hy'
  refine ⟨l, f ≫ g, ?_, ?_⟩
  · exact (congrArg (fun p : F.obj j.right ⟶ F.obj l.right ↦ p.obj a)
      (F.map_comp f.right g.right)).trans
        ((congrArg (F.map g.right).obj hf).trans
          (congrArg (fun p : F.obj j.right ⟶ F.obj l.right ↦ p.obj x)
            (F.map_comp f.right g.right)).symm)
  · exact (congrArg (fun p : F.obj j.right ⟶ F.obj l.right ↦ p.obj b)
      (F.map_comp f.right g.right)).trans
        (hg.trans (congrArg (fun p : F.obj j.right ⟶ F.obj l.right ↦ p.obj y)
          (F.map_comp f.right g.right)).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The actual enriched hom in a filtered colimit is the colimit over the tail
of the stage representing its endpoints. -/
def isColimitTailHomCocone [IsFiltered J] (c : Cocone F) (hc : IsColimit c)
    (x y : F.obj i) : IsColimit (tailHomCocone c x y) := by
  apply evaluationJointlyReflectsColimits
  intro d
  letI := preservesColimitsOfShape_degreeArrows (J := Under i) d
  let hA := isColimitOfPreserves (degreeArrows d)
    ((Functor.Final.isColimitWhiskerEquiv (Under.forget i) c).symm hc)
  apply Types.FilteredColimit.isColimitOf'
  · intro t
    obtain ⟨j, a, ha⟩ := Types.jointly_surjective_of_isColimit hA
      (@Arrow.mk (degreeCat c.pt d) _ ((c.ι.app i).obj x) ((c.ι.app i).obj y) t)
    have hx := (congrArg (fun p : Arrow (degreeCat c.pt d) ↦ p.left) ha).trans
      (tailObject_ι c x j).symm
    have hy := (congrArg (fun p : Arrow (degreeCat c.pt d) ↦ p.right) ha).trans
      (tailObject_ι c y j).symm
    obtain ⟨k, f, hf, hf'⟩ := exists_tail_eq hc a.left a.right
      (tailObject x j) (tailObject y j) hx hy
    let e := hf.trans (tailObject_map x f)
    let e' := hf'.trans (tailObject_map y f)
    let b := (homMap (F.map f.right) e e').app d a.hom
    refine ⟨k, b, ?_⟩
    change t = (homMap (c.ι.app k.right) (tailObject_ι c x k) (tailObject_ι c y k)).app d b
    apply (@Arrow.mk_inj (degreeCat c.pt d) _ _ _ _ _).mp
    have hb : @Arrow.mk (degreeCat (F.obj k.right) d) _ (tailObject x k) (tailObject y k) b =
        (degreeArrows d).map (F.map f.right) a :=
      arrow_mk_homMap (F.map f.right) e e' d a.hom
    rw [arrow_mk_homMap, hb, ← ConcreteCategory.comp_apply, ← Functor.map_comp, c.w f.right]
    exact ha.symm
  · intro j a b hab
    change (homMap (c.ι.app j.right) (tailObject_ι c x j) (tailObject_ι c y j)).app d a =
      (homMap (c.ι.app j.right) (tailObject_ι c x j) (tailObject_ι c y j)).app d b at hab
    let a' := @Arrow.mk (degreeCat (F.obj j.right) d) _ (tailObject x j) (tailObject y j) a
    let b' := @Arrow.mk (degreeCat (F.obj j.right) d) _ (tailObject x j) (tailObject y j) b
    have hEq : (degreeArrows d).map (c.ι.app j.right) a' =
        (degreeArrows d).map (c.ι.app j.right) b' := by
      rw [← arrow_mk_homMap (c.ι.app j.right) (tailObject_ι c x j) (tailObject_ι c y j) d a,
        ← arrow_mk_homMap (c.ι.app j.right) (tailObject_ι c x j) (tailObject_ι c y j) d b, hab]
    obtain ⟨k, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hA a' b').mp hEq
    refine ⟨k, f, ?_⟩
    change (homMap (F.map f.right) (tailObject_map x f) (tailObject_map y f)).app d a =
      (homMap (F.map f.right) (tailObject_map x f) (tailObject_map y f)).app d b
    apply (@Arrow.mk_inj (degreeCat (F.obj k.right) d) _ _ _ _ _).mp
    rw [arrow_mk_homMap, arrow_mk_homMap]
    exact hf

variable {G : J ⥤ SmallSimplicialCategory.{u}}


private theorem tailObject_naturality (η : F ⟶ G) {n : J} (a : F.obj n) (k : Under n) :
    (η.app k.right).obj (tailObject (F := F) a k) = tailObject (F := G) ((η.app n).obj a) k :=
  congrArg (fun t : F.obj n ⟶ G.obj k.right => t.obj a)
    (η.naturality k.hom)

private def tailHomComparison
    (η : F ⟶ G) {n : J} (a b : F.obj n) :
    tailHoms (F := F) a b ⟶ tailHoms (F := G) ((η.app n).obj a) ((η.app n).obj b) where
  app k := homMap (η.app k.right) (tailObject_naturality η a k) (tailObject_naturality η b k)
  naturality i j f := by
    let h (l : F.obj n) :=
      (congrArg (G.map ((Under.forget n).map f)).obj (tailObject_naturality η l i)).trans
        (tailObject_map (F := G) ((η.app n).obj l) f)
    exact (homMap_comp (η.naturality f.right)
      (tailObject_map a f) (tailObject_map b f)
      (tailObject_naturality η a j) (tailObject_naturality η b j) (h a) (h b)).trans
      (homMap_comp rfl (tailObject_naturality η a i) (tailObject_naturality η b i)
        (tailObject_map ((η.app n).obj a) f) (tailObject_map ((η.app n).obj b) f)
        (h a) (h b)).symm

private theorem tailHomComparison_comm
    (η : F ⟶ G) (S : Cocone F) (T : Cocone G) (δ : S.pt ⟶ T.pt)
    (w : ∀ n, S.ι.app n ≫ δ = η.app n ≫ T.ι.app n) {n : J} (a b : F.obj n)
    (k : Under n) :
    (tailHomCocone S a b).ι.app k ≫ homMap δ
      (congrArg (fun f : F.obj n ⟶ T.pt => f.obj a) (w n))
      (congrArg (fun f : F.obj n ⟶ T.pt => f.obj b) (w n)) =
    (tailHomComparison η a b).app k ≫
      (tailHomCocone T ((η.app n).obj a) ((η.app n).obj b)).ι.app k := by
  change _ = homMap (η.app k.right) (tailObject_naturality η a k)
    (tailObject_naturality η b k) ≫ _
  let h (l : F.obj n) : (η.app k.right ≫ T.ι.app k.right).obj (tailObject (F := F) l k) =
      (η.app n ≫ T.ι.app n).obj l :=
    (congrArg (T.ι.app k.right).obj (tailObject_naturality η l k)).trans
      (congrArg (fun f : G.obj n ⟶ T.pt => f.obj ((η.app n).obj l))
        (T.w k.hom))
  exact (homMap_comp (w k.right) (tailObject_ι S a k) (tailObject_ι S b k)
    (congrArg (fun f : F.obj n ⟶ T.pt ↦ f.obj a) (w n))
    (congrArg (fun f : F.obj n ⟶ T.pt ↦ f.obj b) (w n)) (h a) (h b)).trans
    (homMap_comp rfl (tailObject_naturality η a k) (tailObject_naturality η b k)
      (tailObject_ι T ((η.app n).obj a) k) (tailObject_ι T ((η.app n).obj b) k)
      (h a) (h b)).symm

open LeanFormalizations.Quasicategories.SimplicialComponents

/-- Levelwise geometric equivalence implies geometric equivalence of the actual
comparison of filtered colimits of simplicial categories. -/
theorem isGeometricEquivalence_of_filteredColimit [IsFiltered J] (η : F ⟶ G) (S : Cocone F) (T : Cocone G)
    (hS : IsColimit S) (hT : IsColimit T) (δ : S.pt ⟶ T.pt)
    (w : ∀ n, S.ι.app n ≫ δ = η.app n ≫ T.ι.app n)
    (hη : ∀ n, SimplicialFunctor.IsGeometricEquivalence (η.app n)) :
    SimplicialFunctor.IsGeometricEquivalence δ := by
  apply (SimplicialFunctor.isGeometricEquivalence_iff δ).2
  constructor
  · apply (SimplicialFunctor.isFullyFaithful_iff toKanHomotopyCategory δ).2
    intro x y
    obtain ⟨n, a, b, rfl, rfl⟩ := exists_stage_pair (F := F) hS x y
    let τ := tailHomComparison η a b
    let hx := congrArg (fun f : F.obj n ⟶ T.pt => f.obj a) (w n)
    let hy := congrArg (fun f : F.obj n ⟶ T.pt => f.obj b) (w n)
    have h : IsIso (toKanHomotopyCategory.map (homMap δ hx hy)) :=
      isIso_toKanHomotopyCategory_map_of_filtered_isColimit τ
        (isColimitTailHomCocone S hS a b)
        (isColimitTailHomCocone T hT ((η.app n).obj a) ((η.app n).obj b))
        (homMap δ hx hy) (tailHomComparison_comm η S T δ w a b) (by
          intro k
          have ff := (SimplicialFunctor.isGeometricEquivalence_iff _).1 (hη k.right)
          have u := (SimplicialFunctor.isFullyFaithful_iff toKanHomotopyCategory _).1 ff.1
            (tailObject (F := F) a k) (tailObject (F := F) b k)
          change IsIso (toKanHomotopyCategory.map (homMap (η.app k.right)
            (tailObject_naturality η a k) (tailObject_naturality η b k)))
          unfold homMap
          rw [Functor.map_comp, isIso_comp_right_iff]
          exact u)
    unfold homMap at h
    rw [Functor.map_comp, isIso_comp_right_iff] at h
    exact h
  · constructor
    intro y
    obtain ⟨n, b, _, hb, _⟩ := exists_stage_pair (F := G) hT (show T.pt from y) (show T.pt from y)
    have es := (SimplicialFunctor.isGeometricEquivalence_iff _).1 (hη n)
    obtain ⟨a, ⟨e⟩⟩ := es.2.mem_essImage (of b)
    refine ⟨of ((S.ι.app n).obj (show F.obj n from a)), ⟨?_⟩⟩
    let ha := congrArg (fun f : F.obj n ⟶ T.pt => f.obj (show F.obj n from a)) (w n)
    exact eqToIso (congrArg of ha) ≪≫ (componentFunctor (T.ι.app n)).mapIso e ≪≫
      eqToIso (congrArg of hb)

end

end HigherToposTheory.SimplicialCategoryFilteredHoms

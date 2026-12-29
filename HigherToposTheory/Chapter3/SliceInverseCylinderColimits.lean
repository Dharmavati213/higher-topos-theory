module

public import HigherToposTheory.Chapter2.CartesianEdges
public import LeanFormalizations.Quasicategories.SimplicialPullbackComparisonGluing
import LeanFormalizations.Quasicategories.SimplicialDependentProduct
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Gluing inverse cylinders over base tests

The inverse construction in
[HTT Proposition 3.1.3.5, printed p. 156](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=174)
glues compatible inverse maps and homotopies on the restrictions of a
comparison to the base. The chosen pullbacks and their products with a
fixed simplicial set preserve the colimit in the base test. This lets both
maps descend with their exact endpoint identities.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

variable {S X Y J : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}

/-- Ordinary left inverse data on the restriction of a comparison to a
simplicial base test. The maps land in the original source over the base. -/
structure SliceLeftInverseCylinder (f : X ⟶ Y) (hf : f ≫ q = p) (a b : J _⦋0⦌)
    (T : Over S) where
  /-- The inverse from the restricted target. -/
  inverse : pullback T.hom q ⟶ X
  /-- The homotopy on the restricted source. -/
  cylinder : pullback T.hom p ⊗ J ⟶ X
  /-- The inverse is over the original base. -/
  inverse_over : inverse ≫ p = pullback.snd T.hom q ≫ q
  /-- The cylinder is over the original base. -/
  cylinder_over : cylinder ≫ p = fst _ _ ≫ pullback.snd T.hom p ≫ p
  /-- The first endpoint is the composite with the actual pullback comparison. -/
  start : lift (𝟙 _) (SSet.const a) ≫ cylinder =
    (simplicialPullbackComparisonNatTrans f hf).app T ≫ inverse
  /-- The last endpoint is the projection to the original source. -/
  finish : lift (𝟙 _) (SSet.const b) ≫ cylinder = pullback.snd T.hom p

namespace SliceLeftInverseCylinder

private theorem endpoint_naturality {A B : SSet.{u}} (k : A ⟶ B) (j : J _⦋0⦌) :
    k ≫ lift (𝟙 B) (SSet.const j) = lift (𝟙 A) (SSet.const j) ≫ (k ▷ J) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

private theorem pullback_map_snd {Z : SSet.{u}} (t : Z ⟶ S) {A B : Over S} (k : A ⟶ B) :
    ((Over.pullback t).map k).left ≫ pullback.snd B.hom t = pullback.snd A.hom t :=
  pullback.lift_snd _ _ _

variable {f : X ⟶ Y} {hf : f ≫ q = p} {a b : J _⦋0⦌} {T U V : Over S}

@[ext]
theorem ext {d₁ d₂ : SliceLeftInverseCylinder f hf a b T}
    (hInverse : d₁.inverse = d₂.inverse) (hCylinder : d₁.cylinder = d₂.cylinder) :
    d₁ = d₂ := by
  cases d₁
  cases d₂
  cases hInverse
  cases hCylinder
  rfl

/-- Restrict the two actual maps along a morphism of base tests. -/
noncomputable def restrict (d : SliceLeftInverseCylinder f hf a b U) (k : T ⟶ U) :
    SliceLeftInverseCylinder f hf a b T := by
  let m : pullback T.hom p ⟶ pullback U.hom p := ((Over.pullback p).map k).left
  let n : pullback T.hom q ⟶ pullback U.hom q := ((Over.pullback q).map k).left
  let η := simplicialPullbackComparisonNatTrans f hf
  have hm : m ≫ pullback.snd U.hom p = pullback.snd T.hom p := pullback.lift_snd _ _ _
  have hn : n ≫ pullback.snd U.hom q = pullback.snd T.hom q := pullback.lift_snd _ _ _
  have hEndpoint (j : J _⦋0⦌) :
      m ≫ lift (𝟙 (pullback U.hom p)) (SSet.const j) =
        lift (𝟙 (pullback T.hom p)) (SSet.const j) ≫ (m ▷ J) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  refine ⟨n ≫ d.inverse, (m ▷ J) ≫ d.cylinder, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, d.inverse_over, ← Category.assoc, hn]
  · rw [Category.assoc, d.cylinder_over, CartesianMonoidalCategory.whiskerRight_fst_assoc,
      ← Category.assoc m, hm]
  · have hNat : m ≫ η.app U = η.app T ≫ n := η.naturality k
    rw [← Category.assoc, ← hEndpoint a, Category.assoc, d.start,
      ← Category.assoc, hNat, Category.assoc]
  · rw [← Category.assoc, ← hEndpoint b, Category.assoc, d.finish, hm]

/-- The two restricted maps determine equality with prescribed inverse data. -/
theorem restrict_eq_of_maps (d : SliceLeftInverseCylinder f hf a b U) (k : T ⟶ U)
    (d₀ : SliceLeftInverseCylinder f hf a b T)
    (hInverse : ((Over.pullback q).map k).left ≫ d.inverse = d₀.inverse)
    (hCylinder : (((Over.pullback p).map k).left ▷ J) ≫ d.cylinder = d₀.cylinder) :
    d.restrict k = d₀ :=
  ext hInverse hCylinder

@[simp]
theorem restrict_id (d : SliceLeftInverseCylinder f hf a b T) :
    d.restrict (𝟙 T) = d := by
  apply ext <;> simp [restrict]

theorem restrict_comp (d : SliceLeftInverseCylinder f hf a b V) (k : T ⟶ U) (l : U ⟶ V) :
    d.restrict (k ≫ l) = (d.restrict l).restrict k := by
  apply ext <;> simp [restrict, Category.assoc]

/-- Compatible left inverses and their cylinders descend along a colimit of
base tests, with strict restriction equations for each cocone leg. -/
theorem exists_of_isColimit {I : Type v} [Category.{w} I]
    {D : I ⥤ Over S} {c : Cocone D} (hc : IsColimit c)
    {f : X ⟶ Y} {hf : f ≫ q = p} {a b : J _⦋0⦌}
    (data : ∀ i, SliceLeftInverseCylinder f hf a b (D.obj i))
    (hInverse : ∀ ⦃i j⦄ (k : i ⟶ j),
      ((Over.pullback q).map (D.map k)).left ≫ (data j).inverse = (data i).inverse)
    (hCylinder : ∀ ⦃i j⦄ (k : i ⟶ j),
      (((Over.pullback p).map (D.map k)).left ▷ J) ≫ (data j).cylinder = (data i).cylinder) :
    ∃ glued : SliceLeftInverseCylinder f hf a b c.pt,
      (∀ i, ((Over.pullback q).map (c.ι.app i)).left ≫ glued.inverse = (data i).inverse) ∧
      (∀ i, (((Over.pullback p).map (c.ι.app i)).left ▷ J) ≫ glued.cylinder = (data i).cylinder) := by
  let F := Over.pullback p ⋙ Over.forget X
  let G := Over.pullback q ⋙ Over.forget Y
  let η := simplicialPullbackComparisonNatTrans f hf
  let : (Over.pullback p).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint p
  let : (Over.pullback q).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint q
  let hF := isColimitOfPreserves F hc
  let hG := isColimitOfPreserves G hc
  let hTensor := isColimitOfPreserves (F ⋙ tensorRight J) hc
  let inverseCocone : Cocone (D ⋙ G) :=
    ⟨X, { app i := (data i).inverse
          naturality _ _ k := (hInverse k).trans (Category.comp_id _).symm }⟩
  let cylinderCocone : Cocone (D ⋙ (F ⋙ tensorRight J)) :=
    ⟨X, { app i := (data i).cylinder
          naturality _ _ k := (hCylinder k).trans (Category.comp_id _).symm }⟩
  let r := hG.desc inverseCocone
  let H := hTensor.desc cylinderCocone
  have hr (i : I) : G.map (c.ι.app i) ≫ r = (data i).inverse :=
    hG.fac inverseCocone i
  have hH (i : I) : (F.map (c.ι.app i) ▷ J) ≫ H = (data i).cylinder :=
    hTensor.fac cylinderCocone i
  have hSnd (i : I) :
      F.map (c.ι.app i) ≫ pullback.snd c.pt.hom p = pullback.snd (D.obj i).hom p :=
    pullback_map_snd p (c.ι.app i)
  refine ⟨⟨r, H, ?_, ?_, ?_, ?_⟩, hr, hH⟩
  · apply hG.hom_ext
    intro i
    change G.map (c.ι.app i) ≫ r ≫ p = G.map (c.ι.app i) ≫ pullback.snd c.pt.hom q ≫ q
    rw [← Category.assoc, hr i, (data i).inverse_over]
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ q) (pullback_map_snd q (c.ι.app i)))).symm
  · apply hTensor.hom_ext
    intro i
    change (F.map (c.ι.app i) ▷ J) ≫ H ≫ p =
      (F.map (c.ι.app i) ▷ J) ≫ fst _ _ ≫ pullback.snd c.pt.hom p ≫ p
    rw [← Category.assoc, hH i, (data i).cylinder_over,
      CartesianMonoidalCategory.whiskerRight_fst_assoc]
    rw [← Category.assoc (F.map (c.ι.app i)) (pullback.snd c.pt.hom p), hSnd i]
    rfl
  · apply hF.hom_ext
    intro i
    change F.map (c.ι.app i) ≫ lift (𝟙 _) (SSet.const a) ≫ H =
      F.map (c.ι.app i) ≫ η.app c.pt ≫ r
    rw [← Category.assoc, endpoint_naturality, Category.assoc, hH i]
    refine (data i).start.trans ?_
    have hNaturality : F.map (c.ι.app i) ≫ η.app c.pt = η.app (D.obj i) ≫ G.map (c.ι.app i) :=
      η.naturality (c.ι.app i)
    rw [← Category.assoc, hNaturality, Category.assoc, hr i]
  · apply hF.hom_ext
    intro i
    change F.map (c.ι.app i) ≫ lift (𝟙 _) (SSet.const b) ≫ H =
      F.map (c.ι.app i) ≫ pullback.snd c.pt.hom p
    rw [← Category.assoc, endpoint_naturality, Category.assoc, hH i]
    exact (data i).finish.trans (hSnd i).symm

/-- The inverse and cylinder on the identity base test give actual maps on the
original total spaces by the canonical sections of the pullback projections.
The original endpoint equations and the Cartesian condition survive, as needed
in HTT Proposition 3.1.3.5. -/
theorem exists_cartesianCylinder_of_identityTest {f : X ⟶ Y} {hf : f ≫ q = p}
    {a b : J _⦋0⦌} (e : (Δ[1] : SSet.{u}) ⟶ J)
    (d : SliceLeftInverseCylinder f hf a b (Over.mk (𝟙 S)))
    (hCart : ∀ x : (pullback (𝟙 S) p) _⦋0⦌,
      IsCartesianEdge p (lift (SSet.const x) e ≫ d.cylinder)) :
    ∃ (r : Y ⟶ X) (H : X ⊗ J ⟶ X),
      r = pullback.lift q (𝟙 Y) (by simp) ≫ d.inverse ∧
      H = (pullback.lift p (𝟙 X) (by simp) ▷ J) ≫ d.cylinder ∧
      r ≫ p = q ∧ H ≫ p = fst _ _ ≫ p ∧
      lift (𝟙 X) (SSet.const a) ≫ H = f ≫ r ∧
      lift (𝟙 X) (SSet.const b) ≫ H = 𝟙 X ∧
      ∀ x : X _⦋0⦌, IsCartesianEdge p (lift (SSet.const x) e ≫ H) := by
  let sP : X ⟶ pullback (𝟙 S) p := pullback.lift p (𝟙 X) (by simp)
  let sQ : Y ⟶ pullback (𝟙 S) q := pullback.lift q (𝟙 Y) (by simp)
  let T := Over.mk (𝟙 S)
  let cmp : pullback (𝟙 S) p ⟶ pullback (𝟙 S) q :=
    (simplicialPullbackComparisonNatTrans f hf).app T
  have hPFst : sP ≫ pullback.fst (𝟙 S) p = p := pullback.lift_fst _ _ _
  have hPSnd : sP ≫ pullback.snd (𝟙 S) p = 𝟙 X := pullback.lift_snd _ _ _
  have hQFst : sQ ≫ pullback.fst (𝟙 S) q = q := pullback.lift_fst _ _ _
  have hQSnd : sQ ≫ pullback.snd (𝟙 S) q = 𝟙 Y := pullback.lift_snd _ _ _
  have hComp : sP ≫ cmp = f ≫ sQ := by
    have hFst : cmp ≫ pullback.fst (𝟙 S) q = pullback.fst (𝟙 S) p :=
      simplicialPullbackComparisonNatTrans_app_fst f hf T
    have hSnd : cmp ≫ pullback.snd (𝟙 S) q = pullback.snd (𝟙 S) p ≫ f :=
      simplicialPullbackComparisonNatTrans_app_snd f hf T
    apply pullback.hom_ext
    · rw [Category.assoc, hFst, hPFst, Category.assoc, hQFst, hf]
    · rw [Category.assoc, hSnd, ← Category.assoc sP, hPSnd, Category.id_comp,
        Category.assoc, hQSnd, Category.comp_id]
  have hInverse : d.inverse ≫ p = pullback.snd (𝟙 S) q ≫ q := d.inverse_over
  have hCylinder : d.cylinder ≫ p = fst _ _ ≫ pullback.snd (𝟙 S) p ≫ p := d.cylinder_over
  have hStart : lift (𝟙 (pullback (𝟙 S) p)) (SSet.const a) ≫ d.cylinder = cmp ≫ d.inverse :=
    d.start
  have hFinish : lift (𝟙 (pullback (𝟙 S) p)) (SSet.const b) ≫ d.cylinder = pullback.snd (𝟙 S) p :=
    d.finish
  refine ⟨sQ ≫ d.inverse, (sP ▷ J) ≫ d.cylinder, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, hInverse, ← Category.assoc, hQSnd, Category.id_comp]
  · rw [Category.assoc, hCylinder, CartesianMonoidalCategory.whiskerRight_fst_assoc,
      ← Category.assoc sP, hPSnd, Category.id_comp]
  · rw [← Category.assoc, ← endpoint_naturality, Category.assoc, hStart, ← Category.assoc,
      hComp, Category.assoc]
  · rw [← Category.assoc, ← endpoint_naturality, Category.assoc, hFinish, hPSnd]
  · intro x
    have h : lift (SSet.const x) e ≫ (sP ▷ J) =
        lift (SSet.const (sP.app (Opposite.op ⦋0⦌) x)) e := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
    rw [← Category.assoc, h]
    exact hCart _

end SliceLeftInverseCylinder
end HigherToposTheory

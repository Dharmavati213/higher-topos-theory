module

public import HigherToposTheory.Chapter4.ParametrizedFatUndercategory
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import all LeanFormalizations.Quasicategories.CylinderMappingFiberKan

/-!
# Inner fibrations of parametrized fat undercategories

[HTT Lemma 4.3.2.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=296)
concerns the map induced by an inner fibration over a fixed base, when the
shape object is a product with the base.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

universe u

namespace HigherToposTheory.ParametrizedFatUndercategory

noncomputable section

variable {S : SSet.{u}} {J X Y : Over S}

/-- The map of parametrized fat undercategories given by postcomposition. -/
def postcomp (q : J ⟶ X) (p : X ⟶ Y) : obj q ⟶ obj (q ≫ p) :=
  (homEquiv (q ≫ p) (obj q)).symm
    ⟨extend q (𝟙 _) ≫ p, by rw [inl_extend_assoc]⟩

@[reassoc]
theorem extend_postcomp (q : J ⟶ X) (p : X ⟶ Y) {A : Over S} (a : A ⟶ obj q) :
    extend (q ≫ p) (a ≫ postcomp q p) = extend q a ≫ p := by
  have h := congrArg Subtype.val
    ((homEquiv (q ≫ p) (obj q)).apply_symm_apply
      ⟨extend q (𝟙 _) ≫ p, by rw [inl_extend_assoc]⟩)
  simp only [homEquiv_apply_val] at h
  change extend (q ≫ p) (postcomp q p) = extend q (𝟙 _) ≫ p at h
  rw [extend_naturality, h, ← Category.assoc, ← extend_naturality, Category.comp_id]

/-- The constant shape over the fixed parameter space. -/
abbrev constantShape (K S : SSet.{u}) : Over S := Over.mk (snd K S)

open RelativeFatJoin (pairs first second cylinder pairsMapRight)

private def pairsConstantIso (K : SSet.{u}) (A : Over S) :
    pairs (constantShape K S) A ≅ K ⊗ A.left where
  hom := lift (first _ A ≫ fst K S) (second _ A)
  inv := pullback.lift (lift (fst K A.left) (snd K A.left ≫ A.hom)) (snd K A.left) (by simp)
  hom_inv_id := by
    apply pullback.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp [first, Category.assoc]
      · simpa [first, second, Category.assoc] using
          (pullback.condition (f := (constantShape K S).hom) (g := A.hom)).symm
    · simp [second, Category.assoc]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [first, second]

private theorem pairsConstantIso_naturality (K : SSet.{u}) {A B : Over S} (i : A ⟶ B) :
    pairsMapRight (constantShape K S) A i ≫ (pairsConstantIso K B).hom =
      (pairsConstantIso K A).hom ≫ (K ◁ i.left) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [pairsConstantIso]

private theorem innerAnodyne_pairsMapRight (K : SSet.{u}) {A B : Over S} (i : A ⟶ B)
    (hi : innerAnodyneExtensions i.left) :
    innerAnodyneExtensions (pairsMapRight (constantShape K S) A i) := by
  let e : Arrow.mk (pairsMapRight (constantShape K S) A i) ≅ Arrow.mk (K ◁ i.left) :=
    Arrow.isoMk (pairsConstantIso K A) (pairsConstantIso K B)
      (pairsConstantIso_naturality K i).symm
  exact (innerAnodyneExtensions.arrow_mk_iso_iff e).2 (hi.whiskerLeft K)

open LeanFormalizations.Quasicategories

private theorem exists_cylinderLift {A B V W : SSet.{u}} {i : A ⟶ B}
    (hi : innerAnodyneExtensions i) (p : V ⟶ W) [InnerFibration p]
    (side : A ⊗ Δ[1] ⟶ V) (l r : B ⟶ V) (bottom : B ⊗ Δ[1] ⟶ W)
    (hside : side ≫ p = i ▷ Δ[1] ≫ bottom)
    (h₀ : SSet.ι₀ ≫ side = i ≫ l) (h₁ : SSet.ι₁ ≫ side = i ≫ r)
    (hb₀ : SSet.ι₀ ≫ bottom = l ≫ p) (hb₁ : SSet.ι₁ ≫ bottom = r ≫ p) :
    ∃ f : B ⊗ Δ[1] ⟶ V, i ▷ Δ[1] ≫ f = side ∧ f ≫ p = bottom ∧
      SSet.ι₀ ≫ f = l ∧ SSet.ι₁ ≫ f = r := by
  let pp := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i (boundary 1).ι
  let b := boundaryOneFamily l r
  have compatibility :
      (i ▷ (∂Δ[1] : SSet.{u})) ≫ b = (A ◁ (boundary 1).ι) ≫ side := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨a, z⟩
    rw [boundaryOne_is_endpoint z]
    have endpoint (v : Fin 2) :
        (boundaryOneFamily l r).app d (i.app d a, boundaryEndpointSimplex v) =
          side.app d (a, (boundaryEndpointSimplex v).1) := by
      rw [boundaryOneFamily_app_endpoint]
      fin_cases v
      · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ d) a).symm
      · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) a).symm
    exact endpoint _
  let top := pp.isPushout.desc b side compatibility
  have sq : CommSq top pp.ι p bottom := ⟨by
    apply pp.isPushout.hom_ext
    · rw [← Category.assoc, pp.isPushout.inl_desc, ← Category.assoc pp.inl, pp.inl_ι]
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨a, z⟩
      rw [boundaryOne_is_endpoint z]
      have endpoint (v : Fin 2) :
          p.app d ((boundaryOneFamily l r).app d (a, boundaryEndpointSimplex v)) =
            bottom.app d (a, (boundaryEndpointSimplex v).1) := by
        rw [boundaryOneFamily_app_endpoint]
        fin_cases v
        · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hb₀ d) a).symm
        · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hb₁ d) a).symm
      exact endpoint _
    · rw [← Category.assoc, pp.isPushout.inr_desc, ← Category.assoc pp.inr, pp.inr_ι]
      exact hside⟩
  have hpp := innerAnodyneExtensions_pushoutObjObjι' pp hi
  obtain ⟨fill⟩ := ((hpp p (mem_innerFibrations p)).sq_hasLift sq).exists_lift
  have hends : (B ◁ (boundary 1).ι) ≫ fill.l = b := by
    change ((curriedTensor SSet.{u}).obj B).map (boundary 1).ι ≫ fill.l = b
    rw [← pp.inl_ι, Category.assoc, fill.fac_left, pp.isPushout.inl_desc]
  have hrest : i ▷ Δ[1] ≫ fill.l = side := by
    change ((curriedTensor SSet.{u}).map i).app Δ[1] ≫ fill.l = side
    rw [← pp.inr_ι, Category.assoc, fill.fac_left, pp.isPushout.inr_desc]
  refine ⟨fill.l, hrest, fill.fac_right, ?_, ?_⟩
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    exact (congrArg (fun c : B ⊗ (∂Δ[1] : SSet.{u}) ⟶ V ↦
      c.app d (a, boundaryEndpointSimplex 0)) hends).trans
        (boundaryOneFamily_app_endpoint l r 0 a)
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    exact (congrArg (fun c : B ⊗ (∂Δ[1] : SSet.{u}) ⟶ V ↦
      c.app d (a, boundaryEndpointSimplex 1)) hends).trans
        (boundaryOneFamily_app_endpoint l r 1 a)

private theorem lift_joinMapRight {K : SSet.{u}} {A B : Over S} (i : A ⟶ B)
    (hi : innerAnodyneExtensions i.left) (p : X ⟶ Y) [InnerFibration p.left]
    {f : RelativeFatJoin.obj (constantShape K S) A ⟶ X}
    {g : RelativeFatJoin.obj (constantShape K S) B ⟶ Y}
    (h : f ≫ p = RelativeFatJoin.mapRight (constantShape K S) A i ≫ g) :
    ∃ z : RelativeFatJoin.obj (constantShape K S) B ⟶ X,
      RelativeFatJoin.mapRight (constantShape K S) A i ≫ z = f ∧ z ≫ p = g := by
  let J := constantShape K S
  let side := RelativeFatJoin.middle J A ≫ f.left
  let bottom := RelativeFatJoin.middle J B ≫ g.left
  have hl : (RelativeFatJoin.inl J A ≫ f.left) ≫ p.left =
      RelativeFatJoin.inl J B ≫ g.left := by
    have e : RelativeFatJoin.inlOver J A ≫ (f ≫ p) =
        RelativeFatJoin.inlOver J A ≫ (RelativeFatJoin.mapRight J A i ≫ g) :=
      congrArg (fun k ↦ RelativeFatJoin.inlOver J A ≫ k) h
    simp only [RelativeFatJoin.inlOver_mapRight_assoc] at e
    simpa only [Over.comp_left, RelativeFatJoin.inlOver_left, Category.assoc] using
      congrArg (·.left) e
  have hs : side ≫ p.left = pairsMapRight J A i ▷ Δ[1] ≫ bottom := by
    have e : RelativeFatJoin.middleOver J A ≫ (f ≫ p) =
        RelativeFatJoin.middleOver J A ≫ (RelativeFatJoin.mapRight J A i ≫ g) :=
      congrArg (fun k ↦ RelativeFatJoin.middleOver J A ≫ k) h
    simp only [RelativeFatJoin.middleOver_mapRight_assoc] at e
    simpa only [side, bottom, Over.comp_left, RelativeFatJoin.middleOver_left,
      RelativeFatJoin.cylinderMapRight_left, Category.assoc] using congrArg (·.left) e
  have hr : CommSq (RelativeFatJoin.inr J A ≫ f.left) i.left p.left
      (RelativeFatJoin.inr J B ≫ g.left) := ⟨by
    have e : RelativeFatJoin.inrOver J A ≫ (f ≫ p) =
        RelativeFatJoin.inrOver J A ≫ (RelativeFatJoin.mapRight J A i ≫ g) :=
      congrArg (fun k ↦ RelativeFatJoin.inrOver J A ≫ k) h
    simp only [RelativeFatJoin.inrOver_mapRight_assoc] at e
    simpa only [Over.comp_left, RelativeFatJoin.inrOver_left, Category.assoc] using
      congrArg (·.left) e⟩
  obtain ⟨right⟩ := ((hi p.left (mem_innerFibrations p.left)).sq_hasLift hr).exists_lift
  have h₀ : SSet.ι₀ ≫ side = pairsMapRight J A i ≫ (first J B ≫ RelativeFatJoin.inl J A ≫ f.left) := by
    simp [side, RelativeFatJoin.ι₀_middle_assoc]
  have h₁ : SSet.ι₁ ≫ side = pairsMapRight J A i ≫ (second J B ≫ right.l) := by
    simp [side, RelativeFatJoin.ι₁_middle_assoc, right.fac_left]
  have hb₀ : SSet.ι₀ ≫ bottom = (first J B ≫ RelativeFatJoin.inl J A ≫ f.left) ≫ p.left := by
    change SSet.ι₀ ≫ RelativeFatJoin.middle J B ≫ g.left = _
    rw [RelativeFatJoin.ι₀_middle_assoc, ← Category.assoc (first J B), Category.assoc,
      ← hl, ← Category.assoc]
  have hb₁ : SSet.ι₁ ≫ bottom = (second J B ≫ right.l) ≫ p.left := by
    change SSet.ι₁ ≫ RelativeFatJoin.middle J B ≫ g.left = _
    rw [RelativeFatJoin.ι₁_middle_assoc, Category.assoc, right.fac_right]
  obtain ⟨b, hside, hb, b₀, b₁⟩ := exists_cylinderLift
    (innerAnodyne_pairsMapRight K i hi) p.left side _ _ bottom hs h₀ h₁ hb₀ hb₁
  let z := RelativeFatJoin.desc (RelativeFatJoin.inl J A ≫ f.left) b right.l b₀ b₁
  have hz : z ≫ p.left = g.left := by
    apply RelativeFatJoin.hom_ext
    · simpa [z] using hl
    · simpa [z] using hb
    · simpa [z] using right.fac_right
  let z' : RelativeFatJoin.obj J B ⟶ X := Over.homMk z (by
    rw [← Over.w p, ← Category.assoc, hz, Over.w g])
  refine ⟨z', ?_, Over.OverMorphism.ext hz⟩
  apply RelativeFatJoin.hom_ext_over
  · apply Over.OverMorphism.ext
    simp [z', z, J]
  · apply Over.OverMorphism.ext
    simpa [z', z, Category.assoc, side] using hside
  · apply Over.OverMorphism.ext
    simpa [z', z, Category.assoc] using right.fac_left

/-- HTT Lemma 4.3.2.11. Postcomposition with an inner fibration over
`S` is an inner fibration of the actual parametrized fat undercategories
for a diagram of shape `K` over every point of `S`. -/
theorem innerFibration_postcomp_constantShape (K : SSet.{u})
    (q : constantShape K S ⟶ X) (p : X ⟶ Y) [InnerFibration p.left] :
    InnerFibration (postcomp q p).left := by
  constructor
  rintro _ _ i ⟨j, h₀, hₙ⟩
  constructor
  intro a b sq
  let i := (horn _ j).ι
  let B := Over.mk (b ≫ (obj (q ≫ p)).hom)
  let A := Over.mk (i ≫ B.hom)
  let j' : A ⟶ B := Over.homMk i rfl
  let b' : B ⟶ obj (q ≫ p) := Over.homMk b rfl
  let a' : A ⟶ obj q := Over.homMk a (by
    change a ≫ (obj q).hom = i ≫ b ≫ (obj (q ≫ p)).hom
    rw [← Over.w (postcomp q p), ← Category.assoc, sq.w, Category.assoc])
  have comm : a' ≫ postcomp q p = j' ≫ b' := Over.OverMorphism.ext sq.w
  have eq : extend q a' ≫ p =
      RelativeFatJoin.mapRight (constantShape K S) A j' ≫ extend (q ≫ p) b' := by
    rw [← extend_postcomp, comm, extend_naturality]
  obtain ⟨z, hz, hz'⟩ := lift_joinMapRight j' (innerAnodyneExtensions.horn_ι h₀ hₙ) p eq
  have hzq : RelativeFatJoin.inlOver (constantShape K S) B ≫ z = q := by
    rw [← RelativeFatJoin.inlOver_mapRight (constantShape K S) A j', Category.assoc, hz, inl_extend]
  let c := (homEquiv q B).symm ⟨z, hzq⟩
  have hc : extend q c = z := by
    change extend q ((homEquiv q B).symm ⟨z, hzq⟩) = z
    rw [← homEquiv_apply_val, Equiv.apply_symm_apply]
  have left : j' ≫ c = a' := by
    apply (homEquiv q A).injective
    apply Subtype.ext
    simp [extend_naturality, hc, hz]
  have right : c ≫ postcomp q p = b' := by
    apply (homEquiv (q ≫ p) B).injective
    apply Subtype.ext
    simp [extend_postcomp, hc, hz']
  exact CommSq.HasLift.mk' ⟨c.left, congrArg (·.left) left, congrArg (·.left) right⟩

end

end HigherToposTheory.ParametrizedFatUndercategory

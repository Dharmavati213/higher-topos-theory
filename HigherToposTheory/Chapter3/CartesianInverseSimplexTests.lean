module

public import HigherToposTheory.Chapter3.SliceInverseCylinderColimits
public import HigherToposTheory.Chapter2.CartesianFiberwiseEquivalence
import HigherToposTheory.Chapter3.CartesianBoundaryInverseExtension
import HigherToposTheory.Chapter3.TerminalCartesianHomotopyInverse
import LeanFormalizations.Quasicategories.SimplicialDependentProduct
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks

/-!
# Cartesian inverse extensions over simplex tests

This supplies the local extensions needed for the skeletal construction in
[HTT Proposition 3.1.3.5, printed pp. 156–157](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=174).
The strict-fiber criterion supplies the categorical equivalences over a simplex
and its boundary. The same two pullback projections identify the prescribed
boundary data before and after applying the geometric extension theorem.
-/

public section

open CategoryTheory Limits MonoidalCategory SSet Opposite
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

variable {X Y S T : SSet.{u}} {q : Y ⟶ S} {f : X ⟶ Y}

private theorem isCategoricalEquivalence_comparison (s : T ⟶ S)
    (he : SimplicialMap.IsCategoricalEquivalence (baseChangeMap (r := f) (q := q) rfl s)) :
    SimplicialMap.IsCategoricalEquivalence
      ((simplicialPullbackComparisonNatTrans (p := f ≫ q) f rfl).app (Over.mk s)) := by
  let eX := pullbackSymmetry s (f ≫ q)
  let eY := pullbackSymmetry s q
  let cmp := (simplicialPullbackComparisonNatTrans (p := f ≫ q) f rfl).app (Over.mk s)
  have h : cmp ≫ eY.hom = eX.hom ≫ baseChangeMap (r := f) (q := q) rfl s := by
    apply pullback.hom_ext
    · simp only [Category.assoc, eX, eY, cmp, pullbackSymmetry_hom_comp_fst,
        baseChangeMap_fst, pullbackSymmetry_hom_comp_fst_assoc]
      exact simplicialPullbackComparisonNatTrans_app_snd f rfl (Over.mk s)
    · simp only [Category.assoc, eX, eY, cmp, pullbackSymmetry_hom_comp_snd,
        baseChangeMap_snd]
      exact simplicialPullbackComparisonNatTrans_app_fst f rfl (Over.mk s)
  have hComp := (SimplicialMap.IsCategoricalEquivalence.of_isIso eX.hom).comp he
  rw [← h] at hComp
  exact (SimplicialMap.IsCategoricalEquivalence.of_isIso eY.hom).of_postcomp hComp

private theorem isPullback_preimage_comp {A B C : SSet.{u}} {r : A ⟶ X} {p₀ : A ⟶ B}
    {g : B ⟶ C} {p : X ⟶ C} (pb : IsPullback r p₀ p g) (D : B.Subcomplex) :
    IsPullback (D.fromPreimage p₀) ((D.preimage p₀).ι ≫ r) (D.ι ≫ g) p :=
  ((D.isPullback_fromPreimage p₀).flip.paste_horiz pb).flip

private theorem vertex_comp {A B : SSet.{u}} (k : A ⟶ B) (x : A _⦋0⦌) :
    lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ (k ▷ (Δ[1] : SSet.{u})) =
      lift (SSet.const (k.app (op ⦋0⦌) x)) (𝟙 _) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]

private theorem exists_inverseData_of_cylinder (s : T ⟶ S)
    (r : pullback s q ⟶ pullback s (f ≫ q))
    (H : pullback s (f ≫ q) ⊗ (Δ[1] : SSet.{u}) ⟶ pullback s (f ≫ q))
    (hr : r ≫ pullback.fst s (f ≫ q) = pullback.fst s q)
    (hH : H ≫ pullback.fst s (f ≫ q) = fst _ _ ≫ pullback.fst s (f ≫ q))
    (h₀ : SSet.ι₀ ≫ H = (simplicialPullbackComparisonNatTrans (p := f ≫ q) f rfl).app
      (Over.mk s) ≫ r)
    (h₁ : SSet.ι₁ ≫ H = 𝟙 _) :
    ∃ d : SliceLeftInverseCylinder (q := q) f rfl
      (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) (Over.mk s),
      d.inverse = r ≫ pullback.snd s (f ≫ q) ∧ d.cylinder = H ≫ pullback.snd s (f ≫ q) := by
  refine ⟨⟨r ≫ pullback.snd s (f ≫ q), H ≫ pullback.snd s (f ≫ q), ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · change (r ≫ pullback.snd s (f ≫ q)) ≫ f ≫ q = pullback.snd s q ≫ q
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hr, pullback.condition]
  · change (H ≫ pullback.snd s (f ≫ q)) ≫ f ≫ q =
      fst _ _ ≫ pullback.snd s (f ≫ q) ≫ f ≫ q
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hH, Category.assoc,
      pullback.condition]
  · change SSet.ι₀ ≫ H ≫ pullback.snd s (f ≫ q) =
      (simplicialPullbackComparisonNatTrans (p := f ≫ q) f rfl).app (Over.mk s) ≫
        r ≫ pullback.snd s (f ≫ q)
    rw [← Category.assoc, h₀, Category.assoc]
  · change SSet.ι₁ ≫ H ≫ pullback.snd s (f ≫ q) = pullback.snd s (f ≫ q)
    rw [← Category.assoc, h₁, Category.id_comp]

private theorem preimageIsoPullback_comp_restriction {p : X ⟶ S} (s : T ⟶ S)
    (D : T.Subcomplex) {p₀ : pullback s p ⟶ T} (hp₀ : p₀ = pullback.fst s p)
    (pb : IsPullback (pullback.snd s p) p₀ p s) :
    (isPullback_preimage_comp pb D).isoPullback.hom ≫
      ((Over.pullback p).map (Over.homMk D.ι rfl : Over.mk (D.ι ≫ s) ⟶ Over.mk s)).left =
        (D.preimage p₀).ι := by
  subst p₀
  let P := isPullback_preimage_comp pb D
  let m : pullback (D.ι ≫ s) p ⟶ pullback s p :=
    ((Over.pullback p).map (Over.homMk D.ι rfl : Over.mk (D.ι ≫ s) ⟶ Over.mk s)).left
  have hm₁ : m ≫ pullback.fst s p = pullback.fst (D.ι ≫ s) p ≫ D.ι := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd s p = pullback.snd (D.ι ≫ s) p := pullback.lift_snd _ _ _
  change P.isoPullback.hom ≫ m = (D.preimage (pullback.fst s p)).ι
  apply pullback.hom_ext
  · rw [Category.assoc, hm₁, ← Category.assoc, P.isoPullback_hom_fst]
    exact D.fromPreimage_ι _
  · rw [Category.assoc, hm₂, P.isoPullback_hom_snd]

/-- Strict-fiber categorical equivalences extend prescribed inverse and Cartesian
cylinder data over each actual standard-simplex pullback, including dimension zero. -/
theorem exists_sliceLeftInverseCylinder_extension_of_vertexFibers
    (hp : IsCartesianFibration (f ≫ q)) (hq : IsCartesianFibration q)
    (hPreserves : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCartesianEdge (f ≫ q) e →
      IsCartesianEdge q (e ≫ f))
    (hFiber : ∀ z : S _⦋0⦌, SimplicialMap.IsCategoricalEquivalence
      (baseChangeMap (r := f) (q := q) rfl (SSet.const z : (Δ[0] : SSet.{u}) ⟶ S)))
    {n : ℕ} (s : (Δ[n] : SSet.{u}) ⟶ S)
    (d : SliceLeftInverseCylinder (q := q) f rfl
      (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) (stdSimplex.obj₀Equiv.symm (1 : Fin 2))
      (Over.mk ((∂Δ[n]).ι ≫ s)))
    (hCart : ∀ x : (pullback ((∂Δ[n]).ι ≫ s) (f ≫ q)) _⦋0⦌,
      IsCartesianEdge (f ≫ q) (lift (SSet.const x) (𝟙 _) ≫ d.cylinder)) :
    let k : Over.mk ((∂Δ[n]).ι ≫ s) ⟶ Over.mk s := Over.homMk (∂Δ[n]).ι rfl
    ∃ d' : SliceLeftInverseCylinder (q := q) f rfl
        (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) (Over.mk s),
      ((Over.pullback q).map k).left ≫ d'.inverse = d.inverse ∧
      (((Over.pullback (f ≫ q)).map k).left ▷ (Δ[1] : SSet.{u})) ≫ d'.cylinder = d.cylinder ∧
      ∀ x : (pullback s (f ≫ q)) _⦋0⦌,
        IsCartesianEdge (f ≫ q) (lift (SSet.const x) (𝟙 _) ≫ d'.cylinder) := by
  let p := f ≫ q
  let D := boundary n
  let k : Over.mk (D.ι ≫ s) ⟶ Over.mk s := Over.homMk D.ι rfl
  let mP : pullback (D.ι ≫ s) p ⟶ pullback s p := ((Over.pullback p).map k).left
  let mQ : pullback (D.ι ≫ s) q ⟶ pullback s q := ((Over.pullback q).map k).left
  let cmp : pullback s p ⟶ pullback s q :=
    (simplicialPullbackComparisonNatTrans (p := p) f rfl).app (Over.mk s)
  let cmpB : pullback (D.ι ≫ s) p ⟶ pullback (D.ι ≫ s) q :=
    (simplicialPullbackComparisonNatTrans (p := p) f rfl).app (Over.mk (D.ι ≫ s))
  let q₁ := pullback.fst s q
  have hBase : cmp ≫ q₁ = pullback.fst s p :=
    simplicialPullbackComparisonNatTrans_app_fst f rfl (Over.mk s)
  have pbP : IsPullback (pullback.snd s p) (cmp ≫ q₁) p s := by
    rw [hBase]
    exact (IsPullback.of_hasPullback s p).flip
  have pbQ : IsPullback (pullback.snd s q) q₁ q s := (IsPullback.of_hasPullback s q).flip
  have hp₁ : IsCartesianFibration (cmp ≫ q₁) := isCartesianFibration_of_isPullback pbP hp
  have hq₁ : IsCartesianFibration q₁ := isCartesianFibration_of_isPullback pbQ hq
  -- Identify the two boundary preimages with the original boundary pullbacks.
  let XB := D.preimage (cmp ≫ q₁)
  let YB := D.preimage q₁
  let isoP : (XB : SSet.{u}) ≅ pullback (D.ι ≫ s) p := (isPullback_preimage_comp pbP D).isoPullback
  let isoQ : (YB : SSet.{u}) ≅ pullback (D.ι ≫ s) q := (isPullback_preimage_comp pbQ D).isoPullback
  have hPSnd : isoP.hom ≫ pullback.snd (D.ι ≫ s) p = XB.ι ≫ pullback.snd s p :=
    (isPullback_preimage_comp pbP D).isoPullback_hom_snd
  have hQSnd : isoQ.hom ≫ pullback.snd (D.ι ≫ s) q = YB.ι ≫ pullback.snd s q :=
    (isPullback_preimage_comp pbQ D).isoPullback_hom_snd
  have hPInc : isoP.hom ≫ mP = XB.ι := preimageIsoPullback_comp_restriction s D hBase pbP
  have hQInc : isoQ.hom ≫ mQ = YB.ι := preimageIsoPullback_comp_restriction s D rfl pbQ
  let cmp₀ : (XB : SSet.{u}) ⟶ (YB : SSet.{u}) := YB.fromPreimage cmp
  have hCmp₀Iota : cmp₀ ≫ YB.ι = XB.ι ≫ cmp := Subcomplex.fromPreimage_ι _ _
  have hCmp₀ : cmp₀ ≫ isoQ.hom = isoP.hom ≫ cmpB := by
    have hmQ : mQ = isoQ.inv ≫ YB.ι := by
      rw [← hQInc, Iso.inv_hom_id_assoc]
    let : Mono mQ := hmQ.symm ▸ inferInstanceAs (Mono (isoQ.inv ≫ YB.ι))
    apply (cancel_mono mQ).1
    have hSquare : mP ≫ cmp = cmpB ≫ mQ :=
      (simplicialPullbackComparisonNatTrans (p := p) f rfl).naturality k
    rw [Category.assoc, hQInc, Category.assoc, ← hSquare, ← Category.assoc, hPInc]
    exact hCmp₀Iota
  have hAmbient := isCategoricalEquivalence_comparison s
    (categoricalEquivalence_baseChangeMap_of_cartesianFibration_vertexFibers
      f q s hp hq hPreserves hFiber)
  have hBoundary := isCategoricalEquivalence_comparison (D.ι ≫ s)
    (categoricalEquivalence_baseChangeMap_of_cartesianFibration_vertexFibers
      f q (D.ι ≫ s) hp hq hPreserves hFiber)
  have hBoundaryComp : SimplicialMap.IsCategoricalEquivalence cmp₀ := by
    have he := (SimplicialMap.IsCategoricalEquivalence.of_isIso isoP.hom).comp hBoundary
    rw [← hCmp₀] at he
    exact (SimplicialMap.IsCategoricalEquivalence.of_isIso isoQ.hom).of_postcomp he
  -- Lift the prescribed maps into the total space over the simplex.
  have hDR : d.inverse ≫ p = pullback.snd (D.ι ≫ s) q ≫ q := d.inverse_over
  have hDH : d.cylinder ≫ p =
      fst (pullback (D.ι ≫ s) p) _ ≫ pullback.snd (D.ι ≫ s) p ≫ p := d.cylinder_over
  have hDZero : (SSet.ι₀ : pullback (D.ι ≫ s) p ⟶ _) ≫ d.cylinder = cmpB ≫ d.inverse := d.start
  have hDOne : (SSet.ι₁ : pullback (D.ι ≫ s) p ⟶ _) ≫ d.cylinder = pullback.snd (D.ι ≫ s) p :=
    d.finish
  have hrBase : (YB.ι ≫ q₁) ≫ s = (isoQ.hom ≫ d.inverse) ≫ p := by
    calc
      (YB.ι ≫ q₁) ≫ s = (YB.ι ≫ pullback.snd s q) ≫ q := by
        simp only [q₁, Category.assoc, pullback.condition]
      _ = isoQ.hom ≫ (pullback.snd (D.ι ≫ s) q ≫ q) := by rw [← hQSnd, Category.assoc]
      _ = (isoQ.hom ≫ d.inverse) ≫ p := by rw [Category.assoc, hDR]
  let r₀ := pullback.lift (YB.ι ≫ q₁) (isoQ.hom ≫ d.inverse) hrBase
  have hr₀ : r₀ ≫ cmp ≫ q₁ = YB.ι ≫ q₁ := by
    rw [hBase]
    exact pullback.lift_fst _ _ _
  have hHBase : (fst (XB : SSet.{u}) Δ[1] ≫ XB.ι ≫ pullback.fst s p) ≫ s =
      ((isoP.hom ▷ (Δ[1] : SSet.{u})) ≫ d.cylinder) ≫ p := by
    calc
      (fst (XB : SSet.{u}) Δ[1] ≫ XB.ι ≫ pullback.fst s p) ≫ s =
          fst _ _ ≫ XB.ι ≫ pullback.snd s p ≫ p := by simp only [Category.assoc, pullback.condition]
      _ = ((isoP.hom ▷ (Δ[1] : SSet.{u})) ≫ d.cylinder) ≫ p := by
        rw [Category.assoc, hDH, CartesianMonoidalCategory.whiskerRight_fst_assoc,
          ← Category.assoc isoP.hom, hPSnd, Category.assoc]
  let H₀ := pullback.lift (fst (XB : SSet.{u}) Δ[1] ≫ XB.ι ≫ pullback.fst s p)
    ((isoP.hom ▷ (Δ[1] : SSet.{u})) ≫ d.cylinder) hHBase
  have hH₀ : H₀ ≫ cmp ≫ q₁ = fst _ _ ≫ XB.ι ≫ cmp ≫ q₁ := by
    rw [hBase]
    exact pullback.lift_fst _ _ _
  have hZero : SSet.ι₀ ≫ H₀ = cmp₀ ≫ r₀ := by
    apply pullback.hom_ext
    · change SSet.ι₀ ≫ H₀ ≫ pullback.fst s p = cmp₀ ≫ r₀ ≫ pullback.fst s p
      rw [show H₀ ≫ pullback.fst s p = fst _ _ ≫ XB.ι ≫ pullback.fst s p from pullback.lift_fst _ _ _,
        show r₀ ≫ pullback.fst s p = YB.ι ≫ q₁ from pullback.lift_fst _ _ _,
        SSet.ι₀_fst_assoc, ← Category.assoc cmp₀, hCmp₀Iota, Category.assoc, hBase]
    · change SSet.ι₀ ≫ H₀ ≫ pullback.snd s p = cmp₀ ≫ r₀ ≫ pullback.snd s p
      rw [show H₀ ≫ pullback.snd s p =
          (isoP.hom ▷ (Δ[1] : SSet.{u})) ≫ d.cylinder from pullback.lift_snd _ _ _,
        show r₀ ≫ pullback.snd s p = isoQ.hom ≫ d.inverse from pullback.lift_snd _ _ _,
        SSet.ι₀_comp_assoc]
      rw [hDZero, ← Category.assoc isoP.hom, ← Category.assoc cmp₀, hCmp₀]
  have hOne : SSet.ι₁ ≫ H₀ = XB.ι := by
    apply pullback.hom_ext
    · change SSet.ι₁ ≫ H₀ ≫ pullback.fst s p = XB.ι ≫ pullback.fst s p
      rw [show H₀ ≫ pullback.fst s p = fst _ _ ≫ XB.ι ≫ pullback.fst s p from pullback.lift_fst _ _ _,
        SSet.ι₁_fst_assoc]
    · change SSet.ι₁ ≫ H₀ ≫ pullback.snd s p = XB.ι ≫ pullback.snd s p
      rw [show H₀ ≫ pullback.snd s p =
          (isoP.hom ▷ (Δ[1] : SSet.{u})) ≫ d.cylinder from pullback.lift_snd _ _ _,
        SSet.ι₁_comp_assoc]
      rw [hDOne, hPSnd]
  have hCart₀ (x : (XB : SSet.{u}) _⦋0⦌) :
      IsCartesianEdge (cmp ≫ q₁) (lift (SSet.const x) (𝟙 _) ≫ H₀) := by
    apply isCartesianEdge_of_isPullback pbP
    rw [Category.assoc, show H₀ ≫ pullback.snd s p =
        (isoP.hom ▷ (Δ[1] : SSet.{u})) ≫ d.cylinder from pullback.lift_snd _ _ _,
      ← Category.assoc, vertex_comp]
    exact hCart _
  have hFill : ∃ (r : pullback s q ⟶ pullback s p)
      (H : pullback s p ⊗ (Δ[1] : SSet.{u}) ⟶ pullback s p),
      r ≫ cmp ≫ q₁ = q₁ ∧ H ≫ cmp ≫ q₁ = fst _ _ ≫ cmp ≫ q₁ ∧
      SSet.ι₀ ≫ H = cmp ≫ r ∧ SSet.ι₁ ≫ H = 𝟙 _ ∧
      YB.ι ≫ r = r₀ ∧ (XB.ι ▷ (Δ[1] : SSet.{u})) ≫ H = H₀ ∧
      ∀ x : (pullback s p) _⦋0⦌, IsCartesianEdge (cmp ≫ q₁) (lift (SSet.const x) (𝟙 _) ≫ H) := by
    by_cases hn : 0 < n
    · exact exists_cartesianInverseExtension_of_boundary hn q₁ cmp hp₁
        hAmbient.categoricalEquivalences hBoundaryComp.categoricalEquivalences
        r₀ H₀ hr₀ hH₀ hZero hOne hCart₀
    · -- The terminal-base inverse has the required restrictions on the empty boundary.
      have hn₀ : n = 0 := Nat.eq_zero_of_not_pos hn
      have terminal : IsTerminal (Δ[n] : SSet.{u}) := by
        subst n
        exact stdSimplex.isTerminalObj₀
      have hD : D = ⊥ := by
        change boundary n = ⊥
        subst n
        exact boundary_zero
      let hEmpty : IsInitial (D : SSet.{u}) :=
        Subcomplex.isInitialBot.ofIso (Subcomplex.eqToIso hD.symm)
      let initB : IsInitial (Over.mk (D.ι ≫ s)) :=
        IsInitial.ofUniqueHom (fun U ↦ Over.homMk (hEmpty.to U.left) (hEmpty.hom_ext _ _))
          (fun _ _ ↦ Over.OverMorphism.ext (hEmpty.hom_ext _ _))
      let : (Over.pullback p).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint p
      let : (Over.pullback q).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint q
      let initQ : IsInitial (pullback (D.ι ≫ s) q) :=
        initB.isInitialObj (Over.pullback q ⋙ Over.forget Y)
      let initP : IsInitial (pullback (D.ι ≫ s) p ⊗ (Δ[1] : SSet.{u})) :=
        initB.isInitialObj (Over.pullback p ⋙ Over.forget X ⋙ tensorRight (Δ[1] : SSet.{u}))
      have initYB : IsInitial (YB : SSet.{u}) := initQ.ofIso isoQ.symm
      have initXB : IsInitial ((XB : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) :=
        initP.ofIso ((tensorRight (Δ[1] : SSet.{u})).mapIso isoP.symm)
      obtain ⟨r, hr, _, ⟨H, h₀, h₁, hBaseH, hCH⟩, _⟩ :=
        exists_cartesianHomotopyInverse_of_isTerminal terminal cmp q₁ hp₁ hq₁ hAmbient
      exact ⟨r, H, hr, hBaseH, h₀, h₁, initYB.hom_ext _ _, initXB.hom_ext _ _, hCH⟩
  obtain ⟨r, H, hr, hBaseH, h₀, h₁, hR, hH, hCH⟩ := hFill
  rw [hBase] at hr hBaseH
  -- The projections to the original total space recover the two prescribed maps.
  obtain ⟨d', hDataR, hDataH⟩ := exists_inverseData_of_cylinder s r H hr hBaseH h₀ h₁
  refine ⟨d', ?_, ?_, ?_⟩
  · change mQ ≫ d'.inverse = d.inverse
    apply (cancel_epi isoQ.hom).1
    rw [hDataR, ← Category.assoc, hQInc, ← Category.assoc, hR]
    exact pullback.lift_snd _ _ _
  · change (mP ▷ (Δ[1] : SSet.{u})) ≫ d'.cylinder = d.cylinder
    apply (cancel_epi (isoP.hom ▷ (Δ[1] : SSet.{u}))).1
    rw [hDataH, ← Category.assoc, ← comp_whiskerRight, hPInc, ← Category.assoc, hH]
    exact pullback.lift_snd _ _ _
  · intro x
    change IsCartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ d'.cylinder)
    rw [hDataH, ← Category.assoc]
    exact (hp.isCartesianEdge_iff_of_isPullback pbP _).1 (hCH x)

end HigherToposTheory

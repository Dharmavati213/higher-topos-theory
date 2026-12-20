module

public import HigherToposTheory.Chapter5.KappaCofinalUndercategories
import HigherToposTheory.Chapter5.WeaklyContractibleJoinGluing
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.UndercategoryFiberHomotopy
import HigherToposTheory.Chapter4.Idempotents
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

/-!
# Filtered restriction along a κ-cofinal functor

[HTT Lemma 5.4.5.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=458)
(April 2017, printed pp. 440–441), with the correction recorded in
[Hub #2873](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2873).
Clause (1) requires the original shape to be τ-small. Clause (2) tests κ-small
weakly contractible shapes and allows an arbitrary original shape.

Giulio Lo Monaco pointed out the invalid use of Lemma 5.4.5.10, David Yang
confirmed the gap and suggested a size condition, and Sil Linskens reopened
the question. The proof of clause (1) follows
[Yonatan Harpaz's correction](https://mathoverflow.net/a/386139), which also
gives the counterexample to the printed size hypothesis.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

private theorem postcomp_square {T P X Y Z : SSet.{u}} {a : P ⟶ X} {b : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : a ≫ f = b ≫ g) (t : T ⟶ P) :
    simplicialUndercategoryPostcomp t a ≫ simplicialUndercategoryPostcomp (t ≫ a) f =
      simplicialUndercategoryPostcomp t b ≫
        simplicialUndercategoryChange (r := (t ≫ a) ≫ f) (t ≫ b) (𝟙 T) g
          (by simp only [Category.id_comp, Category.assoc, h]) := by
  apply (simplicialUndercategoryHomEquiv _ _).injective
  apply Subtype.ext
  have h₁ := simplicialUndercategoryHomEquiv_postcomp (t ≫ a) f
    (simplicialUndercategoryPostcomp t a)
  have h₂ := simplicialUndercategoryHomEquiv_postcomp t a (𝟙 (simplicialUndercategory t))
  have h₃ := simplicialUndercategoryHomEquiv_postcomp t b (𝟙 (simplicialUndercategory t))
  simp only [Category.id_comp] at h₂ h₃
  rw [h₁, h₂, simplicialUndercategoryHomEquiv_change, h₃, ← prod_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.assoc, Category.assoc, h]

private theorem isPullback_postcomp {T P X Y Z : SSet.{u}} {a : P ⟶ X} {b : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (pb : IsPullback a b f g) (t : T ⟶ P) :
    IsPullback (simplicialUndercategoryPostcomp t a) (simplicialUndercategoryPostcomp t b)
      (simplicialUndercategoryPostcomp (t ≫ a) f)
      (simplicialUndercategoryChange (r := (t ≫ a) ≫ f) (t ≫ b) (𝟙 T) g
        (by simp only [Category.id_comp, Category.assoc, pb.w])) := by
  let af := simplicialUndercategoryPostcomp (t ≫ a) f
  let bg := simplicialUndercategoryChange (r := (t ≫ a) ≫ f) (t ≫ b) (𝟙 T) g
    (by simp only [Category.id_comp, Category.assoc, pb.w])
  let q (s : PullbackCone af bg) := simplicialUndercategoryHomEquiv (t ≫ a) s.pt s.fst
  let r (s : PullbackCone af bg) := simplicialUndercategoryHomEquiv (t ≫ b) s.pt s.snd
  have w (s : PullbackCone af bg) : (q s).val ≫ f = (r s).val ≫ g := by
    have eq := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv ((t ≫ a) ≫ f) s.pt z).val)
      s.condition
    dsimp only [af, bg] at eq
    rw [simplicialUndercategoryHomEquiv_postcomp, simplicialUndercategoryHomEquiv_change,
      ← prod_id, CategoryTheory.Functor.map_id] at eq
    exact eq.trans (Category.id_comp _)
  have hl (s : PullbackCone af bg) :
      simplicialJoinInl T s.pt ≫ pb.lift (q s).val (r s).val (w s) = t := by
    apply pb.hom_ext
    · rw [Category.assoc, pb.lift_fst]
      exact (q s).property
    · rw [Category.assoc, pb.lift_snd]
      exact (r s).property
  let lift (s : PullbackCone af bg) : s.pt ⟶ simplicialUndercategory t :=
    (simplicialUndercategoryHomEquiv t s.pt).symm ⟨_, hl s⟩
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (postcomp_square pb.w t) lift ?_ ?_ ?_)
  · intro s
    apply (simplicialUndercategoryHomEquiv (t ≫ a) s.pt).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_postcomp]
    dsimp only [lift]
    rw [Equiv.apply_symm_apply, pb.lift_fst]
  · intro s
    apply (simplicialUndercategoryHomEquiv (t ≫ b) s.pt).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_postcomp]
    dsimp only [lift]
    rw [Equiv.apply_symm_apply, pb.lift_snd]
  · intro s m hm₁ hm₂
    apply (simplicialUndercategoryHomEquiv t s.pt).injective
    apply Subtype.ext
    dsimp only [lift]
    rw [Equiv.apply_symm_apply]
    apply pb.hom_ext
    · rw [pb.lift_fst, ← simplicialUndercategoryHomEquiv_postcomp, hm₁]
    · rw [pb.lift_snd, ← simplicialUndercategoryHomEquiv_postcomp, hm₂]

private theorem lift_outgoing_edge {X Y : SSet.{u}} {g : X ⟶ Y}
    (hg : IsLeftFibration g) (x : X _⦋0⦌) {y : Y _⦋0⦌}
    (e : Y.Edge (g.app (op ⦋0⦌) x) y) :
    ∃ z : X _⦋0⦌, g.app (op ⦋0⦌) z = y ∧ Nonempty (X.Edge x z) := by
  let δ₀ : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
  let δ₁ : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)
  let e' : (Δ[1] : SSet.{u}) ⟶ Y := SSet.yonedaEquiv.symm e.edge
  have sq : CommSq (SSet.yonedaEquiv.symm x) δ₀ g e' := ⟨by
    dsimp only [δ₀, e']
    rw [e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]⟩
  let : HasLiftingProperty δ₀ g :=
    LeanFormalizations.Quasicategories.leftAnodyneExtensions_initialEndpoint g
      ((isLeftFibration_iff_leftFibrations g).1 hg)
  let z := SSet.yonedaEquiv (δ₁ ≫ sq.lift)
  have hs : X.δ 1 (SSet.yonedaEquiv sq.lift) = x := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, sq.fac_left, Equiv.apply_symm_apply]
  have ht : X.δ 0 (SSet.yonedaEquiv sq.lift) = z :=
    (stdSimplex.yonedaEquiv_δ_comp _ _).symm
  refine ⟨z, ?_, ⟨Edge.mk (SSet.yonedaEquiv sq.lift) hs ht⟩⟩
  dsimp only [z]
  rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.fac_right]
  dsimp only [δ₁, e']
  rw [e.δ_zero_yonedaEquiv_symm,
    Equiv.apply_symm_apply]

private theorem isWeaklyCofinal_of_isPullback {P X Y Z : SSet.{u}}
    {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (pb : IsPullback a b f g) (hg : IsLeftFibration g) (hf : IsWeaklyCofinal f) :
    IsWeaklyCofinal b := by
  intro y
  obtain ⟨x, ⟨e⟩⟩ := hf (g.app (op ⦋0⦌) y)
  obtain ⟨z, hz, edge⟩ := lift_outgoing_edge hg y e
  let v : (Δ[0] : SSet.{u}) ⟶ P :=
    pb.lift (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm z) (by
      apply SSet.yonedaEquiv.injective
      simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using hz.symm)
  have hv : b.app (op ⦋0⦌) (SSet.yonedaEquiv v) = z := by
    rw [← SSet.yonedaEquiv_comp, pb.lift_snd, Equiv.apply_symm_apply]
  exact ⟨SSet.yonedaEquiv v, by rwa [hv]⟩

/-- HTT Lemma 5.4.5.11(2). Cofinality of the original pullback projection
requires no size bound on the diagram (p). -/
theorem isKappaCofinal_filteredRestriction {K I J : SSet.{u}} [J.Quasicategory]
    {κ : Cardinal.{v}} {f : I ⟶ J} (hf : IsKappaCofinal f κ) (p : K ⟶ J) :
    IsKappaCofinal (pullback.snd f (simplicialUndercategoryProjection p)) κ := by
  let π := simplicialUndercategoryProjection p
  intro T hT hc t
  let a := pullback.fst f π
  let b := pullback.snd f π
  have eq : (t ≫ b) ≫ π = (t ≫ a) ≫ f :=
    (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) (pullback.condition (f := f) (g := π)).symm).trans
      (Category.assoc _ _ _).symm)
  have h (r : T ⟶ J) (hr : (t ≫ b) ≫ π = r) :
      trivialKanFibrations (simplicialUndercategoryChange (r := r)
        (t ≫ b) (𝟙 T) π ((Category.id_comp _).trans hr)) := by
    subst r
    exact trivialKanFibrations_simplicialUndercategoryPostcomp_projection (t ≫ b) hc
  have hg' : IsLeftFibration (simplicialUndercategoryChange (r := (t ≫ a) ≫ f)
      (t ≫ b) (𝟙 T) π ((Category.id_comp _).trans eq)) := by
    have hg := h _ eq
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hg
    exact fun n i _ ↦ hg (horn (n + 1) i).ι inferInstance
  exact isWeaklyCofinal_of_isPullback (isPullback_postcomp (IsPullback.of_hasPullback f π) t)
    hg' (hf hT hc (t ≫ a))

private abbrev restrictUnder {A B C : SSet.{u}} (r : B ⟶ C) (j : A ⟶ B)
    {q : A ⟶ C} (h : j ≫ r = q) : simplicialUndercategory r ⟶ simplicialUndercategory q :=
  simplicialUndercategoryChange r j (𝟙 C) ((Category.comp_id _).trans h)

private theorem restrictUnder_comp {A B D C : SSet.{u}} (r : D ⟶ C) (j : B ⟶ D)
    (i : A ⟶ B) {q : B ⟶ C} {p : A ⟶ C} (hq : j ≫ r = q) (hp : i ≫ q = p) :
    restrictUnder r j hq ≫ restrictUnder q i hp =
      restrictUnder r (i ≫ j) ((Category.assoc _ _ _).trans ((congrArg (i ≫ ·) hq).trans hp)) := by
  unfold restrictUnder
  rw [simplicialUndercategoryChange_comp]
  simp only [Category.comp_id]

private theorem postcomp_restrictUnder {A B C D : SSet.{u}} (r : B ⟶ C) (j : A ⟶ B)
    {q : A ⟶ C} (h : j ≫ r = q) (f : C ⟶ D) :
    simplicialUndercategoryPostcomp r f ≫ restrictUnder (r ≫ f) j
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) h)) =
      restrictUnder r j h ≫ simplicialUndercategoryPostcomp q f := by
  unfold restrictUnder simplicialUndercategoryPostcomp
  rw [simplicialUndercategoryChange_comp, simplicialUndercategoryChange_comp]
  simp only [Category.comp_id, Category.id_comp]

private theorem vertexEquiv_restrictUnder {A B C : SSet.{u}} (r : B ⟶ C) (j : A ⟶ B)
    {q : A ⟶ C} (h : j ≫ r = q) (x : (simplicialUndercategory r) _⦋0⦌) :
    (simplicialUndercategoryVertexEquiv q ((restrictUnder r j h).app _ x)).val =
      simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialUndercategoryVertexEquiv r x).val := by
  simp only [simplicialUndercategoryVertexEquiv_apply_val]
  rw [← SSet.yonedaEquiv_symm_comp, restrictUnder, simplicialUndercategoryHomEquiv_change,
    Category.comp_id]

private theorem leftFibration_restrictUnder {A B C : SSet.{u}} [C.Quasicategory]
    (r : B ⟶ C) (j : A ⟶ B) [Mono j] {q : A ⟶ C} (h : j ≫ r = q) :
    IsLeftFibration (restrictUnder r j h) := by
  subst q
  exact isLeftFibration_simplicialUndercategoryRestrict j r

private theorem trivialKanFibrations_restrictUnder {A B C : SSet.{u}} [C.Quasicategory]
    (r : B ⟶ C) (j : A ⟶ B) (hj : IsRightAnodyne j) {q : A ⟶ C} (h : j ≫ r = q) :
    trivialKanFibrations (restrictUnder r j h) := by
  subst q
  exact trivialKanFibrations_simplicialUndercategoryRestrict j hj r

private theorem lift_edge_with_endpoints {X Y : SSet.{u}} {g : X ⟶ Y}
    (hg : trivialKanFibrations g) (x z : X _⦋0⦌)
    (e : Y.Edge (g.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) z)) :
    Nonempty (X.Edge x z) := by
  let vx : (Δ[0] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm x
  let vz : (Δ[0] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm z
  let b := LeanFormalizations.Quasicategories.boundaryOneOfVertices
    (SSet.yonedaEquiv vx) (SSet.yonedaEquiv vz)
  have face (i : Fin 2) : boundary.ι i ≫ b = if i = 0 then vz else vx :=
    LeanFormalizations.Quasicategories.boundaryOneOfVertices_face vx vz i
  let e' : (Δ[1] : SSet.{u}) ⟶ Y := SSet.yonedaEquiv.symm e.edge
  let sq : CommSq b (boundary 1).ι g e' := ⟨by
    apply boundary.hom_ext
    intro i
    rw [← Category.assoc, face, ← Category.assoc, boundary.ι_ι]
    by_cases hi : i = 0
    · subst i
      rw [ite_eq_left rfl]
      change SSet.yonedaEquiv.symm z ≫ g = stdSimplex.δ (0 : Fin 2) ≫ e'
      rw [show e' = SSet.yonedaEquiv.symm e.edge from rfl, e.δ_zero_yonedaEquiv_symm,
        SSet.yonedaEquiv_symm_comp]
    · have he : i = 1 := by
        fin_cases i
        · exact (hi rfl).elim
        · rfl
      subst i
      rw [ite_eq_right hi]
      change SSet.yonedaEquiv.symm x ≫ g = stdSimplex.δ (1 : Fin 2) ≫ e'
      rw [show e' = SSet.yonedaEquiv.symm e.edge from rfl, e.δ_one_yonedaEquiv_symm,
        SSet.yonedaEquiv_symm_comp]⟩
  let : HasLiftingProperty (boundary 1).ι g := (trivialKanFibrations_iff _).1 hg 1
  refine ⟨Edge.mk (SSet.yonedaEquiv sq.lift) ?_ ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, sq.fac_left,
      face, ite_eq_right (by decide)]
    exact Equiv.apply_symm_apply _ _
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, sq.fac_left,
      face, ite_eq_left rfl]
    exact Equiv.apply_symm_apply _ _

open LeanFormalizations.Quasicategories (IsKappaSmall hasCardinalLT_nonDegenerate_of_epi) in
private theorem isKappaSmall_pushout {A B D : SSet.{u}} (i : A ⟶ B) (j : A ⟶ D)
    {τ : Cardinal.{w}} (hτ : τ.IsRegular)
    (hA : IsKappaSmall A τ) (hB : IsKappaSmall B τ) (hD : IsKappaSmall D τ) :
    IsKappaSmall (pushout i j) τ := by
  let : Fact τ.IsRegular := ⟨hτ⟩
  let c := PushoutCocone.mk (pushout.inl i j) (pushout.inr i j) pushout.condition
  have hc : IsColimit c := (IsPushout.of_hasPushout i j).isColimit
  have h := IsKappaSmall.iSup (fun k ↦ Subcomplex.range (c.ι.app k))
    (hasCardinalLT_of_finite WalkingSpan τ hτ.aleph0_le)
    (fun k ↦ hasCardinalLT_nonDegenerate_of_epi (Subcomplex.toRange (c.ι.app k))
      (by cases k with
          | none => exact hA
          | some k => cases k <;> assumption))
  rw [iSup_range_eq_top_of_isColimit hc] at h
  exact h.of_mono (Subcomplex.topIso (pushout i j)).inv

private theorem exists_apex_lift {T I : SSet.{u}} [I.Quasicategory]
    (q : simplicialRightCone T ⟶ I) (x : (simplicialUndercategory
      (simplicialRightConePoint.app T ≫ q)) _⦋0⦌) :
    ∃ z : (simplicialUndercategory q) _⦋0⦌,
      (restrictUnder q (simplicialRightConePoint.app T) rfl).app _ z = x := by
  let P := (Δ[0] : SSet.{u})
  let m := simplicialJoinGluingMap T P P
  let v := simplicialUndercategoryVertexEquiv (simplicialJoinInr T P ≫ q) x
  let d := pushout.desc (f := simplicialJoinInr T P) (g := simplicialJoinInl P P)
    q v.val v.property.symm
  have hinner : SSet.innerAnodyneExtensions.rlp (terminal.from I) := by
    rw [SSet.innerAnodyneExtensions_eq_llp_rlp, rlp_llp_rlp]
    exact SSet.mem_innerFibrations (terminal.from I)
  have hm : HasLiftingProperty m (terminal.from I) := hinner _
    (innerAnodyneExtensions_simplicialJoinGluingMap T P P
      (isWeaklyContractible_stdSimplex ⦋0⦌))
  let sq : CommSq d m (terminal.from I) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  obtain ⟨lift⟩ := (hm.sq_hasLift sq).exists_lift
  have hq : simplicialJoinInl (simplicialRightCone T) P ≫ lift.l = q := by
    change simplicialJoinInl (simplicialJoin T P) P ≫ lift.l = q
    rw [← simplicialJoinGluingMap_inl, Category.assoc, lift.fac_left]
    exact pushout.inl_desc _ _ _
  let z := (simplicialUndercategoryVertexEquiv q).symm ⟨lift.l, hq⟩
  refine ⟨z, (simplicialUndercategoryVertexEquiv _).injective (Subtype.ext ?_)⟩
  rw [vertexEquiv_restrictUnder]
  dsimp only [z]
  rw [Equiv.apply_symm_apply]
  change simplicialJoinBifunctor.map (simplicialJoinInr T P ×ₘ 𝟙 P) ≫ lift.l = v.val
  rw [← simplicialJoinGluingMap_inr, Category.assoc, lift.fac_left]
  exact pushout.inr_desc _ _ _

private theorem vertex_comp {A B C : SSet.{u}} (a : A ⟶ B) (b : B ⟶ C) (x : A _⦋0⦌) :
    b.app (op ⦋0⦌) (a.app (op ⦋0⦌) x) = (a ≫ b).app (op ⦋0⦌) x := rfl

private theorem iteratedIso_comp_restrictUnder {K T J : SSet.{u}} {p : K ⟶ J}
    (b : T ⟶ simplicialUndercategory p) {s : T ⟶ J}
    (h : b ≫ simplicialUndercategoryProjection p = s) :
    (simplicialUndercategoryIteratedIso b).hom ≫
        restrictUnder (simplicialUndercategoryHomEquiv p T b).val (simplicialJoinInr K T)
          ((simplicialJoinInr_comp_undercategoryTranspose b).trans h) =
      simplicialUndercategoryChange (r := s) b (𝟙 T) (simplicialUndercategoryProjection p)
        ((Category.id_comp _).trans h) := by
  subst s
  exact simplicialUndercategoryIteratedIso_hom_comp_joinRightRestrict b

private theorem point_small (μ : Cardinal.{v}) (hμ : Cardinal.aleph0 ≤ μ) :
    HasCardinalLT (Δ[0] : SSet.{u}).N μ :=
  ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff
    (Δ[0] : SSet.{u})).2 inferInstance).of_le hμ

/-- HTT Lemma 5.4.5.11(1) with the corrected τ-smallness assumption.
The restrictions of the cocones agree on the original join and on its right factor. -/
theorem isKappaFiltered_filteredRestriction {K I J : SSet.{u}}
    {κ : Cardinal.{v}} {τ : Cardinal.{w}} (hκ : κ.IsRegular)
    (hI : IsKappaFiltered I τ) (hJ : IsKappaFiltered J τ)
    {f : I ⟶ J} (hf : IsKappaCofinal f κ) (p : K ⟶ J) (hK : HasCardinalLT K.N τ) :
    IsKappaFiltered (pullback f (simplicialUndercategoryProjection p)) τ := by
  let : I.Quasicategory := hI.1
  let : J.Quasicategory := hJ.1
  let π := simplicialUndercategoryProjection p
  let : InnerFibration π := ⟨fun _ _ _ ⟨i, _, hi⟩ ↦
    isLeftFibration_simplicialUndercategoryProjection p _ i hi⟩
  let : InnerFibration (pullback.fst f π) :=
    ⟨innerFibrations.pullback_fst f π (mem_innerFibrations π)⟩
  let : (pullback f π).Quasicategory := quasicategory_of_innerFibration (pullback.fst f π)
  apply (isKappaFiltered_iff_nonempty_simplicialUndercategory (pullback f π) hI.2.1).2
  intro T hT t
  let a := pullback.fst f π
  let b := pullback.snd f π
  let q := t ≫ a
  let s := t ≫ b
  let q' := (simplicialUndercategoryHomEquiv p T s).val
  have hs : s ≫ π = q ≫ f := by
    dsimp only [s, q]
    rw [Category.assoc, Category.assoc, show b ≫ π = a ≫ f from pullback.condition.symm]
  let j := simplicialJoinInr K T
  have hright : j ≫ q' = q ≫ f :=
    (simplicialJoinInr_comp_undercategoryTranspose s).trans hs

  -- Form Harpaz's glued shape using a cone in I and the original joined diagram in J.
  obtain ⟨qbar, hqbar⟩ := hI.2.2 hT q
  let L := simplicialRightCone T
  let i := simplicialRightConeDiagram.app T
  let jQ := pushout.inl j i
  let jL := pushout.inr j i
  let r := pushout.desc q' (qbar ≫ f) (by rw [hright, ← Category.assoc, hqbar])
  have hrQ : jQ ≫ r = q' := pushout.inl_desc _ _ _
  have hrL : jL ≫ r = qbar ≫ f := pushout.inr_desc _ _ _
  have hL : HasCardinalLT L.N τ :=
    LeanFormalizations.Quasicategories.IsKappaSmall.join hI.2.1.aleph0_le hT
      (point_small τ hI.2.1.aleph0_le)
  have hP : HasCardinalLT (pushout j i).N τ := isKappaSmall_pushout j i hI.2.1 hT
    (LeanFormalizations.Quasicategories.IsKappaSmall.join hI.2.1.aleph0_le hK hT) hL
  obtain ⟨α⟩ := (isKappaFiltered_iff_nonempty_simplicialUndercategory J hJ.2.1).1 hJ hP r

  -- Use κ-cofinality at the apex, then lift the resulting edge through the two restrictions.
  let k := simplicialRightConePoint.app T
  let x := k ≫ qbar
  let αL := (restrictUnder r jL hrL).app (op ⦋0⦌) α
  let rx := restrictUnder (qbar ≫ f) k (Category.assoc _ _ _).symm
  obtain ⟨β, ⟨η⟩⟩ := hf (point_small κ hκ.aleph0_le)
    (isWeaklyContractible_stdSimplex ⦋0⦌) x (rx.app (op ⦋0⦌) αL)
  obtain ⟨βbar, hβbar⟩ := exists_apex_lift qbar β
  let βJ := (simplicialUndercategoryPostcomp qbar f).app (op ⦋0⦌) βbar
  have hβJ : rx.app (op ⦋0⦌) βJ = (simplicialUndercategoryPostcomp x f).app (op ⦋0⦌) β := by
    dsimp only [βJ]
    rw [vertex_comp, show simplicialUndercategoryPostcomp qbar f ≫ rx =
      restrictUnder qbar k rfl ≫ simplicialUndercategoryPostcomp x f from
        postcomp_restrictUnder qbar k rfl f, ← vertex_comp, hβbar]
  obtain ⟨ηL⟩ := lift_edge_with_endpoints
    (trivialKanFibrations_restrictUnder (qbar ≫ f) k
      (isRightAnodyne_simplicialRightConePoint T) (Category.assoc _ _ _).symm)
    αL βJ (η.ofEq rfl hβJ.symm)
  have hj : Mono j :=
    (LeanFormalizations.Quasicategories.isPullback_simplicialJoinInr_color K T).mono_fst_of_mono
  let : Mono jL := IsStableUnderCobaseChange.of_isPushout (P := monomorphisms SSet.{u})
    (IsPushout.of_hasPushout j i).flip hj
  obtain ⟨γ, hγ, _⟩ := lift_outgoing_edge (leftFibration_restrictUnder r jL hrL) α ηL

  -- The two vertices give a cone over t via the actual pullback of undercategories.
  let u := (restrictUnder qbar i hqbar).app (op ⦋0⦌) βbar
  let e := simplicialUndercategoryIteratedIso s
  let v := (restrictUnder r jQ hrQ).app (op ⦋0⦌) γ
  let g := simplicialUndercategoryChange (r := q ≫ f) s (𝟙 T) π ((Category.id_comp _).trans hs)
  have hg : e.hom ≫ restrictUnder q' j hright = g := iteratedIso_comp_restrictUnder s hs
  have hres : restrictUnder r jQ hrQ ≫ restrictUnder q' j hright =
      restrictUnder r jL hrL ≫ restrictUnder (qbar ≫ f) i
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) hqbar)) := by
    rw [restrictUnder_comp, restrictUnder_comp]
    congr 1
    exact pushout.condition
  let w := e.inv.app (op ⦋0⦌) v
  have hw : g.app (op ⦋0⦌) w = (simplicialUndercategoryPostcomp q f).app (op ⦋0⦌) u := by
    rw [← hg]
    dsimp only [w, v, u]
    rw [← vertex_comp, vertex_comp e.inv e.hom, e.inv_hom_id, NatTrans.id_app,
      ConcreteCategory.id_apply, vertex_comp, hres, ← vertex_comp, hγ]
    dsimp only [βJ]
    rw [vertex_comp, postcomp_restrictUnder qbar i hqbar f, ← vertex_comp]
    rfl
  have pb := isPullback_postcomp (IsPullback.of_hasPullback f π) t
  refine ⟨SSet.yonedaEquiv (pb.lift (SSet.yonedaEquiv.symm u) (SSet.yonedaEquiv.symm w) ?_)⟩
  apply SSet.yonedaEquiv.injective
  simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using hw.symm

end

end HigherToposTheory

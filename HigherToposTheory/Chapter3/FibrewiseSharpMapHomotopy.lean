module

public import HigherToposTheory.Chapter3.SharpMappingPostcompHomotopy
public import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import HigherToposTheory.Chapter3.MarkedStrongHomotopy
import HigherToposTheory.Chapter3.CartesianStrongInverse
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Homotopy invariance of fibrewise sharp mapping spaces

Preparatory material for
[HTT Corollary 3.3.3.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=234)
(April 2017, printed p. 216).

For a marked simplicial set `A`, postcomposition with a map `f : E ⟶ E'` of marked
simplicial sets over `S♯` induces a map `fibrewiseSharpMap A E ⟶ fibrewiseSharpMap A E'`
over `S`. When `f` is a Cartesian equivalence between Cartesian fibrations carrying their
natural markings, this map is a simplicial homotopy equivalence over `S`, i.e. an
equivalence of right fibrations over `S`
([HTT Lemma 2.2.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=86)).
The homotopies are transported from strong homotopies (HTT §3.1.3) through evaluation.
-/

public section

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra
  Limits MonoidalCategory MonoidalClosed MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory

universe v

namespace HigherToposTheory

noncomputable section

namespace MarkedSSet

variable {S : SSet.{v}} (A : MarkedSSet.{v})

/-- The evaluation map `A ⊗ (fibrewiseSharpMap A E)♯ ⟶ E` over `S♯`. -/
def fibrewiseSharpMapEval (E : MarkedSSetOver S) :
    A ⊗ sharp.obj (fibrewiseSharpMap A E).left ⟶ E.left :=
  (fibrewiseSharpMapHomEquiv A E (fibrewiseSharpMap A E) (𝟙 _)).1

theorem fibrewiseSharpMapEval_w (E : MarkedSSetOver S) :
    fibrewiseSharpMapEval A E ≫ E.hom =
      snd A (sharp.obj (fibrewiseSharpMap A E).left) ≫ sharp.map (fibrewiseSharpMap A E).hom :=
  (fibrewiseSharpMapHomEquiv A E (fibrewiseSharpMap A E) (𝟙 _)).2

theorem fibrewiseSharpMapHomEquiv_eq_eval (E : MarkedSSetOver S) {T : Over S}
    (h : T ⟶ fibrewiseSharpMap A E) :
    (fibrewiseSharpMapHomEquiv A E T h).1 = (A ◁ sharp.map h.left) ≫ fibrewiseSharpMapEval A E := by
  have := fibrewiseSharpMapHomEquiv_natural A E h (𝟙 _)
  rw [Category.comp_id] at this
  exact this

/-- Postcomposition on fibrewise sharp mapping spaces. -/
def fibrewiseSharpMapPostcomp {E E' : MarkedSSetOver S} (f : E ⟶ E') :
    fibrewiseSharpMap A E ⟶ fibrewiseSharpMap A E' :=
  (fibrewiseSharpMapHomEquiv A E' _).symm ⟨fibrewiseSharpMapEval A E ≫ f.left, by
    rw [Category.assoc, Over.w f, fibrewiseSharpMapEval_w]⟩

theorem fibrewiseSharpMapHomEquiv_postcomp {E E' : MarkedSSetOver S} (f : E ⟶ E') {T : Over S}
    (h : T ⟶ fibrewiseSharpMap A E) :
    (fibrewiseSharpMapHomEquiv A E' T (h ≫ fibrewiseSharpMapPostcomp A f)).1 =
      (fibrewiseSharpMapHomEquiv A E T h).1 ≫ f.left := by
  rw [fibrewiseSharpMapHomEquiv_natural, fibrewiseSharpMapPostcomp, Equiv.apply_symm_apply,
    fibrewiseSharpMapHomEquiv_eq_eval, Category.assoc]

theorem fibrewiseSharpMapPostcomp_comp {E E' E'' : MarkedSSetOver S} (f : E ⟶ E')
    (g : E' ⟶ E'') :
    fibrewiseSharpMapPostcomp A (f ≫ g) =
      fibrewiseSharpMapPostcomp A f ≫ fibrewiseSharpMapPostcomp A g := by
  apply (fibrewiseSharpMapHomEquiv A E'' _).injective
  apply Subtype.ext
  rw [fibrewiseSharpMapHomEquiv_postcomp, fibrewiseSharpMapPostcomp, Equiv.apply_symm_apply]
  rw [fibrewiseSharpMapPostcomp, Equiv.apply_symm_apply]
  dsimp only
  rw [Over.comp_left, Category.assoc]

theorem fibrewiseSharpMapPostcomp_id (E : MarkedSSetOver S) :
    fibrewiseSharpMapPostcomp A (𝟙 E) = 𝟙 _ := by
  apply (fibrewiseSharpMapHomEquiv A E _).injective
  apply Subtype.ext
  rw [fibrewiseSharpMapPostcomp, Equiv.apply_symm_apply]
  dsimp only
  rw [Over.id_left, Category.comp_id]
  rfl

end MarkedSSet

/-- A strong self-homotopy `g ≃ 𝟙` of a fibrant object over `S♯`, as a sharp cylinder. -/
private theorem exists_sharpCylinder_of_stronglyHomotopic {S : SSet.{v}}
    {X : MarkedSSetOver S} (hX : MarkedSSet.markedAnodyne.rlp X.hom)
    (g : X ⟶ X) (hg : MarkedSSet.StronglyHomotopic g (𝟙 X)) :
    ∃ H : MarkedSSet.sharp.obj (Δ[1] : SSet.{v}) ⊗ X.left ⟶ X.left,
      H ≫ X.hom = snd _ _ ≫ X.hom ∧
      (MarkedSSet.sharp.map (stdSimplex.δ (1 : Fin 2)) ▷ X.left) ≫ H = snd _ _ ≫ g.left ∧
      (MarkedSSet.sharp.map (stdSimplex.δ (0 : Fin 2)) ▷ X.left) ≫ H = snd _ _ := by
  obtain ⟨k, h₀, h₁⟩ := (MarkedSSet.stronglyHomotopic_iff_coherentIso g (𝟙 X)).1 hg
  let e : (Δ[1] : SSet.{v}) ⟶ coherentIso.{v} := SSet.yonedaEquiv.symm coherentIso.hom.edge
  let k₁ := e ≫ k
  let i := MarkedSSet.sharpMapOver X X
  let : coherentIso.{v}.KanComplex :=
    (SSet.modelCategoryQuillen.fibration_iff _).2
      (fun _ _ j hj ↦ coherentIso.rlp_terminal_from j (SSet.modelCategoryQuillen.J_le_monomorphisms _ hj))
  let : (MarkedSSet.flatMapOver X X : SSet.{v}).Quasicategory :=
    MarkedSSet.quasicategory_flatMapOver X hX
  have hcore : Subcomplex.range k ≤ i := by
    change Subcomplex.range k ≤ MarkedSSet.sharpMapOver X X
    rw [MarkedSSet.sharpMapOver_eq_equivalenceCore X hX]
    exact SSet.range_le_equivalenceCore_of_kanComplex k
  let k' : coherentIso.{v} ⟶ (i : SSet.{v}) := Subcomplex.lift k hcore
  let H := MarkedSSet.sharpMapOverEquiv (Δ[1] : SSet.{v}) X X (e ≫ k')
  have hH_hom : H.1.hom = (MarkedSSet.flatMapOverEquiv (Δ[1] : SSet.{v}) X X k₁).1.hom := by
    have hk' : (e ≫ k') ≫ i.ι = k₁ := by
      rw [Category.assoc, Subcomplex.lift_ι]
    have hflat := MarkedSSet.flatMapOverEquiv_comp_sharpMapOver_ι (Δ[1] : SSet.{v}) X X (e ≫ k')
    rw [hk'] at hflat
    exact (congrArg MarkedSSet.Hom.hom hflat).symm
  have hend (δ : (Δ[0] : SSet.{v}) ⟶ Δ[1]) (φ : X ⟶ X)
      (hδ : δ ≫ k₁ = MarkedSSet.flatMapOverVertexEquiv X X φ) :
      (MarkedSSet.sharp.map δ ▷ X.left) ≫ H.1 = snd _ _ ≫ φ.left := by
    apply MarkedSSet.hom_ext
    have hf := MarkedSSet.flatMapOverEquiv_comp_parameter X X δ k₁
    rw [hδ, MarkedSSet.flatMapOverEquiv_vertex] at hf
    have hf' := (congrArg MarkedSSet.Hom.hom hf).symm
    change (δ ▷ X.left.obj) ≫ H.1.hom = _
    rw [hH_hom]
    exact hf'
  refine ⟨H.1, H.2, hend _ g ?_, (hend _ (𝟙 X) ?_).trans (Category.comp_id _)⟩
  · dsimp only [k₁, e]
    rw [← Category.assoc, coherentIso.hom.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, h₀]
  · dsimp only [k₁, e]
    rw [← Category.assoc, coherentIso.hom.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, h₁]

private theorem simplicialHomotopicOver_fibrewiseSharpMapPostcomp {S : SSet.{v}}
    (A : MarkedSSet.{v}) {X : MarkedSSetOver S} (hX : MarkedSSet.markedAnodyne.rlp X.hom)
    (g : X ⟶ X) (hg : MarkedSSet.StronglyHomotopic g (𝟙 X)) :
    SimplicialHomotopicOver (MarkedSSet.fibrewiseSharpMapPostcomp A g) (𝟙 _) := by
  obtain ⟨H, hHw, hH₀, hH₁⟩ := exists_sharpCylinder_of_stronglyHomotopic hX g hg
  let F := MarkedSSet.fibrewiseSharpMap A X
  let ev := MarkedSSet.fibrewiseSharpMapEval A X
  let T : Over S := Over.mk (fst F.left Δ[1] ≫ F.hom)
  let φ : A ⊗ MarkedSSet.sharp.obj T.left ⟶ X.left :=
    lift (snd A _ ≫ MarkedSSet.sharp.map (snd F.left Δ[1]))
      ((A ◁ MarkedSSet.sharp.map (fst F.left Δ[1])) ≫ ev) ≫ H
  have hφ : φ ≫ X.hom = snd A (MarkedSSet.sharp.obj T.left) ≫ MarkedSSet.sharp.map T.hom := by
    change (lift (snd A _ ≫ MarkedSSet.sharp.map (snd F.left Δ[1]))
      ((A ◁ MarkedSSet.sharp.map (fst F.left Δ[1])) ≫ ev) ≫ H) ≫ X.hom = _
    rw [Category.assoc, hHw, lift_snd_assoc, Category.assoc, MarkedSSet.fibrewiseSharpMapEval_w,
      whiskerLeft_snd_assoc, ← Functor.map_comp]
    rfl
  let cyl : T ⟶ F := (MarkedSSet.fibrewiseSharpMapHomEquiv A X T).symm ⟨φ, hφ⟩
  have hend (u : F ⟶ T) (δ : (Δ[0] : SSet.{v}) ⟶ Δ[1])
      (hu₁ : u.left ≫ fst F.left Δ[1] = 𝟙 _)
      (hu₂ : u.left ≫ snd F.left Δ[1] = SSet.stdSimplex.isTerminalObj₀.from F.left ≫ δ)
      (ψ : X ⟶ X) (hδ : (MarkedSSet.sharp.map δ ▷ X.left) ≫ H = snd _ _ ≫ ψ.left) :
      u ≫ cyl = MarkedSSet.fibrewiseSharpMapPostcomp A ψ := by
    apply (MarkedSSet.fibrewiseSharpMapHomEquiv A X F).injective
    apply Subtype.ext
    rw [MarkedSSet.fibrewiseSharpMapHomEquiv_natural, Equiv.apply_symm_apply,
      MarkedSSet.fibrewiseSharpMapPostcomp, Equiv.apply_symm_apply]
    dsimp only [φ]
    have hL : (A ◁ MarkedSSet.sharp.map u.left) ≫
        lift (snd A _ ≫ MarkedSSet.sharp.map (snd F.left Δ[1]))
          ((A ◁ MarkedSSet.sharp.map (fst F.left Δ[1])) ≫ ev) =
        lift (snd A _ ≫ MarkedSSet.sharp.map (SSet.stdSimplex.isTerminalObj₀.from F.left)) ev ≫
          (MarkedSSet.sharp.map δ ▷ X.left) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, whiskerLeft_snd_assoc, ← Functor.map_comp, hu₂,
          Category.assoc, whiskerRight_fst, lift_fst_assoc, Functor.map_comp, Category.assoc]
      · rw [Category.assoc, lift_snd, ← whiskerLeft_comp_assoc, ← Functor.map_comp, hu₁,
          CategoryTheory.Functor.map_id, whiskerLeft_id, Category.id_comp, Category.assoc, whiskerRight_snd,
          lift_snd]
    rw [← Category.assoc, hL, Category.assoc, hδ, lift_snd_assoc]
  refine ⟨simplicialHomotopyOfCylinder cyl.left ?_ ?_, ?_⟩
  rotate_left 2
  · exact Over.w cyl
  · exact congrArg Over.Hom.left (hend (Over.homMk SSet.ι₀ (by
        change SSet.ι₀ ≫ fst F.left Δ[1] ≫ F.hom = F.hom
        rw [SSet.ι₀_fst_assoc]))
      (stdSimplex.δ (1 : Fin 2)) (by simp [SSet.ι₀]) (by simp [SSet.ι₀, SSet.const]; rfl) g hH₀)
  · exact (congrArg Over.Hom.left (hend (Over.homMk SSet.ι₁ (by
        change SSet.ι₁ ≫ fst F.left Δ[1] ≫ F.hom = F.hom
        rw [SSet.ι₁_fst_assoc]))
      (stdSimplex.δ (0 : Fin 2)) (by simp [SSet.ι₁]) (by simp [SSet.ι₁, SSet.const]; rfl) (𝟙 X)
      (hH₁.trans (Category.comp_id _).symm))).trans
      (congrArg Over.Hom.left (MarkedSSet.fibrewiseSharpMapPostcomp_id A X))

/-- Postcomposition with a Cartesian equivalence between Cartesian fibrations over `S`
carrying their natural markings induces a simplicial homotopy equivalence over `S` of
fibrewise sharp mapping spaces, for every marked simplicial set `A`. -/
theorem hasSimplicialHomotopyInverseOver_fibrewiseSharpMapPostcomp {S : SSet.{v}}
    (A : MarkedSSet.{v}) {X Y : SSet.{v}} {p : X ⟶ S} {q : Y ⟶ S}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (f : MarkedSSetOver.mk (MarkedSSet.natural p hp) p ⟶ MarkedSSetOver.mk (MarkedSSet.natural q hq) q)
    (hf : MarkedSSet.IsCartesianEquivalence f) :
    HasSimplicialHomotopyInverseOver (MarkedSSet.fibrewiseSharpMapPostcomp A f) := by
  obtain ⟨r, hL, hR⟩ := (MarkedSSet.isCartesianEquivalence_iff_exists_strongInverse hp hq f).1 hf
  refine ⟨MarkedSSet.fibrewiseSharpMapPostcomp A r, ?_, ?_⟩
  · rw [← MarkedSSet.fibrewiseSharpMapPostcomp_comp]
    exact simplicialHomotopicOver_fibrewiseSharpMapPostcomp A
      (MarkedSSet.rlp_markedAnodyne_naturalHom hp) (f ≫ r) hL
  · rw [← MarkedSSet.fibrewiseSharpMapPostcomp_comp]
    exact simplicialHomotopicOver_fibrewiseSharpMapPostcomp A
      (MarkedSSet.rlp_markedAnodyne_naturalHom hq) (r ≫ f) hR

end

end HigherToposTheory

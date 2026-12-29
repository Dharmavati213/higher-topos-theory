module

public import HigherToposTheory.Chapter4.PointwiseKanExtensionExistence
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.Basic.Finite.Sigma
import Mathlib.Order.CompleteLattice.Finset
import HigherToposTheory.Chapter2.SimplicialJoinPushouts
import HigherToposTheory.Chapter4.FatJoinGeneral
import LeanFormalizations.Quasicategories.CategoricalEquivalences
import LeanFormalizations.Quasicategories.CategoricalGluing

/-!
# The degenerate relative link for a pointwise left Kan extension

For a simplex `σ : Δ[n] ⟶ B`, HTT Lemma 4.3.2.7
(April 2017, printed pp. 276–277, PDF pp. 294–295) uses the subcomplex of
`B_{/σ} ×_B A` consisting of probes whose join maps factor through a
proper quotient on the right factor. Lemma 4.3.2.13 (printed pp. 282–283,
PDF pp. 300–301) uses this same subcomplex for the degenerate successor
of the Kan-extension filtration.

The index below keeps the actual proper epimorphisms of standard ordinals
and their factor simplices. The degenerate link is the union of the images
of their contravariant link maps. Each such link map is both monic and a
categorical equivalence since it is split by a section of the ordinal
epimorphism and commutes with the two trivial Kan fibrations to the
first-vertex comma object. The Eilenberg–Zilber factorization in the
undercategory identifies overlaps of component images and makes their
union the colimit. Finite gluing of these images gives the categorical
equivalence of the degenerate link with the full link.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.PointwiseKanExtension

noncomputable section

variable {A B : SSet.{u}}

/-- A proper degeneracy factorization of a fixed simplex. A morphism of
factorizations is a map of the quotient ordinals under the original ordinal. -/
structure DegeneracyFactorization {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ B) where
  dim : ℕ
  proper : dim < n
  quotient : ⦋n⦌ ⟶ ⦋dim⦌
  epi_quotient : Epi quotient
  simplex : (Δ[dim] : SSet.{u}) ⟶ B
  factor : SSet.stdSimplex.map quotient ≫ simplex = σ

namespace DegeneracyFactorization

variable {n : ℕ} {σ : (Δ[n] : SSet.{u}) ⟶ B}

attribute [instance] epi_quotient

instance : Category (DegeneracyFactorization σ) :=
  inferInstanceAs (Category (InducedCategory (Under ⦋n⦌)
    (fun a : DegeneracyFactorization σ ↦ Under.mk a.quotient)))

/-- The actual map between quotient ordinals. -/
abbrev quotientMap {a b : DegeneracyFactorization σ} (f : a ⟶ b) :
    ⦋a.dim⦌ ⟶ ⦋b.dim⦌ :=
  f.hom.right

@[reassoc (attr := simp)]
theorem quotient_comp {a b : DegeneracyFactorization σ} (f : a ⟶ b) :
    a.quotient ≫ quotientMap f = b.quotient :=
  Under.w f.hom

@[reassoc (attr := simp)]
theorem map_comp_simplex {a b : DegeneracyFactorization σ} (f : a ⟶ b) :
    SSet.stdSimplex.map (quotientMap f) ≫ b.simplex = a.simplex := by
  let := isSplitEpi_of_epi a.quotient
  apply (cancel_epi (SSet.stdSimplex.{u}.map a.quotient)).1
  rw [← Category.assoc, ← SSet.stdSimplex.map_comp, quotient_comp, a.factor, b.factor]

private theorem eq_of_quotient {a b : DegeneracyFactorization σ}
    (hd : a.dim = b.dim) (hq : HEq a.quotient b.quotient) : a = b := by
  cases a with
  | mk m hm q hqepi τ hτ =>
    cases b with
    | mk k hk r hrepi ρ hρ =>
      change m = k at hd
      subst k
      change HEq q r at hq
      have hqr := eq_of_heq hq
      subst r
      let := isSplitEpi_of_epi q
      have hτρ : τ = ρ := (cancel_epi (SSet.stdSimplex.{u}.map q)).1 (hτ.trans hρ.symm)
      subst ρ
      rfl

instance : Finite (DegeneracyFactorization σ) := by
  let toQuotient (a : DegeneracyFactorization σ) := (⟨⟨a.dim, a.proper⟩, a.quotient⟩ :
    Σ m : Fin n, ⦋n⦌ ⟶ ⦋m.val⦌)
  refine Finite.of_injective toQuotient (fun a b h ↦ ?_)
  obtain ⟨hd, hq⟩ := Sigma.mk.inj_iff.1 h
  exact eq_of_quotient (congrArg Fin.val hd) hq

/-- A further quotient has no larger dimension. -/
theorem dim_le_of_hom {a b : DegeneracyFactorization σ} (f : a ⟶ b) : b.dim ≤ a.dim := by
  let : Epi (quotientMap f) := epi_of_epi_fac (quotient_comp f)
  exact SimplexCategory.len_le_of_epi (quotientMap f)

/-- A further quotient of the same dimension is the same factorization. -/
theorem eq_of_hom_of_dim_eq {a b : DegeneracyFactorization σ} (f : a ⟶ b)
    (hd : a.dim = b.dim) : a = b := by
  have heq {j k : ℕ} (q : ⦋n⦌ ⟶ ⦋j⦌) (r : ⦋n⦌ ⟶ ⦋k⦌)
      (e : ⦋j⦌ ⟶ ⦋k⦌) [Epi e] (h : j = k) (w : q ≫ e = r) : HEq q r := by
    subst k
    rw [SimplexCategory.eq_id_of_epi e, Category.comp_id] at w
    exact heq_of_eq w
  let : Epi (quotientMap f) := epi_of_epi_fac (quotient_comp f)
  exact eq_of_quotient hd (heq _ _ _ hd (quotient_comp f))

/-- Degeneracy factorizations exist exactly for degenerate simplices. -/
theorem nonempty_iff :
    Nonempty (DegeneracyFactorization σ) ↔ SSet.yonedaEquiv σ ∈ B.degenerate n := by
  rw [SSet.mem_degenerate_iff]
  constructor
  · rintro ⟨a⟩
    refine ⟨a.dim, a.proper, a.quotient, inferInstance, SSet.yonedaEquiv a.simplex, ?_⟩
    rw [SSet.yonedaEquiv_naturality, a.factor]
  · rintro ⟨m, hm, q, hq, y, hy⟩
    exact ⟨⟨m, hm, q, hq, SSet.yonedaEquiv.symm y, by
      rw [SSet.yonedaEquiv_symm_naturality_left, hy, Equiv.symm_apply_apply]⟩⟩

instance (a b : DegeneracyFactorization σ) : Subsingleton (a ⟶ b) := by
  constructor
  intro f g
  apply InducedCategory.hom_ext
  apply Under.UnderMorphism.ext
  apply (cancel_epi a.quotient).1
  exact (quotient_comp f).trans (quotient_comp g).symm

/-- The nondegenerate simplex underlying any proper quotient is also the
nondegenerate simplex underlying the original simplex. -/
theorem nonempty_homToNonDegenerate (a b : DegeneracyFactorization σ)
    (hb : SSet.yonedaEquiv b.simplex ∈ B.nonDegenerate b.dim) : Nonempty (a ⟶ b) := by
  obtain ⟨m, e, he, y, hy⟩ := B.exists_nonDegenerate (SSet.yonedaEquiv a.simplex)
  have h₁ : SSet.yonedaEquiv σ = B.map (a.quotient ≫ e).op y := by
    calc
      _ = SSet.yonedaEquiv (SSet.stdSimplex.map a.quotient ≫ a.simplex) :=
        congrArg SSet.yonedaEquiv a.factor.symm
      _ = B.map a.quotient.op (SSet.yonedaEquiv a.simplex) :=
        (SSet.yonedaEquiv_naturality _ _).symm
      _ = _ := by rw [hy, op_comp, CategoryTheory.Functor.map_comp, comp_apply]
  let z : B.nonDegenerate b.dim := ⟨_, hb⟩
  have h₂ : SSet.yonedaEquiv σ = B.map b.quotient.op z := by
    change SSet.yonedaEquiv σ = B.map b.quotient.op (SSet.yonedaEquiv b.simplex)
    rw [SSet.yonedaEquiv_naturality, b.factor]
  have hm : m = b.dim :=
    B.unique_nonDegenerate_dim (SSet.yonedaEquiv σ) (a.quotient ≫ e) y h₁ b.quotient z h₂
  subst m
  exact ⟨InducedCategory.homMk (Under.homMk e
    (B.unique_nonDegenerate_map (SSet.yonedaEquiv σ) (a.quotient ≫ e) y h₁ b.quotient z h₂))⟩

/-- A factorization with nondegenerate target simplex is final in the
category of proper factorizations. -/
def isTerminal_of_nonDegenerate (b : DegeneracyFactorization σ)
    (hb : SSet.yonedaEquiv b.simplex ∈ B.nonDegenerate b.dim) : IsTerminal b :=
  IsTerminal.ofUniqueHom (fun a ↦ (nonempty_homToNonDegenerate a b hb).some)
    (fun _ _ ↦ Subsingleton.elim _ _)

/-- The proper factorization to the nondegenerate simplex is a final object
whenever the original simplex is degenerate. -/
theorem exists_terminal_of_degenerate (hσ : SSet.yonedaEquiv σ ∈ B.degenerate n) :
    ∃ a : DegeneracyFactorization σ, Nonempty (IsTerminal a) := by
  obtain ⟨m, e, he, y, hy⟩ := B.exists_nonDegenerate (SSet.yonedaEquiv σ)
  have hm : m < n := by
    have hm' : m ≤ n := SimplexCategory.len_le_of_epi e
    obtain h | rfl := hm'.lt_or_eq
    · exact h
    · have hn : SSet.yonedaEquiv σ = y.val := by
        simpa only [SimplexCategory.eq_id_of_epi e, op_id, CategoryTheory.Functor.map_id,
          id_apply] using hy
      exact False.elim ((SSet.mem_degenerate_iff_notMem_nonDegenerate _ _).1 hσ
        (hn.symm ▸ y.property))
  let a : DegeneracyFactorization σ :=
    ⟨m, hm, e, he, SSet.yonedaEquiv.symm y, by
      rw [SSet.yonedaEquiv_symm_naturality_left, ← hy, Equiv.symm_apply_apply]⟩
  refine ⟨a, ⟨isTerminal_of_nonDegenerate a ?_⟩⟩
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm y.val) ∈ B.nonDegenerate m
  simpa only [Equiv.apply_symm_apply] using y.property

end DegeneracyFactorization

section Restriction

variable {S T U : SSet.{u}}

/-- The reviewed link restriction with the target simplex named explicitly. -/
def linkRestriction (i : A ⟶ B) {p : S ⟶ B} {q : T ⟶ B}
    (k : T ⟶ S) (h : k ≫ p = q) : relativeLink i p ⟶ relativeLink i q :=
  h ▸ linkRestrict i p k

theorem linkRestriction_congr (i : A ⟶ B) {p : S ⟶ B} {q : T ⟶ B}
    {k l : T ⟶ S} (h : k ≫ p = q) (h' : l ≫ p = q) (e : k = l) :
    linkRestriction i k h = linkRestriction i l h' := by
  subst l
  rfl

@[reassoc (attr := simp)]
theorem linkRestriction_fst (i : A ⟶ B) {p : S ⟶ B} {q : T ⟶ B}
    (k : T ⟶ S) (h : k ≫ p = q) :
    linkRestriction i k h ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ simplicialOvercategoryRestrict k h := by
  subst q
  exact linkRestrict_fst i p k

@[reassoc (attr := simp)]
theorem linkRestriction_projection (i : A ⟶ B) {p : S ⟶ B} {q : T ⟶ B}
    (k : T ⟶ S) (h : k ≫ p = q) :
    linkRestriction i k h ≫ linkProjection i q = linkProjection i p := by
  subst q
  exact linkRestrict_projection i p k

/-- Inclusion of the relative link of a factor preserves the actual
evaluation on every probe, by precomposition on the right of the join. -/
theorem linkRestriction_eval (i : A ⟶ B) {p : S ⟶ B} {q : T ⟶ B}
    (k : T ⟶ S) (h : k ≫ p = q) {X : SSet.{u}} (x : X ⟶ relativeLink i p) :
    (simplicialOvercategoryHomEquiv q X (x ≫ linkRestriction i k h ≫ pullback.fst _ _)).val =
      simplicialJoinBifunctor.map (𝟙 X ×ₘ k) ≫
        (simplicialOvercategoryHomEquiv p X (x ≫ pullback.fst _ _)).val := by
  rw [linkRestriction_fst, ← Category.assoc, simplicialOvercategoryHomEquiv_restrict]

theorem linkRestriction_id (i : A ⟶ B) (p : S ⟶ B) :
    linkRestriction i (𝟙 S) (Category.id_comp p) = 𝟙 (relativeLink i p) := by
  apply pullback.hom_ext
  · rw [Category.id_comp]
    apply (simplicialOvercategoryHomEquiv p _).injective
    apply Subtype.ext
    simpa only [Category.id_comp, ← prod_id, CategoryTheory.Functor.map_id] using
      linkRestriction_eval i (𝟙 S) (Category.id_comp p) (𝟙 (relativeLink i p))
  · simp

theorem linkRestriction_comp (i : A ⟶ B) {p : S ⟶ B} {q : T ⟶ B} {r : U ⟶ B}
    (k : T ⟶ S) (l : U ⟶ T) (h : k ≫ p = q) (h' : l ≫ q = r) :
    linkRestriction i k h ≫ linkRestriction i l h' =
      linkRestriction i (l ≫ k) (by rw [Category.assoc, h, h']) := by
  apply pullback.hom_ext
  · apply (simplicialOvercategoryHomEquiv r _).injective
    apply Subtype.ext
    change (simplicialOvercategoryHomEquiv r _
      (linkRestriction i k h ≫ linkRestriction i l h' ≫ pullback.fst _ _)).val = _
    rw [linkRestriction_eval i l h', ← Category.id_comp (linkRestriction i k h), Category.assoc,
      linkRestriction_eval i k h]
    rw [← Category.id_comp (linkRestriction i (l ≫ k) _), Category.assoc,
      linkRestriction_eval, Category.id_comp]
    simp only [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp]
  · simp

end Restriction

section DegeneratePart

variable {n : ℕ} {σ : (Δ[n] : SSet.{u}) ⟶ B}

/-- The contravariant map of actual relative links for a proper quotient. -/
abbrev degenerationLinkMap (i : A ⟶ B) (a : DegeneracyFactorization σ) :
    relativeLink i a.simplex ⟶ relativeLink i σ :=
  linkRestriction i (SSet.stdSimplex.map a.quotient) a.factor

/-- A section of the ordinal epimorphism induces a retraction on links. -/
instance (i : A ⟶ B) (a : DegeneracyFactorization σ) : Mono (degenerationLinkMap i a) := by
  let := isSplitEpi_of_epi a.quotient
  let s := CategoryTheory.section_ a.quotient
  have hs : s ≫ a.quotient = 𝟙 _ := IsSplitEpi.id a.quotient
  have hh : SSet.stdSimplex.map s ≫ σ = a.simplex := by
    calc
      _ = SSet.stdSimplex.map s ≫ SSet.stdSimplex.map a.quotient ≫ a.simplex :=
        congrArg (SSet.stdSimplex.map s ≫ ·) a.factor.symm
      _ = _ := by
        rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, hs,
          CategoryTheory.Functor.map_id, Category.id_comp]
  apply mono_of_mono_fac (g := degenerationLinkMap i a)
    (f := linkRestriction i (SSet.stdSimplex.map s) hh) (h := 𝟙 (relativeLink i a.simplex))
  change linkRestriction i (SSet.stdSimplex.map a.quotient) a.factor ≫ _ = _
  rw [linkRestriction_comp, ← linkRestriction_id i a.simplex]
  apply linkRestriction_congr
  rw [← CategoryTheory.Functor.map_comp, hs, CategoryTheory.Functor.map_id]

/-- The quotient epimorphism preserves the initial vertex. -/
theorem firstVertex_quotient (a : DegeneracyFactorization σ) :
    firstVertex.{u} n ≫ SSet.stdSimplex.map a.quotient = firstVertex a.dim := by
  have h₀ : a.quotient.toOrderHom 0 = 0 := by
    obtain ⟨j, hj⟩ := (SimplexCategory.epi_iff_surjective (f := a.quotient)).1
      a.epi_quotient 0
    exact le_antisymm (hj ▸ a.quotient.toOrderHom.monotone (Fin.zero_le j)) (Fin.zero_le _)
  rw [← Functor.map_comp]
  congr 1
  ext t : 3
  exact h₀

/-- Every component of the degenerate-link diagram is equivalent to the
full link. Both projections to the same first-vertex link are trivial
Kan fibrations. -/
theorem categoricalEquivalences_degenerationLinkMap [B.Quasicategory] (i : A ⟶ B)
    (a : DegeneracyFactorization σ) : SSet.categoricalEquivalences (degenerationLinkMap i a) := by
  have h := trivialKanFibrations_linkRestrict i σ (firstVertex n)
    (leftAnodyneExtensions_firstVertex n)
  have h' := trivialKanFibrations_linkRestrict i a.simplex (firstVertex a.dim)
    (leftAnodyneExtensions_firstVertex a.dim)
  have he : firstVertex a.dim ≫ a.simplex = firstVertex n ≫ σ := by
    rw [← firstVertex_quotient a, Category.assoc, a.factor]
  have h'' : trivialKanFibrations (linkRestriction i (firstVertex a.dim) he) := by
    generalize firstVertex n ≫ σ = τ at he
    subst τ
    exact h'
  have hc : SSet.categoricalEquivalences (linkRestrict i σ (firstVertex n)) := by
    apply SSet.categoricalEquivalence_of_rlp_monomorphisms
    rw [SSet.rlp_monomorphisms]
    exact h
  refine SSet.categoricalEquivalences.of_postcomp _ (linkRestrict i σ (firstVertex n)) hc ?_
  have e : (degenerationLinkMap i a) ≫ linkRestrict i σ (firstVertex n) =
      linkRestriction i (firstVertex a.dim) he := by
    change linkRestriction i _ _ ≫ linkRestriction i _ rfl = _
    rw [linkRestriction_comp]
    exact linkRestriction_congr i _ _ (firstVertex_quotient a)
  rw [e]
  apply SSet.categoricalEquivalence_of_rlp_monomorphisms
  rw [SSet.rlp_monomorphisms]
  exact h''

theorem degenerationLinkMap_eval (i : A ⟶ B) (a : DegeneracyFactorization σ)
    {X : SSet.{u}} (y : X ⟶ relativeLink i a.simplex) :
    simplicialJoinBifunctor.map ((y ≫ degenerationLinkMap i a) ×ₘ 𝟙 (Δ[n] : SSet.{u})) ≫
      linkEvaluation i σ =
    simplicialJoinBifunctor.map (𝟙 X ×ₘ SSet.stdSimplex.map a.quotient) ≫
      simplicialJoinBifunctor.map (y ×ₘ 𝟙 (Δ[a.dim] : SSet.{u})) ≫
        linkEvaluation i a.simplex := by
  rw [linkEvaluation_on_probe, Category.assoc y, linkRestriction_eval, linkEvaluation_on_probe]

/-- A probe takes values in the image of the factor link precisely when its
actual evaluation factors through the corresponding quotient of the right
join factor. The factored evaluation has the same original-diagram leg. -/
theorem exists_degenerationLinkMap_factor_iff (i : A ⟶ B) (a : DegeneracyFactorization σ)
    {X : SSet.{u}} (x : X ⟶ relativeLink i σ) :
    (∃ y : X ⟶ relativeLink i a.simplex, y ≫ degenerationLinkMap i a = x) ↔
      ∃ g : simplicialJoin X (Δ[a.dim] : SSet.{u}) ⟶ B,
        simplicialJoinBifunctor.map (𝟙 X ×ₘ SSet.stdSimplex.map a.quotient) ≫ g =
          simplicialJoinBifunctor.map (x ×ₘ 𝟙 (Δ[n] : SSet.{u})) ≫ linkEvaluation i σ := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (degenerationLinkMap_eval i a y).symm⟩
  · rintro ⟨g, hg⟩
    let := isSplitEpi_of_epi a.quotient
    have hr : simplicialJoinInr X _ ≫ g = a.simplex := by
      apply (cancel_epi (SSet.stdSimplex.{u}.map a.quotient)).1
      rw [a.factor, ← Category.assoc, ← simplicialJoinInr_naturality, Category.assoc, hg,
        ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, linkEvaluation_inr]
    have hl : simplicialJoinInl X _ ≫ g = (x ≫ linkProjection i σ) ≫ i := by
      calc
        _ = (simplicialJoinInl X (Δ[n] : SSet.{u}) ≫
            simplicialJoinBifunctor.map (𝟙 X ×ₘ SSet.stdSimplex.map a.quotient)) ≫ g := by
          rw [simplicialJoinInl_naturality, Category.id_comp]
        _ = _ := by
          rw [Category.assoc, hg, ← Category.assoc (simplicialJoinInl X Δ[n]),
            simplicialJoinInl_naturality, Category.assoc, linkEvaluation_inl]
          exact (Category.assoc _ _ _).symm
    let z := (simplicialOvercategoryHomEquiv a.simplex X).symm ⟨g, hr⟩
    have hz : z ≫ simplicialOvercategoryProjection a.simplex = (x ≫ linkProjection i σ) ≫ i := by
      rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
      exact hl
    let y : X ⟶ relativeLink i a.simplex := pullback.lift z _ hz
    have hy : simplicialJoinBifunctor.map (y ×ₘ 𝟙 (Δ[a.dim] : SSet.{u})) ≫
        linkEvaluation i a.simplex = g := by
      rw [linkEvaluation_on_probe, pullback.lift_fst, Equiv.apply_symm_apply]
    refine ⟨y, pullback.hom_ext ?_ ?_⟩
    · apply (simplicialOvercategoryHomEquiv σ X).injective
      apply Subtype.ext
      rw [← linkEvaluation_on_probe, ← linkEvaluation_on_probe, degenerationLinkMap_eval,
        hy]
      exact hg
    · rw [Category.assoc, linkRestriction_projection, pullback.lift_snd]

/-- The subcomplex of relative probes whose join maps factor through a
proper degeneracy of the right-hand simplex. -/
@[expose]
def degenerateLink (i : A ⟶ B) (σ : (Δ[n] : SSet.{u}) ⟶ B) : (relativeLink i σ).Subcomplex :=
  ⨆ a : DegeneracyFactorization σ, SSet.Subcomplex.range (degenerationLinkMap i a)

/-- The actual contravariant diagram of links of the proper quotient
simplices of `σ`. -/
@[expose]
def degeneracyLinkDiagram (i : A ⟶ B) (σ : (Δ[n] : SSet.{u}) ⟶ B) :
    (DegeneracyFactorization σ)ᵒᵖ ⥤ SSet.{u} where
  obj a := relativeLink i a.unop.simplex
  map f := linkRestriction i (SSet.stdSimplex.map (DegeneracyFactorization.quotientMap f.unop))
    (DegeneracyFactorization.map_comp_simplex f.unop)
  map_id a := by
    change linkRestriction i (SSet.stdSimplex.map (𝟙 ⦋a.unop.dim⦌)) _ = _
    rw [← linkRestriction_id i a.unop.simplex]
    exact linkRestriction_congr i _ _ (CategoryTheory.Functor.map_id _ _)
  map_comp f g := by
    change linkRestriction i (SSet.stdSimplex.map
      (DegeneracyFactorization.quotientMap g.unop ≫ DegeneracyFactorization.quotientMap f.unop)) _ = _
    rw [linkRestriction_comp]
    exact linkRestriction_congr i _ _ (CategoryTheory.Functor.map_comp _ _ _)

/-- The components of the quotient-link diagram map to the same actual
relative link over the original diagram. -/
@[expose]
def degenerationLinkCocone (i : A ⟶ B) (σ : (Δ[n] : SSet.{u}) ⟶ B) :
    Cocone (degeneracyLinkDiagram i σ) where
  pt := relativeLink i σ
  ι.app a := degenerationLinkMap i a.unop
  ι.naturality {a b} f := by
    change linkRestriction i (SSet.stdSimplex.map (DegeneracyFactorization.quotientMap f.unop)) _ ≫
      linkRestriction i (SSet.stdSimplex.map b.unop.quotient) _ =
      𝟙 _ ≫ linkRestriction i (SSet.stdSimplex.map a.unop.quotient) _
    rw [Category.id_comp, linkRestriction_comp]
    apply linkRestriction_congr
    rw [← CategoryTheory.Functor.map_comp, DegeneracyFactorization.quotient_comp]

theorem mem_degenerateLink_iff (i : A ⟶ B) {d : SimplexCategoryᵒᵖ}
    (x : (relativeLink i σ).obj d) :
    x ∈ (degenerateLink i σ).obj d ↔ ∃ (a : DegeneracyFactorization σ)
      (y : (relativeLink i a.simplex).obj d), (degenerationLinkMap i a).app d y = x := by
  simp [degenerateLink, Set.mem_range]

/-- A simplex belongs to a component range precisely when its join
evaluation factors through the corresponding quotient. -/
theorem mem_degenerationLinkRange_iff_join_factor (i : A ⟶ B) (a : DegeneracyFactorization σ)
    {d : ℕ} (x : (relativeLink i σ) _⦋d⦌) :
    x ∈ (SSet.Subcomplex.range (degenerationLinkMap i a)).obj (op ⦋d⦌) ↔
      ∃ g : simplicialJoin (Δ[d] : SSet.{u}) Δ[a.dim] ⟶ B,
        simplicialJoinBifunctor.map (𝟙 (Δ[d] : SSet.{u}) ×ₘ
            SSet.stdSimplex.map a.quotient) ≫ g =
          simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm x ×ₘ 𝟙 (Δ[n] : SSet.{u})) ≫
            linkEvaluation i σ := by
  rw [← exists_degenerationLinkMap_factor_iff]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨SSet.yonedaEquiv.symm y, by rw [SSet.yonedaEquiv_symm_comp, hy]⟩
  · rintro ⟨y, hy⟩
    exact ⟨SSet.yonedaEquiv y, by
      rw [← SSet.yonedaEquiv_comp, hy, Equiv.apply_symm_apply]⟩

/-- The pointwise form of the degenerate-link criterion on the actual
join evaluation of a simplex of the link. -/
theorem mem_degenerateLink_iff_join_factor (i : A ⟶ B) {d : ℕ}
    (x : (relativeLink i σ) _⦋d⦌) :
    x ∈ (degenerateLink i σ).obj (op ⦋d⦌) ↔ ∃ (a : DegeneracyFactorization σ)
      (g : simplicialJoin (Δ[d] : SSet.{u}) Δ[a.dim] ⟶ B),
      simplicialJoinBifunctor.map (𝟙 (Δ[d] : SSet.{u}) ×ₘ
          SSet.stdSimplex.map a.quotient) ≫ g =
        simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm x ×ₘ 𝟙 (Δ[n] : SSet.{u})) ≫
          linkEvaluation i σ := by
  rw [mem_degenerateLink_iff]
  exact exists_congr fun a ↦ mem_degenerationLinkRange_iff_join_factor i a x

/-- When a probe is in two component ranges, the nondegenerate representative
of its classifying simplex in the undercategory supplies a common further
quotient whose link still contains the probe. -/
theorem exists_common_factor_of_mem_ranges (i : A ⟶ B) {d : ℕ}
    (x : (relativeLink i σ) _⦋d⦌) (a b : DegeneracyFactorization σ)
    (ha : x ∈ (SSet.Subcomplex.range (degenerationLinkMap i a)).obj (op ⦋d⦌))
    (hb : x ∈ (SSet.Subcomplex.range (degenerationLinkMap i b)).obj (op ⦋d⦌)) :
    ∃ c : DegeneracyFactorization σ, Nonempty (a ⟶ c) ∧ Nonempty (b ⟶ c) ∧
      x ∈ (SSet.Subcomplex.range (degenerationLinkMap i c)).obj (op ⦋d⦌) := by
  let x' : (Δ[d] : SSet.{u}) ⟶ relativeLink i σ := SSet.yonedaEquiv.symm x
  let p := x' ≫ linkProjection i σ ≫ i
  let g := simplicialJoinBifunctor.map (x' ×ₘ 𝟙 (Δ[n] : SSet.{u})) ≫ linkEvaluation i σ
  have hl : simplicialJoinInl (Δ[d] : SSet.{u}) Δ[n] ≫ g = p := by
    dsimp [g, p]
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, linkEvaluation_inl]
  have hr : simplicialJoinInr (Δ[d] : SSet.{u}) Δ[n] ≫ g = σ := by
    dsimp [g]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, linkEvaluation_inr]
  let α := (simplicialUndercategoryHomEquiv p _).symm ⟨g, hl⟩
  have liftFactor (q : DegeneracyFactorization σ)
      (hq : x ∈ (SSet.Subcomplex.range (degenerationLinkMap i q)).obj (op ⦋d⦌)) :
      ∃ q' : DegeneracyFactorization α, ∃ h : q'.dim = q.dim,
        q'.quotient ≫ eqToHom (congrArg SimplexCategory.mk h) = q.quotient := by
    obtain ⟨gq, hq⟩ := (mem_degenerationLinkRange_iff_join_factor i q x).1 hq
    change _ = g at hq
    have hleft : simplicialJoinInl (Δ[d] : SSet.{u}) Δ[q.dim] ≫ gq = p := by
      rw [← hl, ← hq, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
    let β := (simplicialUndercategoryHomEquiv p _).symm ⟨gq, hleft⟩
    refine ⟨⟨q.dim, q.proper, q.quotient, q.epi_quotient, β, ?_⟩, rfl, ?_⟩
    · apply (simplicialUndercategoryHomEquiv p _).injective
      apply Subtype.ext
      simpa only [simplicialUndercategoryHomEquiv_naturality, α, β,
        Equiv.apply_symm_apply] using hq
    · simp
  obtain ⟨a', had, haq⟩ := liftFactor a ha
  obtain ⟨b', hbd, hbq⟩ := liftFactor b hb
  obtain ⟨c', ⟨hc'⟩⟩ := DegeneracyFactorization.exists_terminal_of_degenerate
    (DegeneracyFactorization.nonempty_iff.1 ⟨a'⟩)
  let gc := (simplicialUndercategoryHomEquiv p _ c'.simplex).val
  have hg : simplicialJoinBifunctor.map
      (𝟙 (Δ[d] : SSet.{u}) ×ₘ SSet.stdSimplex.map c'.quotient) ≫ gc = g := by
    change _ ≫ (simplicialUndercategoryHomEquiv p _ c'.simplex).val = g
    rw [← simplicialUndercategoryHomEquiv_naturality, c'.factor]
    simp only [α, Equiv.apply_symm_apply]
  let c : DegeneracyFactorization σ :=
    ⟨c'.dim, c'.proper, c'.quotient, c'.epi_quotient, simplicialJoinInr _ _ ≫ gc, by
      rw [← hr, ← hg, ← Category.assoc (simplicialJoinInr (Δ[d] : SSet.{u}) Δ[n]),
        simplicialJoinInr_naturality, Category.assoc]⟩
  have toC (q : DegeneracyFactorization σ) (q' : DegeneracyFactorization α)
      (hd : q'.dim = q.dim) (hq : q'.quotient ≫ eqToHom (congrArg SimplexCategory.mk hd) =
        q.quotient) : Nonempty (q ⟶ c) := by
    refine ⟨InducedCategory.homMk (Under.homMk
      (eqToHom (congrArg SimplexCategory.mk hd.symm) ≫
        DegeneracyFactorization.quotientMap (hc'.from q')) ?_)⟩
    change q.quotient ≫ _ = c'.quotient
    rw [← hq, Category.assoc, ← Category.assoc (eqToHom _) (eqToHom _),
      eqToHom_trans, eqToHom_refl, Category.id_comp, DegeneracyFactorization.quotient_comp]
  exact ⟨c, toC a a' had haq, toC b b' hbd hbq,
    (mem_degenerationLinkRange_iff_join_factor i c x).2 ⟨gc, hg⟩⟩

/-- The actual quotient links form a cocone over their union. -/
@[expose]
def degenerateLinkCocone (i : A ⟶ B) (σ : (Δ[n] : SSet.{u}) ⟶ B) :
    Cocone (degeneracyLinkDiagram i σ) where
  pt := degenerateLink i σ
  ι.app a := SSet.Subcomplex.lift (degenerationLinkMap i a.unop)
    (le_iSup (fun q ↦ SSet.Subcomplex.range (degenerationLinkMap i q)) a.unop)
  ι.naturality {a b} f := by
    rw [← cancel_mono (degenerateLink i σ).ι]
    change ((degeneracyLinkDiagram i σ).map f ≫ SSet.Subcomplex.lift _ _) ≫ _ =
      (SSet.Subcomplex.lift _ _ ≫ 𝟙 _) ≫ _
    rw [Category.comp_id, Category.assoc]
    change (degeneracyLinkDiagram i σ).map f ≫ (degenerationLinkCocone i σ).ι.app b =
      (degenerationLinkCocone i σ).ι.app a
    exact (degenerationLinkCocone i σ).w f

@[reassoc (attr := simp)]
theorem degenerateLinkCocone_ι_app_ι (i : A ⟶ B) (a : (DegeneracyFactorization σ)ᵒᵖ) :
    (degenerateLinkCocone i σ).ι.app a ≫ (degenerateLink i σ).ι =
      (degenerationLinkCocone i σ).ι.app a := rfl

/-- Quotient-link probes agree in the union exactly when they agree in
the colimit. The common further quotient identifies any two presentations
of the same probe. -/
def degenerateLinkCocone_isColimit (i : A ⟶ B) (σ : (Δ[n] : SSet.{u}) ⟶ B) :
    IsColimit (degenerateLinkCocone i σ) := by
  apply evaluationJointlyReflectsColimits
  intro j
  obtain ⟨j⟩ := j
  induction j using SimplexCategory.rec with
  | _ d =>
    let j := op ⦋d⦌
    let F := degeneracyLinkDiagram i σ ⋙ (evaluation _ _).obj j
    let c : Cocone F := ((evaluation _ _).obj j).mapCocone (degenerateLinkCocone i σ)
    change IsColimit c
    let ct := F.coconeTypesEquiv.symm c
    refine ((Types.isColimit_iff_coconeTypesIsColimit c).2 ⟨?_⟩).some
    constructor
    · intro u v h
      obtain ⟨a, y, rfl⟩ := F.ιColimitType_jointly_surjective u
      obtain ⟨b, z, rfl⟩ := F.ιColimitType_jointly_surjective v
      change ct.ι a y = ct.ι b z at h
      let x := (degenerationLinkMap i a.unop).app j y
      have hxy : x = (degenerationLinkMap i b.unop).app j z :=
        congrArg Subtype.val h
      obtain ⟨q, ⟨fa⟩, ⟨fb⟩, w, hw⟩ :=
        exists_common_factor_of_mem_ranges i x a.unop b.unop ⟨y, rfl⟩ ⟨z, hxy.symm⟩
      let w' : F.obj (op q) := w
      have lift_eq {e : DegeneracyFactorization σ} (f : e ⟶ q)
          (s : F.obj (op e)) (hs : (degenerationLinkMap i e).app j s = x) :
          F.map f.op w' = s := by
        apply (mono_iff_injective ((degenerationLinkMap i e).app j)).1
          ((NatTrans.mono_iff_mono_app _).1 inferInstance j)
        have hnat := (degenerationLinkCocone i σ).ι.naturality f.op
        change (degeneracyLinkDiagram i σ).map f.op ≫ degenerationLinkMap i e =
          𝟙 _ ≫ degenerationLinkMap i q at hnat
        rw [Category.id_comp] at hnat
        exact (congrArg (fun k : relativeLink i q.simplex ⟶ relativeLink i σ ↦
          k.app j w) hnat).trans (hw.trans hs.symm)
      rw [← lift_eq fa y rfl, ← lift_eq fb z hxy.symm]
      exact (F.ιColimitType_map fa.op w').trans (F.ιColimitType_map fb.op w').symm
    · apply (Functor.CoconeTypes.descColimitType_surjective_iff ct).2
      intro x
      obtain ⟨a, y, hy⟩ := (mem_degenerateLink_iff i x.val).1 x.property
      exact ⟨op a, y, Subtype.ext hy⟩

theorem degenerationLinkRange_le_of_hom (i : A ⟶ B) {a b : DegeneracyFactorization σ}
    (f : a ⟶ b) :
    SSet.Subcomplex.range (degenerationLinkMap i b) ≤
      SSet.Subcomplex.range (degenerationLinkMap i a) := by
  have h := (degenerationLinkCocone i σ).ι.naturality f.op
  change (degeneracyLinkDiagram i σ).map f.op ≫ degenerationLinkMap i a =
    𝟙 _ ≫ degenerationLinkMap i b at h
  rw [Category.id_comp] at h
  rw [← h]
  exact Subfunctor.range_comp_le _ _

theorem categoricalEquivalences_degenerationLinkRange_ι [B.Quasicategory] (i : A ⟶ B)
    (a : DegeneracyFactorization σ) :
    SSet.categoricalEquivalences (SSet.Subcomplex.range (degenerationLinkMap i a)).ι := by
  let e := SSet.Subcomplex.toRange (degenerationLinkMap i a)
  have he : SSet.categoricalEquivalences e := SSet.categoricalEquivalences.of_isIso _
  refine SSet.categoricalEquivalences.of_precomp e _ he ?_
  rw [SSet.Subcomplex.toRange_ι]
  exact categoricalEquivalences_degenerationLinkMap i a

private def factorLinkUnion (i : A ⟶ B) (F : Finset (DegeneracyFactorization σ)) :
    (relativeLink i σ).Subcomplex :=
  ⨆ a ∈ F, SSet.Subcomplex.range (degenerationLinkMap i a)

private theorem mem_factorLinkUnion (i : A ⟶ B) (F : Finset (DegeneracyFactorization σ))
    {j : SimplexCategoryᵒᵖ} (x : (relativeLink i σ).obj j) :
    x ∈ (factorLinkUnion i F).obj j ↔
      ∃ a ∈ F, x ∈ (SSet.Subcomplex.range (degenerationLinkMap i a)).obj j := by
  simp [factorLinkUnion]

private def commonFactors (a : DegeneracyFactorization σ) (F : Finset (DegeneracyFactorization σ)) :
    Finset (DegeneracyFactorization σ) := by
  classical
  letI := Fintype.ofFinite (DegeneracyFactorization σ)
  exact Finset.univ.filter (fun c ↦ Nonempty (a ⟶ c) ∧ ∃ b ∈ F, Nonempty (b ⟶ c))

private theorem mem_commonFactors {a c : DegeneracyFactorization σ}
    {F : Finset (DegeneracyFactorization σ)} :
    c ∈ commonFactors a F ↔ Nonempty (a ⟶ c) ∧ ∃ b ∈ F, Nonempty (b ⟶ c) := by
  classical
  simp [commonFactors]

private theorem range_inf_factorLinkUnion (i : A ⟶ B) (a : DegeneracyFactorization σ)
    (F : Finset (DegeneracyFactorization σ)) :
    SSet.Subcomplex.range (degenerationLinkMap i a) ⊓ factorLinkUnion i F =
      factorLinkUnion i (commonFactors a F) := by
  apply Subfunctor.ext
  funext j
  obtain ⟨j⟩ := j
  induction j using SimplexCategory.rec with
  | _ d =>
    ext x
    change (x ∈ (SSet.Subcomplex.range (degenerationLinkMap i a)).obj (op ⦋d⦌) ∧
      x ∈ (factorLinkUnion i F).obj (op ⦋d⦌)) ↔ _
    rw [mem_factorLinkUnion, mem_factorLinkUnion]
    constructor
    · rintro ⟨ha, b, hbF, hb⟩
      obtain ⟨c, hac, hbc, hc⟩ := exists_common_factor_of_mem_ranges i x a b ha hb
      exact ⟨c, mem_commonFactors.2 ⟨hac, b, hbF, hbc⟩, hc⟩
    · rintro ⟨c, hcF, hc⟩
      obtain ⟨⟨f⟩, b, hb, ⟨g⟩⟩ := mem_commonFactors.1 hcF
      exact ⟨degenerationLinkRange_le_of_hom i f _ hc, b, hb,
        degenerationLinkRange_le_of_hom i g _ hc⟩

private theorem categoricalEquivalences_factorLinkUnion_ι [B.Quasicategory] (i : A ⟶ B)
    (bound : ℕ) (F : Finset (DegeneracyFactorization σ)) (hF : F.Nonempty)
    (hbound : ∀ a ∈ F, a.dim < bound) :
    SSet.categoricalEquivalences (factorLinkUnion i F).ι := by
  classical
  induction bound generalizing F with
  | zero =>
    obtain ⟨a, ha⟩ := hF
    exact (Nat.not_lt_zero _ (hbound a ha)).elim
  | succ k ih =>
    induction F using Finset.induction_on with
    | empty => exact (Finset.not_nonempty_empty hF).elim
    | insert a F ha ihF =>
      have haDim := hbound a (Finset.mem_insert_self a F)
      by_cases hne : F.Nonempty
      · have hFDim b (hb : b ∈ F) := hbound b (Finset.mem_insert_of_mem hb)
        have hOld := ihF hne hFDim
        have hNew := categoricalEquivalences_degenerationLinkRange_ι i a
        obtain ⟨t, ⟨ht⟩⟩ := DegeneracyFactorization.exists_terminal_of_degenerate
          (DegeneracyFactorization.nonempty_iff.1 ⟨a⟩)
        obtain ⟨b, hb⟩ := hne
        have hOverlap := ih (commonFactors a F) ⟨t, mem_commonFactors.2
          ⟨⟨ht.from a⟩, b, hb, ⟨ht.from b⟩⟩⟩ (by
            intro c hc
            obtain ⟨⟨ac⟩, b, hb, ⟨bc⟩⟩ := mem_commonFactors.1 hc
            have hac := DegeneracyFactorization.dim_le_of_hom ac
            have hbc := DegeneracyFactorization.dim_le_of_hom bc
            by_contra! h
            have hbd := hFDim b hb
            have ea : a = c := DegeneracyFactorization.eq_of_hom_of_dim_eq ac (by omega)
            have eb : b = c := DegeneracyFactorization.eq_of_hom_of_dim_eq bc (by omega)
            exact ha (ea.trans eb.symm ▸ hb))
        rw [← range_inf_factorLinkUnion] at hOverlap
        let R := SSet.Subcomplex.range (degenerationLinkMap i a)
        let U := factorLinkUnion i F
        have pushout : SSet.Subcomplex.BicartSq (R ⊓ U) R U (R ⊔ U) := ⟨rfl, rfl⟩
        have hf : SSet.categoricalEquivalences (SSet.Subcomplex.homOfLE pushout.le₁₂) :=
          SSet.categoricalEquivalences.of_postcomp _ R.ι hNew (by
            rw [SSet.Subcomplex.homOfLE_ι]
            exact hOverlap)
        have hg := SSet.categoricalEquivalences_of_isPushout_of_mono pushout.isPushout hf
        have hUnion : SSet.categoricalEquivalences (R ⊔ U).ι :=
          SSet.categoricalEquivalences.of_precomp _ _ hg (by
            rw [SSet.Subcomplex.homOfLE_ι]
            exact hOld)
        rw [factorLinkUnion, Finset.iSup_insert]
        exact hUnion
      · have hEmpty : F = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
        subst F
        have hBot : factorLinkUnion i (∅ : Finset (DegeneracyFactorization σ)) = ⊥ :=
          eq_bot_iff.2 (iSup₂_le fun q hq ↦ (Finset.notMem_empty q hq).elim)
        rw [factorLinkUnion, Finset.iSup_insert]
        change SSet.categoricalEquivalences
          (SSet.Subcomplex.range (degenerationLinkMap i a) ⊔ factorLinkUnion i ∅).ι
        rw [hBot, sup_bot_eq]
        exact categoricalEquivalences_degenerationLinkRange_ι i a

/-- For every degenerate simplex in a quasicategory, the subcomplex of
properly factored join probes is categorically equivalent to the full
relative link. -/
theorem categoricalEquivalences_degenerateLink_ι [B.Quasicategory] (i : A ⟶ B)
    (hσ : SSet.yonedaEquiv σ ∈ B.degenerate n) :
    SSet.categoricalEquivalences (degenerateLink i σ).ι := by
  classical
  let := Fintype.ofFinite (DegeneracyFactorization σ)
  let : Nonempty (DegeneracyFactorization σ) := DegeneracyFactorization.nonempty_iff.2 hσ
  have hUnion : factorLinkUnion i (Finset.univ : Finset (DegeneracyFactorization σ)) =
      degenerateLink i σ := by
    simp only [factorLinkUnion, Finset.mem_univ, iSup_pos, degenerateLink]
  rw [← hUnion]
  exact categoricalEquivalences_factorLinkUnion_ι i n Finset.univ Finset.univ_nonempty
    (fun a _ ↦ a.proper)

/-- The union of the full link joined with the boundary of the simplex
and the degenerate link joined with the whole simplex. -/
@[expose] def degenerateLinkJoinedBoundary (i : A ⟶ B) (σ : (Δ[n] : SSet.{u}) ⟶ B) :
    (simplicialJoin (relativeLink i σ) Δ[n]).Subcomplex :=
  SSet.Subcomplex.range
      (simplicialJoinBifunctor.map ((degenerateLink i σ).ι ×ₘ 𝟙 (Δ[n] : SSet.{u}))) ⊔
    SSet.Subcomplex.range
      (simplicialJoinBifunctor.map (𝟙 (relativeLink i σ) ×ₘ (SSet.boundary n).ι))

/-- The joined boundary used in the degenerate successor of HTT 4.3.2.13
is categorically equivalent to the full joined link. -/
theorem categoricalEquivalences_degenerateLinkJoinedBoundary_ι [B.Quasicategory] (i : A ⟶ B)
    (hσ : SSet.yonedaEquiv σ ∈ B.degenerate n) :
    SSet.categoricalEquivalences (degenerateLinkJoinedBoundary i σ).ι := by
  let k := (degenerateLink i σ).ι
  let j := (SSet.boundary n).ι
  let : Mono k := inferInstanceAs (Mono (degenerateLink i σ).ι)
  let : Mono j := inferInstanceAs (Mono (SSet.boundary n).ι)
  have h := simplicialJoin_isPushout k j (Q := degenerateLinkJoinedBoundary i σ) rfl
  have hk : SSet.categoricalEquivalences k := categoricalEquivalences_degenerateLink_ι i hσ
  have hg := categoricalEquivalences_simplicialJoin_map hk
    (SSet.categoricalEquivalences.id_mem ((SSet.boundary n : SSet.{u})))
  let : Mono (simplicialJoinBifunctor.map (𝟙 (degenerateLink i σ).toSSet ×ₘ j)) :=
    simplicialJoin_map_mono _ _
  have hPush := SSet.categoricalEquivalences_of_isPushout_of_mono h.flip hg
  refine SSet.categoricalEquivalences.of_precomp _ _ hPush ?_
  rw [SSet.Subcomplex.lift_ι]
  exact categoricalEquivalences_simplicialJoin_map hk
    (SSet.categoricalEquivalences.id_mem (Δ[n] : SSet.{u}))

end DegeneratePart

end

end HigherToposTheory.PointwiseKanExtension

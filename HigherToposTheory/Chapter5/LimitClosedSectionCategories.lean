module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter4.RelativeColimitEdgeTransport
public import HigherToposTheory.Chapter4.SectionSpaceGluing
public import HigherToposTheory.Chapter5.CocartesianSectionPullback
public import HigherToposTheory.Chapter5.CocartesianSectionTriangleEvaluation
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.EdgeFunctorAdjoints
import all LeanFormalizations.Quasicategories.CofinalComposition
import all LeanFormalizations.Quasicategories.CocartesianSectionEvaluation
import all HigherToposTheory.Chapter5.FullFactorizationSystem
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.CocartesianTriangleCancellation
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations

/-!
# Sections of locally coCartesian fibrations in limit-closed subcategories of `Ĉat∞`

[HTT Proposition 5.4.7.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=470)
(April 2017, printed pp. 452–453). Let `C ⊆ Ĉat∞` be a subcategory such that

* (a) `C` admits small limits and the inclusion `C ⊆ Ĉat∞` preserves them,
* (b) `Fun(Δ¹, X)` belongs to `C` whenever `X` does,
* (c) a functor `X ⟶ Fun(Δ¹, Y)` between objects of `C` is a morphism of `C` if and only if
  both evaluations `X ⟶ Y` are.

For a categorical and locally coCartesian fibration `p : X ⟶ S` over a small `S` whose fibers
and associated functors lie in `C`, and a set `E` of edges of `S`, the full subcategory
`Y ⊆ Map_S(S, X)` of sections carrying the edges in `E` to locally coCartesian edges belongs
to `C`, and a functor `Z ⟶ Y` from an object of `C` is a morphism of `C` if and only if its
composites with all the evaluations `Y ⟶ X_s` are.

## The Lean presentation of `C`

`LimitClosedCatSubcategory` presents `C` on quasicategories in `SSet.{v}`. Objects and
morphisms are predicates `Obj` and `Mor`, closed under identities and composition.

* Condition (a) enters through the strict models of the small limits used by the proof:
  products indexed by `u`-small types, pullbacks along categorical fibrations between
  quasicategories, and limits of towers of categorical fibrations between quasicategories.
  Each of these strict limits is a homotopy limit in the Joyal model structure, hence a limit
  in `Ĉat∞` (HTT Theorem 4.2.4.1 and Corollary 4.2.4.8). For each of them the field asks that
  the limit belongs to `C`, that the projections are morphisms of `C`, and that a functor from
  an object of `C` into the limit is a morphism of `C` if and only if its composites with the
  projections are. This is what (a) says about them, so the fields follow from (a).
* `C` is replete. Its objects are closed under categorical equivalence, and categorical
  equivalences between objects of `C` are morphisms of `C`. The printed statement needs this.
  Without it, `C` may contain a limit of the diagram of the proof without containing the
  particular quasicategory `Y`, so that `Y ∉ C`. This is the same correction as the repleteness
  hypothesis of HTT Proposition 5.4.7.10.
* Conditions (b) and (c) are stated for the internal hom `(ihom Δ[1]).obj X` and the
  evaluations `arrowEvaluation v` at the two vertices `v : Δ[0] ⟶ Δ[1]`.

## Fibers

The fiber over a vertex `s` of `S` is the section space `vertexSections p s = Map_S(Δ⁰, X)` over
the vertex `s : Δ⁰ ⟶ S`. It is canonically isomorphic to the strict fiber `X ×_S {s}`. The
evaluation of a family of sections at a vertex `t` of its shape is the restriction
`sectionVertexEvaluation p g t`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Restriction of sections is a categorical fibration -/

section Restriction

variable {A B X Y : SSet.{v}}

/-- The Leibniz cotensor of a monomorphism with a categorical fibration is a categorical
fibration: the Joyal model structure is Cartesian. -/
theorem categoricalFibrations_pullbackObjObjπ {i : A ⟶ B} [Mono i] {p : X ⟶ Y}
    (hp : categoricalFibrations p) (sq : internalHom.PullbackObjObj i p) :
    categoricalFibrations sq.π := by
  intro K L j hj
  let : Mono j := hj.1
  let prod := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff prod sq]
  exact hp prod.ι (categoricalAnodyneExtensions_pushoutObjObjι prod (.inr hj.2))

/-- Restriction of sections of a categorical fibration along a monomorphism of shapes is a
categorical fibration. -/
theorem categoricalFibrations_sectionSpaceRestrictTo {p : X ⟶ Y} (hp : categoricalFibrations p)
    (k : A ⟶ B) [Mono k] {g : B ⟶ Y} {g' : A ⟶ Y} (h : k ≫ g = g') :
    categoricalFibrations (sectionSpaceRestrictTo p k h) := by
  subst h
  obtain ⟨_, -, -, hpb⟩ := isPullback_sectionSpaceRestriction k p g
    (Functor.PullbackObjObj.ofHasPullback internalHom k p)
  exact categoricalFibrations.of_isPullback hpb (categoricalFibrations_pullbackObjObjπ hp _)

end Restriction

/-! ### Fibers and evaluations -/

section Evaluation

variable {T X S : SSet.{v}}

/-- The fiber `Map_S(Δ⁰, X) ≅ X ×_S {s}` of `p` over a vertex `s`. -/
abbrev vertexSections (p : X ⟶ S) (s : S _⦋0⦌) : SSet.{v} :=
  sectionSpace p (yonedaEquiv.symm s)

theorem yonedaEquiv_symm_comp_vertex (g : T ⟶ S) (t : T _⦋0⦌) :
    yonedaEquiv.symm t ≫ g = yonedaEquiv.symm (g.app _ t) :=
  yonedaEquiv_symm_comp t g

/-- Evaluation of a family of sections at a vertex `t` of its shape. -/
def sectionVertexEvaluation (p : X ⟶ S) (g : T ⟶ S) (t : T _⦋0⦌) :
    sectionSpace p g ⟶ vertexSections p (g.app _ t) :=
  sectionSpaceRestrictTo p (yonedaEquiv.symm t) (yonedaEquiv_symm_comp_vertex g t)

/-- Evaluation after restriction along `k` is evaluation at the image vertex. -/
theorem sectionSpaceRestriction_sectionVertexEvaluation (p : X ⟶ S) {A : SSet.{v}} (g : T ⟶ S)
    (k : A ⟶ T) (a : A _⦋0⦌) :
    sectionSpaceRestriction k p g ≫ sectionVertexEvaluation p (k ≫ g) a =
      sectionVertexEvaluation p g (k.app _ a) := by
  rw [← sectionSpaceRestrictTo_rfl, sectionVertexEvaluation, sectionVertexEvaluation,
    sectionSpaceRestrictTo_comp]
  exact sectionSpaceRestrictTo_congr p (yonedaEquiv_symm_comp a k) _ _

/-- `sectionSpaceRestriction_sectionVertexEvaluation` with an explicit identification of the
restricted base diagram. -/
theorem sectionSpaceRestrictTo_sectionVertexEvaluation (p : X ⟶ S) {A : SSet.{v}} {g : T ⟶ S}
    {g' : A ⟶ S} (k : A ⟶ T) (h : k ≫ g = g') (a : A _⦋0⦌) :
    sectionSpaceRestrictTo p k h ≫ sectionVertexEvaluation p g' a =
      sectionVertexEvaluation p g (k.app _ a) ≫ eqToHom (by subst h; rfl) := by
  subst h
  rw [eqToHom_refl, Category.comp_id, sectionSpaceRestrictTo_rfl]
  exact sectionSpaceRestriction_sectionVertexEvaluation p g k a

end Evaluation

/-- Every vertex of a pushout of simplicial sets comes from one of the two pieces. -/
theorem isPushout_vertex_cases {A B T T' : SSet.{v}} {a : A ⟶ T} {i : A ⟶ B} {j : T ⟶ T'}
    {b : B ⟶ T'} (h : IsPushout a i j b) (x : T' _⦋0⦌) :
    (∃ t, j.app _ t = x) ∨ ∃ y, b.app _ y = x := by
  have hc := (h.map ((evaluation SimplexCategoryᵒᵖ (Type v)).obj (op ⦋0⦌))).isColimit
  obtain ⟨k, y, hy⟩ := Types.jointly_surjective_of_isColimit hc x
  rcases k with (_ | (_ | _))
  · left
    refine ⟨a.app _ y, ?_⟩
    rw [← hy]
    rfl
  · exact .inl ⟨y, hy⟩
  · exact .inr ⟨y, hy⟩

/-! ### Subcategories of `Ĉat∞` closed under small limits -/

/-- Evaluation `Fun(Δ¹, Y) ⟶ Fun(Δ⁰, Y) ≅ Y` at a vertex `v` of `Δ¹`. -/
abbrev arrowEvaluation (v : (Δ[0] : SSet.{v}) ⟶ Δ[1]) (Y : SSet.{v}) :
    (ihom (Δ[1] : SSet.{v})).obj Y ⟶ Y :=
  (pre v).app Y ≫ pointCotensorNatIso.hom.app Y

/-- A replete subcategory `C` of `Ĉat∞` satisfying conditions (a), (b) and (c) of
[HTT Proposition 5.4.7.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=470), presented
on quasicategories in `SSet.{v}`. Small means `u`-small. Condition (a) is recorded through the
strict models of the small limits used by the proof; see the module documentation. -/
structure LimitClosedCatSubcategory where
  /-- The objects of `C`. -/
  Obj : SSet.{v} → Prop
  /-- The morphisms of `C`. -/
  Mor : ∀ {X Y : SSet.{v}}, (X ⟶ Y) → Prop
  quasicategory_of_obj : ∀ {X : SSet.{v}}, Obj X → X.Quasicategory
  mor_id : ∀ {X : SSet.{v}}, Obj X → Mor (𝟙 X)
  mor_comp : ∀ {X Y Z : SSet.{v}} {f : X ⟶ Y} {g : Y ⟶ Z}, Mor f → Mor g → Mor (f ≫ g)
  /-- Repleteness on objects. -/
  obj_of_categoricalEquivalence : ∀ {X Y : SSet.{v}} (f : X ⟶ Y), Obj X → Y.Quasicategory →
    categoricalEquivalences f → Obj Y
  /-- Repleteness on morphisms. -/
  mor_of_categoricalEquivalence : ∀ {X Y : SSet.{v}} (f : X ⟶ Y), Obj X → Obj Y →
    categoricalEquivalences f → Mor f
  /-- Morphisms of a subcategory of `Ĉat∞` are closed under natural equivalence. -/
  mor_congr : ∀ {X Y : SSet.{v}} {f g : X ⟶ Y}, functionSpaceIsoClass f = functionSpaceIsoClass g →
    Mor f → Mor g
  /-- (a) for `u`-small products. -/
  product : ∀ {I : Type v} [Small.{u} I] {D : I → SSet.{v}} {c : Fan D}, IsLimit c →
    (∀ i, Obj (D i)) →
      Obj c.pt ∧ (∀ i, Mor (c.proj i)) ∧
        ∀ {Z : SSet.{v}}, Obj Z → ∀ f : Z ⟶ c.pt, Mor f ↔ ∀ i, Mor (f ≫ c.proj i)
  /-- (a) for pullbacks along categorical fibrations. -/
  pullback : ∀ {P A B Q : SSet.{v}} {fst : P ⟶ A} {snd : P ⟶ B} {f : A ⟶ Q} {g : B ⟶ Q},
    IsPullback fst snd f g → categoricalFibrations g → Obj A → Obj B → Obj Q → Mor f → Mor g →
      Obj P ∧ Mor fst ∧ Mor snd ∧
        ∀ {Z : SSet.{v}}, Obj Z → ∀ h : Z ⟶ P, Mor h ↔ Mor (h ≫ fst) ∧ Mor (h ≫ snd)
  /-- (a) for towers of categorical fibrations. -/
  tower : ∀ {F : ℕᵒᵖ ⥤ SSet.{v}} {c : Cone F}, IsLimit c → (∀ n, Obj (F.obj (op n))) →
    (∀ n, categoricalFibrations (F.map (homOfLE (Nat.le_succ n)).op)) →
    (∀ n, Mor (F.map (homOfLE (Nat.le_succ n)).op)) →
      Obj c.pt ∧ (∀ n, Mor (c.π.app (op n))) ∧
        ∀ {Z : SSet.{v}}, Obj Z → ∀ h : Z ⟶ c.pt, Mor h ↔ ∀ n, Mor (h ≫ c.π.app (op n))
  /-- (b) -/
  obj_arrow : ∀ {X : SSet.{v}}, Obj X → Obj ((ihom (Δ[1] : SSet.{v})).obj X)
  /-- (c) -/
  mor_arrow_iff : ∀ {X Y : SSet.{v}}, Obj X → Obj Y → ∀ f : X ⟶ (ihom (Δ[1] : SSet.{v})).obj Y,
    Mor f ↔ ∀ v : (Δ[0] : SSet.{v}) ⟶ Δ[1], Mor (f ≫ arrowEvaluation v Y)

namespace LimitClosedCatSubcategory

variable (C : LimitClosedCatSubcategory.{u, v})

/-- An isomorphism out of an object of `C` lands in `C` and is a morphism of `C`. -/
theorem obj_of_iso {X Y : SSet.{v}} (e : X ≅ Y) (hX : C.Obj X) : C.Obj Y := by
  let := C.quasicategory_of_obj hX
  have : Y.Quasicategory := by
    refine (quasicategory_iff_categoricalFibrations_terminal_from Y).2 ?_
    rw [show terminal.from Y = e.inv ≫ terminal.from X from Subsingleton.elim _ _]
    exact categoricalFibrations.comp_mem _ _ (categoricalFibrations.of_isIso _)
      ((quasicategory_iff_categoricalFibrations_terminal_from X).1 inferInstance)
  exact C.obj_of_categoricalEquivalence e.hom hX inferInstance
    (categoricalEquivalences.of_isIso _)

theorem mor_of_iso {X Y : SSet.{v}} (e : X ≅ Y) (hX : C.Obj X) : C.Mor e.hom :=
  C.mor_of_categoricalEquivalence e.hom hX (C.obj_of_iso e hX) (categoricalEquivalences.of_isIso _)

theorem mor_eqToHom {X Y : SSet.{v}} (h : X = Y) (hX : C.Obj X) : C.Mor (eqToHom h) := by
  subst h
  exact C.mor_id hX

/-- The family of sections of `p` over `g` belongs to `C`, and a functor from an object of `C`
into it is a morphism of `C` if and only if all its vertex evaluations are. -/
def SectionsIn {X S T : SSet.{v}} (p : X ⟶ S) (g : T ⟶ S) : Prop :=
  C.Obj (sectionSpace p g) ∧
    ∀ {Z : SSet.{v}}, C.Obj Z → ∀ f : Z ⟶ sectionSpace p g,
      C.Mor f ↔ ∀ t : T _⦋0⦌, C.Mor (f ≫ sectionVertexEvaluation p g t)

variable {C}

/-- The vertex evaluations of a family in `C` are morphisms of `C`. -/
theorem SectionsIn.mor_sectionVertexEvaluation {X S T : SSet.{v}} {p : X ⟶ S} {g : T ⟶ S}
    (h : C.SectionsIn p g) (t : T _⦋0⦌) : C.Mor (sectionVertexEvaluation p g t) := by
  have := ((h.2 h.1 (𝟙 _)).1 (C.mor_id h.1)) t
  rwa [Category.id_comp] at this

variable (C)

theorem mor_comp_eqToHom_iff {X S : SSet.{v}} {p : X ⟶ S}
    (hfib : ∀ s, C.Obj (vertexSections p s)) {Z : SSet.{v}} {s s' : S _⦋0⦌}
    (φ : Z ⟶ vertexSections p s) (e : vertexSections p s = vertexSections p s') :
    C.Mor (φ ≫ eqToHom e) ↔ C.Mor φ := by
  refine ⟨fun hφ ↦ ?_, fun hφ ↦ C.mor_comp hφ (C.mor_eqToHom e (hfib s))⟩
  have := C.mor_comp hφ (C.mor_eqToHom e.symm (hfib s'))
  rwa [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at this

/-- A categorical equivalence `r : M ⟶ N` between objects of `C` detects morphisms of `C`. -/
theorem mor_iff_comp_of_categoricalEquivalence {M N : SSet.{v}} (r : M ⟶ N) (hM : C.Obj M)
    (hN : C.Obj N) (hr : categoricalEquivalences r) {Z : SSet.{v}} (f : Z ⟶ M) :
    C.Mor f ↔ C.Mor (f ≫ r) := by
  refine ⟨fun hf ↦ C.mor_comp hf (C.mor_of_categoricalEquivalence r hM hN hr), fun hf ↦ ?_⟩
  let := C.quasicategory_of_obj hM
  let := C.quasicategory_of_obj hN
  obtain ⟨s, hrs, hsr⟩ := (categoricalEquivalences_iff_exists_inverse r).1 hr
  have hs : categoricalEquivalences s :=
    (categoricalEquivalences_iff_exists_inverse s).2 ⟨r, hsr, hrs⟩
  have h := C.mor_comp hf (C.mor_of_categoricalEquivalence s hN hM hs)
  refine C.mor_congr ?_ h
  rw [Category.assoc, ← pre_functionSpaceIsoClass, hrs, pre_functionSpaceIsoClass,
    Category.comp_id]

/-- An object of `C` equivalent to `M` through `r : M ⟶ N` with `M` a quasicategory. -/
theorem obj_of_categoricalEquivalence_source {M N : SSet.{v}} [M.Quasicategory] (r : M ⟶ N)
    (hN : C.Obj N) (hr : categoricalEquivalences r) : C.Obj M := by
  let := C.quasicategory_of_obj hN
  obtain ⟨s, hrs, hsr⟩ := (categoricalEquivalences_iff_exists_inverse r).1 hr
  exact C.obj_of_categoricalEquivalence s hN inferInstance
    ((categoricalEquivalences_iff_exists_inverse s).2 ⟨r, hsr, hrs⟩)

variable {C}

/-- **Pushout step.** Sections over a pushout `T ⊔_A B` along a monomorphism `A ⟶ B` lie in
`C` when the sections over `T`, `B` and `A` do. -/
theorem SectionsIn.of_isPushout {X S A B T T' : SSet.{v}} {p : X ⟶ S}
    (hp : categoricalFibrations p) (hfib : ∀ s, C.Obj (vertexSections p s))
    {a : A ⟶ T} {i : A ⟶ B} {j : T ⟶ T'} {b : B ⟶ T'} (h : IsPushout a i j b) [Mono i]
    (g : T' ⟶ S) (hT : C.SectionsIn p (j ≫ g)) (hB : C.SectionsIn p (b ≫ g))
    (hA : C.SectionsIn p (a ≫ j ≫ g)) : C.SectionsIn p g := by
  have hi : i ≫ b ≫ g = a ≫ j ≫ g := by rw [← Category.assoc, ← h.w, Category.assoc]
  have sq := isPullback_sectionSpaceRestrictTo_of_isPushout h p (g := g) (gT := j ≫ g)
    (gB := b ≫ g) (gA := a ≫ j ≫ g) rfl rfl rfl hi
  have hMa : C.Mor (sectionSpaceRestrictTo p a (rfl : a ≫ j ≫ g = a ≫ j ≫ g)) := by
    rw [hA.2 hT.1]
    intro x
    rw [sectionSpaceRestrictTo_sectionVertexEvaluation, C.mor_comp_eqToHom_iff hfib]
    exact hT.mor_sectionVertexEvaluation _
  have hMi : C.Mor (sectionSpaceRestrictTo p i hi) := by
    rw [hA.2 hB.1]
    intro x
    rw [sectionSpaceRestrictTo_sectionVertexEvaluation, C.mor_comp_eqToHom_iff hfib]
    exact hB.mor_sectionVertexEvaluation _
  obtain ⟨hP, -, -, hdet⟩ := C.pullback sq (categoricalFibrations_sectionSpaceRestrictTo hp i hi)
    hT.1 hB.1 hA.1 hMa hMi
  refine ⟨hP, fun hZ f ↦ ?_⟩
  rw [hdet hZ, hT.2 hZ, hB.2 hZ]
  simp only [Category.assoc, sectionSpaceRestrictTo_sectionVertexEvaluation]
  refine ⟨fun ⟨h₁, h₂⟩ x ↦ ?_, fun hx ↦ ⟨fun t ↦ hx _, fun y ↦ hx _⟩⟩
  obtain ⟨t, rfl⟩ | ⟨y, rfl⟩ := isPushout_vertex_cases h x
  exacts [h₁ t, h₂ y]

/-- **Equivalence step.** If restriction along `k : A ⟶ T` is a trivial Kan fibration of
section spaces and every vertex of `T` comes from `A`, then sections over `T` lie in `C` when
those over `A` do. -/
theorem SectionsIn.of_restriction_trivialKanFibration {X S A T : SSet.{v}} {p : X ⟶ S}
    (k : A ⟶ T) (g : T ⟶ S) (hk : trivialKanFibrations (sectionSpaceRestriction k p g))
    (hsurj : Function.Surjective (k.app (op ⦋0⦌))) (hA : C.SectionsIn p (k ≫ g)) :
    C.SectionsIn p g := by
  let := C.quasicategory_of_obj hA.1
  rw [trivialKanFibrations_eq_rlp_monomorphisms, ← categoricalFibrations_inf_categoricalEquivalences]
    at hk
  let : InnerFibration (sectionSpaceRestriction k p g) :=
    ((quasicategoryIsofibrations_iff _).1
      ((categoricalFibrations_iff_quasicategoryIsofibrations _).1 hk.1)).1
  let : (sectionSpace p g).Quasicategory := quasicategory_of_innerFibration (sectionSpaceRestriction k p g)
  have hT : C.Obj (sectionSpace p g) :=
    C.obj_of_categoricalEquivalence_source _ hA.1 hk.2
  refine ⟨hT, fun hZ f ↦ ?_⟩
  rw [C.mor_iff_comp_of_categoricalEquivalence _ hT hA.1 hk.2, hA.2 hZ]
  simp only [Category.assoc, sectionSpaceRestriction_sectionVertexEvaluation]
  refine ⟨fun h x ↦ ?_, fun h a ↦ h _⟩
  obtain ⟨a, rfl⟩ := hsurj x
  exact h a

/-- Sections over isomorphic shapes. -/
theorem SectionsIn.of_iso {X S T T' : SSet.{v}} {p : X ⟶ S} (e : T ≅ T') (g : T' ⟶ S)
    (h : C.SectionsIn p (e.hom ≫ g)) : C.SectionsIn p g := by
  refine h.of_restriction_trivialKanFibration e.hom g ?_ ?_
  · have : IsIso (sectionSpaceRestriction e.hom p g) := by
      refine ⟨sectionSpaceRestrictTo p e.inv (by simp), ?_, ?_⟩
      · rw [← sectionSpaceRestrictTo_rfl, sectionSpaceRestrictTo_comp]
        exact (sectionSpaceRestrictTo_congr p e.inv_hom_id _ (Category.id_comp g)).trans
          (sectionSpaceRestrictTo_id p g _)
      · rw [← sectionSpaceRestrictTo_rfl, sectionSpaceRestrictTo_comp]
        exact (sectionSpaceRestrictTo_congr p e.hom_inv_id _ (Category.id_comp _)).trans
          (sectionSpaceRestrictTo_id p _ _)
    exact trivialKanFibrations.of_isIso _
  · intro x
    exact ⟨e.inv.app _ x, by simp⟩

variable (C) in
/-- Sections over a vertex: the fiber. -/
theorem sectionsIn_vertex {X S : SSet.{v}} {p : X ⟶ S} (hfib : ∀ s, C.Obj (vertexSections p s))
    (σ : (Δ[0] : SSet.{v}) ⟶ S) : C.SectionsIn p σ := by
  obtain ⟨s, rfl⟩ := yonedaEquiv.symm.surjective σ
  refine ⟨hfib s, fun hZ f ↦ ?_⟩
  have key (t : (Δ[0] : SSet.{v}) _⦋0⦌) : C.Mor (f ≫ sectionVertexEvaluation p (yonedaEquiv.symm s) t) ↔
      C.Mor f := by
    have ht : yonedaEquiv.symm t = 𝟙 (Δ[0] : SSet.{v}) := stdSimplex.isTerminalObj₀.hom_ext _ _
    have hst : yonedaEquiv.symm ((yonedaEquiv.symm s).app _ t) = yonedaEquiv.symm s := by
      rw [← yonedaEquiv_symm_comp, ht, Category.id_comp]
    have he : sectionVertexEvaluation p (yonedaEquiv.symm s) t =
        eqToHom (congrArg (sectionSpace p) hst.symm) := by
      rw [sectionVertexEvaluation, sectionSpaceRestrictTo_congr p ht _ (Category.id_comp _ |>.trans hst.symm),
        sectionSpaceRestrictTo_eq, ← sectionSpaceRestrictTo_rfl, sectionSpaceRestrictTo_id,
        Category.id_comp]
    rw [he, ← Category.comp_id f, Category.assoc, Category.id_comp]
    exact C.mor_comp_eqToHom_iff hfib f _
  simp only [key]
  exact ⟨fun h _ ↦ h, fun h ↦ h (yonedaEquiv (𝟙 _))⟩

/-- **Inner horn step.** For `n ≥ 2`, sections over `Δⁿ` lie in `C` when the sections over the
inner horn `Λⁿ₁` do. -/
theorem SectionsIn.of_horn {X S : SSet.{v}} {p : X ⟶ S} (hp : categoricalFibrations p) (n : ℕ)
    (σ : (Δ[n + 2] : SSet.{v}) ⟶ S) (h : C.SectionsIn p (Λ[n + 2, 1].ι ≫ σ)) :
    C.SectionsIn p σ := by
  refine h.of_restriction_trivialKanFibration _ σ ?_ ?_
  · obtain ⟨_, -, -, hpb⟩ := isPullback_sectionSpaceRestriction Λ[n + 2, 1].ι p σ
      (Functor.PullbackObjObj.ofHasPullback internalHom Λ[n + 2, 1].ι p)
    have hi : categoricalAnodyneExtensions Λ[n + 2, 1].ι :=
      ⟨inferInstanceAs (Mono _), (innerAnodyneExtensions.horn_ι (n := n + 2) (i := 1)
        (by rw [Fin.lt_def]; simp) (by rw [Fin.lt_def]; simp)).categoricalEquivalence⟩
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact MorphismProperty.of_isPullback hpb (hi.rlp_pullbackObjObjπ hp _)
  · intro x
    refine ⟨⟨x, ?_⟩, rfl⟩
    rw [horn_obj_zero]
    trivial

/-- **Coproduct step.** Sections over a `u`-small coproduct of shapes lie in `C` when the
sections over each summand do. -/
theorem SectionsIn.of_isColimit_cofan {X S : SSet.{v}} {p : X ⟶ S}
    {I : Type v} [Small.{u} I] {T : I → SSet.{v}} {c : Cofan T} (hc : IsColimit c)
    (g : c.pt ⟶ S) (hT : ∀ i, C.SectionsIn p (c.inj i ≫ g)) : C.SectionsIn p g := by
  obtain ⟨hP, -, hdet⟩ := C.product (isLimitSectionSpaceFan hc p g) (fun i ↦ (hT i).1)
  refine ⟨hP, fun hZ f ↦ ?_⟩
  have key (i : I) : C.Mor (f ≫ sectionSpaceRestriction (c.inj i) p g) ↔
      ∀ t, C.Mor (f ≫ sectionVertexEvaluation p g ((c.inj i).app _ t)) := by
    rw [(hT i).2 hZ]
    simp only [Category.assoc, sectionSpaceRestriction_sectionVertexEvaluation]
  refine (hdet hZ f).trans ((forall_congr' key).trans ?_)
  refine ⟨fun h x ↦ ?_, fun h i t ↦ h _⟩
  have hc₀ := isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type v)).obj (op ⦋0⦌)) hc
  obtain ⟨⟨i⟩, t, rfl⟩ := Types.jointly_surjective_of_isColimit hc₀ x
  exact h i t

/-- **Tower step.** Sections over a sequential colimit of monomorphisms of shapes lie in `C`
when the sections over each stage do. -/
theorem SectionsIn.of_isColimit_nat {X S : SSet.{v}} {p : X ⟶ S}
    (hp : categoricalFibrations p) (hfib : ∀ s, C.Obj (vertexSections p s))
    {D : ℕ ⥤ SSet.{v}} [∀ n, Mono (D.map (homOfLE (Nat.le_succ n)))] {c : Cocone D}
    (hc : IsColimit c) (g : c.pt ⟶ S) (hD : ∀ n, C.SectionsIn p (c.ι.app n ≫ g)) :
    C.SectionsIn p g := by
  have hres (n : ℕ) : C.Mor ((sectionSpaceDiagram c p g).map (homOfLE (Nat.le_succ n)).op) := by
    change C.Mor (sectionSpaceRestrictTo p (D.map (homOfLE (Nat.le_succ n))) (c.w_assoc _ g))
    rw [(hD n).2 (hD (n + 1)).1]
    intro x
    rw [sectionSpaceRestrictTo_sectionVertexEvaluation, C.mor_comp_eqToHom_iff hfib]
    exact (hD (n + 1)).mor_sectionVertexEvaluation _
  obtain ⟨hP, -, hdet⟩ := C.tower (isLimitSectionSpaceCone hc p g) (fun n ↦ (hD n).1)
    (fun n ↦ categoricalFibrations_sectionSpaceRestrictTo hp (D.map (homOfLE (Nat.le_succ n)))
      (c.w_assoc _ g)) hres
  refine ⟨hP, fun hZ f ↦ ?_⟩
  have key (n : ℕ) : C.Mor (f ≫ sectionSpaceRestriction (c.ι.app n) p g) ↔
      ∀ t, C.Mor (f ≫ sectionVertexEvaluation p g ((c.ι.app n).app _ t)) := by
    rw [(hD n).2 hZ]
    simp only [Category.assoc, sectionSpaceRestriction_sectionVertexEvaluation]
  refine (hdet hZ f).trans ((forall_congr' key).trans ?_)
  refine ⟨fun h x ↦ ?_, fun h n t ↦ h _⟩
  have hc₀ := isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type v)).obj (op ⦋0⦌)) hc
  obtain ⟨n, t, rfl⟩ := Types.jointly_surjective_of_isColimit hc₀ x
  exact h n t

/-! ### Skeletal induction -/

/-- The empty cofan on the empty subcomplex is a colimit. -/
def isColimitBotCofan (T : SSet.{v}) :
    IsColimit (Cofan.mk (f := fun _ : PEmpty.{v + 1} ↦ ((⊥ : T.Subcomplex) : SSet.{v}))
      ((⊥ : T.Subcomplex) : SSet.{v}) (fun i ↦ i.elim)) :=
  Cofan.IsColimit.mk _ (fun s ↦ Subcomplex.isInitialBot.to s.pt) (fun _ i ↦ i.elim)
    (fun _ _ _ ↦ Subcomplex.isInitialBot.hom_ext _ _)

/-- Sections over the empty shape. -/
theorem sectionsIn_bot {X S T : SSet.{v}} {p : X ⟶ S} (g : ((⊥ : T.Subcomplex) : SSet.{v}) ⟶ S) :
    C.SectionsIn p g :=
  have : Small.{u} PEmpty.{v + 1} := ⟨⟨PEmpty.{u + 1}, ⟨Equiv.equivPEmpty _⟩⟩⟩
  SectionsIn.of_isColimit_cofan (I := PEmpty.{v + 1}) (isColimitBotCofan T) g
    (fun i : PEmpty.{v + 1} ↦ i.elim)

/-- The `d`-skeleton, as the stages of the relative cell complex of `∅ ⟶ T`. -/
abbrev skeletonStage (T : SSet.{v}) (d : ℕ) : T.Subcomplex :=
  skeletonOfMono (⊥ : T.Subcomplex).ι d

/-- **Skeletal step.** If sections over every `d`-simplex and over the `d`-skeleta of all small
shapes lie in `C`, so do the sections over the `(d+1)`-skeleta. -/
theorem sectionsIn_skeletonStage_succ {X S : SSet.{v}} {p : X ⟶ S}
    (hp : categoricalFibrations p) (hfib : ∀ s, C.Obj (vertexSections p s)) (d : ℕ)
    (hsimplex : ∀ σ : (Δ[d] : SSet.{v}) ⟶ S, C.SectionsIn p σ)
    (hboundary : ∀ σ : (boundary.{v} d : SSet.{v}) ⟶ S, C.SectionsIn p σ)
    (hskel : ∀ (T : SSet.{v}) [∀ n : SimplexCategoryᵒᵖ, Small.{u} (T.obj n)] (g : T ⟶ S),
      C.SectionsIn p ((skeletonStage T d).ι ≫ g))
    (T : SSet.{v}) [∀ n : SimplexCategoryᵒᵖ, Small.{u} (T.obj n)] (g : T ⟶ S) :
    C.SectionsIn p ((skeletonStage T (d + 1)).ι ≫ g) := by
  let i := (⊥ : T.Subcomplex).ι
  have : Small.{u} (relativeCellComplexOfMono.Cell i d) :=
    small_of_injective (f := fun c ↦ c.simplex) (fun c c' h ↦ relativeCellComplexOfMono.Cell.ext h)
  refine SectionsIn.of_isPushout hp hfib (relativeCellComplexOfMono.isPushout i d) _ ?_ ?_ ?_
  · rw [← Category.assoc, Subcomplex.homOfLE_ι]
    exact hskel T g
  · exact SectionsIn.of_isColimit_cofan (coproductIsCoproduct _) _ (fun _ ↦ hsimplex _)
  · exact SectionsIn.of_isColimit_cofan (coproductIsCoproduct _) _ (fun _ ↦ hboundary _)

/-- Sections over all `d`-skeleta from sections over simplices of dimension `< d` and over
boundaries of dimension `< d`. -/
theorem sectionsIn_skeletonStage {X S : SSet.{v}} {p : X ⟶ S}
    (hp : categoricalFibrations p) (hfib : ∀ s, C.Obj (vertexSections p s)) (d : ℕ)
    (hsimplex : ∀ e < d, ∀ σ : (Δ[e] : SSet.{v}) ⟶ S, C.SectionsIn p σ)
    (hboundary : ∀ e < d, ∀ σ : (boundary.{v} e : SSet.{v}) ⟶ S,
      C.SectionsIn p σ)
    (T : SSet.{v}) [∀ n : SimplexCategoryᵒᵖ, Small.{u} (T.obj n)] (g : T ⟶ S) :
    C.SectionsIn p ((skeletonStage T d).ι ≫ g) := by
  induction d generalizing T with
  | zero =>
    have h : skeletonStage T 0 = ⊥ := by simp [skeletonStage]
    refine SectionsIn.of_iso (Subcomplex.eqToIso h.symm) _ ?_
    exact sectionsIn_bot _
  | succ d ih =>
    exact sectionsIn_skeletonStage_succ hp hfib d (hsimplex d (by lia)) (hboundary d (by lia))
      (fun T _ g ↦ ih (fun e he ↦ hsimplex e (by lia)) (fun e he ↦ hboundary e (by lia)) T g) T g

/-- A shape of dimension `< d` is its own `d`-skeleton. -/
theorem SectionsIn.of_skeletonStage {X S : SSet.{v}} {p : X ⟶ S} {T : SSet.{v}} (d : ℕ)
    [T.HasDimensionLT d] (g : T ⟶ S) (h : C.SectionsIn p ((skeletonStage T d).ι ≫ g)) :
    C.SectionsIn p g := by
  have htop : skeletonStage T d = ⊤ := by
    rw [Subcomplex.eq_top_iff_of_hasDimensionLT _ d]
    intro e he x _
    rw [skeletonOfMono_obj_eq_top _ he]
    trivial
  refine SectionsIn.of_iso (Subcomplex.eqToIso htop ≪≫ Subcomplex.topIso T) g ?_
  exact h

/-- **Reduction to edges (the case `E = ∅` of HTT Proposition 5.4.7.11).** If the sections over
every edge of `S` lie in `C`, then so do the sections over every small shape. -/
theorem sectionsIn_of_edges {X S : SSet.{v}} {p : X ⟶ S}
    (hp : categoricalFibrations p) (hfib : ∀ s, C.Obj (vertexSections p s))
    (hedge : ∀ σ : (Δ[1] : SSet.{v}) ⟶ S, C.SectionsIn p σ)
    (T : SSet.{v}) [∀ n : SimplexCategoryᵒᵖ, Small.{u} (T.obj n)] (g : T ⟶ S) :
    C.SectionsIn p g := by
  have key : ∀ d, (∀ e < d, ∀ σ : (Δ[e] : SSet.{v}) ⟶ S, C.SectionsIn p σ) ∧
      ∀ e < d, ∀ σ : (boundary.{v} e : SSet.{v}) ⟶ S, C.SectionsIn p σ := by
    intro d
    induction d with
    | zero => exact ⟨fun e he ↦ absurd he (by lia), fun e he ↦ absurd he (by lia)⟩
    | succ d ih =>
      have hsk : ∀ (T : SSet.{v}) [∀ n : SimplexCategoryᵒᵖ, Small.{u} (T.obj n)] (g : T ⟶ S),
          C.SectionsIn p ((skeletonStage T d).ι ≫ g) :=
        fun T _ g ↦ sectionsIn_skeletonStage hp hfib d ih.1 ih.2 T g
      have hb : ∀ σ : (boundary.{v} d : SSet.{v}) ⟶ S, C.SectionsIn p σ :=
        fun σ ↦ SectionsIn.of_skeletonStage d σ (hsk _ σ)
      have hs : ∀ σ : (Δ[d] : SSet.{v}) ⟶ S, C.SectionsIn p σ := by
        intro σ
        match d, σ, hsk with
        | 0, σ, _ => exact sectionsIn_vertex C hfib σ
        | 1, σ, _ => exact hedge σ
        | n + 2, σ, hsk =>
          exact SectionsIn.of_horn hp n σ (SectionsIn.of_skeletonStage (n + 2) _ (hsk _ _))
      refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 he with he | rfl
        exacts [ih.1 e he, hs]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 he with he | rfl
        exacts [ih.2 e he, hb]
  have hc := (relativeCellComplex T).isColimit
  have : ∀ n, Mono ((relativeCellComplex T).F.map (homOfLE (Nat.le_succ n))) := fun n ↦ by
    exact Subcomplex.mono_homOfLE ((skeletonOfMono _).monotone (Nat.le_succ n))
  exact SectionsIn.of_isColimit_nat hp hfib hc g
    (fun n ↦ sectionsIn_skeletonStage hp hfib n (key n).1 (key n).2 T g)

end LimitClosedCatSubcategory

/-! ### The printed statement -/

section Statement

variable {X S : SSet.{v}}

/-- The section `S ⟶ X` of `p` underlying a vertex of `Map_S(S, X)`. -/
def sectionOfVertex (p : X ⟶ S) (σ : (sectionSpace p (𝟙 S)) _⦋0⦌) : S ⟶ X :=
  CartesianMonoidalCategory.lift (𝟙 S) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
    (sectionSpaceHomEquiv p (𝟙 S) Δ[0] (yonedaEquiv.symm σ)).val

theorem sectionOfVertex_comp (p : X ⟶ S) (σ : (sectionSpace p (𝟙 S)) _⦋0⦌) :
    sectionOfVertex p σ ≫ p = 𝟙 S := by
  rw [sectionOfVertex, Category.assoc, (sectionSpaceHomEquiv p (𝟙 S) Δ[0] _).property,
    Category.comp_id, CartesianMonoidalCategory.lift_fst]

/-- The edge of the pullback `Δ¹ ×_S X` traced out by a section along an edge `e` of `S`. -/
def sectionEdge (p : X ⟶ S) (σ : (sectionSpace p (𝟙 S)) _⦋0⦌) (e : (Δ[1] : SSet.{v}) ⟶ S) :
    (Δ[1] : SSet.{v}) ⟶ pullback p e :=
  pullback.lift (e ≫ sectionOfVertex p σ) (𝟙 _) (by
    rw [Category.assoc, sectionOfVertex_comp, Category.comp_id, Category.id_comp])

/-- Condition (∗) of HTT Proposition 5.4.7.11: the section carries every edge `e ∈ E` to a
`pₑ`-coCartesian edge of `Δ¹ ×_S X`. -/
def cocartesianOnEdges (p : X ⟶ S) (E : Set ((Δ[1] : SSet.{v}) ⟶ S)) :
    ObjectProperty (sectionSpace p (𝟙 S)).HomotopyCategory := fun x ↦
  ∀ e ∈ E, HigherToposTheory.IsCocartesianEdge (pullback.snd p e)
    (sectionEdge p (SSet.HomotopyCategory.objEquiv x) e)

/-- The full subcategory `Y ⊆ Map_S(S, X)` of sections satisfying (∗) for the edges in `E`. -/
abbrev edgeCocartesianSections (p : X ⟶ S) (E : Set ((Δ[1] : SSet.{v}) ⟶ S)) :
    (sectionSpace p (𝟙 S)).Subcomplex :=
  fullSubcategory _ (cocartesianOnEdges p E)

/-- The evaluation `Y ⟶ X_s` at a vertex `s` of `S`. -/
abbrev edgeCocartesianSectionsEvaluation (p : X ⟶ S) (E : Set ((Δ[1] : SSet.{v}) ⟶ S))
    (s : S _⦋0⦌) : (edgeCocartesianSections p E : SSet.{v}) ⟶ vertexSections p s :=
  (edgeCocartesianSections p E).ι ≫ sectionVertexEvaluation p (𝟙 S) s

end Statement

/-! ### Sections over an edge -/

/-- A vertex of `Δ¹` is one of its two cofaces. -/
theorem stdSimplex_one_vertex_cases (x : (Δ[0] : SSet.{v}) ⟶ Δ[1]) :
    x = stdSimplex.δ 0 ∨ x = stdSimplex.δ 1 := by
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) (stdSimplex.obj₀Equiv (yonedaEquiv x)) with h | h
  · right
    apply yonedaEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    rw [h]
    rfl
  · left
    apply yonedaEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    rw [h]
    rfl

/-- Function-space isomorphism classes are compatible with whiskering on both sides. -/
theorem functionSpaceIsoClass_whisker {Z A B W : SSet.{v}} {g g' : A ⟶ B}
    (h : functionSpaceIsoClass g = functionSpaceIsoClass g') (f : Z ⟶ A) (e : B ⟶ W) :
    functionSpaceIsoClass (f ≫ g ≫ e) = functionSpaceIsoClass (f ≫ g' ≫ e) := by
  rw [← pre_functionSpaceIsoClass f, ← pre_functionSpaceIsoClass f, ← post_functionSpaceIsoClass,
    ← post_functionSpaceIsoClass g', h]

section CocartesianClosure

open CartesianMonoidalCategory

/-- CoCartesian sections over `Δ¹` are closed under isomorphism in the section category: an
equivalence of sections is a square whose vertical edges are equivalences, and its two triangles
transport the coCartesian property from one horizontal edge to the other. -/
theorem isCocartesianEdge_sectionEdge_of_iso {M : SSet.{v}} (q : M ⟶ Δ[1]) [InnerFibration q]
    {x y : (sectionSpace q (𝟙 (Δ[1] : SSet.{v}))) _⦋0⦌}
    (i : HomotopyCategory.mk x ≅ HomotopyCategory.mk y)
    (hx : LeanFormalizations.Quasicategories.IsCocartesianEdge q
      (LeanFormalizations.Quasicategories.sectionEdge q (𝟙 _) x)) :
    LeanFormalizations.Quasicategories.IsCocartesianEdge q
      (LeanFormalizations.Quasicategories.sectionEdge q (𝟙 _) y) := by
  let : (Δ[1] : SSet.{v}).Quasicategory := quasicategory_stdSimplex 1
  let : M.Quasicategory := quasicategory_of_innerFibration q
  let : (sectionSpace q (𝟙 (Δ[1] : SSet.{v}))).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration q _
  obtain ⟨f, hf⟩ := exists_edge_of_homotopyCategory_hom i.hom
  have hI : Nonempty f.InvStruct := by
    have : IsIso (HomotopyCategory.homMk f) := by rw [hf]; exact Iso.isIso_hom i
    exact (isIso_homMk_iff_nonempty_invStruct f).1 this
  let F : (Δ[1] : SSet.{v}) ⟶ sectionSpace q (𝟙 _) := SSet.yonedaEquiv.symm f.edge
  let Φ := (sectionSpaceHomEquiv q (𝟙 _) Δ[1] F).val
  have hFx : F.app _ (stdSimplex.obj₀Equiv.symm 0) = x := by
    have h : (stdSimplex.objEquiv (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{v}) _⦋0⦌) : ⦋0⦌ ⟶ ⦋1⦌) =
        SimplexCategory.δ 1 := by decide
    rw [SSet.yonedaEquiv_symm_app, h]
    exact f.src_eq
  have hFy : F.app _ (stdSimplex.obj₀Equiv.symm 1) = y := by
    have h : (stdSimplex.objEquiv (stdSimplex.obj₀Equiv.symm (1 : Fin 2) : (Δ[1] : SSet.{v}) _⦋0⦌) : ⦋0⦌ ⟶ ⦋1⦌) =
        SimplexCategory.δ 0 := by decide
    rw [SSet.yonedaEquiv_symm_app, h]
    exact f.tgt_eq
  have ex : LeanFormalizations.Quasicategories.sectionEdge q (𝟙 _) x =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ Φ := by
    rw [← hFx, sectionEdge_vertex]
  have ey : LeanFormalizations.Quasicategories.sectionEdge q (𝟙 _) y =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ Φ := by
    rw [← hFy, sectionEdge_vertex]
  have heq (j : Fin 2) : LeanFormalizations.Quasicategories.IsCocartesianEdge q
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 _) ≫ Φ) := by
    apply isCocartesianEdge_of_invStruct
    let ev := edgeSectionEvaluation q (𝟙 _) j.rev ≫ pullback.fst _ _
    refine ⟨(hI.some.map ev).ofEq ?_⟩
    have hfe : f.edge = SSet.yonedaEquiv F := (Equiv.apply_symm_apply _ _).symm
    rw [Edge.map_edge, hfe, ← SSet.yonedaEquiv_comp]
    congr 1
    have h := edgeSectionEvaluation_fst_eq_family q (𝟙 _) j.rev F
    rw [h, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, stdSimplex_δ_rev,
        SSet.comp_const]
    · rw [Category.assoc, whiskerRight_snd, lift_snd, lift_snd]
  have face (k : Fin 3) (a b : Fin 2) (u w : (Δ[1] : SSet.{v}) ⟶ Δ[1])
      (hu : stdSimplex.δ k ≫ stdSimplex.σ a = u) (hw : stdSimplex.δ k ≫ stdSimplex.σ b = w) :
      stdSimplex.δ k ≫ lift (stdSimplex.σ a) (stdSimplex.σ b) ≫ Φ = lift u w ≫ Φ := by
    rw [← Category.assoc, comp_lift, hu, hw]
  have e (k : Fin 3) (a : Fin 2) (u : (Δ[1] : SSet.{v}) ⟶ Δ[1])
      (h : SSet.yonedaEquiv (stdSimplex.δ k ≫ stdSimplex.σ a) = SSet.yonedaEquiv u) :
      stdSimplex.δ k ≫ stdSimplex.σ a = u := SSet.yonedaEquiv.injective h
  let v0 : (Δ[1] : SSet.{v}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  let v1 : (Δ[1] : SSet.{v}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 1)
  have h21 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{v}) :=
    e _ _ _ (by apply stdSimplex.ext; intro i; fin_cases i <;> rfl)
  have h20 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = v0 :=
    e _ _ _ (by apply stdSimplex.ext; intro i; fin_cases i <;> rfl)
  have h01 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = v1 :=
    e _ _ _ (by apply stdSimplex.ext; intro i; fin_cases i <;> rfl)
  have h00 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{v}) :=
    e _ _ _ (by apply stdSimplex.ext; intro i; fin_cases i <;> rfl)
  have h11 : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{v}) :=
    e _ _ _ (by apply stdSimplex.ext; intro i; fin_cases i <;> rfl)
  have h10 : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{v}) :=
    e _ _ _ (by apply stdSimplex.ext; intro i; fin_cases i <;> rfl)
  have hdiag := (isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first q
    (lift (stdSimplex.σ 1) (stdSimplex.σ 0) ≫ Φ)
    (by rw [face 2 1 0 _ _ h21 h20, ← ex]; exact hx)).1
    (by rw [face 0 1 0 _ _ h01 h00]; exact heq 1)
  rw [face 1 1 0 _ _ h11 h10] at hdiag
  have h := (isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first q
    (lift (stdSimplex.σ 0) (stdSimplex.σ 1) ≫ Φ)
    (by rw [face 2 0 1 _ _ h20 h21]; exact heq 0)).2
    (by rw [face 1 0 1 _ _ h10 h11]; exact hdiag)
  rw [face 0 0 1 _ _ h00 h01, ← ey] at h
  exact h

/-- The inclusion of the coCartesian sections over `Δ¹` is a categorical fibration. -/
theorem categoricalFibrations_cocartesianEdgeSections_ι {M : SSet.{v}} (q : M ⟶ Δ[1])
    [InnerFibration q] : categoricalFibrations (cocartesianEdgeSections q (𝟙 Δ[1])).ι := by
  let : (Δ[1] : SSet.{v}).Quasicategory := quasicategory_stdSimplex 1
  let : M.Quasicategory := quasicategory_of_innerFibration q
  let : (sectionSpace q (𝟙 (Δ[1] : SSet.{v}))).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration q _
  let P : ObjectProperty (sectionSpace q (𝟙 (Δ[1] : SSet.{v}))).HomotopyCategory := fun w ↦
    LeanFormalizations.Quasicategories.IsCocartesianEdge q
      (LeanFormalizations.Quasicategories.sectionEdge q (𝟙 _) (HomotopyCategory.objEquiv w))
  have hP : cocartesianEdgeSections q (𝟙 Δ[1]) = fullSubcategory _ P := rfl
  rw [hP]
  refine categoricalFibrations_fullSubcategory P (fun {v w} i hv ↦ ?_)
  induction v
  induction w
  exact isCocartesianEdge_sectionEdge_of_iso q i hv

end CocartesianClosure

namespace LimitClosedCatSubcategory

variable (C : LimitClosedCatSubcategory.{u, v})

/-- Composing with an isomorphism out of an object of `C` does not change membership in `C`. -/
theorem mor_comp_iso_iff {Z A B : SSet.{v}} (e : A ≅ B) (hA : C.Obj A) (f : Z ⟶ A) :
    C.Mor (f ≫ e.hom) ↔ C.Mor f := by
  refine ⟨fun h ↦ ?_, fun h ↦ C.mor_comp h (C.mor_of_iso e hA)⟩
  have := C.mor_comp h (C.mor_of_iso e.symm (C.obj_of_iso e hA))
  rwa [Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id] at this

theorem mor_comp_isIso_iff {Z A B : SSet.{v}} (g : A ⟶ B) [IsIso g] (hA : C.Obj A) (f : Z ⟶ A) :
    C.Mor (f ≫ g) ↔ C.Mor f :=
  C.mor_comp_iso_iff (asIso g) hA f

/-- Every section space over a vertex is a fiber, hence in `C`. -/
theorem obj_sectionSpace_vertex {X S : SSet.{v}} {p : X ⟶ S}
    (hfib : ∀ s, C.Obj (vertexSections p s)) (a : (Δ[0] : SSet.{v}) ⟶ S) :
    C.Obj (sectionSpace p a) := by
  obtain ⟨s, rfl⟩ := yonedaEquiv.symm.surjective a
  exact hfib s

/-- Restriction to a vertex, with or without the identification of base diagrams. -/
theorem mor_comp_sectionSpaceRestrictTo_iff {X S T Z : SSet.{v}} {p : X ⟶ S}
    (hfib : ∀ s, C.Obj (vertexSections p s)) (k : (Δ[0] : SSet.{v}) ⟶ T) {g : T ⟶ S}
    {g' : (Δ[0] : SSet.{v}) ⟶ S} (h : k ≫ g = g') (f : Z ⟶ sectionSpace p g) :
    C.Mor (f ≫ sectionSpaceRestrictTo p k h) ↔ C.Mor (f ≫ sectionSpaceRestriction k p g) := by
  rw [sectionSpaceRestrictTo_eq, ← Category.assoc]
  exact C.mor_comp_isIso_iff _ (C.obj_sectionSpace_vertex hfib _) _

/-- **The edge case over `Δ¹` (HTT Lemma 5.4.7.15 applied in `C`).** For a coCartesian fibration
`q : M ⟶ Δ¹` whose fibers lie in `C` and whose associated functors are morphisms of `C`, the
sections lie in `C`, and a functor into them from an object of `C` is a morphism of `C` if and
only if its two endpoint evaluations are. -/
theorem correspondenceSections_mem (C : LimitClosedCatSubcategory.{u, v}) {M : SSet.{v}}
    (q : M ⟶ Δ[1]) (hq : IsCocartesianFibration q) (h₀ : C.Obj (correspondenceFiber q 0))
    (h₁ : C.Obj (correspondenceFiber q 1))
    (hF : ∀ F : correspondenceFiber q 0 ⟶ correspondenceFiber q 1,
      (strictSectionIntervalCorrespondence q).IsAssociatedLeft F → C.Mor F) :
    C.Obj (correspondenceSections q) ∧
      ∀ {Z : SSet.{v}}, C.Obj Z → ∀ f : Z ⟶ correspondenceSections q,
        C.Mor f ↔ ∀ i : Fin 2, C.Mor (f ≫ correspondenceEvaluation q i) := by
  let := C.quasicategory_of_obj h₁
  obtain ⟨F, hFa⟩ := (strictSectionIntervalCorrespondence q).exists_isAssociatedLeft hq
  obtain ⟨s, a, hs₀, -, ha₀, ha₁, ha⟩ := exists_cocartesianSectionTriangleComparison q hq F hFa
  let φ := a ≫ cocartesianSectionTriangleToSections q hq
  have E₀ : φ ≫ correspondenceEvaluation q 0 = pullback.fst F (targetFiberArrowSource q) := by
    have := congrArg (· ≫ markedCocartesianSectionEvaluation q 0) ha₀
    simp only [Category.assoc] at this
    simp only [φ, Category.assoc, cocartesianSectionTriangleToSections_correspondenceEvaluation_zero,
      this, hs₀, Category.comp_id]
  have E₁ : φ ≫ correspondenceEvaluation q 1 =
      pullback.snd F (targetFiberArrowSource q) ≫ arrowEvaluation (stdSimplex.δ 0) _ := by
    have := congrArg (· ≫ arrowEvaluation (stdSimplex.δ 0) (correspondenceFiber q 1)) ha₁
    simp only [Category.assoc] at this
    simp only [φ, Category.assoc, cocartesianSectionTriangleToSections_correspondenceEvaluation_one]
    exact this
  have hev (w : (Δ[0] : SSet.{v}) ⟶ Δ[1]) : C.Mor (arrowEvaluation w (correspondenceFiber q 1)) := by
    have := (C.mor_arrow_iff (C.obj_arrow h₁) h₁ (𝟙 _)).1 (C.mor_id (C.obj_arrow h₁)) w
    rwa [Category.id_comp] at this
  obtain ⟨hP, -, -, hdet⟩ := C.pullback (IsPullback.of_hasPullback F (targetFiberArrowSource q))
    (categoricalFibrations_targetFiberArrowSource q inferInstance) h₀ (C.obj_arrow h₁) h₁
    (hF F hFa) (hev (stdSimplex.δ 1))
  let : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let : (correspondenceSections q).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration q (𝟙 _)
  have hSec : C.Obj (correspondenceSections q) :=
    C.obj_of_categoricalEquivalence φ hP inferInstance ha
  let := C.quasicategory_of_obj hP
  obtain ⟨ψ, hφψ, hψφ⟩ := (categoricalEquivalences_iff_exists_inverse φ).1 ha
  have hψ : categoricalEquivalences ψ :=
    (categoricalEquivalences_iff_exists_inverse ψ).2 ⟨φ, hψφ, hφψ⟩
  have key {Z W : SSet.{v}} (g : Z ⟶ correspondenceSections q) (e : correspondenceSections q ⟶ W) :
      C.Mor (g ≫ ψ ≫ φ ≫ e) ↔ C.Mor (g ≫ e) := by
    have h := functionSpaceIsoClass_whisker hψφ g e
    simp only [Category.assoc, Category.id_comp] at h
    exact ⟨fun h' ↦ C.mor_congr h h', fun h' ↦ C.mor_congr h.symm h'⟩
  refine ⟨hSec, fun hZ f ↦ ?_⟩
  rw [C.mor_iff_comp_of_categoricalEquivalence ψ hSec hP hψ f, hdet hZ, C.mor_arrow_iff hZ h₁,
    Fin.forall_fin_two]
  have k₀ : C.Mor ((f ≫ ψ) ≫ pullback.fst F (targetFiberArrowSource q)) ↔ C.Mor (f ≫ correspondenceEvaluation q 0) := by
    rw [← E₀, ← key f]
    simp only [Category.assoc]
  have k₁ : C.Mor (((f ≫ ψ) ≫ pullback.snd F (targetFiberArrowSource q)) ≫ arrowEvaluation (stdSimplex.δ 0) _) ↔
      C.Mor (f ≫ correspondenceEvaluation q 1) := by
    rw [← key f, E₁]
    simp only [Category.assoc]
  have k₂ : C.Mor ((f ≫ ψ) ≫ pullback.fst F (targetFiberArrowSource q)) →
      C.Mor (((f ≫ ψ) ≫ pullback.snd F (targetFiberArrowSource q)) ≫ arrowEvaluation (stdSimplex.δ 1) _) := by
    intro h
    have hc : pullback.snd F (targetFiberArrowSource q) ≫ arrowEvaluation (stdSimplex.δ 1) _ = pullback.fst F (targetFiberArrowSource q) ≫ F :=
      pullback.condition.symm
    rw [Category.assoc, hc, ← Category.assoc]
    exact C.mor_comp h (hF F hFa)
  rw [← k₀, ← k₁]
  refine ⟨fun ⟨h, hv⟩ ↦ ⟨h, hv _⟩, fun ⟨h, hv⟩ ↦ ⟨h, fun w ↦ ?_⟩⟩
  rcases stdSimplex_one_vertex_cases w with rfl | rfl
  exacts [hv, k₂ h]

/-- **The edge case (HTT Proposition 5.4.7.11, step for `Δ¹`).** Sections of `p` over an edge
`σ` of `S` lie in `C`, through the identification of `Map_S(Δ¹, X)` with the sections of the
coCartesian fibration `Δ¹ ×_S X ⟶ Δ¹`. -/
theorem sectionsIn_edge {X S : SSet.{v}} {p : X ⟶ S} (hp : IsLocallyCocartesianFibration p)
    (hfib : ∀ s, C.Obj (vertexSections p s))
    (hF : ∀ (e : (Δ[1] : SSet.{v}) ⟶ S) (F : correspondenceFiber (pullback.snd p e) 0 ⟶
        correspondenceFiber (pullback.snd p e) 1),
      (strictSectionIntervalCorrespondence (pullback.snd p e)).IsAssociatedLeft F → C.Mor F)
    (σ : (Δ[1] : SSet.{v}) ⟶ S) : C.SectionsIn p σ := by
  let q := pullback.snd p σ
  have hbc (a : (Δ[0] : SSet.{v}) ⟶ Δ[1]) : C.Obj (sectionSpace q a) :=
    C.obj_of_iso (asIso (sectionSpaceBaseChange p σ a (a ≫ σ) rfl))
      (C.obj_sectionSpace_vertex hfib _)
  have hpt (a : (Δ[0] : SSet.{v}) ⟶ Δ[1]) : C.Obj (Limits.pullback q a) :=
    C.obj_of_iso (pointSectionSpaceIso q a) (hbc a)
  obtain ⟨hSec, hdet⟩ := C.correspondenceSections_mem q (hp.isCocartesianFibration_pullback σ)
    (hpt _) (hpt _) (hF σ)
  let β := asIso (sectionSpaceBaseChange p σ (𝟙 _) σ (Category.id_comp σ))
  have hObj : C.Obj (sectionSpace p σ) := C.obj_of_iso β.symm hSec
  refine ⟨hObj, fun hZ f ↦ ?_⟩
  have hev (i : Fin 2) : C.Mor (f ≫ β.hom ≫ correspondenceEvaluation q i) ↔
      C.Mor (f ≫ sectionSpaceRestriction (stdSimplex.δ i.rev) p σ) := by
    have hr := sectionSpaceRestriction_baseChange (stdSimplex.δ i.rev) p σ
    rw [correspondenceEvaluation, edgeSectionEvaluation, pointSectionEvaluation]
    simp only [← Category.assoc]
    rw [C.mor_comp_isIso_iff _ (hpt _), C.mor_comp_isIso_iff _ (hbc _),
      Category.assoc f, show β.hom = sectionSpaceBaseChange p σ (𝟙 _) σ (Category.id_comp σ) from rfl,
      ← hr, ← Category.assoc, C.mor_comp_isIso_iff _ (C.obj_sectionSpace_vertex hfib _)]
  rw [← C.mor_comp_iso_iff β hObj f, hdet hZ]
  simp only [Category.assoc, hev]
  refine ⟨fun h t ↦ ?_, fun h i ↦ ?_⟩
  · rw [sectionVertexEvaluation, C.mor_comp_sectionSpaceRestrictTo_iff hfib]
    rcases stdSimplex_one_vertex_cases (yonedaEquiv.symm t) with ht | ht
    · rw [ht]
      exact h 1
    · rw [ht]
      exact h 0
  · have := h (yonedaEquiv (stdSimplex.δ i.rev))
    rwa [sectionVertexEvaluation, C.mor_comp_sectionSpaceRestrictTo_iff hfib,
      Equiv.symm_apply_apply] at this

end LimitClosedCatSubcategory

/-- [HTT Proposition 5.4.7.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=470), as
printed, for a replete subcategory `C ⊆ Ĉat∞` satisfying (a)–(c).

Hypotheses on `p : X ⟶ S`: `S` is `u`-small, (i) `p` is a categorical fibration and a locally
coCartesian fibration, (ii) every fiber belongs to `C`, and (iii) for every edge `e` of `S`, every
functor associated to the coCartesian fibration `Δ¹ ×_S X ⟶ Δ¹` is a morphism of `C`. -/
def LocallyCocartesianSectionsStatement : Prop :=
  ∀ (C : LimitClosedCatSubcategory.{u, v}) {X S : SSet.{v}} (p : X ⟶ S),
    (∀ n : SimplexCategoryᵒᵖ, Small.{u} (S.obj n)) →
    categoricalFibrations p → IsLocallyCocartesianFibration p →
    (∀ s : S _⦋0⦌, C.Obj (vertexSections p s)) →
    (∀ (e : (Δ[1] : SSet.{v}) ⟶ S) (F : correspondenceFiber (pullback.snd p e) 0 ⟶
        correspondenceFiber (pullback.snd p e) 1),
      (strictSectionIntervalCorrespondence (pullback.snd p e)).IsAssociatedLeft F → C.Mor F) →
    ∀ E : Set ((Δ[1] : SSet.{v}) ⟶ S),
      C.Obj (edgeCocartesianSections p E : SSet.{v}) ∧
        ∀ {Z : SSet.{v}}, C.Obj Z → ∀ f : Z ⟶ (edgeCocartesianSections p E : SSet.{v}),
          C.Mor f ↔ ∀ s : S _⦋0⦌, C.Mor (f ≫ edgeCocartesianSectionsEvaluation p E s)

end

end HigherToposTheory

module

public import HigherToposTheory.Chapter2.NCategoryCharacterizations
import HigherToposTheory.Chapter1.FullSubcategory
import Mathlib.Order.Antisymmetrization
import HigherToposTheory.Chapter1.FullSubcategory

/-!
# Reflections into nonpositive categories

HTT Remark 2.3.4.13 (April 2017, printed p. 112) asks for an alternative
reflection in degrees at most zero. At degree zero, take the partial
order obtained from the vertices by identifying pairs that admit edges
in both directions. In degree minus one, the reflection records whether
there is a vertex. At lower degrees it is the point.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

@[instance_reducible]
private def edgePreorder (C : SSet.{u}) [C.Quasicategory] : Preorder (C _⦋0⦌) where
  le x y := Nonempty (Edge x y)
  le_refl x := ⟨Edge.id x⟩
  le_trans _ _ _ := fun ⟨e⟩ ⟨f⟩ ↦ ⟨e.comp f⟩

private def vertexValue {X : SSet.{u}} {P : Type u} [Preorder P]
    (f : X ⟶ nerve P) (x : X _⦋0⦌) : P :=
  nerveEquiv (f.app (op ⦋0⦌) x)

private theorem vertexValue_edge_le {X : SSet.{u}} {P : Type u} [Preorder P]
    (f : X ⟶ nerve P) {x y : X _⦋0⦌} (e : Edge x y) :
    vertexValue f x ≤ vertexValue f y := by
  let a := e.map f
  have hx : a.edge.obj 0 = vertexValue f x := congrArg nerveEquiv a.src_eq
  have hy : a.edge.obj 1 = vertexValue f y := congrArg nerveEquiv a.tgt_eq
  rw [← hx, ← hy]
  exact leOfHom (a.edge.map (homOfLE (Fin.zero_le (1 : Fin 2))))

private def toPosetNerve {X : SSet.{u}} {P : Type u} [Preorder P]
    (f : X _⦋0⦌ → P) (hf : ∀ {x y : X _⦋0⦌}, Edge x y → f x ≤ f y) : X ⟶ nerve P :=
  let F : X.HomotopyCategory ⥤ P :=
    SSet.Truncated.HomotopyCategory.lift (V := (truncation 2).obj X) f
      (fun e ↦ homOfLE (hf (Edge.ofTruncated e))) (fun _ ↦ rfl) (fun _ ↦ rfl)
  nerveAdjunction.unit.app X ≫ nerveMap F

private theorem vertexValue_toPosetNerve {X : SSet.{u}} {P : Type u} [Preorder P]
    (f : X _⦋0⦌ → P) (hf : ∀ {x y : X _⦋0⦌}, Edge x y → f x ≤ f y) (x : X _⦋0⦌) :
    vertexValue (toPosetNerve f hf) x = f x := by
  let F : X.HomotopyCategory ⥤ P :=
    SSet.Truncated.HomotopyCategory.lift (V := (truncation 2).obj X) f
      (fun e ↦ homOfLE (hf (Edge.ofTruncated e))) (fun _ ↦ rfl) (fun _ ↦ rfl)
  change F.obj (nerveEquiv ((nerveAdjunction.unit.app X).app (op ⦋0⦌) x)) = f x
  exact congrArg F.obj (nerveAdjunction_unit_vertex x)

private theorem posetNerve_hom_ext {X : SSet.{u}} {P : Type u} [PartialOrder P]
    {f g : X ⟶ nerve P} (h : ∀ x, vertexValue f x = vertexValue g x) : f = g := by
  apply (isNCategory_zero_nerve P).hom_ext_of_le
  intro n hn x
  have h₀ : n = 0 := by omega
  subst n
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact nerveEquiv.injective (h x)

section Zero

variable (C : SSet.{u}) [C.Quasicategory]

attribute [local instance] edgePreorder

private abbrev ZeroVertices := Antisymmetrization (C _⦋0⦌) (· ≤ ·)

private abbrev vertexClass : C _⦋0⦌ → ZeroVertices C := toAntisymmetrization (· ≤ ·)

private theorem vertexClass_edge_le {x y : C _⦋0⦌} (a : Edge x y) :
    vertexClass C x ≤ vertexClass C y :=
  toAntisymmetrization_mono ⟨a⟩

/-- The zero-category reflection is the nerve of the partial order obtained by identifying
vertices that admit edges in both directions. -/
def zeroCategoryReflection : SSet.{u} :=
  nerve (ZeroVertices C)

/-- The unit of the zero-category reflection sends a vertex to its class. -/
def zeroCategoryReflectionUnit : C ⟶ zeroCategoryReflection C :=
  toPosetNerve (vertexClass C) (vertexClass_edge_le C)

private theorem zeroUnit_vertex (x : C _⦋0⦌) :
    vertexValue (zeroCategoryReflectionUnit C) x = vertexClass C x :=
  vertexValue_toPosetNerve _ (vertexClass_edge_le C) _

/-- The zero-category unit identifies precisely those vertices joined by edges in both
directions. In a quasicategory, a composite of edges can itself be represented by an edge. -/
theorem zeroCategoryReflectionUnit_vertex_eq_iff (x y : C _⦋0⦌) :
    (zeroCategoryReflectionUnit C).app (op ⦋0⦌) x =
      (zeroCategoryReflectionUnit C).app (op ⦋0⦌) y ↔
        Nonempty (Edge x y) ∧ Nonempty (Edge y x) := by
  let e := (nerveEquiv : (nerve (ZeroVertices C)) _⦋0⦌ ≃ ZeroVertices C)
  change _ ↔ AntisymmRel (· ≤ ·) x y
  rw [← toAntisymmetrization_eq]
  constructor
  · intro h
    exact (zeroUnit_vertex C x).symm.trans ((congrArg e h).trans (zeroUnit_vertex C y))
  · intro h
    exact e.injective ((zeroUnit_vertex C x).trans (h.trans (zeroUnit_vertex C y).symm))

private def productEdge {X T : SSet.{u}} {x x' : X _⦋0⦌} {y y' : T _⦋0⦌}
    (a : Edge x x') (b : Edge y y') :
    @SSet.Edge (X ⊗ T) (x, y) (x', y') :=
  ⟨(a.edge, b.edge), Prod.ext a.src_eq b.src_eq, Prod.ext a.tgt_eq b.tgt_eq⟩

private abbrev vertexRepresentative : ZeroVertices C → C _⦋0⦌ := ofAntisymmetrization (· ≤ ·)

private theorem zero_precomp_nerve_bijective (T : SSet.{u}) (P : Type u) [PartialOrder P] :
    Function.Bijective (fun g : (nerve (ZeroVertices C) ⊗ T) ⟶ nerve P ↦
      ((zeroCategoryReflectionUnit C) ▷ T) ≫ g) := by
  constructor
  · intro f g h
    apply posetNerve_hom_ext
    intro z
    let a := vertexRepresentative C (nerveEquiv z.1)
    have ha : (zeroCategoryReflectionUnit C).app (op ⦋0⦌) a = z.1 := by
      apply nerveEquiv.injective
      exact (zeroUnit_vertex C a).trans (toAntisymmetrization_ofAntisymmetrization _ _)
    have he : (((zeroCategoryReflectionUnit C) ▷ T).app (op ⦋0⦌) (a, z.2)) = z :=
      Prod.ext ha rfl
    have hv := congrArg (fun k : C ⊗ T ⟶ nerve P ↦ vertexValue k (a, z.2)) h
    change vertexValue f (((zeroCategoryReflectionUnit C) ▷ T).app _ (a, z.2)) =
      vertexValue g (((zeroCategoryReflectionUnit C) ▷ T).app _ (a, z.2)) at hv
    rwa [he] at hv
  · intro f
    let values : (nerve (ZeroVertices C) ⊗ T : SSet.{u}) _⦋0⦌ → P :=
      fun z ↦ vertexValue f (vertexRepresentative C (nerveEquiv z.1), z.2)
    have hvalues {x y : (nerve (ZeroVertices C) ⊗ T : SSet.{u}) _⦋0⦌} (a : Edge x y) :
        values x ≤ values y := by
      have hle : nerveEquiv x.1 ≤ nerveEquiv y.1 :=
        vertexValue_edge_le (fst (nerve (ZeroVertices C)) T) a
      have hrep : vertexRepresentative C (nerveEquiv x.1) ≤ vertexRepresentative C (nerveEquiv y.1) :=
        ofAntisymmetrization_le_ofAntisymmetrization_iff.2 hle
      obtain ⟨b⟩ := hrep
      exact vertexValue_edge_le f (productEdge b (a.map (snd _ _)))
    refine ⟨toPosetNerve values hvalues, ?_⟩
    apply posetNerve_hom_ext
    rintro ⟨x, y⟩
    have hx : AntisymmRel (· ≤ ·) (vertexRepresentative C (vertexClass C x)) x :=
      (toAntisymmetrization_eq _ _ _).1 (toAntisymmetrization_ofAntisymmetrization _ _)
    obtain ⟨e⟩ := hx.1
    obtain ⟨e'⟩ := hx.2
    have h : vertexValue f (vertexRepresentative C (vertexClass C x), y) = vertexValue f (x, y) :=
      le_antisymm (vertexValue_edge_le f (productEdge e (Edge.id y)))
        (vertexValue_edge_le f (productEdge e' (Edge.id y)))
    change vertexValue (toPosetNerve values hvalues) ((zeroCategoryReflectionUnit C).app (op ⦋0⦌) x, y) = _
    refine (vertexValue_toPosetNerve (X := nerve (ZeroVertices C) ⊗ T) values hvalues _).trans ?_
    change vertexValue f (vertexRepresentative C (vertexValue (zeroCategoryReflectionUnit C) x), y) =
      vertexValue f (x, y)
    rw [zeroUnit_vertex, h]

end Zero

private theorem zero_precomp_bijective (C : SSet.{u}) [C.Quasicategory] (T D : SSet.{u})
    (hD : IsNCategory 0 D) :
    Function.Bijective (fun g : (zeroCategoryReflection C ⊗ T) ⟶ D ↦
      (zeroCategoryReflectionUnit C ▷ T) ≫ g) := by
  obtain ⟨P, _, ⟨e⟩⟩ := hD.exists_iso_nerve_partialOrder
  have h := zero_precomp_nerve_bijective C T P
  constructor
  · intro f g eq
    apply (cancel_mono e.hom).1
    exact h.injective (by
      simpa only [Category.assoc] using congrArg (· ≫ e.hom) eq)
  · intro f
    obtain ⟨g, hg⟩ := h.surjective (f ≫ e.hom)
    change (zeroCategoryReflectionUnit C ▷ T) ≫ g = f ≫ e.hom at hg
    refine ⟨g ≫ e.inv, ?_⟩
    change (zeroCategoryReflectionUnit C ▷ T) ≫ (g ≫ e.inv) = f
    calc
      _ = ((zeroCategoryReflectionUnit C ▷ T) ≫ g) ≫ e.inv := (Category.assoc _ _ _).symm
      _ = (f ≫ e.hom) ≫ e.inv := congrArg (· ≫ e.inv) hg
      _ = f := by rw [Category.assoc, e.hom_inv_id, Category.comp_id]

private theorem exists_nonpositive_unit (C : SSet.{u}) [C.Quasicategory] (n : ℤ) (hn : n ≤ 0) :
    ∃ (R : SSet.{u}) (η : C ⟶ R), IsNCategory n R ∧
      ∀ (T D : SSet.{u}), IsNCategory n D →
        Function.Bijective (fun f : R ⊗ T ⟶ D ↦ (η ▷ T) ≫ f) := by
  classical
  by_cases h₀ : n = 0
  · subst n
    exact ⟨_, zeroCategoryReflectionUnit C, isNCategory_zero_nerve _,
      fun T D hD ↦ zero_precomp_bijective C T D hD⟩
  by_cases h₁ : n = -1
  · subst n
    by_cases hC : IsEmpty (C _⦋0⦌)
    · refine ⟨C, 𝟙 C, isNCategory_of_isEmpty hC le_rfl, fun T D _ ↦ ?_⟩
      simp only [id_whiskerRight, Category.id_comp]
      exact (Function.bijective_id : Function.Bijective (id : (C ⊗ T ⟶ D) → _))
    · obtain ⟨x⟩ := not_isEmpty_iff.mp hC
      let P := (Δ[0] : SSet.{u})
      let η := stdSimplex.isTerminalObj₀.from C
      let s : P ⟶ C := SSet.const x
      have hs : s ≫ η = 𝟙 P := stdSimplex.isTerminalObj₀.hom_ext _ _
      refine ⟨P, η, isNCategory_stdSimplex_zero _, fun T D hD ↦ ⟨?_, ?_⟩⟩
      · intro f g eq
        have h : (s ▷ T) ≫ (η ▷ T) = 𝟙 (P ⊗ T) := by rw [← comp_whiskerRight, hs, id_whiskerRight]
        simpa only [← Category.assoc, h, Category.id_comp] using congrArg ((s ▷ T) ≫ ·) eq
      · intro f
        exact ⟨(s ▷ T) ≫ f, hD.hom_ext_of_le (fun d hd ↦ by omega)⟩
  · refine ⟨Δ[0], stdSimplex.isTerminalObj₀.from C, isNCategory_stdSimplex_zero n, fun T D hD ↦ ?_⟩
    obtain ⟨e⟩ := hD.nonempty_iso_of_le (by omega)
    let hT := stdSimplex.isTerminalObj₀.ofIso e.symm
    exact ⟨fun _ _ _ ↦ hT.hom_ext _ _, fun a ↦ ⟨hT.from _, hT.hom_ext _ _⟩⟩

private theorem precomp_bijective_of_tensor_right_unit {C R D : SSet.{u}} (η : C ⟶ R)
    (h : Function.Bijective
      (fun f : R ⊗ (𝟙_ SSet.{u}) ⟶ D ↦ (η ▷ (𝟙_ SSet.{u})) ≫ f)) :
    Function.Bijective (fun f : R ⟶ D ↦ η ≫ f) := by
  let eR := (ρ_ R).symm.homCongr (Iso.refl D)
  let eC := (ρ_ C).symm.homCongr (Iso.refl D)
  apply (eC.bijective.of_comp_iff' _).1
  have w : eC ∘ (fun f ↦ η ≫ f) = (fun f ↦ (η ▷ (𝟙_ SSet.{u})) ≫ f) ∘ eR := by
    funext f
    change (ρ_ C).hom ≫ η ≫ f = (η ▷ (𝟙_ SSet.{u})) ≫ (ρ_ R).hom ≫ f
    rw [← Category.assoc, ← Category.assoc, rightUnitor_naturality]
  rw [w]
  exact h.comp eR.bijective

private theorem isIso_pre_of_bijective_on_products {C R D : SSet.{u}} (η : C ⟶ R)
    (h : ∀ T : SSet.{u}, Function.Bijective (fun f : R ⊗ T ⟶ D ↦ (η ▷ T) ≫ f)) :
    IsIso ((pre η).app D) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  rintro ⟨q⟩
  apply (isIso_iff_bijective _).2
  let eR := functorSimplicialSetSimplexEquiv R D q
  let eC := functorSimplicialSetSimplexEquiv C D q
  apply (eC.bijective.of_comp_iff' _).1
  have w : eC ∘ ((pre η).app D).app (op q) =
      (fun f ↦ (η ▷ stdSimplex.obj q) ≫ f) ∘ eR := by
    funext f
    change uncurry (SSet.yonedaEquiv.symm (((pre η).app D).app (op q) f)) =
      (η ▷ stdSimplex.obj q) ≫ uncurry (SSet.yonedaEquiv.symm f)
    rw [← SSet.yonedaEquiv_symm_comp, uncurry_pre_app]
  rw [w]
  exact (h (stdSimplex.obj q)).comp eR.bijective

/-- HTT Remark 2.3.4.13, April 2017 edition, printed p. 112. An arbitrary
quasicategory has a reflection into `n`-categories for `n ≤ 0`. The unit
is an isomorphism for an `n`-category and induces an isomorphism of actual
functor simplicial sets into every `n`-category. -/
theorem exists_nonpositiveCategoryReflection (C : SSet.{u}) [C.Quasicategory]
    (n : ℤ) (hn : n ≤ 0) :
    ∃ (R : SSet.{u}) (η : C ⟶ R), IsNCategory n R ∧
      (IsNCategory n C → IsIso η) ∧
      ∀ (D : SSet.{u}), IsNCategory n D → IsIso ((pre η).app D) := by
  obtain ⟨R, η, hR, h⟩ := exists_nonpositive_unit C n hn
  refine ⟨R, η, hR, ?_, fun D hD ↦ isIso_pre_of_bijective_on_products η (fun T ↦ h T D hD)⟩
  intro hC
  obtain ⟨r, hr⟩ := (precomp_bijective_of_tensor_right_unit η (h _ C hC)).2 (𝟙 C)
  change η ≫ r = 𝟙 C at hr
  refine ⟨r, hr, (precomp_bijective_of_tensor_right_unit η (h _ R hR)).1 ?_⟩
  change η ≫ (r ≫ η) = η ≫ 𝟙 R
  rw [← Category.assoc, hr, Category.id_comp, Category.comp_id]

end

end HigherToposTheory

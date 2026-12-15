/-
`opJoinPointIso`, `opJoinPointIso_inr` and `isRightAnodyne_simplicialRightConePoint` are adapted
from the private `opJoinPointIso`, `opJoinPointIso_inr` and
`rightAnodyneExtensions_simplicialJoinInr_point` in
LeanFormalizations/Quasicategories/TwistedArrowZeroSection.lean
at 8ee304188d38b22d3972836a7a7f75c9c4a04c41.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter4.QuillenTheoremA
public import LeanFormalizations.Quasicategories.IdempotentNerveCone
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.SimplicialJoinOpposite

/-!
# Idempotents and retracts

HTT Definition 4.4.5.2, Remark 4.4.5.3 and Lemmas 4.4.5.9–4.4.5.11
(April 9, 2017, printed pp. 304–307,
[PDF pp. 322–325](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=322)).

The category `R` of Definition 4.4.5.2 is `WalkingRetract`. It has objects `X`
and `Y`, the idempotent `e : X ⟶ X`, the retraction `r : X ⟶ Y` and the section
`i : Y ⟶ X`. Its nerve is `IdemPlus`, written `Idem⁺` in HTT. The sentence of the
source defining `Idem⁺` and `Idem` has two misprints. It calls the category `J`
instead of `R`, and it defines `Idem` as a full subcategory of `Idem` instead of
`Idem⁺`. The name `J` for `R` recurs in the proof of Proposition 4.4.5.6
(PDF p. 324).

The simplicial set `Idem` is the shared `LeanFormalizations.Quasicategories.Idem`,
the nerve of the one-object category whose endomorphisms are `1` and `e` with
`e * e = e`. It is the classifying space of Remark 4.4.5.3. The nerve of the
inclusion of this category into `R` at `X` is injective, and its image consists
of the simplices of `Idem⁺` all of whose vertices are `X`. This image is the Book
full subcategory of HTT §1.2.11 on the object `X`. So `Idem` is the full
subcategory of `Idem⁺` spanned by `X`, as in Definition 4.4.5.2.

The 2-simplex `σ` classifies `Y ⟶ X ⟶ Y`, and `Ret` is its image. Collapsing the
long edge `Δ^{0,2}` of `Δ²` to a point gives `Ret`: the square formed by `σ` and the
vertex `Y` is a pushout, as asserted in the definition.

For Remark 4.4.5.3, a simplex of `Idem` is degenerate exactly when one of the
consecutive arrows of its chain is the identity. So the chain `e, e, …, e` is the only
nondegenerate simplex of each dimension, and its faces are again such chains. Every
simplicial set with these two properties is isomorphic to `Idem`: by the
Eilenberg–Zilber lemma each simplex is a unique degeneracy of the nondegenerate simplex,
and injective operators preserve the nondegenerate simplices. The isomorphism is unique
because isomorphisms preserve nondegenerate simplices.

Lemma 4.4.5.9 is the shared retraction of the right cone, stated with the Book
right cone of Notation 1.2.8.4. For Lemma 4.4.5.10 we do not use the final
object of `Idem▷` as HTT does. The inclusion of the cone point of any right cone
`K▷ = K ⋆ Δ⁰` is right anodyne, hence a weak homotopy equivalence, so every right
cone is weakly contractible. Weak contractibility passes to retracts in the
homotopy category of Kan complexes.

Lemma 4.4.5.11 follows the source through Theorem 4.1.3.1. An `n`-simplex of the
undercategory of a nerve `N(C)` at an object `c` is a chain of `n + 1` composable
arrows of `C` starting at `c`, and the projection forgets `c`. Since `Y` is initial
in `R`, the projection `Idem⁺_{Y/} ⟶ Idem⁺` is an isomorphism, so the comma object
over `Y` is isomorphic to `Idem`. The comma object over `X` is isomorphic to the
undercategory `Idem_{X/}`, because a chain of `R` with all objects `X` comes from
`Idem`. HTT notes that `Idem_{X/}` has an initial object. We instead apply
Theorem 4.1.3.1 to the identity of `Idem`, which is cofinal.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty Opposite
open LeanFormalizations.Quasicategories (Idem WalkingIdempotent WalkingIdempotentEnd)

universe u v

namespace HigherToposTheory

/-! ### The categories of Definition 4.4.5.2 -/

/-- The objects `X` and `Y` of the category `R` of HTT Definition 4.4.5.2. -/
inductive WalkingRetract : Type
  | X
  | Y
  deriving DecidableEq

namespace WalkingRetract

/-- The morphisms of `R`. The hom set `Hom(X, X) = {id_X, e}` is the walking
idempotent monoid. The other hom sets are the singletons `{r}`, `{i}` and
`{id_Y}`. -/
def Hom : WalkingRetract → WalkingRetract → Type u
  | .X, .X => ULift.{u} WalkingIdempotentEnd
  | .X, .Y => PUnit.{u + 1}
  | .Y, .X => PUnit.{u + 1}
  | .Y, .Y => PUnit.{u + 1}

/-- The identities of `R`. -/
def Hom.id : (a : WalkingRetract) → Hom a a
  | .X => ⟨.identity⟩
  | .Y => PUnit.unit

/-- Composition in `R`, written in diagrammatic order. On `Hom(X, X)` it is the
multiplication of the walking idempotent, and `r` followed by `i` is `e`. -/
def Hom.comp : {a b c : WalkingRetract} → Hom a b → Hom b c → Hom a c
  | .X, .X, .X, f, g =>
    ULift.up ((g : ULift.{u} WalkingIdempotentEnd).down * (f : ULift.{u} WalkingIdempotentEnd).down)
  | .X, .X, .Y, _, _ => PUnit.unit
  | .X, .Y, .X, _, _ => ⟨.idempotent⟩
  | .X, .Y, .Y, _, _ => PUnit.unit
  | .Y, .X, .X, _, _ => PUnit.unit
  | .Y, .X, .Y, _, _ => PUnit.unit
  | .Y, .Y, .X, _, _ => PUnit.unit
  | .Y, .Y, .Y, _, _ => PUnit.unit

/-- The category `R` of HTT Definition 4.4.5.2. -/
instance : Category.{u} WalkingRetract where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := by
    rintro (_ | _) (_ | _) f
    · rcases f with ⟨_ | _⟩ <;> rfl
    all_goals rfl
  comp_id := by
    rintro (_ | _) (_ | _) f
    · rcases f with ⟨_ | _⟩ <;> rfl
    all_goals rfl
  assoc := by
    rintro (_ | _) (_ | _) (_ | _) (_ | _) f g h
    all_goals
      first
      | rfl
      | (rcases f with ⟨_ | _⟩ <;> rcases g with ⟨_ | _⟩ <;> rcases h with ⟨_ | _⟩ <;> rfl)

/-- The idempotent `e : X ⟶ X`. -/
def e : (X : WalkingRetract) ⟶ X := ULift.up WalkingIdempotentEnd.idempotent

/-- The retraction `r : X ⟶ Y`. -/
def r : (X : WalkingRetract) ⟶ Y := PUnit.unit

/-- The section `i : Y ⟶ X`. -/
def i : (Y : WalkingRetract) ⟶ X := PUnit.unit

/-- The composition law `r ∘ i = id_Y` of Definition 4.4.5.2. -/
@[reassoc (attr := simp)]
theorem i_comp_r : i.{u} ≫ r = 𝟙 Y := rfl

/-- The composition law `i ∘ r = e` of Definition 4.4.5.2. -/
@[reassoc (attr := simp)]
theorem r_comp_i : r.{u} ≫ i = e := rfl

/-- `r ∘ e = r` follows from the two composition laws. -/
theorem e_comp_r : e.{u} ≫ r = r := by
  rw [← r_comp_i, Category.assoc, i_comp_r, Category.comp_id]

/-- `e ∘ i = i` follows from the two composition laws. -/
theorem i_comp_e : i.{u} ≫ e = i := by
  rw [← r_comp_i, ← Category.assoc, i_comp_r, Category.id_comp]

/-- `e ∘ e = e` follows from the two composition laws. -/
theorem e_comp_e : e.{u} ≫ e = e := by
  rw [← r_comp_i, Category.assoc, i_comp_r_assoc]

/-- The category `R` has exactly the two objects `X` and `Y`. -/
theorem eq_X_or_eq_Y (a : WalkingRetract) : a = X ∨ a = Y := by
  cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem X_ne_Y : (X : WalkingRetract) ≠ Y := nofun

/-- `Hom(X, X) = {id_X, e}`. -/
theorem hom_X_X (f : (X : WalkingRetract) ⟶ X) : f = 𝟙 X ∨ f = e := by
  rcases f with ⟨_ | _⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The idempotent `e` is not the identity of `X`. -/
theorem e_ne_id : e.{u} ≠ 𝟙 X := fun h ↦
  WalkingIdempotentEnd.noConfusion (congrArg ULift.down h)

/-- `Hom(X, Y) = {r}`. -/
theorem hom_X_Y (f : (X : WalkingRetract) ⟶ Y) : f = r := rfl

/-- `Hom(Y, X) = {i}`. -/
theorem hom_Y_X (f : (Y : WalkingRetract) ⟶ X) : f = i := rfl

/-- `Hom(Y, Y) = {id_Y}`. -/
theorem hom_Y_Y (f : (Y : WalkingRetract) ⟶ Y) : f = 𝟙 Y := rfl

instance (a : WalkingRetract) : Subsingleton ((Y : WalkingRetract) ⟶ a) := by
  cases a <;> exact ⟨fun _ _ ↦ rfl⟩

/-- The object `Y` is initial in `R`. -/
def isInitialY : IsInitial (Y : WalkingRetract) :=
  IsInitial.ofUniqueHom (fun a ↦ match a with | .X => i | .Y => 𝟙 Y)
    (fun _ _ ↦ Subsingleton.elim _ _)

/-- The inclusion of the walking idempotent into `R` at the object `X`. -/
def idemInclusion : WalkingIdempotent.{u} ⥤ WalkingRetract where
  obj _ := X
  map f := (f : ULift.{u} WalkingIdempotentEnd)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The walking idempotent is the full subcategory of `R` on `X`. -/
def idemInclusionFullyFaithful : idemInclusion.{u}.FullyFaithful where
  preimage f := (f : ULift.{u} WalkingIdempotentEnd)
  map_preimage _ := rfl
  preimage_map _ := rfl

theorem idemInclusion_map_idempotent :
    idemInclusion.{u}.map (X := SingleObj.star _) (Y := SingleObj.star _)
      (ULift.up WalkingIdempotentEnd.idempotent) = e :=
  rfl

end WalkingRetract

open WalkingRetract
-- The realization notation `|X|` of this scope interferes with constructor syntax,
-- so it is opened only after `WalkingRetract` is declared.
open scoped Simplicial CategoryTheory.Prod

section

variable {C : Type v} [Category.{u} C]

/-- The vertex of the nerve `N(C)` at an object `c`. -/
def nerveVertex (c : C) : (nerve C) _⦋0⦌ := nerveEquiv.symm c

@[simp]
theorem nerveEquiv_nerveVertex (c : C) : nerveEquiv (nerveVertex c) = c := rfl

theorem nerveVertex_surjective : Function.Surjective (nerveVertex : C → (nerve C) _⦋0⦌) :=
  nerveEquiv.symm.surjective

end

/-- The simplicial set `Idem⁺` of HTT Definition 4.4.5.2, the nerve of `R`. -/
abbrev IdemPlus : SSet.{u} := nerve WalkingRetract

/-- The inclusion `Idem ⊆ Idem⁺` of HTT Definition 4.4.5.2. -/
def idemToIdemPlus : (Idem : SSet.{u}) ⟶ IdemPlus.{u} := nerveMap idemInclusion.{u}

/-- A chain of `R` whose objects are all `X` comes from a unique chain of the walking
idempotent. -/
private def idemChainOfX {n : ℕ} (s : ComposableArrows WalkingRetract n)
    (h : ∀ k, s.obj k = X) : ComposableArrows WalkingIdempotent.{u} n where
  obj _ := SingleObj.star _
  map {k l} f := (eqToHom (h k).symm ≫ s.map f ≫ eqToHom (h l) : (X : WalkingRetract) ⟶ X)
  map_id k := by
    change eqToHom (h k).symm ≫ s.map (𝟙 k) ≫ eqToHom (h k) = 𝟙 X
    simp
  map_comp {k l m} f g := by
    change eqToHom (h k).symm ≫ s.map (f ≫ g) ≫ eqToHom (h m) =
      (eqToHom (h k).symm ≫ s.map f ≫ eqToHom (h l)) ≫
        (eqToHom (h l).symm ≫ s.map g ≫ eqToHom (h m))
    simp

private theorem idemChainOfX_comp {n : ℕ} (s : ComposableArrows WalkingRetract n)
    (h : ∀ k, s.obj k = X) : idemChainOfX s h ⋙ idemInclusion = s := by
  refine CategoryTheory.Functor.ext (fun k ↦ (h k).symm) ?_
  intro k l f
  rfl

/-- Chains of the walking idempotent are determined by their images in `R`. -/
theorem idemInclusion_comp_injective {n : ℕ} {s t : ComposableArrows WalkingIdempotent.{u} n}
    (hst : s ⋙ idemInclusion = t ⋙ idemInclusion) : s = t := by
  refine CategoryTheory.Functor.hext (fun _ ↦ Subsingleton.elim _ _) ?_
  intro k l f
  apply heq_of_eq
  have := CategoryTheory.Functor.congr_hom hst f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at this
  exact this

/-- The inclusion `Idem ⊆ Idem⁺` is injective on simplices. -/
instance : Mono idemToIdemPlus.{u} := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  intro s t hst
  exact idemInclusion_comp_injective hst

/-- `Idem` is the full subcategory of `Idem⁺` spanned by `X`: a simplex of `Idem⁺`
comes from `Idem` exactly when all of its vertices are `X`. -/
theorem mem_range_idemToIdemPlus_iff {n : ℕ} (s : IdemPlus.{u} _⦋n⦌) :
    s ∈ Set.range (idemToIdemPlus.app (op ⦋n⦌)) ↔ ∀ k, s.obj k = X := by
  constructor
  · rintro ⟨t, rfl⟩ k
    exact rfl
  · intro h
    exact ⟨idemChainOfX s h, (idemChainOfX_comp s h :)⟩

/-- `Idem` is the full subcategory of `Idem⁺` spanned by `X` in the sense of HTT §1.2.11:
the image of `Idem ⊆ Idem⁺` is the Book full subcategory on the object `X` of the
homotopy category. -/
theorem range_idemToIdemPlus_eq_fullSubcategory :
    SSet.Subcomplex.range idemToIdemPlus.{u} =
      fullSubcategory IdemPlus.{u} (fun o ↦ o = SSet.HomotopyCategory.mk (nerveVertex X)) := by
  ext d s
  induction d using Opposite.rec with
  | op d =>
  rw [mem_fullSubcategory_obj]
  change s ∈ Set.range (idemToIdemPlus.app (op ⦋d.len⦌)) ↔ _
  rw [mem_range_idemToIdemPlus_iff]
  constructor
  · intro h v
    congr 1
    exact nerveEquiv.injective (h _)
  · intro h k
    have hk := congrArg SSet.HomotopyCategory.objEquiv (h (SimplexCategory.const ⦋0⦌ d k))
    exact congrArg (fun x : IdemPlus.{u} _⦋0⦌ ↦ nerveEquiv x) hk

/-- The 2-simplex `σ : Δ² ⟶ Idem⁺` of Definition 4.4.5.2. It classifies the chain
`Y ⟶ X ⟶ Y` of `i` and `r`, whose long edge is `r ∘ i = id_Y`. -/
def retractSimplex : (Δ[2] : SSet.{u}) ⟶ IdemPlus.{u} :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₂ i r)

/-- The simplicial subset `Ret ⊆ Idem⁺` of Definition 4.4.5.2, the image of `σ`. -/
def Ret : IdemPlus.{u}.Subcomplex := SSet.Subcomplex.range retractSimplex

/-- The objects `Y, X, Y` of the chain classified by `σ`. -/
def retractObj : Fin 3 → WalkingRetract := ![Y, X, Y]

/-- The chain `Y ⟶ X ⟶ Y` classified by `σ` has the objects `retractObj`. -/
theorem retractChain_obj (j : Fin 3) : (ComposableArrows.mk₂ i.{u} r).obj j = retractObj j := by
  fin_cases j <;> rfl

/-- Two chains of `R` whose objects are all `Y` agree. -/
theorem retractChain_eq_of_forall_obj_eq_Y {n : ℕ} {s t : ComposableArrows.{u, 0} WalkingRetract n}
    (hs : ∀ k, s.obj k = Y) (ht : ∀ k, t.obj k = Y) : s = t :=
  CategoryTheory.Functor.ext (fun k ↦ (hs k).trans (ht k).symm)
    (fun k l f ↦ by
      have : Subsingleton (s.obj k ⟶ s.obj l) := by rw [hs k]; infer_instance
      exact Subsingleton.elim _ _)

/-- The objects of a simplex of `Ret` are read off from the vertices of `Δ²`. -/
theorem retractSimplex_app_obj {n : ℕ} (f : (Δ[2] : SSet.{u}) _⦋n⦌) (k : Fin (n + 1)) :
    (retractSimplex.{u}.app (op ⦋n⦌) f).obj k = retractObj (f k) :=
  retractChain_obj.{u} _

/-- The vertex `Y` lies in `Ret`. -/
theorem nerveVertex_Y_mem_ret : nerveVertex Y ∈ Ret.{u}.obj (op ⦋0⦌) :=
  ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0),
    ComposableArrows.ext₀ rfl⟩

/-- The map `Δ² ⟶ Ret` given by `σ`. -/
noncomputable def retractSimplexToRet : (Δ[2] : SSet.{u}) ⟶ Ret.{u} :=
  SSet.Subcomplex.toRange retractSimplex

/-- The vertex `Y` of `Ret`. -/
def retVertexY : (Δ[0] : SSet.{u}) ⟶ Ret.{u} := SSet.const ⟨nerveVertex Y, nerveVertex_Y_mem_ret⟩

/-- A simplex of `Δ²` lies on the long edge `Δ^{0,2}` exactly when it misses vertex `1`. -/
theorem mem_range_stdSimplex_δ_one_iff {n : ℕ} (f : (Δ[2] : SSet.{u}) _⦋n⦌) :
    f ∈ Set.range ((SSet.stdSimplex.δ (1 : Fin 3)).app (op ⦋n⦌)) ↔ ∀ k, f k ≠ 1 := by
  constructor
  · rintro ⟨g, rfl⟩ k
    exact Fin.succAbove_ne _ _
  · intro h
    have hf : f ∈ (SSet.stdSimplex.face {(1 : Fin 3)}ᶜ).obj (op ⦋n⦌) := by
      rw [SSet.stdSimplex.mem_face_iff]
      intro k
      simpa using h k
    rw [SSet.stdSimplex.face_singleton_compl, SSet.Subcomplex.mem_ofSimplex_obj_iff] at hf
    obtain ⟨g, rfl⟩ := hf
    exact ⟨SSet.stdSimplex.objEquiv.symm g, rfl⟩

/-- The vertex `j` of `σ` is `Y` exactly when `j` is an end of the long edge. -/
theorem retractObj_eq_Y_iff (j : Fin 3) : retractObj j = Y ↔ j ≠ 1 := by
  fin_cases j <;> simp [retractObj, X_ne_Y]

/-- Two vertices of `σ` are the same object of `R` exactly when both or neither are `1`. -/
theorem retractObj_eq_iff (a b : Fin 3) : retractObj a = retractObj b ↔ (a = 1 ↔ b = 1) := by
  fin_cases a <;> fin_cases b <;> simp [retractObj, X_ne_Y, X_ne_Y.symm]

private theorem stdSimplex_zero_ext {n : ℕ} (x y : (Δ[0] : SSet.{u}) _⦋n⦌) : x = y :=
  SSet.stdSimplex.ext x y (fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)

/-- The long edge of `σ` is the degenerate edge at `Y`. -/
theorem retVertexY_w :
    SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ retVertexY =
      SSet.stdSimplex.δ (1 : Fin 3) ≫ retractSimplexToRet := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  apply retractChain_eq_of_forall_obj_eq_Y
  · intro k
    rfl
  · intro k
    change (retractSimplex.app (op ⦋n⦌) ((SSet.stdSimplex.δ (1 : Fin 3)).app _ x)).obj k = Y
    rw [retractSimplex_app_obj, retractObj_eq_Y_iff]
    exact (mem_range_stdSimplex_δ_one_iff _).1 ⟨x, rfl⟩ k

private theorem isPullback_ret_app (n : ℕ) :
    IsPullback ((SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app (op ⦋n⦌))
      ((SSet.stdSimplex.δ (1 : Fin 3)).app (op ⦋n⦌)) (retVertexY.{u}.app (op ⦋n⦌))
      (retractSimplexToRet.app (op ⦋n⦌)) := by
  rw [Types.isPullback_iff]
  refine ⟨congr_app retVertexY_w (op ⦋n⦌), ?_, ?_⟩
  · rintro x y ⟨-, h⟩
    exact SSet.stdSimplex.ext _ _ fun k ↦
      Fin.succAbove_right_injective (congrArg (fun z : (Δ[2] : SSet.{u}) _⦋n⦌ ↦ z k) h)
  · intro x f h
    have hf : ∀ k, f k ≠ 1 := by
      intro k
      have := congrArg (fun z : (Ret.{u} : SSet.{u}) _⦋n⦌ ↦ z.val.obj k) h
      change Y = (retractSimplex.app (op ⦋n⦌) f).obj k at this
      rw [retractSimplex_app_obj] at this
      exact (retractObj_eq_Y_iff _).1 this.symm
    obtain ⟨g, rfl⟩ := (mem_range_stdSimplex_δ_one_iff f).2 hf
    exact ⟨g, stdSimplex_zero_ext _ _, rfl⟩

private theorem range_ret_app (n : ℕ) :
    Set.range (retVertexY.{u}.app (op ⦋n⦌)) ⊔ Set.range (retractSimplexToRet.app (op ⦋n⦌)) =
      Set.univ := by
  ext y
  simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
  right
  obtain ⟨s, f, rfl⟩ := y
  exact ⟨f, rfl⟩

private theorem ret_app_injective {n : ℕ} (f g : (Δ[2] : SSet.{u}) _⦋n⦌)
    (hf : f ∉ Set.range ((SSet.stdSimplex.δ (1 : Fin 3)).app (op ⦋n⦌)))
    (_hg : g ∉ Set.range ((SSet.stdSimplex.δ (1 : Fin 3)).app (op ⦋n⦌)))
    (h : retractSimplexToRet.app (op ⦋n⦌) f = retractSimplexToRet.app (op ⦋n⦌) g) : f = g := by
  rw [mem_range_stdSimplex_δ_one_iff] at hf
  push Not at hf
  obtain ⟨j, hj⟩ := hf
  have hobj : ∀ k, retractObj (f k) = retractObj (g k) := by
    intro k
    have := congrArg (fun z : (Ret.{u} : SSet.{u}) _⦋n⦌ ↦ z.val.obj k) h
    change (retractSimplex.app (op ⦋n⦌) f).obj k = (retractSimplex.app (op ⦋n⦌) g).obj k at this
    rwa [retractSimplex_app_obj, retractSimplex_app_obj] at this
  have hgj : g j = 1 := ((retractObj_eq_iff _ _).1 (hobj j)).1 hj
  have e1 : ∀ a : Fin 3, a = 1 ↔ a.val = 1 := by decide
  apply SSet.stdSimplex.ext
  intro k
  have hk := (retractObj_eq_iff _ _).1 (hobj k)
  rw [e1, e1] at hk
  rw [e1] at hj hgj
  rw [Fin.ext_iff]
  have h3 := (f k).isLt
  have h4 := (g k).isLt
  rcases le_total k j with hkj | hjk
  · have h1 : (f k).val ≤ (f j).val := SSet.stdSimplex.monotone_apply f hkj
    have h2 : (g k).val ≤ (g j).val := SSet.stdSimplex.monotone_apply g hkj
    omega
  · have h1 : (f j).val ≤ (f k).val := SSet.stdSimplex.monotone_apply f hjk
    have h2 : (g j).val ≤ (g k).val := SSet.stdSimplex.monotone_apply g hjk
    omega

/-- HTT Definition 4.4.5.2. `Ret` is the quotient of `Δ²` that collapses the long edge
`Δ^{0,2}` to a point: the square formed by `σ` and the vertex `Y` is a pushout. -/
theorem isPushout_ret :
    IsPushout (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
      (SSet.stdSimplex.δ (1 : Fin 3)) retVertexY retractSimplexToRet where
  w := retVertexY_w
  isColimit' := ⟨evaluationJointlyReflectsColimits _ (fun ⟨⟨n⟩⟩ ↦ by
    refine (isColimitMapCoconePushoutCoconeEquiv _ _).2 (IsPushout.isColimit ?_)
    have : Mono (((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋n⦌)).map retVertexY.{u}) := by
      rw [mono_iff_injective]
      intro x y _
      exact stdSimplex_zero_ext x y
    exact Types.isPushout_of_isPullback_of_mono' (isPullback_ret_app n) (range_ret_app n)
      (fun f g hf hg h ↦ ret_app_injective f g hf hg h))⟩

/-! ### Remark 4.4.5.3 -/

/-- The chain of `Idem` all of whose arrows `k ⟶ l` with `k < l` are `e`. -/
def idemChainE (n : ℕ) : ComposableArrows WalkingIdempotent.{u} n where
  obj _ := SingleObj.star _
  map {k l} _ := if k = l then (1 : ULift.{u} WalkingIdempotentEnd) else ⟨.idempotent⟩
  map_id k := by simp; rfl
  map_comp {k l m} f g := by
    have hkl := leOfHom f
    have hlm := leOfHom g
    change (if k = m then _ else _) =
      (if l = m then (1 : ULift.{u} WalkingIdempotentEnd) else ⟨.idempotent⟩) *
        (if k = l then (1 : ULift.{u} WalkingIdempotentEnd) else ⟨.idempotent⟩)
    by_cases h₁ : k = l <;> by_cases h₂ : l = m
    · subst h₁ h₂; simp
    · subst h₁; simp [h₂]
    · subst h₂; simp [h₁]
    · have : k ≠ m := fun h ↦ h₁ (le_antisymm hkl (h ▸ hlm))
      simp [h₁, h₂, this]
      rfl

/-- Arrows of a chain of `Idem` depend only on their endpoints. -/
private theorem map_eq_of_eq {n : ℕ} (s : ComposableArrows WalkingIdempotent.{u} n)
    {k l k' l' : Fin (n + 1)} (f : k ⟶ l) (f' : k' ⟶ l') (hk : k = k') (hl : l = l') :
    s.map f = (s.map f' : ULift.{u} WalkingIdempotentEnd) := by
  subst hk hl
  rw [Subsingleton.elim f f']

private theorem map_eq_one_of_eq {n : ℕ} (s : ComposableArrows WalkingIdempotent.{u} n)
    {k l : Fin (n + 1)} (f : k ⟶ l) (h : k = l) :
    s.map f = (1 : ULift.{u} WalkingIdempotentEnd) := by
  subst h
  rw [Subsingleton.elim f (𝟙 k), s.map_id]
  rfl

private theorem succAbove_predAbove_eq (i : Fin (n + 1)) (k : Fin (n + 2)) :
    i.castSucc.succAbove (i.predAbove k) = if k = i.castSucc then i.succ else k := by
  split_ifs with h
  · subst h
    simp
  · exact Fin.succAbove_predAbove h

/-- A simplicial operator of `Idem` restricts a chain along a monotone map. -/
def idemRestrict {m n : ℕ} (g : ⦋n⦌ ⟶ ⦋m⦌) (t : ComposableArrows WalkingIdempotent.{u} m) :
    ComposableArrows WalkingIdempotent.{u} n :=
  (Idem : SSet.{u}).map g.op t

theorem idemRestrict_map {m n : ℕ} (g : ⦋n⦌ ⟶ ⦋m⦌)
    (t : ComposableArrows WalkingIdempotent.{u} m) {k l : Fin (n + 1)} (f : k ⟶ l) :
    (idemRestrict g t).map f =
      (t.map (homOfLE (g.toOrderHom.monotone (leOfHom f))) : ULift.{u} WalkingIdempotentEnd) :=
  rfl

/-- The arrow at position `i` of a degeneracy `σᵢ t` is the identity. -/
theorem idem_σ_map_eq_one {n : ℕ} (t : ComposableArrows WalkingIdempotent.{u} n)
    (i : Fin (n + 1)) :
    (idemRestrict (SimplexCategory.σ i) t).map (homOfLE (Fin.castSucc_le_succ i)) =
      (1 : ULift.{u} WalkingIdempotentEnd) := by
  rw [idemRestrict_map]
  exact map_eq_one_of_eq t _ (by
    change i.predAbove i.castSucc = i.predAbove i.succ
    simp)

/-- A simplex of `Idem` is degenerate exactly when one of its consecutive arrows is the
identity. -/
theorem idem_mem_degenerate_iff {n : ℕ} (s : (Idem : SSet.{u}) _⦋n + 1⦌) :
    s ∈ (Idem : SSet.{u}).degenerate (n + 1) ↔
      ∃ i : Fin (n + 1), s.map (homOfLE (Fin.castSucc_le_succ i)) =
        (1 : ULift.{u} WalkingIdempotentEnd) := by
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨i, idem_σ_map_eq_one t i⟩
  · rintro ⟨i, h⟩
    refine ⟨i, idemRestrict (SimplexCategory.δ i.castSucc) s, ?_⟩
    let t : ComposableArrows WalkingIdempotent.{u} (n + 1) := s
    change idemRestrict (SimplexCategory.σ i) (idemRestrict (SimplexCategory.δ i.castSucc) t) = t
    replace h : t.map (homOfLE (Fin.castSucc_le_succ i)) =
      (1 : ULift.{u} WalkingIdempotentEnd) := h
    clear_value t
    refine CategoryTheory.Functor.hext (fun _ ↦ Subsingleton.elim _ _) ?_
    intro k l f
    apply heq_of_eq
    rw [idemRestrict_map, idemRestrict_map]
    have hkl := leOfHom f
    have hk : i.castSucc.succAbove (i.predAbove k) = if k = i.castSucc then i.succ else k :=
      succAbove_predAbove_eq i k
    have hl : i.castSucc.succAbove (i.predAbove l) = if l = i.castSucc then i.succ else l :=
      succAbove_predAbove_eq i l
    have h' : t.map (homOfLE (Fin.castSucc_le_succ i)) = 𝟙 _ := h
    by_cases hk' : k = i.castSucc <;> by_cases hl' : l = i.castSucc
    · subst hk' hl'
      exact (map_eq_one_of_eq t _ rfl).trans (map_eq_one_of_eq t f rfl).symm
    · simp only [hk', ↓reduceIte] at hk
      simp only [hl', ↓reduceIte] at hl
      subst hk'
      have hsl : i.succ ≤ l := by
        rw [← Fin.castSucc_lt_iff_succ_le]
        exact lt_of_le_of_ne hkl (Ne.symm hl')
      refine (map_eq_of_eq t _ (homOfLE hsl) hk hl).trans ?_
      have hf : f = homOfLE (Fin.castSucc_le_succ i) ≫ homOfLE hsl := Subsingleton.elim _ _
      rw [hf, t.map_comp, h', Category.id_comp]
    · simp only [hk', ↓reduceIte] at hk
      simp only [hl', ↓reduceIte] at hl
      subst hl'
      refine (map_eq_of_eq t _ (homOfLE (le_trans hkl (Fin.castSucc_le_succ i))) hk hl).trans ?_
      have hf : homOfLE (le_trans hkl (Fin.castSucc_le_succ i)) =
          f ≫ homOfLE (Fin.castSucc_le_succ i) := Subsingleton.elim _ _
      rw [hf, t.map_comp, h', Category.comp_id]
    · simp only [hk', ↓reduceIte] at hk
      simp only [hl', ↓reduceIte] at hl
      exact map_eq_of_eq t _ _ hk hl

private theorem idemChainE_map {n : ℕ} {k l : Fin (n + 1)} (f : k ⟶ l) :
    (idemChainE.{u} n).map f =
      if k = l then (1 : ULift.{u} WalkingIdempotentEnd) else ⟨.idempotent⟩ :=
  rfl

/-- A chain of `Idem` whose consecutive arrows are all `e` is `idemChainE`. -/
private theorem eq_idemChainE {n : ℕ} (t : ComposableArrows WalkingIdempotent.{u} n)
    (h : ∀ i : Fin n, t.map (homOfLE (Fin.castSucc_le_succ i)) =
      (⟨.idempotent⟩ : ULift.{u} WalkingIdempotentEnd)) : t = idemChainE n := by
  refine CategoryTheory.Functor.hext (fun _ ↦ Subsingleton.elim _ _) ?_
  intro k l f
  apply heq_of_eq
  rw [idemChainE_map]
  split_ifs with hkl
  · exact map_eq_one_of_eq t f hkl
  · have hlt : k < l := lt_of_le_of_ne (leOfHom f) hkl
    obtain ⟨l', rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hlt)
    have hk : k ≤ l'.castSucc := Fin.le_castSucc_iff.2 hlt
    have hf : f = homOfLE hk ≫ homOfLE (Fin.castSucc_le_succ l') := Subsingleton.elim _ _
    rw [hf, t.map_comp, h l']
    rfl

/-- The simplices of `Idem` that are nondegenerate are exactly the chains `idemChainE`. -/
theorem idem_mem_nonDegenerate_iff {n : ℕ} (s : (Idem : SSet.{u}) _⦋n⦌) :
    s ∈ (Idem : SSet.{u}).nonDegenerate n ↔ s = idemChainE n := by
  cases n with
  | zero =>
    simp only [SSet.nonDegenerate_zero, Set.mem_univ, true_iff]
    exact ComposableArrows.ext₀ rfl
  | succ n =>
    change s ∉ (Idem : SSet.{u}).degenerate (n + 1) ↔ _
    rw [idem_mem_degenerate_iff]
    constructor
    · intro h
      apply eq_idemChainE
      intro i
      have hi : ¬ s.map (homOfLE (Fin.castSucc_le_succ i)) =
          (1 : ULift.{u} WalkingIdempotentEnd) := fun h' ↦ h ⟨i, h'⟩
      revert hi
      generalize (s.map (homOfLE (Fin.castSucc_le_succ i)) : ULift.{u} WalkingIdempotentEnd) = x
      rcases x with ⟨_ | _⟩
      · exact fun hi ↦ (hi rfl).elim
      · exact fun _ ↦ rfl
    · rintro rfl ⟨i, hi⟩
      rw [idemChainE_map, ite_eq_right (Fin.castSucc_lt_succ (i := i)).ne] at hi
      exact WalkingIdempotentEnd.noConfusion (congrArg ULift.down hi)

/-- HTT Remark 4.4.5.3. `Idem` has exactly one nondegenerate simplex in each dimension. -/
theorem existsUnique_idem_nonDegenerate (n : ℕ) :
    ∃! s : (Idem : SSet.{u}) _⦋n⦌, s ∈ (Idem : SSet.{u}).nonDegenerate n :=
  ⟨idemChainE n, (idem_mem_nonDegenerate_iff _).2 rfl,
    fun s hs ↦ (idem_mem_nonDegenerate_iff s).1 hs⟩

/-- HTT Remark 4.4.5.3. The nondegenerate simplices of `Idem` are closed under face maps. -/
theorem idem_δ_mem_nonDegenerate {n : ℕ} (i : Fin (n + 2)) {s : (Idem : SSet.{u}) _⦋n + 1⦌}
    (hs : s ∈ (Idem : SSet.{u}).nonDegenerate (n + 1)) :
    (Idem : SSet.{u}).δ i s ∈ (Idem : SSet.{u}).nonDegenerate n := by
  rw [idem_mem_nonDegenerate_iff] at hs ⊢
  subst hs
  change idemRestrict (SimplexCategory.δ i) (idemChainE (n + 1)) = idemChainE n
  refine CategoryTheory.Functor.hext (fun _ ↦ Subsingleton.elim _ _) ?_
  intro k l f
  apply heq_of_eq
  change (if i.succAbove k = i.succAbove l then (1 : ULift.{u} WalkingIdempotentEnd)
      else ⟨.idempotent⟩) = if k = l then 1 else ⟨.idempotent⟩
  simp only [Fin.succAbove_right_inj]

/-- The nondegenerate simplices of `K` are closed under face maps. -/
def NonDegenerateClosedUnderFaces (K : SSet.{u}) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 2)) (x : K _⦋n + 1⦌), x ∈ K.nonDegenerate (n + 1) →
    K.δ i x ∈ K.nonDegenerate n

/-- If the nondegenerate simplices are closed under faces, they are closed under all
injective simplicial operators. -/
theorem NonDegenerateClosedUnderFaces.map_mono {K : SSet.{u}} (hK : NonDegenerateClosedUnderFaces K)
    {m m' : ℕ} (i : ⦋m'⦌ ⟶ ⦋m⦌) [Mono i] {x : K _⦋m⦌} (hx : x ∈ K.nonDegenerate m) :
    K.map i.op x ∈ K.nonDegenerate m' := by
  induction m generalizing m' with
  | zero =>
    obtain rfl : m' = 0 := Nat.le_zero.1 (SimplexCategory.len_le_of_mono i)
    rw [SimplexCategory.eq_id_of_mono i, op_id, Functor.map_id_apply]
    exact hx
  | succ m ih =>
    by_cases hs : Function.Surjective i.toOrderHom
    · have : Epi i := SimplexCategory.epi_iff_surjective.2 hs
      obtain rfl : m' = m + 1 :=
        le_antisymm (SimplexCategory.len_le_of_mono i) (SimplexCategory.len_le_of_epi i)
      rw [SimplexCategory.eq_id_of_mono i, op_id, Functor.map_id_apply]
      exact hx
    · obtain ⟨j, θ, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective i hs
      have : Mono θ := mono_of_mono θ (SimplexCategory.δ j)
      rw [op_comp, Functor.map_comp_apply]
      exact ih θ (hK m j x hx)

/-- `K` has exactly one nondegenerate simplex in each dimension. -/
def HasUniqueNonDegenerateSimplices (K : SSet.{u}) : Prop :=
  ∀ n : ℕ, ∃! x : K _⦋n⦌, x ∈ K.nonDegenerate n

namespace HasUniqueNonDegenerateSimplices

variable {K L : SSet.{u}}

/-- The nondegenerate simplex of dimension `n`. -/
noncomputable def simplex (hK : HasUniqueNonDegenerateSimplices K) (n : ℕ) : K _⦋n⦌ :=
  (hK n).exists.choose

theorem simplex_mem (hK : HasUniqueNonDegenerateSimplices K) (n : ℕ) :
    hK.simplex n ∈ K.nonDegenerate n :=
  (hK n).exists.choose_spec

theorem eq_simplex (hK : HasUniqueNonDegenerateSimplices K) {n : ℕ} {x : K _⦋n⦌}
    (hx : x ∈ K.nonDegenerate n) : x = hK.simplex n :=
  (hK n).unique hx (hK.simplex_mem n)

/-- Every simplex is a degeneracy of the nondegenerate simplex of some dimension. -/
theorem exists_eq_map_simplex (hK : HasUniqueNonDegenerateSimplices K) {n : ℕ} (y : K _⦋n⦌) :
    ∃ (m : ℕ) (f : ⦋n⦌ ⟶ ⦋m⦌), Epi f ∧ y = K.map f.op (hK.simplex m) := by
  obtain ⟨m, f, hf, ⟨z, hz⟩, rfl⟩ := K.exists_nonDegenerate y
  exact ⟨m, f, hf, by rw [← hK.eq_simplex hz]⟩

/-- An operator applied to the nondegenerate simplex only depends on the epimorphic part
of its image factorization. -/
theorem map_simplex_eq (hK : HasUniqueNonDegenerateSimplices K)
    (hKf : NonDegenerateClosedUnderFaces K)
    {n m : ℕ} (g : ⦋n⦌ ⟶ ⦋m⦌) :
    K.map g.op (hK.simplex m) = K.map (factorThruImage g).op (hK.simplex (image g).len) := by
  conv_lhs => rw [← image.fac g, op_comp, Functor.map_comp_apply]
  congr 1
  exact hK.eq_simplex (hKf.map_mono (m' := (image g).len) (image.ι g) (hK.simplex_mem m))

theorem exists_comparisonValue (hK : HasUniqueNonDegenerateSimplices K)
    (hL : HasUniqueNonDegenerateSimplices L)
    {n : ℕ} (y : K _⦋n⦌) :
    ∃ s : L _⦋n⦌, ∃ (m : ℕ) (f : ⦋n⦌ ⟶ ⦋m⦌),
      Epi f ∧ y = K.map f.op (hK.simplex m) ∧ s = L.map f.op (hL.simplex m) := by
  obtain ⟨m, f, hf, hy⟩ := hK.exists_eq_map_simplex y
  exact ⟨_, m, f, hf, hy, rfl⟩

/-- The value of the comparison on a simplex. -/
noncomputable def comparisonValue (hK : HasUniqueNonDegenerateSimplices K)
    (hL : HasUniqueNonDegenerateSimplices L)
    {n : ℕ} (y : K _⦋n⦌) : L _⦋n⦌ :=
  (exists_comparisonValue hK hL y).choose

theorem comparisonValue_eq (hK : HasUniqueNonDegenerateSimplices K)
    (hL : HasUniqueNonDegenerateSimplices L)
    {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) [Epi f] :
    comparisonValue hK hL (K.map f.op (hK.simplex m)) = L.map f.op (hL.simplex m) := by
  obtain ⟨m₂, f₂, hf₂, hy₂, hs⟩ :=
    (exists_comparisonValue hK hL (K.map f.op (hK.simplex m))).choose_spec
  obtain rfl : m = m₂ := K.unique_nonDegenerate_dim _ f ⟨_, hK.simplex_mem m⟩ rfl f₂
    ⟨_, hK.simplex_mem m₂⟩ hy₂
  obtain rfl : f = f₂ := K.unique_nonDegenerate_map _ f ⟨_, hK.simplex_mem m⟩ rfl f₂
    ⟨_, hK.simplex_mem m⟩ hy₂
  exact hs

/-- The comparison map between two simplicial sets with unique nondegenerate simplices
closed under faces. -/
noncomputable def hom (hK : HasUniqueNonDegenerateSimplices K)
    (hKf : NonDegenerateClosedUnderFaces K)
    (hL : HasUniqueNonDegenerateSimplices L) (hLf : NonDegenerateClosedUnderFaces L) : K ⟶ L where
  app d := ↾fun y ↦ comparisonValue hK hL (n := d.unop.len) y
  naturality := by
    rintro ⟨⟨n⟩⟩ ⟨⟨n'⟩⟩ ⟨g⟩
    ext y
    obtain ⟨m, f, hf, hy, hs⟩ := (exists_comparisonValue hK hL (n := n) y).choose_spec
    change comparisonValue hK hL (K.map g.op y) = L.map g.op (comparisonValue hK hL y)
    change _ = L.map g.op (exists_comparisonValue hK hL (n := n) y).choose
    rw [hs, hy, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp,
      hK.map_simplex_eq hKf, hL.map_simplex_eq hLf]
    exact comparisonValue_eq hK hL _

theorem hom_app (hK : HasUniqueNonDegenerateSimplices K)
    (hKf : NonDegenerateClosedUnderFaces K)
    (hL : HasUniqueNonDegenerateSimplices L) (hLf : NonDegenerateClosedUnderFaces L) {n m : ℕ}
    (f : ⦋n⦌ ⟶ ⦋m⦌) [Epi f] :
    (hom hK hKf hL hLf).app (op ⦋n⦌) (K.map f.op (hK.simplex m)) = L.map f.op (hL.simplex m) :=
  comparisonValue_eq hK hL f

theorem hom_comp_hom (hK : HasUniqueNonDegenerateSimplices K)
    (hKf : NonDegenerateClosedUnderFaces K)
    (hL : HasUniqueNonDegenerateSimplices L) (hLf : NonDegenerateClosedUnderFaces L) :
    hom hK hKf hL hLf ≫ hom hL hLf hK hKf = 𝟙 K := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  ext y
  obtain ⟨m, f, hf, rfl⟩ := hK.exists_eq_map_simplex y
  change (hom hL hLf hK hKf).app _ ((hom hK hKf hL hLf).app _ (K.map f.op (hK.simplex m))) = _
  rw [hom_app, hom_app]
  rfl

/-- Two simplicial sets with exactly one nondegenerate simplex in each dimension and
nondegenerate simplices closed under faces are isomorphic. -/
noncomputable def iso (hK : HasUniqueNonDegenerateSimplices K)
    (hKf : NonDegenerateClosedUnderFaces K)
    (hL : HasUniqueNonDegenerateSimplices L) (hLf : NonDegenerateClosedUnderFaces L) : K ≅ L where
  hom := hom hK hKf hL hLf
  inv := hom hL hLf hK hKf
  hom_inv_id := hom_comp_hom hK hKf hL hLf
  inv_hom_id := hom_comp_hom hL hLf hK hKf

/-- Maps out of `K` that send nondegenerate simplices to nondegenerate simplices of `L`
agree. -/
theorem hom_ext (hK : HasUniqueNonDegenerateSimplices K) (hL : HasUniqueNonDegenerateSimplices L)
    {φ ψ : K ⟶ L} (hφ : ∀ n, φ.app (op ⦋n⦌) (hK.simplex n) ∈ L.nonDegenerate n)
    (hψ : ∀ n, ψ.app (op ⦋n⦌) (hK.simplex n) ∈ L.nonDegenerate n) : φ = ψ := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  ext y
  obtain ⟨m, f, hf, rfl⟩ := hK.exists_eq_map_simplex y
  change φ.app _ (K.map f.op _) = ψ.app _ (K.map f.op _)
  rw [NatTrans.naturality_apply φ, NatTrans.naturality_apply ψ, hL.eq_simplex (hφ m),
    hL.eq_simplex (hψ m)]

end HasUniqueNonDegenerateSimplices

/-- `Idem` has exactly one nondegenerate simplex in each dimension. -/
theorem idem_hasUniqueNonDegenerateSimplices :
    HasUniqueNonDegenerateSimplices (Idem : SSet.{u}) :=
  existsUnique_idem_nonDegenerate

/-- The nondegenerate simplices of `Idem` are closed under faces. -/
theorem idem_nonDegenerateClosedUnderFaces : NonDegenerateClosedUnderFaces (Idem : SSet.{u}) :=
  fun _ i _ hx ↦ idem_δ_mem_nonDegenerate i hx

/-- HTT Remark 4.4.5.3. A simplicial set with exactly one nondegenerate simplex in each
dimension, whose nondegenerate simplices are closed under face maps, is isomorphic to
`Idem`. -/
noncomputable def isoIdem {K : SSet.{u}} (hK : HasUniqueNonDegenerateSimplices K)
    (hKf : NonDegenerateClosedUnderFaces K) : K ≅ Idem :=
  HasUniqueNonDegenerateSimplices.iso hK hKf idem_hasUniqueNonDegenerateSimplices
    idem_nonDegenerateClosedUnderFaces

/-- HTT Remark 4.4.5.3. The isomorphism with `Idem` is unique. -/
theorem iso_idem_ext {K : SSet.{u}} (hK : HasUniqueNonDegenerateSimplices K)
    (e₁ e₂ : K ≅ Idem) : e₁ = e₂ :=
  Iso.ext (HasUniqueNonDegenerateSimplices.hom_ext hK idem_hasUniqueNonDegenerateSimplices
    (fun n ↦ (SSet.nonDegenerate_iff_of_isIso e₁.hom _).2 (hK.simplex_mem n))
    (fun n ↦ (SSet.nonDegenerate_iff_of_isIso e₂.hom _).2 (hK.simplex_mem n)))

/-- HTT Remark 4.4.5.3. `Idem` is characterized up to unique isomorphism by having exactly
one nondegenerate simplex in each dimension, closed under face maps. -/
theorem nonempty_unique_iso_idem {K : SSet.{u}} (hK : HasUniqueNonDegenerateSimplices K)
    (hKf : NonDegenerateClosedUnderFaces K) : Nonempty (Unique (K ≅ Idem)) :=
  ⟨{ default := isoIdem hK hKf
     uniq e := iso_idem_ext hK e _ }⟩

/-! ### Lemma 4.4.5.9 -/

/-- The retraction `F : Idem▷ ⟶ Idem` of HTT Lemma 4.4.5.9 on the Book right cone.
The shared construction keeps each simplex of `Idem` and sends the arrows into the
cone point to `e`, as in the proof in HTT. -/
noncomputable def idemRightConeRetraction : simplicialRightCone (Idem : SSet.{u}) ⟶ Idem :=
  LeanFormalizations.Quasicategories.idemConeRetraction

/-- HTT Lemma 4.4.5.9. `Idem` is a retract of its right cone: the retraction is a
left inverse of the inclusion `Idem ⊆ Idem▷`. -/
theorem simplicialRightConeDiagram_app_idemRightConeRetraction :
    simplicialRightConeDiagram.app (Idem : SSet.{u}) ≫ idemRightConeRetraction = 𝟙 Idem :=
  LeanFormalizations.Quasicategories.simplicialJoinInl_idemConeRetraction

/-- HTT Lemma 4.4.5.9. The inclusion `Idem ⊆ Idem▷` has a left inverse. -/
theorem exists_simplicialRightCone_idem_retraction :
    ∃ F : simplicialRightCone (Idem : SSet.{u}) ⟶ Idem,
      simplicialRightConeDiagram.app (Idem : SSet.{u}) ≫ F = 𝟙 Idem :=
  ⟨_, simplicialRightConeDiagram_app_idemRightConeRetraction⟩

/-! ### Weak contractibility and Lemma 4.4.5.10 -/

/-- Every standard simplex is weakly contractible. -/
theorem isWeaklyContractible_stdSimplex (n : SimplexCategory) :
    IsWeaklyContractible (SSet.stdSimplex.{u}.obj n) :=
  simplicialGeometricWeakEquivalences_stdSimplex _

/-- A retract of a weakly contractible simplicial set is weakly contractible. -/
theorem IsWeaklyContractible.of_retract {A B : SSet.{u}} (i : A ⟶ B) (r : B ⟶ A)
    (h : i ≫ r = 𝟙 A) (hB : IsWeaklyContractible B) : IsWeaklyContractible A := by
  rw [isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map] at hB ⊢
  let F := LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u}
  have hA : SSet.stdSimplex.isTerminalObj₀.from A = i ≫ SSet.stdSimplex.isTerminalObj₀.from B :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hB' : SSet.stdSimplex.isTerminalObj₀.from B = r ≫ SSet.stdSimplex.isTerminalObj₀.from A :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨⟨inv (F.map (SSet.stdSimplex.isTerminalObj₀.from B)) ≫ F.map r, ?_, ?_⟩⟩
  · rw [hA, F.map_comp, Category.assoc, IsIso.hom_inv_id_assoc, ← F.map_comp, h, F.map_id]
  · rw [Category.assoc, ← F.map_comp, ← hB', IsIso.inv_hom_id]

/-- The opposite of a right cone is a left cone, in the shared join model. -/
private noncomputable def opJoinPointIso (K : SSet.{u}) :
    (LeanFormalizations.Quasicategories.simplicialJoin K (Δ[0] : SSet.{u})).op ≅
      LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) K.op :=
  LeanFormalizations.Quasicategories.simplicialJoinOpIso K Δ[0] ≪≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso
      ((SSet.stdSimplex.opIso ⦋0⦌).prod (Iso.refl K.op))

private theorem opJoinPointIso_inr (K : SSet.{u}) :
    SSet.opFunctor.map
        (LeanFormalizations.Quasicategories.simplicialJoinInr K (Δ[0] : SSet.{u})) ≫
      (opJoinPointIso K).hom =
      (SSet.stdSimplex.opIso ⦋0⦌).hom ≫
        LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K.op := by
  rw [opJoinPointIso, Iso.trans_hom, ← Category.assoc,
    LeanFormalizations.Quasicategories.simplicialJoinOpIso_inr]
  exact LeanFormalizations.Quasicategories.simplicialJoinInl_naturality
    (SSet.stdSimplex.opIso ⦋0⦌).hom (𝟙 K.op)

/-- The inclusion of the cone point into a right cone `K▷ = K ⋆ Δ⁰` is right
anodyne. This is the opposite of the shared theorem that the cone point of a left
cone is left anodyne. -/
theorem isRightAnodyne_simplicialRightConePoint (K : SSet.{u}) :
    IsRightAnodyne (simplicialRightConePoint.app K) := by
  rw [isRightAnodyne_iff_rightAnodyneExtensions]
  intro E B p hp
  let F := SSet.opEquivalence.{u}.functor
  let j := LeanFormalizations.Quasicategories.simplicialJoinInr K (Δ[0] : SSet.{u})
  change HasLiftingProperty j p
  apply (F.hasLiftingProperty_iff_of_isEquivalence j p).1
  let e : Arrow.mk (F.map j) ≅
      Arrow.mk (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) K.op) :=
    Arrow.isoMk (SSet.stdSimplex.opIso ⦋0⦌) (opJoinPointIso K) (opJoinPointIso_inr K).symm
  exact (HasLiftingProperty.iff_of_arrow_iso_left e (F.map p)).2
    (LeanFormalizations.Quasicategories.leftAnodyneExtensions_simplicialJoinInl_point K.op _
      ((LeanFormalizations.Quasicategories.rightFibrations_iff_op_leftFibrations p).1 hp))

/-- Every right cone `K▷` is weakly contractible. -/
theorem isWeaklyContractible_simplicialRightCone (K : SSet.{u}) :
    IsWeaklyContractible (simplicialRightCone K) :=
  (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_of_isRightAnodyne
      (isRightAnodyne_simplicialRightConePoint K))).1 (isWeaklyContractible_stdSimplex ⦋0⦌)

/-- A retract of a right cone is weakly contractible: if the inclusion `K ⊆ K▷` has a
left inverse, then `K` is weakly contractible. -/
theorem isWeaklyContractible_of_simplicialRightCone_retraction {K : SSet.{u}}
    (F : simplicialRightCone K ⟶ K) (hF : simplicialRightConeDiagram.app K ≫ F = 𝟙 K) :
    IsWeaklyContractible K :=
  IsWeaklyContractible.of_retract _ F hF (isWeaklyContractible_simplicialRightCone K)

/-- HTT Lemma 4.4.5.10. The ∞-category `Idem` is weakly contractible. -/
theorem isWeaklyContractible_idem : IsWeaklyContractible (Idem : SSet.{u}) :=
  isWeaklyContractible_of_simplicialRightCone_retraction _
    simplicialRightConeDiagram_app_idemRightConeRetraction

/-- A map of simplicial sets is an isomorphism if composition with it is bijective on
maps from every standard simplex. -/
theorem isIso_of_bijective_comp {A B : SSet.{u}} (f : A ⟶ B)
    (h : ∀ n : ℕ, Function.Bijective (fun x : (Δ[n] : SSet.{u}) ⟶ A ↦ x ≫ f)) : IsIso f := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  induction d using Opposite.rec with
  | op d =>
  rw [isIso_iff_bijective]
  have e : (fun a ↦ f.app (op d) a) =
      SSet.yonedaEquiv ∘ (fun x : (Δ[d.len] : SSet.{u}) ⟶ A ↦ x ≫ f) ∘ SSet.yonedaEquiv.symm := by
    funext a
    simp [SSet.yonedaEquiv_comp]
  change Function.Bijective (fun a ↦ f.app (op d) a)
  rw [e]
  exact SSet.yonedaEquiv.bijective.comp ((h d.len).comp SSet.yonedaEquiv.symm.bijective)

/-! ### Undercategories of nerves

The category `C` has objects in `Type v` and morphisms in `Type u`, so that its nerve
is a simplicial set in universe `max v u`. This covers `R` and the walking idempotent,
with objects in `Type`, as well as categories that are small relative to `u`. -/

section NerveUndercategory

variable {C : Type v} [Category.{u} C]

/-- The join `Δ⁰ ⋆ Δⁿ` is `Δⁿ⁺¹`, with the point at vertex `0`. -/
noncomputable def joinPointStdIso (n : ℕ) :
    simplicialJoin (Δ[0] : SSet.{u}) Δ[n] ≅ Δ[n + 1] :=
  LeanFormalizations.Quasicategories.prefixPointJoinStdIso n

theorem joinPointStdIso_inl (n : ℕ) :
    simplicialJoinInl (Δ[0] : SSet.{u}) Δ[n] ≫ (joinPointStdIso n).hom =
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) :=
  LeanFormalizations.Quasicategories.prefixPointJoinStdIso_point n

theorem joinPointStdIso_inr (n : ℕ) :
    simplicialJoinInr (Δ[0] : SSet.{u}) Δ[n] ≫ (joinPointStdIso n).hom =
      SSet.stdSimplex.δ (0 : Fin (n + 2)) :=
  LeanFormalizations.Quasicategories.prefixPointJoinStdIso_base n

/-- Maps from the join `Δ⁰ ⋆ Δⁿ` to a nerve are chains of `n + 1` composable arrows. -/
noncomputable def joinPointChainEquiv (n : ℕ) :
    (simplicialJoin (Δ[0] : SSet.{max v u}) Δ[n] ⟶ nerve C) ≃ ComposableArrows C (n + 1) :=
  ((joinPointStdIso n).homCongr (Iso.refl _)).trans SSet.yonedaEquiv

theorem joinPointChainEquiv_apply (n : ℕ)
    (f : simplicialJoin (Δ[0] : SSet.{max v u}) Δ[n] ⟶ nerve C) :
    joinPointChainEquiv n f = SSet.yonedaEquiv ((joinPointStdIso n).inv ≫ f) := by
  change SSet.yonedaEquiv ((joinPointStdIso n).inv ≫ f ≫ 𝟙 _) = _
  rw [Category.comp_id]

/-- The point of the join goes to the first object of the chain. -/
theorem joinPointChainEquiv_point (c : C) (n : ℕ)
    (f : simplicialJoin (Δ[0] : SSet.{max v u}) Δ[n] ⟶ nerve C) :
    simplicialJoinInl Δ[0] Δ[n] ≫ f = SSet.const (nerveVertex c) ↔
      (joinPointChainEquiv n f).obj 0 = c := by
  have h : simplicialJoinInl Δ[0] Δ[n] ≫ f =
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) ≫ (joinPointStdIso n).inv ≫ f := by
    rw [← joinPointStdIso_inl, Category.assoc, Iso.hom_inv_id_assoc]
  rw [h, joinPointChainEquiv_apply, ← SSet.yonedaEquiv.injective.eq_iff, SSet.yonedaEquiv_const,
    ← SSet.yonedaEquiv_naturality]
  constructor
  · intro h'
    exact congrArg (fun x : (nerve C) _⦋0⦌ ↦ nerveEquiv x) h'
  · intro h'
    exact nerveEquiv.injective h'

/-- The base `Δⁿ` of the join goes to the chain without its first object. -/
theorem joinPointChainEquiv_base (n : ℕ)
    (f : simplicialJoin (Δ[0] : SSet.{max v u}) Δ[n] ⟶ nerve C) :
    SSet.yonedaEquiv (simplicialJoinInr Δ[0] Δ[n] ≫ f) = (joinPointChainEquiv n f).δ₀ := by
  have h : simplicialJoinInr Δ[0] Δ[n] ≫ f =
      SSet.stdSimplex.δ 0 ≫ (joinPointStdIso n).inv ≫ f := by
    rw [← joinPointStdIso_inr, Category.assoc, Iso.hom_inv_id_assoc]
  rw [h, joinPointChainEquiv_apply, SSet.stdSimplex.yonedaEquiv_δ_comp]
  rfl

/-- Postcomposition with the nerve of a functor composes the chains with it. -/
theorem joinPointChainEquiv_comp {D : Type v} [Category.{u} D] (n : ℕ)
    (f : simplicialJoin (Δ[0] : SSet.{max v u}) Δ[n] ⟶ nerve C) (G : C ⥤ D) :
    joinPointChainEquiv n (f ≫ nerveMap G) = joinPointChainEquiv n f ⋙ G := by
  rw [joinPointChainEquiv_apply, joinPointChainEquiv_apply, ← Category.assoc,
    SSet.yonedaEquiv_comp]
  rfl

/-- An `n`-simplex of the undercategory of `N(C)` at an object `c` is a chain of
`n + 1` composable arrows of `C` starting at `c`. This is the undercategory form of
the description of overcategories of nerves in HTT Remark 1.2.9.6. -/
noncomputable def nerveUndercategoryHomEquiv (c : C) (n : ℕ) :
    (Δ[n] ⟶ simplicialUndercategory (SSet.const (nerveVertex c) : Δ[0] ⟶ nerve C)) ≃
      { F : ComposableArrows C (n + 1) // F.obj 0 = c } :=
  (simplicialUndercategoryHomEquiv _ Δ[n]).trans
    ((joinPointChainEquiv n).subtypeEquiv (joinPointChainEquiv_point c n))

/-- The projection of a simplex of the undercategory forgets the first object of its
chain. -/
theorem nerveUndercategoryHomEquiv_projection (c : C) (n : ℕ)
    (x : Δ[n] ⟶ simplicialUndercategory (SSet.const (nerveVertex c) : Δ[0] ⟶ nerve C)) :
    SSet.yonedaEquiv (x ≫ simplicialUndercategoryProjection _) =
      (nerveUndercategoryHomEquiv c n x).val.δ₀ := by
  rw [simplicialUndercategoryProjection_homEquiv]
  exact joinPointChainEquiv_base n _

theorem const_nerveVertex_comp {D : Type v} [Category.{u} D] (G : C ⥤ D) (c : C) :
    𝟙 (Δ[0] : SSet.{max v u}) ≫ SSet.const (nerveVertex c) ≫ nerveMap G =
      SSet.const (nerveVertex (G.obj c)) := by
  rw [Category.id_comp, SSet.const_comp]
  congr 1
  exact nerveMap_app_mk₀ G c

/-- Changing the ambient nerve along a functor composes the chains with it. -/
theorem nerveUndercategoryHomEquiv_change {D : Type v} [Category.{u} D] (G : C ⥤ D) (c : C)
    (n : ℕ)
    (x : Δ[n] ⟶ simplicialUndercategory (SSet.const (nerveVertex c) : Δ[0] ⟶ nerve C)) :
    (nerveUndercategoryHomEquiv (G.obj c) n
        (x ≫ simplicialUndercategoryChange _ (𝟙 _) (nerveMap G)
          (const_nerveVertex_comp G c))).val =
      (nerveUndercategoryHomEquiv c n x).val ⋙ G := by
  change joinPointChainEquiv n _ = joinPointChainEquiv n _ ⋙ G
  rw [simplicialUndercategoryHomEquiv_change, ← joinPointChainEquiv_comp]
  congr 1
  rw [show (𝟙 (Δ[0] : SSet.{max v u}) ×ₘ 𝟙 (Δ[n] : SSet.{max v u})) =
      𝟙 ((Δ[0] : SSet.{max v u}), (Δ[n] : SSet.{max v u})) from rfl,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- At an initial object the undercategory projection of the nerve is an isomorphism:
every chain extends uniquely by the arrow out of the initial object. -/
theorem isIso_simplicialUndercategoryProjection_nerve_of_isInitial {c : C} (hc : IsInitial c) :
    IsIso (simplicialUndercategoryProjection
      (SSet.const (nerveVertex c) : Δ[0] ⟶ nerve C)) := by
  apply isIso_of_bijective_comp
  intro n
  let E := nerveUndercategoryHomEquiv c n
  have key : (fun x ↦ x ≫ simplicialUndercategoryProjection _) =
      SSet.yonedaEquiv.symm ∘ (fun F : { F : ComposableArrows C (n + 1) // F.obj 0 = c } ↦
        F.val.δ₀) ∘ E := by
    funext x
    apply SSet.yonedaEquiv.injective
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    exact nerveUndercategoryHomEquiv_projection c n x
  rw [key]
  refine SSet.yonedaEquiv.symm.bijective.comp (Function.Bijective.comp ⟨?_, ?_⟩ E.bijective)
  · rintro ⟨F, hF⟩ ⟨G, hG⟩ h
    apply Subtype.ext
    have h₀ : F.obj' 0 = G.obj' 0 := hF.trans hG.symm
    refine ComposableArrows.ext_succ h₀ h ?_
    exact (hc.ofIso (eqToIso hF.symm)).hom_ext _ _
  · intro σ
    exact ⟨⟨σ.precomp (hc.to σ.left), rfl⟩, rfl⟩

end NerveUndercategory

/-! ### Lemma 4.4.5.11 -/

/-- The undercategory of a vertex of a quasicategory is weakly contractible: the
identity is cofinal, so by Theorem 4.1.3.1 its comma objects are weakly
contractible. -/
theorem isWeaklyContractible_simplicialUndercategory_vertex {D : SSet.{u}} [D.Quasicategory]
    (d : D _⦋0⦌) : IsWeaklyContractible (simplicialUndercategory (SSet.const d : Δ[0] ⟶ D)) :=
  (isWeaklyContractible_iff_of_iso (asIso (pullback.snd (𝟙 D) _))).1
    ((isCofinal_iff_isWeaklyContractible_pullback (𝟙 D)).1 (isCofinal_of_isIso _) d)

/-- The vertex `X` of `Idem`. -/
abbrev idemVertex : (Idem : SSet.{u}) _⦋0⦌ := nerveVertex (SingleObj.star _)

theorem const_idemVertex_comp :
    𝟙 (Δ[0] : SSet.{u}) ≫ SSet.const idemVertex ≫ idemToIdemPlus.{u} =
      SSet.const (nerveVertex X) :=
  const_nerveVertex_comp idemInclusion _

/-- The undercategory of `Idem` at `X` maps to the undercategory of `Idem⁺` at `X`. -/
noncomputable def idemUndercategoryChange :
    simplicialUndercategory (SSet.const idemVertex.{u} : Δ[0] ⟶ Idem) ⟶
      simplicialUndercategory (SSet.const (nerveVertex X) : Δ[0] ⟶ IdemPlus.{u}) :=
  simplicialUndercategoryChange _ (𝟙 _) idemToIdemPlus const_idemVertex_comp

@[reassoc]
theorem idemUndercategoryChange_projection :
    idemUndercategoryChange.{u} ≫ simplicialUndercategoryProjection _ =
      simplicialUndercategoryProjection _ ≫ idemToIdemPlus :=
  simplicialUndercategoryChange_projection _ _ _ _

/-- On chains, `Idem_{X/} ⟶ Idem⁺_{X/}` composes with the inclusion `Idem ⊆ Idem⁺`. -/
theorem nerveUndercategoryHomEquiv_idemUndercategoryChange (n : ℕ)
    (x : (Δ[n] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const idemVertex.{u})) :
    (nerveUndercategoryHomEquiv X n (x ≫ idemUndercategoryChange)).val =
      (nerveUndercategoryHomEquiv (SingleObj.star _) n x).val ⋙ idemInclusion :=
  nerveUndercategoryHomEquiv_change idemInclusion _ n x

/-- The comparison from `Idem_{X/}` to the comma object `Idem ×_{Idem⁺} Idem⁺_{X/}`. -/
noncomputable def idemCommaComparison :
    simplicialUndercategory (SSet.const idemVertex.{u} : Δ[0] ⟶ Idem) ⟶
      pullback idemToIdemPlus.{u}
        (simplicialUndercategoryProjection (SSet.const (nerveVertex X) : Δ[0] ⟶ IdemPlus)) :=
  pullback.lift (simplicialUndercategoryProjection _) idemUndercategoryChange
    idemUndercategoryChange_projection.symm

@[reassoc (attr := simp)]
theorem idemCommaComparison_fst :
    idemCommaComparison.{u} ≫ pullback.fst _ _ = simplicialUndercategoryProjection _ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem idemCommaComparison_snd :
    idemCommaComparison.{u} ≫ pullback.snd _ _ = idemUndercategoryChange :=
  pullback.lift_snd _ _ _

/-- The comma object `Idem ×_{Idem⁺} Idem⁺_{X/}` is the undercategory `Idem_{X/}`.
A chain of `R` that starts at `X` and continues in `Idem` lies in `Idem`. -/
instance isIso_idemCommaComparison : IsIso idemCommaComparison.{u} := by
  apply isIso_of_bijective_comp
  intro n
  let E := nerveUndercategoryHomEquiv (C := WalkingIdempotent.{u}) (SingleObj.star _) n
  let E' := nerveUndercategoryHomEquiv (C := WalkingRetract) X n
  have hchange (x : (Δ[n] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const idemVertex.{u})) :
      (E' (x ≫ idemUndercategoryChange)).val = (E x).val ⋙ idemInclusion :=
    nerveUndercategoryHomEquiv_idemUndercategoryChange n x
  constructor
  · intro x y hxy
    have h := congrArg (· ≫ pullback.snd _ _) hxy
    simp only [Category.assoc, idemCommaComparison_snd] at h
    apply E.injective
    apply Subtype.ext
    apply idemInclusion_comp_injective
    rw [← hchange, ← hchange, h]
  · intro z
    let a := z ≫ pullback.fst _ _
    let b := z ≫ pullback.snd _ _
    have w : a ≫ idemToIdemPlus = b ≫ simplicialUndercategoryProjection _ := by
      simp only [a, b, Category.assoc, pullback.condition]
    let Fp := E' b
    have hδ : Fp.val.δ₀ = SSet.yonedaEquiv a ⋙ idemInclusion := by
      rw [← nerveUndercategoryHomEquiv_projection, ← w, SSet.yonedaEquiv_comp]
      rfl
    have hall : ∀ k, Fp.val.obj k = X := by
      intro k
      induction k using Fin.cases with
      | zero => exact Fp.property
      | succ j => exact CategoryTheory.Functor.congr_obj hδ j
    let F := idemChainOfX Fp.val hall
    have hF : F ⋙ idemInclusion = Fp.val := idemChainOfX_comp Fp.val hall
    refine ⟨E.symm ⟨F, rfl⟩, ?_⟩
    apply pullback.hom_ext
    · simp only [Category.assoc, idemCommaComparison_fst]
      apply SSet.yonedaEquiv.injective
      rw [nerveUndercategoryHomEquiv_projection, Equiv.apply_symm_apply]
      apply idemInclusion_comp_injective
      change ComposableArrows.δ₀ (F ⋙ idemInclusion) = _
      rw [hF, hδ]
    · simp only [Category.assoc, idemCommaComparison_snd]
      apply E'.injective
      apply Subtype.ext
      rw [hchange, Equiv.apply_symm_apply]
      exact hF

/-- HTT Lemma 4.4.5.11. The inclusion `Idem ⊆ Idem⁺` is a cofinal map of simplicial
sets. -/
theorem isCofinal_idemToIdemPlus : IsCofinal idemToIdemPlus.{u} := by
  rw [isCofinal_iff_isWeaklyContractible_pullback]
  intro d
  obtain ⟨c, rfl⟩ := nerveVertex_surjective d
  cases c with
  | X =>
    exact (isWeaklyContractible_iff_of_iso (asIso idemCommaComparison.{u})).1
      (isWeaklyContractible_simplicialUndercategory_vertex idemVertex)
  | Y =>
    have := isIso_simplicialUndercategoryProjection_nerve_of_isInitial isInitialY
    exact (isWeaklyContractible_iff_of_iso (asIso (pullback.fst idemToIdemPlus _))).2
      isWeaklyContractible_idem

end HigherToposTheory

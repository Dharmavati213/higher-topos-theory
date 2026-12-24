module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Strict local lifting along finite monomorphisms

Let `(C, J)` be a small site and `f : F ⟶ G` a map of simplicial presheaves on `C`. A lifting
problem for a map `i : K ⟶ L` of simplicial sets against `f` at `T` is a commutative square
`K ⟶ F(T)`, `L ⟶ G(T)`. Such problems form a presheaf of sets on `C`, and so do the actual maps
`L ⟶ F(T)`. Sending a map to its two composites is a map of presheaves; `f` has the *local
right lifting property* against `i` (`LocallyLift J i f`) when this map is locally surjective
in the sense of Mathlib's `Presheaf.IsLocallySurjective`. Concretely
(`locallyLift_iff`, `liftSieve_iff`), the restrictions of each square to the arrows of a
covering sieve admit actual lifts satisfying both equations on the nose.

`f` is a *strict local acyclic fibration* (`StrictLocalAcyclic J f`) when it has the local
lifting property against every boundary inclusion `∂Δ[n] ⟶ Δ[n]`, `n ≥ 0`. This is the notion of
local acyclic fibration of
[Dugger–Hollander–Isaksen, *Hypercovers and simplicial presheaves*, §5](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/DHI.pdf#page=13),
used in the hypercover description of the shape of
[HTT Example 7.1.6.9(2)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=733)
(April 2017, printed p. 715).

## Main results

- `localLift_iso`, `localLift_comp`, `localLift_sigmaMap`, `localLift_pushout`: the class of
  maps against which `f` locally lifts contains isomorphisms and is closed under composition,
  finite coproducts and cobase change.
- `localLift_finite_mono`: a strict local acyclic fibration locally lifts against every
  monomorphism `K ⟶ L` with `L` finite. The proof attaches the finitely many cells of each
  stage of Mathlib's relative skeleton `SSet.skeletonOfMono`; for the next stage it refines each
  arrow of the previous covering sieve by a further covering sieve (the transitivity axiom).

Only finitely many sieves are intersected at any step. The Cantor-space fixture on Hub #4070
(not formalized here) shows that the finiteness of `L` cannot be dropped.

This follows the sketch on Hub #4070.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.StrictLocalLifting

noncomputable section

variable {C : Type u} [SmallCategory C]
variable {F G : Cᵒᵖ ⥤ SSet.{u}} {K L M : SSet.{u}}

/-- A lifting problem for `i : K ⟶ L` against `f : F ⟶ G` at `T`. -/
@[ext] structure Square (i : K ⟶ L) (f : F ⟶ G) (T : Cᵒᵖ) where
  /-- The map on the source of `i`. -/
  top : K ⟶ F.obj T
  /-- The map on the target of `i`. -/
  bottom : L ⟶ G.obj T
  comm : top ≫ f.app T = i ≫ bottom

/-- Restriction of a lifting problem along an arrow of `Cᵒᵖ`. -/
def Square.restrict {i : K ⟶ L} {f : F ⟶ G} {T V : Cᵒᵖ}
    (s : Square i f T) (g : T ⟶ V) : Square i f V where
  top := s.top ≫ F.map g
  bottom := s.bottom ≫ G.map g
  comm := by
    rw [Category.assoc, f.naturality, ← Category.assoc, s.comm, Category.assoc]

/-- The presheaf of lifting problems. -/
def squarePresheaf (i : K ⟶ L) (f : F ⟶ G) : Cᵒᵖ ⥤ Type u where
  obj T := Square i f T
  map g := TypeCat.ofHom fun s => s.restrict g
  map_id _ := by
    ext s <;> simp [Square.restrict]
  map_comp _ _ := by
    ext s <;> simp [Square.restrict]

/-- The presheaf of maps `L ⟶ F(T)`. -/
def liftPresheaf (L : SSet.{u}) (F : Cᵒᵖ ⥤ SSet.{u}) : Cᵒᵖ ⥤ Type u where
  obj T := L ⟶ F.obj T
  map g := TypeCat.ofHom fun ℓ => ℓ ≫ F.map g
  map_id _ := by ext ℓ; simp
  map_comp _ _ := by ext ℓ; simp

/-- A map `L ⟶ F(T)` determines the lifting problem it solves. -/
def liftComparison (i : K ⟶ L) (f : F ⟶ G) :
    liftPresheaf L F ⟶ squarePresheaf i f where
  app T := TypeCat.ofHom fun ℓ => ⟨i ≫ ℓ, ℓ ≫ f.app T, Category.assoc _ _ _⟩
  naturality {T V} g := by
    ext ℓ
    change L ⟶ F.obj T at ℓ
    refine Square.ext ?_ ?_
    · change i ≫ ℓ ≫ F.map g = (i ≫ ℓ) ≫ F.map g
      rw [Category.assoc]
    · change (ℓ ≫ F.map g) ≫ f.app V = (ℓ ≫ f.app T) ≫ G.map g
      rw [Category.assoc, f.naturality, ← Category.assoc]

/-- The sieve of arrows along which a lifting problem acquires an actual solution. -/
abbrev liftSieve {i : K ⟶ L} {f : F ⟶ G} {T : C} (s : Square i f (op T)) : Sieve T :=
  Presheaf.imageSieve (liftComparison i f) s

theorem liftSieve_iff {i : K ⟶ L} {f : F ⟶ G} {T V : C}
    (s : Square i f (op T)) (g : V ⟶ T) :
    liftSieve s g ↔ ∃ ℓ : L ⟶ F.obj (op V),
      i ≫ ℓ = s.top ≫ F.map g.op ∧ ℓ ≫ f.app (op V) = s.bottom ≫ G.map g.op := by
  constructor
  · rintro ⟨ℓ, h⟩
    exact ⟨ℓ, congrArg Square.top h, congrArg Square.bottom h⟩
  · rintro ⟨ℓ, h₁, h₂⟩
    exact ⟨ℓ, Square.ext h₁ h₂⟩

/-- `f` has the local right lifting property against `i`. -/
abbrev LocallyLift (J : GrothendieckTopology C) (i : K ⟶ L) (f : F ⟶ G) : Prop :=
  Presheaf.IsLocallySurjective J (liftComparison i f)

theorem locallyLift_iff (J : GrothendieckTopology C) (i : K ⟶ L) (f : F ⟶ G) :
    LocallyLift J i f ↔ ∀ (T : C) (s : Square i f (op T)), liftSieve s ∈ J T := by
  constructor
  · intro h T s
    exact Presheaf.imageSieve_mem J (liftComparison i f) s
  · intro h
    exact ⟨fun {T} s => h T s⟩

/-- Restate local lifting with explicit equations. -/
theorem locallyLift_iff_exists (J : GrothendieckTopology C) (i : K ⟶ L) (f : F ⟶ G) :
    LocallyLift J i f ↔ ∀ (T : C) (a : K ⟶ F.obj (op T)) (b : L ⟶ G.obj (op T)),
      a ≫ f.app (op T) = i ≫ b →
        ∃ S ∈ J T, ∀ ⦃V : C⦄ (g : V ⟶ T), S g → ∃ ℓ : L ⟶ F.obj (op V),
          i ≫ ℓ = a ≫ F.map g.op ∧ ℓ ≫ f.app (op V) = b ≫ G.map g.op := by
  rw [locallyLift_iff]
  constructor
  · intro h T a b w
    exact ⟨_, h T ⟨a, b, w⟩, fun V g hg => (liftSieve_iff ⟨a, b, w⟩ g).1 hg⟩
  · intro h T s
    obtain ⟨S, hS, hl⟩ := h T s.top s.bottom s.comm
    exact J.superset_covering (fun V g hg => (liftSieve_iff s g).2 (hl g hg)) hS

theorem localLift_iso (J : GrothendieckTopology C) (i : K ⟶ L) [IsIso i] (f : F ⟶ G) :
    LocallyLift J i f := by
  apply (locallyLift_iff J i f).2
  intro T s
  refine J.superset_covering (show ⊤ ≤ liftSieve s from ?_) (J.top_mem T)
  intro V g _
  apply (liftSieve_iff s g).2
  refine ⟨inv i ≫ s.top ≫ F.map g.op, by simp, ?_⟩
  calc
    (inv i ≫ s.top ≫ F.map g.op) ≫ f.app (op V) =
        inv i ≫ (s.top ≫ f.app (op T)) ≫ G.map g.op := by
      simp only [Category.assoc, f.naturality]
    _ = s.bottom ≫ G.map g.op := by rw [s.comm]; simp

theorem localLift_comp (J : GrothendieckTopology C)
    {i : K ⟶ L} {j : L ⟶ M} {f : F ⟶ G}
    (hi : LocallyLift J i f) (hj : LocallyLift J j f) :
    LocallyLift J (i ≫ j) f := by
  apply (locallyLift_iff J (i ≫ j) f).2
  intro T s
  let s₁ : Square i f (op T) :=
    ⟨s.top, j ≫ s.bottom, by simpa only [Category.assoc] using s.comm⟩
  have h₁ := (locallyLift_iff J i f).1 hi T s₁
  apply J.transitive h₁ (liftSieve s)
  intro V g hg
  obtain ⟨a, ha₁, ha₂⟩ := (liftSieve_iff s₁ g).1 hg
  let s₂ : Square j f (op V) :=
    ⟨a, s.bottom ≫ G.map g.op, by simpa [s₁, Category.assoc] using ha₂⟩
  refine J.superset_covering ?_ ((locallyLift_iff J j f).1 hj V s₂)
  intro W h hh
  obtain ⟨b, hb₁, hb₂⟩ := (liftSieve_iff s₂ h).1 hh
  change liftSieve s (h ≫ g)
  apply (liftSieve_iff s (h ≫ g)).2
  refine ⟨b, ?_, ?_⟩
  · change j ≫ b = a ≫ F.map h.op at hb₁
    change i ≫ a = s.top ≫ F.map g.op at ha₁
    rw [Category.assoc, hb₁, ← Category.assoc, ha₁, Category.assoc, op_comp, F.map_comp]
  · simpa [s₂, op_comp, Category.assoc] using hb₂

private theorem finiteSieveInf_cover (J : GrothendieckTopology C) {T : C}
    {ι : Type*} (S : ι → Sieve T) (hS : ∀ k, S k ∈ J T) (A : Finset ι) :
    A.inf S ∈ J T := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert k A hk ih =>
    rw [Finset.inf_insert]
    exact J.intersection_covering (hS k) ih

theorem localLift_sigmaMap (J : GrothendieckTopology C)
    {ι : Type u} [Finite ι]
    {A B : ι → SSet.{u}} (j : ∀ k, A k ⟶ B k) {f : F ⟶ G}
    (hj : ∀ k, LocallyLift J (j k) f) :
    LocallyLift J (Limits.Sigma.map j) f := by
  classical
  let := Fintype.ofFinite ι
  apply (locallyLift_iff J (Limits.Sigma.map j) f).2
  intro T s
  let sq (k : ι) : Square (j k) f (op T) :=
    ⟨Sigma.ι A k ≫ s.top, Sigma.ι B k ≫ s.bottom, by
      rw [Category.assoc, s.comm, ← Category.assoc, Sigma.ι_map, Category.assoc]⟩
  let R := Finset.univ.inf (fun k => liftSieve (sq k))
  have hR : R ∈ J T := finiteSieveInf_cover J _
    (fun k => (locallyLift_iff J (j k) f).1 (hj k) T (sq k)) _
  refine J.superset_covering ?_ hR
  intro V g hg
  have hmem (k : ι) : liftSieve (sq k) g :=
    (Finset.inf_le (Finset.mem_univ k) : R ≤ _) g hg
  choose a ha₁ ha₂ using fun k => (liftSieve_iff (sq k) g).1 (hmem k)
  apply (liftSieve_iff s g).2
  refine ⟨Sigma.desc a, ?_, ?_⟩
  · apply Sigma.hom_ext
    intro k
    rw [← Category.assoc, Sigma.ι_map, Category.assoc, Sigma.ι_comp_desc]
    simpa [sq, Category.assoc] using ha₁ k
  · apply Sigma.hom_ext
    intro k
    rw [← Category.assoc, Sigma.ι_comp_desc]
    simpa [sq, Category.assoc] using ha₂ k

theorem localLift_pushout (J : GrothendieckTopology C)
    {A B K L : SSet.{u}} {t : A ⟶ K} {l : A ⟶ B} {r : K ⟶ L} {b : B ⟶ L}
    (P : IsPushout t l r b) {f : F ⟶ G}
    (hl : LocallyLift J l f) : LocallyLift J r f := by
  apply (locallyLift_iff J r f).2
  intro T s
  let sq : Square l f (op T) :=
    ⟨t ≫ s.top, b ≫ s.bottom, by
      rw [Category.assoc, s.comm, ← Category.assoc, P.w, Category.assoc]⟩
  refine J.superset_covering ?_ ((locallyLift_iff J l f).1 hl T sq)
  intro V g hg
  obtain ⟨a, ha₁, ha₂⟩ := (liftSieve_iff sq g).1 hg
  have hh : t ≫ (s.top ≫ F.map g.op) = l ≫ a := by
    simpa [sq, Category.assoc] using ha₁.symm
  let z := P.desc (s.top ≫ F.map g.op) a hh
  apply (liftSieve_iff s g).2
  refine ⟨z, P.inl_desc _ _ _, ?_⟩
  apply P.hom_ext
  · rw [← Category.assoc, P.inl_desc, Category.assoc, f.naturality, ← Category.assoc, s.comm,
      Category.assoc]
  · rw [← Category.assoc, P.inr_desc]
    simpa [sq, Category.assoc] using ha₂

/-- **Strict local acyclic fibration.** Local lifting against every boundary inclusion. -/
def StrictLocalAcyclic (J : GrothendieckTopology C) (f : F ⟶ G) : Prop :=
  ∀ n : ℕ, LocallyLift J (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι f

open SSet.relativeCellComplexOfMono

/-- The original map into the `n`-th relative skeleton. -/
def stageMap (i : K ⟶ L) (n : ℕ) : K ⟶ SSet.skeletonOfMono i n :=
  Subcomplex.lift i (le_sup_left : Subcomplex.range i ≤ _)

@[reassoc (attr := simp)]
theorem stageMap_ι (i : K ⟶ L) (n : ℕ) :
    stageMap i n ≫ (SSet.skeletonOfMono i n).ι = i := rfl

theorem stageMap_succ (i : K ⟶ L) (n : ℕ) :
    stageMap i n ≫ SSet.relativeCellComplexOfMono.r i n = stageMap i (n + 1) := by
  apply (cancel_mono (SSet.skeletonOfMono i (n + 1)).ι).1
  rfl

private theorem isIso_lift_of_eq_range (i : K ⟶ L) [Mono i] (A : L.Subcomplex)
    (h : Subcomplex.range i ≤ A) (e : A = Subcomplex.range i) :
    IsIso (Subcomplex.lift i h) := by
  subst e
  exact inferInstanceAs (IsIso (Subcomplex.toRange i))

private theorem isIso_ι_of_eq_top (A : L.Subcomplex) (e : A = ⊤) : IsIso A.ι := by
  subst e
  exact inferInstanceAs (IsIso (Subcomplex.topIso L).hom)

/-- **Local lifting along finite monomorphisms.** A strict local acyclic fibration has the local
right lifting property against every monomorphism `i : K ⟶ L` with `L` finite. -/
theorem localLift_finite_mono (J : GrothendieckTopology C)
    (i : K ⟶ L) [Mono i] [L.Finite] {f : F ⟶ G}
    (hf : StrictLocalAcyclic J f) : LocallyLift J i f := by
  have hs (n : ℕ) : LocallyLift J (stageMap i n) f := by
    induction n with
    | zero =>
      have : IsIso (stageMap i 0) := isIso_lift_of_eq_range i (SSet.skeletonOfMono i 0)
        le_sup_left (skeletonOfMono_zero i)
      exact localLift_iso J (stageMap i 0) f
    | succ n ih =>
      have : Finite (Cell i n) := Finite.of_injective
        (fun c : Cell i n => c.simplex) (fun a b h => Cell.ext h)
      have hl : LocallyLift J (SSet.relativeCellComplexOfMono.l i n) f :=
        localLift_sigmaMap J (fun _ : Cell i n => (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι)
          (fun _ => hf n)
      have hr := localLift_pushout J (SSet.relativeCellComplexOfMono.isPushout i n) hl
      rw [← stageMap_succ]
      exact localLift_comp J ih hr
  obtain ⟨d, hd⟩ := L.hasDimensionLT_of_finite
  have ht : SSet.skeletonOfMono i d = ⊤ := by
    apply (Subcomplex.eq_top_iff_of_hasDimensionLT _ d).2
    intro k hk x hx
    exact (mem_skeletonOfMono_obj_iff_of_nonDegenerate i ⟨x, hx⟩ d).2 (Or.inr hk)
  have := isIso_ι_of_eq_top _ ht
  have hh := localLift_comp J (hs d) (localLift_iso J (SSet.skeletonOfMono i d).ι f)
  rwa [stageMap_ι] at hh

end

end HigherToposTheory.StrictLocalLifting

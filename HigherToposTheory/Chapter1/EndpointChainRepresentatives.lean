module

public import HigherToposTheory.Chapter1.EndpointChainFlags
public import Mathlib.Data.Finset.Sort

/-!
# Representatives of simplices of the finite-chain homs

An increasing flag has a largest finite support. Its elements in order
give an injectively labelled ordinal representing the flag. Arbitrary
representatives need not inject into the poset: we first restrict their
ordinal to the *positions used* by the flag, and only then identify equal
labels. Two composable flags can be represented in a single ordinal.
-/

@[expose] public section

open CategoryTheory Opposite SimplicialThickening
open scoped Classical Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.EndpointChain

noncomputable section

/-- An arrow in one degree, bundled with its endpoints. This lets us compare
representatives in different ordinals without arbitrary endpoint transports. -/
structure Cell (D : SmallSimplicialCategory.{u}) (k : SimplexCategoryᵒᵖ) where
  src : D
  tgt : D
  val : (src ⟶[SSet.{u}] tgt).obj k

namespace Cell

variable {C D E : SmallSimplicialCategory.{u}} {k l : SimplexCategoryᵒᵖ}

/-- Apply an enriched functor at one degree. -/
def push (F : C ⟶ D) (p : Cell C k) : Cell D k :=
  ⟨F.obj p.src, F.obj p.tgt, (F.map _ _).app k p.val⟩

theorem push_push (F : C ⟶ D) (G : D ⟶ E) (p : Cell C k) :
    push G (push F p) = push (F ≫ G) p := rfl

/-- Apply a simplex operator to the arrow. -/
def restrict (α : k ⟶ l) (p : Cell C k) : Cell C l :=
  ⟨p.src, p.tgt, (p.src ⟶[SSet.{u}] p.tgt).map α p.val⟩

theorem restrict_push (F : C ⟶ D) (α : k ⟶ l) (p : Cell C k) :
    restrict α (push F p) = push F (restrict α p) :=
  congrArg (Cell.mk _ _) ((F.map _ _).naturality_apply α p.val).symm

/-- The identity at one degree. -/
def identity (k : SimplexCategoryᵒᵖ) (X : C) : Cell C k :=
  ⟨X, X, (eId SSet.{u} X).app k PUnit.unit⟩

theorem push_identity (F : C ⟶ D) (X : C) :
    push F (identity k X) = identity k (F.obj X) :=
  congrArg (Cell.mk _ _) (congr($(F.map_id X).app k PUnit.unit))

/-- Compose a composable pair in one degree. -/
def composite {X Y Z : C} (p : (X ⟶[SSet.{u}] Y).obj k) (q : (Y ⟶[SSet.{u}] Z).obj k) :
    Cell C k := ⟨X, Z, (eComp SSet.{u} X Y Z).app k ⟨p, q⟩⟩

theorem push_composite (F : C ⟶ D) {X Y Z : C}
    (p : (X ⟶[SSet.{u}] Y).obj k) (q : (Y ⟶[SSet.{u}] Z).obj k) :
    push F (composite (C := C) p q) =
      composite (C := D) ((F.map X Y).app k p) ((F.map Y Z).app k q) :=
  congrArg (Cell.mk _ _) (congr($(F.map_comp X Y Z).app k ⟨p, q⟩))

theorem mk_injective (X Y : C) : Function.Injective (@Cell.mk C k X Y) := by
  intro p q h
  exact eq_of_heq (Cell.mk.inj h).2.2

/-- Change endpoints by equality without changing the bundled cell. -/
def atEndpoints (p : Cell C k) {X Y : C} (h : p.src = X) (h' : p.tgt = Y) :
    (X ⟶[SSet.{u}] Y).obj k := h ▸ h' ▸ p.val

theorem mk_atEndpoints (p : Cell C k) {X Y : C} (h : p.src = X) (h' : p.tgt = Y) :
    Cell.mk X Y (p.atEndpoints h h') = p := by
  subst X Y
  rfl

private theorem transport {x y z w : D} (hx : x = z) (hy : y = w)
    {p : (x ⟶[SSet.{u}] y).obj k} {q : (z ⟶[SSet.{u}] w).obj k}
    (h : Cell.mk x y p = Cell.mk z w q) :
    (eqToHom (show (x ⟶[SSet.{u}] y) = (z ⟶[SSet.{u}] w) by rw [hx, hy])).app k p = q := by
  subst z w
  exact mk_injective x y h

theorem functor_ext {F G : C ⟶ D}
    (h : ∀ (k : SimplexCategoryᵒᵖ) (p : Cell C k), push F p = push G p) : F = G := by
  have ho : ∀ X, F.obj X = G.obj X := fun X ↦
    congrArg Cell.src (h (op ⦋0⦌) (identity _ X))
  refine EnrichedFunctor.ext _ ho (fun X Y ↦ ?_)
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro p
  exact transport (ho X) (ho Y) (h k ⟨X, Y, p⟩)

end Cell

/-- The finite ordinal in the universe of the poset. -/
abbrev Index (n : ℕ) := ULift.{u} (Fin (n + 1))

/-- The actual ordinal thickening in the Book. -/
abbrev Thick (n : ℕ) : SmallSimplicialCategory.{u} :=
  cosimplicialThickening.{u}.obj ⦋n⦌

variable {A : Type u} [PartialOrder A] {n m : ℕ} {k : SimplexCategoryᵒᵖ}

abbrev simplexMap (f : Index.{u} n →o A) : Thick n ⟶ flagCategory A :=
  fromOrdinal f

abbrev thickMap (f : Index.{u} m →o Index.{u} n) : Thick.{u} m ⟶ Thick.{u} n :=
  SimplicialThickening.functor f

/-- Enumerate an endpoint chain without repetitions, even when the interval
in the ambient poset is infinite. -/
theorem enumerate {a b : A} (s : EndpointChain a b) :
    ∃ (n : ℕ) (f : Index.{u} n ↪o A), ∀ x, x ∈ Set.range f ↔ x ∈ s.chain.finset := by
  let : LinearOrder (↥s.chain.finset) :=
    { (inferInstance : PartialOrder (↥s.chain.finset)) with
      le_total := s.chain.comparable
      toDecidableLE := Classical.decRel _ }
  have hc : 0 < Fintype.card (↥s.chain.finset) := Fintype.card_pos_iff.mpr ⟨⟨a, s.left⟩⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  let e := Fintype.orderIsoFinOfCardEq (↥s.chain.finset) hn
  let f : Index.{u} n ↪o A :=
    { toFun := fun i ↦ (e i.down).val
      inj' := fun _ _ h ↦ ULift.down_injective (e.injective (Subtype.ext h))
      map_rel_iff' := by
        intro i j
        exact e.le_iff_le }
  refine ⟨n, f, fun x ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨i, rfl⟩
    exact (e i.down).property
  · intro hx
    exact ⟨ULift.up (e.symm ⟨x, hx⟩), congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩

section Pull

variable {J : Type u} [LinearOrder J] [Fintype J]

/-- Pull back a flag along an ordered enumeration of its labels. -/
def pull (f : J ↪o A) {i j : J}
    (p : (nerve (EndpointChain (f i) (f j))).obj k) :
    (nerve (Path i j)).obj k where
  obj l :=
    { I := {t | f t ∈ (p.obj l).chain.finset}
      left := (p.obj l).left
      right := (p.obj l).right
      left_le := fun _ h ↦ f.le_iff_le.mp ((p.obj l).bounds h).1
      le_right := fun _ h ↦ f.le_iff_le.mp ((p.obj l).bounds h).2 }
  map h := ⟨⟨⟨fun _ ht ↦ (le_iff _ _).mp (p.map h).le ht⟩⟩⟩

/-- Only the top support needs to be in the image. -/
theorem image_pull (f : J ↪o A) {i j : J}
    (p : (nerve (EndpointChain (f i) (f j))).obj k)
    (h : ∀ x ∈ (p.obj (Fin.last _)).chain.finset, x ∈ Set.range f) :
    (nerveMap (image f.toOrderHom ⟨i⟩ ⟨j⟩)).app k (pull f p) = p := by
  apply nerve.ext_of_isThin
  funext l
  change (image f.toOrderHom ⟨i⟩ ⟨j⟩).obj ((pull f p).obj l) = p.obj l
  ext x
  rw [mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    obtain ⟨y, rfl⟩ := h x ((le_iff _ _).mp (p.monotone (Fin.le_last l)) hx)
    exact ⟨y, hx, rfl⟩

/-- Labels in a nondegenerate simplex preserve all the information of a flag. -/
theorem image_injective (f : J ↪o A) (i j : SimplicialThickening J) :
    Function.Injective ((nerveMap (image f.toOrderHom i j)).app k) := by
  intro p q h
  refine CategoryTheory.Functor.ext (fun l ↦ ?_) (by intros; rfl)
  apply Path.ext
  apply Set.ext
  intro x
  have hs : (image f.toOrderHom i j).obj (p.obj l) =
      (image f.toOrderHom i j).obj (q.obj l) :=
    congrArg (fun r ↦ r.obj l) h
  have hm := congrArg (fun s ↦ f x ∈ s.chain.finset) hs
  rw [mem_image, mem_image] at hm
  change (∃ y ∈ (p.obj l).I, f y = f x) = (∃ y ∈ (q.obj l).I, f y = f x) at hm
  simpa only [f.injective.eq_iff, exists_eq_right] using iff_of_eq hm

end Pull

/-- The maximal support of a flag of endpoint chains. -/
def support (x : Cell (flagCategory A) k) : Finset A :=
  (x.val.obj (Fin.last _)).chain.finset

/-- Ordinal positions used anywhere in a flag. -/
def positions (p : Cell (Thick.{u} n) k) : Set (Index.{u} n) :=
  let q : (nerve (Path p.src.as p.tgt.as)).obj k := p.val
  (q.obj (Fin.last _)).I

theorem mem_support (f : Index.{u} n →o A) (p : Cell (Thick.{u} n) k) (x : A) :
    x ∈ support (Cell.push (simplexMap f) p) ↔
      ∃ t ∈ positions p, f t = x :=
  mem_image f p.src p.tgt
    ((show (nerve (Path p.src.as p.tgt.as)).obj k from p.val).obj (Fin.last _)) x

/-- Every hom simplex comes from an injectively labelled ordinal. -/
theorem represent (x : Cell (flagCategory A) k) :
    ∃ (n : ℕ) (f : Index.{u} n ↪o A) (p : Cell (Thick.{u} n) k),
      Cell.push (simplexMap f.toOrderHom) p = x ∧ ∀ t, f t ∈ support x := by
  rcases x with ⟨⟨a⟩, ⟨b⟩, p⟩
  change (nerve (EndpointChain a b)).obj k at p
  obtain ⟨n, f, hf⟩ := enumerate (p.obj (Fin.last _))
  obtain ⟨i, rfl⟩ := (hf a).mpr (p.obj (Fin.last _)).left
  obtain ⟨j, rfl⟩ := (hf b).mpr (p.obj (Fin.last _)).right
  exact ⟨n, f, ⟨⟨i⟩, ⟨j⟩, pull f p⟩,
    congrArg (Cell.mk _ _) (image_pull f p (fun x hx ↦ (hf x).mpr hx)),
    fun t ↦ (hf (f t)).mp ⟨t, rfl⟩⟩

theorem simplexMap_injective (f : Index.{u} n ↪o A) :
    Function.Injective (Cell.push (k := k) (simplexMap f.toOrderHom)) := by
  rintro ⟨⟨i⟩, ⟨j⟩, p⟩ ⟨⟨i'⟩, ⟨j'⟩, q⟩ h
  obtain rfl : i = i' := f.injective (congrArg (fun x ↦ x.src.val) h)
  obtain rfl : j = j' := f.injective (congrArg (fun x ↦ x.tgt.val) h)
  exact congrArg (Cell.mk _ _)
    (image_injective (k := k) f ⟨i⟩ ⟨j⟩ (Cell.mk_injective _ _ h))

/-- Discard unused ordinal positions *before* passing to the distinct labels. -/
theorem restrictToSupport (p : Cell (Thick.{u} n) k) :
    ∃ (m : ℕ) (r : Index.{u} m ↪o Index.{u} n) (q : Cell (Thick.{u} m) k),
      Cell.push (thickMap r.toOrderHom) q = p ∧
        ∀ x, r x ∈ positions p := by
  let e := (OrderIso.refl (Index.{u} n)).toOrderEmbedding
  obtain ⟨m, r, q, hq, hr⟩ := represent (Cell.push (simplexMap e.toOrderHom) p)
  refine ⟨m, r, q, simplexMap_injective e ?_, ?_⟩
  · rw [Cell.push_push]
    have hh : simplexMap r.toOrderHom = thickMap r.toOrderHom ≫ simplexMap e.toOrderHom :=
      fromOrdinal_comp r.toOrderHom e.toOrderHom
    rw [← hh]
    exact hq
  · intro x
    obtain ⟨t, ht, he⟩ := (mem_support _ _ _).mp (hr x)
    change t = r x at he
    exact he ▸ ht

/-- Comparison of an arbitrary representative with an injective representative
of the same flag. The common flag maps to the former by inclusion of positions,
and to the latter by the monotone map labelling those positions. -/
theorem commonSource (f : Index.{u} n →o A) (p : Cell (Thick.{u} n) k)
    (g : Index.{u} m ↪o A) (q : Cell (Thick.{u} m) k)
    (h : Cell.push (simplexMap f) p = Cell.push (simplexMap g.toOrderHom) q) :
    ∃ (l : ℕ) (r : Index.{u} l →o Index.{u} n) (t : Index.{u} l →o Index.{u} m)
      (w : Cell (Thick.{u} l) k),
        Cell.push (thickMap r) w = p ∧ Cell.push (thickMap t) w = q ∧
        f.comp r = g.toOrderHom.comp t := by
  obtain ⟨l, r, w, hw, hr⟩ := restrictToSupport p
  have hs : ∀ i, ∃ j, g j = f (r i) := by
    intro i
    have hi := (mem_support f p (f (r i))).mpr ⟨_, hr i, rfl⟩
    rw [h] at hi
    obtain ⟨j, _, hj⟩ := (mem_support g.toOrderHom q _).mp hi
    exact ⟨j, hj⟩
  choose v hv using hs
  let t : Index.{u} l →o Index.{u} m :=
    ⟨v, fun {i j} hij ↦ g.le_iff_le.mp (by rw [hv, hv]; exact f.monotone (r.monotone hij))⟩
  have ht : f.comp r.toOrderHom = g.toOrderHom.comp t := by
    ext i
    exact (hv i).symm
  refine ⟨l, r.toOrderHom, t, w, hw, simplexMap_injective g ?_, ht⟩
  have h₁ : simplexMap (f.comp r.toOrderHom) = thickMap r.toOrderHom ≫ simplexMap f :=
    fromOrdinal_comp _ _
  have h₂ : simplexMap (g.toOrderHom.comp t) = thickMap t ≫ simplexMap g.toOrderHom :=
    fromOrdinal_comp _ _
  rw [Cell.push_push, ← h₂, ← ht, h₁, ← Cell.push_push, hw, h]

/-- Two composable flags lift to one ordinal with an identical middle vertex.
No simultaneous linear ordering of unrelated chains is needed. -/
theorem jointRepresent {a b c : A} (p : (nerve (EndpointChain a b)).obj k)
    (q : (nerve (EndpointChain b c)).obj k) :
    ∃ (n : ℕ) (f : Index.{u} n ↪o A) (i j l : Index.{u} n)
      (p' : (nerve (Path i j)).obj k) (q' : (nerve (Path j l)).obj k),
      Cell.push (simplexMap f.toOrderHom) ⟨⟨i⟩, ⟨j⟩, p'⟩ = ⟨⟨a⟩, ⟨b⟩, p⟩ ∧
      Cell.push (simplexMap f.toOrderHom) ⟨⟨j⟩, ⟨l⟩, q'⟩ = ⟨⟨b⟩, ⟨c⟩, q⟩ := by
  obtain ⟨n, f, hf⟩ := enumerate ((p.obj (Fin.last _)).comp (q.obj (Fin.last _)))
  have hp : ∀ x ∈ (p.obj (Fin.last _)).chain.finset, x ∈ Set.range f :=
    fun x hx ↦ (hf x).mpr ((mem_comp _ _ _).mpr (Or.inl hx))
  have hq : ∀ x ∈ (q.obj (Fin.last _)).chain.finset, x ∈ Set.range f :=
    fun x hx ↦ (hf x).mpr ((mem_comp _ _ _).mpr (Or.inr hx))
  obtain ⟨i, rfl⟩ := hp a (p.obj (Fin.last _)).left
  obtain ⟨j, rfl⟩ := hp b (p.obj (Fin.last _)).right
  obtain ⟨l, rfl⟩ := hq c (q.obj (Fin.last _)).right
  exact ⟨n, f, i, j, l, pull f p, pull f q,
    congrArg (Cell.mk _ _) (image_pull f p hp),
    congrArg (Cell.mk _ _) (image_pull f q hq)⟩

end

end HigherToposTheory.EndpointChain

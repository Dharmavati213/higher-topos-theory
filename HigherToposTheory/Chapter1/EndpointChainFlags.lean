module

public import HigherToposTheory.Chapter1.EndpointChain
public import HigherToposTheory.Chapter1.SimplicialNerve

/-!
# Endpoint flags on the ordinary nerve of a partially ordered set

For the finite-support version of HTT Example 1.1.5.9, a hom simplex is
an increasing flag of finite chains with the two fixed endpoints. Take
images of the paths in the ordinal thickening, not preimages: a degenerate
simplex of the poset can identify any number of labels.
-/

@[expose] public section

open CategoryTheory Opposite SimplicialThickening
open scoped Classical Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.EndpointChain

noncomputable section

variable {A : Type u} [PartialOrder A]

/-- Objects of the simplicial category with endpoint flags as hom simplices. -/
structure Point (A : Type u) where
  val : A

/-- The identity flag consists of the same singleton at all levels. -/
def unit (a : A) : 𝟙_ SSet.{u} ⟶ nerve (EndpointChain a a) where
  app _ := ↾fun _ ↦ (Functor.const _).obj (single a)
  naturality _ _ _ := by rfl

/-- Concatenate two flags by taking unions at each level. -/
def join (a b c : A) :
    nerve (EndpointChain a b) ⊗ nerve (EndpointChain b c) ⟶ nerve (EndpointChain a c) where
  app _ := ↾fun p ↦
    { obj := fun i ↦ (p.1.obj i).comp (p.2.obj i)
      map := fun f ↦ homOfLE (comp_mono (p.1.map f).le (p.2.map f).le) }
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro p
    apply nerve.ext_of_isThin
    rfl

instance : EnrichedCategory SSet.{u} (Point A) where
  Hom x y := nerve (EndpointChain x.val y.val)
  id x := unit x.val
  comp x y z := join x.val y.val z.val
  id_comp x y := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro s
    apply nerve.ext_of_isThin
    funext i
    exact single_comp (s.obj i)
  comp_id x y := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro s
    apply nerve.ext_of_isThin
    funext i
    exact comp_single (s.obj i)
  assoc w x y z := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro p
    apply nerve.ext_of_isThin
    funext i
    exact comp_assoc (p.1.obj i) (p.2.1.obj i) (p.2.2.obj i)

/-- The candidate simplicial category of finite-support paths in the poset. -/
abbrev flagCategory (A : Type u) [PartialOrder A] : SmallSimplicialCategory.{u} :=
  EnrichedCat.of SSet.{u} (Point A)

section Ordinal

variable {J K : Type u} [LinearOrder J] [Fintype J] [LinearOrder K] [Fintype K]

/-- A path on a finite ordinal has a finite support. -/
def ofPath {i j : J} (p : Path i j) : EndpointChain i j := by
  refine ⟨{ finset := p.I.toFinset
            nonempty := ⟨i, Set.mem_toFinset.mpr p.left⟩
            comparable := fun x y ↦ le_total x.val y.val },
    Set.mem_toFinset.mpr p.left, Set.mem_toFinset.mpr p.right, ?_⟩
  intro x hx
  exact ⟨p.left_le x (Set.mem_toFinset.mp hx), p.le_right x (Set.mem_toFinset.mp hx)⟩

@[simp]
theorem mem_ofPath {i j : J} (p : Path i j) (x : J) :
    x ∈ (ofPath p).chain.finset ↔ x ∈ p.I := Set.mem_toFinset

/-- The direct image of an ordinal path in the poset. -/
def image (f : J →o A) (i j : SimplicialThickening J) :
    (i ⟶ j) ⥤ EndpointChain (f i.as) (f j.as) where
  obj p := (ofPath p).map f
  map h := homOfLE (map_mono f (by
    refine (le_iff _ _).mpr ?_
    intro x hx
    exact (mem_ofPath _ _).mpr (h.1.1.1 ((mem_ofPath _ _).mp hx))))

@[simp]
theorem mem_image (f : J →o A) (i j : SimplicialThickening J)
    (p : i ⟶ j) (x : A) :
    x ∈ ((image f i j).obj p).chain.finset ↔ ∃ t ∈ p.I, f t = x := by
  change x ∈ ((ofPath p).map f).chain.finset ↔ _
  simp only [mem_map, mem_ofPath]

/-- Push an ordinal thickening into the flag category of a poset. -/
def fromOrdinal (f : J →o A) :
    EnrichedFunctor SSet.{u} (SimplicialThickening J) (Point A) where
  obj i := ⟨f i.as⟩
  map i j := nerveMap (image f i j)
  map_id i := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro s
    apply nerve.ext_of_isThin
    funext k
    change (image f i i).obj (𝟙 i) = single (f i.as)
    ext x
    simp only [mem_image, SimplicialThickening.id_I, Set.mem_singleton_iff, mem_single]
    simp [eq_comm]
  map_comp i j k := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro p
    apply nerve.ext_of_isThin
    funext l
    change (image f i k).obj (p.1.obj l ≫ p.2.obj l) =
      ((image f i j).obj (p.1.obj l)).comp ((image f j k).obj (p.2.obj l))
    ext x
    simp only [mem_comp, mem_image, SimplicialThickening.comp_I, Set.mem_union,
      or_and_right, exists_or]

/-- Compatibility with all ordinal maps, including repetitions. -/
theorem fromOrdinal_comp (f : J →o K) (g : K →o A) :
    fromOrdinal (g.comp f) =
      (SimplicialThickening.functor f).comp SSet.{u} (fromOrdinal g) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun i j ↦ ?_)
  change (fromOrdinal (g.comp f)).map i j ≫ 𝟙 _ = _
  rw [Category.comp_id]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro s
  apply nerve.ext_of_isThin
  funext l
  change (image (g.comp f) i j).obj (s.obj l) =
    (image g ⟨f i.as⟩ ⟨f j.as⟩).obj ((functorMap f i j).obj (s.obj l))
  ext x
  refine (mem_image _ _ _ _ _).trans (Iff.trans ?_
    (mem_image g ⟨f i.as⟩ ⟨f j.as⟩ ((functorMap f i j).obj (s.obj l)) x).symm)
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨f t, ⟨t, ht, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, rfl⟩

end Ordinal

/-- The order map on labels of a simplex of the ordinary nerve. -/
def labels {n : SimplexCategoryᵒᵖ} (s : (nerve A).obj n) :
    ULift.{u} (Fin (n.unop.len + 1)) →o A where
  toFun i := s.obj i.down
  monotone' _ _ h := s.monotone h

/-- The comparison on every simplex of the ordinary nerve. -/
def flagNerve (A : Type u) [PartialOrder A] :
    nerve A ⟶ simplicialNerveFunctor.obj (flagCategory A) where
  app _ := ↾fun s ↦ fromOrdinal (labels s)
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro s
    exact fromOrdinal_comp f.unop.toOrderHom.uliftMap (labels s)

end

end HigherToposTheory.EndpointChain

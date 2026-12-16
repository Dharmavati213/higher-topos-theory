module

public import HigherToposTheory.Chapter4.NecklaceMaps
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import HigherToposTheory.Chapter1.CoherentPosetHom

/-!
# The cube model of the coherent homs of necklaces

This module computes the coherent realization of a necklace. It is unit E2 of the Dugger–Spivak
route to HTT Proposition 2.2.4.1 (hub issue #1913, tracker hub issue #1871) and is not a
statement of HTT. Like `HigherToposTheory.Chapter4.NecklaceMaps` it is Book-local.

The references are Dugger and Spivak, *Rigidification of quasi-categories* (arXiv:0910.0814),
§3.6, Proposition 3.7 and Corollary 3.8, and Hebestreit, Heuts and Ruit, *A short proof of the
straightening theorem* (arXiv:2111.00069), §6. HHR record, in the display just before their
Proposition 6.2, that the hom between two joints of a necklace is the product of the homs of the
beads between them. Their Proposition 6.2 writes every coherent hom as a colimit over necklaces,
and item (i) of its unwinding describes the simplices of that hom by flags in necklaces.

The code follows the Book's `HigherToposTheory.Chapter1.EndpointChainFlags` (`unit`, `join` and
the enriched instance) and `HigherToposTheory.Chapter1.EndpointChainDescent` (`chart`,
`chart_comp`, `vtx`, which is `vertex` there, and `chart_obj`). The proof of
`necklaceThickeningIso` has the shape of the proof of `EndpointChain.realizationIso` in
`HigherToposTheory.Chapter1.CoherentPosetHom`.

## The necklace thickening

Let `T` be a necklace with vertices `0, …, N` (`N = T.dim`). The *necklace thickening*
`necklaceThickening T` has the vertices of `T` as objects. Its hom from `a` to `b` is the nerve of
the poset `NecklaceCubes.NecklacePath T a b` of the sets of vertices between `a` and `b` that
contain `a`, `b` and every joint strictly between `a` and `b`, ordered by inclusion. Composition
is union. This is the simplicial category written `N C_T` by Dugger and Spivak. It is a simplicial
subcategory of the ordinal thickening of `[0, N]`: the inclusion `necklaceThickeningInclusion` is
the identity on vertices and injective on hom simplices
(`necklaceThickeningInclusion_map_app_injective`).

## The cube model

`necklaceThickeningIso T : necklaceThickening T ≅ coherentRealization.obj (necklace T)` is Dugger
and Spivak's Proposition 3.7 for the Book's coherent realization. Dugger and Spivak present the
realization of `T` as an iterated pushout of the realizations of its beads. They then invert the
comparison map on each hom by cutting flags at the joints. Here the necklace thickening is shown
to have the universal property of the realization instead, as `EndpointChain.realizationIso`
does for the nerves of partial orders in `HigherToposTheory.Chapter1.CoherentPosetHom`. The
endpoint-chain model itself does not apply, since a necklace with more than one bead is not the
nerve of a partial order.

* *The unit* (`NecklaceCubes.necklaceUnit`). A simplex of `T` lies in a single bead, so under it
  the image of a path of its ordinal thickening contains no joint strictly inside. This gives a
  simplicial functor from its ordinal thickening to the necklace thickening
  (`NecklaceCubes.fromBead`).
* *Descent* (`NecklaceCubes.descend`). Let `θ` be a map from `T` to the simplicial nerve of `D`.
  The hom from `a` to `b` is evaluated by recursion on `b - a` (`NecklaceCubes.valMap`). If no
  joint lies strictly between `a` and `b`, then `[a, b]` lies in a bead. The retraction of
  `[0, N]` onto `[a, b]` (`NecklaceCubes.clampHom`) is then a simplex of `T`, and `θ` sends it
  to a simplicial functor on the ordinal thickening of `[0, N]`, which is applied to the flag.
  Otherwise every path from `a` to `b` passes through some joint `q` strictly between them; the
  flag is cut at `q`, and the values of the two halves are composed in `D`. Composition is
  preserved (`NecklaceCubes.valMap_comp`), by induction on `b - a`, comparing the chosen joint
  with the middle object. In a bead, clamping onto a smaller interval does not change values
  (`NecklaceCubes.push_chart_clampHom`).
* *Factorization and uniqueness.* The unit followed by the descended functor is `θ`
  (`NecklaceCubes.necklaceUnit_comp_descend`). Functors out of the necklace thickening are
  determined on the unit (`NecklaceCubes.necklaceThickening_hom_ext`), because every flag is a
  composite of flags inside beads, and these come from simplices of `T`.

## Homs and joint sets

`necklaceRealizedHomIso T a b` identifies the Book's coherent hom
`realizedHom coherentRealization coherentRealizationObjectsIso` between the vertices `a` and `b`
of `T` with the nerve of `NecklacePath T a b`. The isomorphism sends the vertex `a` of the
necklace thickening to the object labelled by `a` (`NecklaceCubes.necklaceThickeningIso_hom_obj`).

From the first to the last vertex the paths are the *joint sets* `JointSets T`: the subsets of
`Fin (N + 1)` containing every joint, ordered by inclusion. So the coherent hom from the first to
the last vertex is the nerve of `JointSets T` (`necklaceJointSetsIso`). This poset is the cube
with one coordinate for each vertex that is not a joint, as in Dugger and Spivak's
Corollary 3.8. The decomposition into a product of copies of `Δ[1]` is not formalized here.

## Naturality

Let `f : T ⟶ T'` be a map of necklaces with vertex map `φ = NecklaceVertexMap.ofHom f`. Taking
images under `φ` gives `necklaceThickeningMap φ`. An image contains the joints of `T'`, because
every joint of `T'` is the image of a joint of `T`
(`NecklaceVertexMap.exists_isNecklaceJoint_apply_eq`). Taking images is functorial
(`necklaceThickeningMap_id`, `necklaceThickeningMap_comp`). The isomorphisms of the cube model are
natural (`necklaceThickeningIso_inv_naturality`), and so on coherent homs
(`necklaceRealizedHomIso_naturality'`). On joint sets the map of coherent homs is `S ↦ φ(S)`
(`jointSetsMap`, `necklaceJointSetsIso_naturality`).

## Contractibility

For `a ≤ b` the set of all vertices from `a` to `b` is the top path (`NecklacePath.top`). So the
coherent hom from `a` to `b` is weakly contractible
(`isWeaklyContractible_realizedHom_necklace_of_le`), as in the last sentence of Dugger and
Spivak's Corollary 3.8. From the first to the last vertex this is
`isWeaklyContractible_realizedHom_necklace`. That case also follows from
`isCategoricalInterval_necklaceShape`, by inner anodyne invariance; the proof here goes through
the cube.

The description of all coherent homs by flagged necklaces (Dugger–Spivak Corollary 4.4, HHR
Proposition 6.2) is a later unit of the tracker and is not part of this module.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet EnrichedCategory MonoidalCategory
open HigherToposTheory.EndpointChain (Cell Index Thick thickMap)
open LeanFormalizations.Quasicategories.RightMappingComparison
  (realizedHom realizedHomMap homMap homMap_comp)
open scoped Simplicial Classical

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Joint sets -/

/-- **The joint sets of a necklace.** The sets of vertices of the necklace `T` that contain all
joints of `T`, ordered by inclusion. Their nerve is the coherent hom of `T` from its first to its
last vertex (`necklaceJointSetsIso`). It is a cube with one coordinate for each vertex that is not
a joint. -/
@[ext]
structure JointSets (T : NecklaceShape.{u}) : Type u where
  /-- The set of vertices. -/
  carrier : Set (Fin (T.dim + 1))
  /-- The set contains every joint. -/
  joint_mem : ∀ p : Fin (T.dim + 1), IsNecklaceJoint T.beads p → p ∈ carrier

namespace JointSets

variable {T : NecklaceShape.{u}}

instance : PartialOrder (JointSets T) :=
  PartialOrder.lift JointSets.carrier fun _ _ h ↦ JointSets.ext h

theorem le_iff {S S' : JointSets T} : S ≤ S' ↔ S.carrier ⊆ S'.carrier :=
  Iff.rfl

/-- The set of all vertices is the top joint set. -/
instance : OrderTop (JointSets T) where
  top := ⟨Set.univ, fun _ _ ↦ Set.mem_univ _⟩
  le_top _ := Set.subset_univ _

@[simp]
theorem carrier_top : (⊤ : JointSets T).carrier = Set.univ :=
  rfl

end JointSets

/-! ### Paths through the joints -/

namespace NecklaceCubes

variable (T : NecklaceShape.{u})

/-- A vertex `p` of the necklace `T` is a joint. -/
abbrev IsJoint (p : Index.{u} T.dim) : Prop :=
  IsNecklaceJoint T.beads p.down

/-- A path from `a` to `b` in the necklace thickening of `T`: a set of vertices from `a` to `b`
containing `a`, `b` and every joint strictly between them. -/
@[ext]
structure NecklacePath (a b : Index.{u} T.dim) where
  /-- The vertices of the path. -/
  I : Set (Index.{u} T.dim)
  /-- The path contains its first vertex. -/
  left : a ∈ I
  /-- The path contains its last vertex. -/
  right : b ∈ I
  /-- The vertices of the path are at least `a`. -/
  left_le : ∀ x ∈ I, a ≤ x
  /-- The vertices of the path are at most `b`. -/
  le_right : ∀ x ∈ I, x ≤ b
  /-- The path contains every joint strictly between `a` and `b`. -/
  joint_mem : ∀ p, IsJoint T p → a < p → p < b → p ∈ I

variable {T}

namespace NecklacePath

instance (a b : Index.{u} T.dim) : PartialOrder (NecklacePath T a b) :=
  PartialOrder.lift NecklacePath.I fun _ _ h ↦ NecklacePath.ext h

theorem le_iff {a b : Index.{u} T.dim} {P Q : NecklacePath T a b} : P ≤ Q ↔ P.I ⊆ Q.I :=
  Iff.rfl

theorem le {a b : Index.{u} T.dim} (P : NecklacePath T a b) : a ≤ b :=
  P.left_le b P.right

/-- The path with the single vertex `a`. -/
def single (a : Index.{u} T.dim) : NecklacePath T a a where
  I := {a}
  left := rfl
  right := rfl
  left_le _ hx := (Set.mem_singleton_iff.1 hx).ge
  le_right _ hx := (Set.mem_singleton_iff.1 hx).le
  joint_mem _ _ h₁ h₂ := absurd (h₁.trans h₂) (lt_irrefl _)

theorem eq_single {a : Index.{u} T.dim} (P : NecklacePath T a a) : P = single a := by
  ext x
  exact ⟨fun h ↦ le_antisymm (P.le_right x h) (P.left_le x h), fun h ↦ h ▸ P.left⟩

/-- Concatenation of paths by union. -/
def comp {a b c : Index.{u} T.dim} (P : NecklacePath T a b) (Q : NecklacePath T b c) :
    NecklacePath T a c where
  I := P.I ∪ Q.I
  left := Or.inl P.left
  right := Or.inr Q.right
  left_le x := by
    rintro (h | h)
    exacts [P.left_le x h, P.le.trans (Q.left_le x h)]
  le_right x := by
    rintro (h | h)
    exacts [(P.le_right x h).trans Q.le, Q.le_right x h]
  joint_mem p hp h₁ h₂ := by
    rcases lt_trichotomy p b with h | rfl | h
    · exact Or.inl (P.joint_mem p hp h₁ h)
    · exact Or.inl P.right
    · exact Or.inr (Q.joint_mem p hp h h₂)

@[simp]
theorem comp_I {a b c : Index.{u} T.dim} (P : NecklacePath T a b) (Q : NecklacePath T b c) :
    (P.comp Q).I = P.I ∪ Q.I :=
  rfl

theorem comp_mono {a b c : Index.{u} T.dim} {P P' : NecklacePath T a b}
    {Q Q' : NecklacePath T b c} (hP : P ≤ P') (hQ : Q ≤ Q') : P.comp Q ≤ P'.comp Q' :=
  Set.union_subset_union hP hQ

/-- The part of a path up to one of its vertices `q`. -/
def restrictLeft {a b : Index.{u} T.dim} (P : NecklacePath T a b) (q : Index.{u} T.dim)
    (hq : q ∈ P.I) : NecklacePath T a q where
  I := P.I ∩ Set.Iic q
  left := ⟨P.left, P.left_le q hq⟩
  right := ⟨hq, le_refl q⟩
  left_le x hx := P.left_le x hx.1
  le_right _ hx := hx.2
  joint_mem p hp h₁ h₂ := ⟨P.joint_mem p hp h₁ (h₂.trans_le (P.le_right q hq)), h₂.le⟩

/-- The part of a path from one of its vertices `q` on. -/
def restrictRight {a b : Index.{u} T.dim} (P : NecklacePath T a b) (q : Index.{u} T.dim)
    (hq : q ∈ P.I) : NecklacePath T q b where
  I := P.I ∩ Set.Ici q
  left := ⟨hq, le_refl q⟩
  right := ⟨P.right, P.le_right q hq⟩
  left_le _ hx := hx.2
  le_right x hx := P.le_right x hx.1
  joint_mem p hp h₁ h₂ := ⟨P.joint_mem p hp ((P.left_le q hq).trans_lt h₁) h₂, h₁.le⟩

@[simp]
theorem restrictLeft_I {a b : Index.{u} T.dim} (P : NecklacePath T a b) (q : Index.{u} T.dim)
    (hq : q ∈ P.I) : (P.restrictLeft q hq).I = P.I ∩ Set.Iic q :=
  rfl

@[simp]
theorem restrictRight_I {a b : Index.{u} T.dim} (P : NecklacePath T a b) (q : Index.{u} T.dim)
    (hq : q ∈ P.I) : (P.restrictRight q hq).I = P.I ∩ Set.Ici q :=
  rfl

/-- The underlying path of the simplicial thickening. -/
def toPath {a b : Index.{u} T.dim} (P : NecklacePath T a b) : SimplicialThickening.Path a b where
  I := P.I
  left := P.left
  right := P.right
  left_le := P.left_le
  le_right := P.le_right

/-- The underlying paths, as a functor. -/
def toPathFunctor (a b : Index.{u} T.dim) : NecklacePath T a b ⥤ SimplicialThickening.Path a b where
  obj P := P.toPath
  map h := InducedCategory.homMk (homOfLE h.le)

theorem single_comp {a b : Index.{u} T.dim} (P : NecklacePath T a b) : (single a).comp P = P := by
  ext x
  simp only [comp_I, Set.mem_union]
  exact ⟨fun h ↦ h.elim (fun h ↦ (Set.mem_singleton_iff.1 h) ▸ P.left) id, Or.inr⟩

theorem comp_single {a b : Index.{u} T.dim} (P : NecklacePath T a b) : P.comp (single b) = P := by
  ext x
  simp only [comp_I, Set.mem_union]
  exact ⟨fun h ↦ h.elim id (fun h ↦ (Set.mem_singleton_iff.1 h) ▸ P.right), Or.inl⟩

theorem comp_assoc {a b c d : Index.{u} T.dim} (P : NecklacePath T a b) (Q : NecklacePath T b c)
    (R : NecklacePath T c d) : (P.comp Q).comp R = P.comp (Q.comp R) :=
  NecklacePath.ext (Set.union_assoc _ _ _)

/-- The path through every vertex from `a` to `b`, the largest path from `a` to `b`. -/
def top {a b : Index.{u} T.dim} (h : a ≤ b) : NecklacePath T a b where
  I := Set.Icc a b
  left := ⟨le_rfl, h⟩
  right := ⟨h, le_rfl⟩
  left_le _ hx := hx.1
  le_right _ hx := hx.2
  joint_mem _ _ h₁ h₂ := ⟨h₁.le, h₂.le⟩

theorem le_top {a b : Index.{u} T.dim} (h : a ≤ b) (P : NecklacePath T a b) : P ≤ top h :=
  fun x hx ↦ ⟨P.left_le x hx, P.le_right x hx⟩

/-- The path through every vertex is terminal among the paths from `a` to `b`. -/
def isTerminalTop {a b : Index.{u} T.dim} (h : a ≤ b) : IsTerminal (top (T := T) h) :=
  IsTerminal.ofUniqueHom (fun P ↦ homOfLE (le_top h P)) fun _ _ ↦ Subsingleton.elim _ _

end NecklacePath

/-- Simplices of the nerve of the paths of the simplicial thickening are determined by their
vertex sets. -/
theorem pathNerve_ext {J : Type u} [LinearOrder J] {i j : J} {k : SimplexCategoryᵒᵖ}
    {x y : (nerve (SimplicialThickening.Path i j)).obj k} (h : ∀ t, (x.obj t).I = (y.obj t).I) :
    x = y :=
  CategoryTheory.Functor.ext (fun t ↦ SimplicialThickening.Path.ext (h t)) (by intros; rfl)

/-! ### The necklace thickening -/

variable (T) in
/-- The objects of the necklace thickening: the vertices of `T`. -/
structure Vertex : Type u where
  /-- The underlying vertex. -/
  as : Index.{u} T.dim

/-- The identity flag: the single vertex at all levels. -/
def unit (a : Index.{u} T.dim) : 𝟙_ SSet.{u} ⟶ nerve (NecklacePath T a a) where
  app _ := ↾fun _ ↦ (Functor.const _).obj (NecklacePath.single a)
  naturality _ _ _ := by rfl

/-- Composition of flags of paths by union at each level. -/
def join (a b c : Index.{u} T.dim) :
    nerve (NecklacePath T a b) ⊗ nerve (NecklacePath T b c) ⟶ nerve (NecklacePath T a c) where
  app _ := ↾fun p ↦
    { obj := fun i ↦ (p.1.obj i).comp (p.2.obj i)
      map := fun f ↦ homOfLE (NecklacePath.comp_mono (p.1.map f).le (p.2.map f).le) }
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro p
    apply nerve.ext_of_isThin
    rfl

instance : EnrichedCategory SSet.{u} (Vertex T) where
  Hom x y := nerve (NecklacePath T x.as y.as)
  id x := unit x.as
  comp x y z := join x.as y.as z.as
  id_comp x y := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro s
    apply nerve.ext_of_isThin
    funext i
    exact NecklacePath.single_comp (s.obj i)
  comp_id x y := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro s
    apply nerve.ext_of_isThin
    funext i
    exact NecklacePath.comp_single (s.obj i)
  assoc w x y z := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro p
    apply nerve.ext_of_isThin
    funext i
    exact NecklacePath.comp_assoc (p.1.obj i) (p.2.1.obj i) (p.2.2.obj i)

end NecklaceCubes

open NecklaceCubes

/-- **The necklace thickening** of a necklace `T` (Dugger–Spivak §3.6): the simplicial category
whose objects are the vertices of `T` and whose hom from `a` to `b` is the nerve of the poset of
sets of vertices from `a` to `b` that contain `a`, `b` and every joint between them, with union as
composition. It is a simplicial subcategory of the ordinal thickening of the vertices
(`necklaceThickeningInclusion`, `necklaceThickeningInclusion_map_app_injective`), and it is the
coherent realization of `T` (`necklaceThickeningIso`). -/
abbrev necklaceThickening (T : NecklaceShape.{u}) : SmallSimplicialCategory.{u} :=
  EnrichedCat.of SSet.{u} (Vertex T)

/-- The inclusion of the necklace thickening into the ordinal thickening of its vertices. -/
def necklaceThickeningInclusion (T : NecklaceShape.{u}) :
    necklaceThickening T ⟶ Thick.{u} T.dim where
  obj x := ⟨x.as⟩
  map x y := nerveMap (NecklacePath.toPathFunctor x.as y.as)
  map_id x := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro s
    exact pathNerve_ext fun _ ↦ rfl
  map_comp x y z := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro s
    exact pathNerve_ext fun _ ↦ rfl

/-- The inclusion of the necklace thickening is injective on hom simplices, so the necklace
thickening is a simplicial subcategory of the ordinal thickening. -/
theorem necklaceThickeningInclusion_map_app_injective (T : NecklaceShape.{u})
    (x y : necklaceThickening T) (k : SimplexCategoryᵒᵖ) :
    Function.Injective (((necklaceThickeningInclusion T).map x y).app k) := fun _ _ h ↦
  nerve.ext_of_isThin (funext fun i ↦ NecklacePath.ext
    (congrArg (fun z : (nerve (SimplicialThickening.Path x.as y.as)).obj k ↦ (z.obj i).I) h))

namespace NecklaceCubes

variable {T : NecklaceShape.{u}}

/-! ### Bead maps -/

variable (T) in
/-- A map into the vertices of `T` whose values all lie in a single bead. -/
def IsBeadMap {J : Type*} (f : J → Index.{u} T.dim) : Prop :=
  ∀ x y, InNecklaceBead T.beads (f x).down (f y).down

theorem IsBeadMap.comp {J K : Type*} {f : J → Index.{u} T.dim} (hf : IsBeadMap T f)
    (g : K → J) : IsBeadMap T (f ∘ g) :=
  fun x y ↦ hf (g x) (g y)

theorem IsBeadMap.comp_orderHom {J K : Type*} [Preorder J] [Preorder K]
    {f : J →o Index.{u} T.dim} (hf : IsBeadMap T f) (g : K →o J) : IsBeadMap T (f.comp g) :=
  hf.comp g

/-- The image of a path of a linear order under a bead map. -/
def imagePath {J : Type u} [LinearOrder J] (f : J →o Index.{u} T.dim) (hf : IsBeadMap T f)
    {i j : J} (P : SimplicialThickening.Path i j) : NecklacePath T (f i) (f j) where
  I := f '' P.I
  left := ⟨i, P.left, rfl⟩
  right := ⟨j, P.right, rfl⟩
  left_le := by
    rintro _ ⟨x, hx, rfl⟩
    exact f.monotone (P.left_le x hx)
  le_right := by
    rintro _ ⟨x, hx, rfl⟩
    exact f.monotone (P.le_right x hx)
  joint_mem p hp h₁ h₂ := absurd ⟨h₁, h₂⟩ (hf i j p.down hp)

/-- The image of paths under a bead map, as a functor. -/
def imageFunctor {J : Type u} [LinearOrder J] (f : J →o Index.{u} T.dim) (hf : IsBeadMap T f)
    (i j : SimplicialThickening J) : (i ⟶ j) ⥤ NecklacePath T (f i.as) (f j.as) where
  obj P := imagePath f hf P
  map h := homOfLE (Set.image_mono (leOfHom h.hom))

/-- The simplicial functor from an ordinal thickening given by a bead map. -/
def fromBead {J : Type u} [LinearOrder J] (f : J →o Index.{u} T.dim) (hf : IsBeadMap T f) :
    EnrichedFunctor SSet.{u} (SimplicialThickening J) (Vertex T) where
  obj i := ⟨f i.as⟩
  map i j := nerveMap (imageFunctor f hf i j)
  map_id i := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro s
    apply nerve.ext_of_isThin
    funext k
    apply NecklacePath.ext
    change f '' {i.as} = {f i.as}
    exact Set.image_singleton
  map_comp i j k := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro p
    apply nerve.ext_of_isThin
    funext l
    apply NecklacePath.ext
    exact Set.image_union _ _ _

theorem fromBead_comp {J K : Type u} [LinearOrder J] [LinearOrder K] (f : J →o Index.{u} T.dim)
    (hf : IsBeadMap T f) (g : K →o J) :
    fromBead (f.comp g) (hf.comp_orderHom g) =
      (SimplicialThickening.functor g).comp SSet.{u} (fromBead f hf) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun i j ↦ ?_)
  change (fromBead (f.comp g) (hf.comp_orderHom g)).map i j ≫ 𝟙 _ = _
  rw [Category.comp_id]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro s
  apply nerve.ext_of_isThin
  funext l
  apply NecklacePath.ext
  exact (Set.image_image (⇑f) (⇑g) _).symm

/-- The functor of a bead map from a simplex, as a morphism of small simplicial categories. -/
abbrev beadFunctor {d : ℕ} (f : Index.{u} d →o Index.{u} T.dim) (hf : IsBeadMap T f) :
    Thick.{u} d ⟶ necklaceThickening T :=
  fromBead f hf

/-- Followed by the inclusion into the ordinal thickening, the functor of a bead map is the
functor of the underlying monotone map. -/
theorem fromBead_comp_inclusion {d : ℕ} (f : Index.{u} d →o Index.{u} T.dim)
    (hf : IsBeadMap T f) :
    beadFunctor f hf ≫ necklaceThickeningInclusion T = thickMap f := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun i j ↦ ?_)
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro s
  exact pathNerve_ext fun _ ↦ rfl

/-! ### The unit -/

/-- The vertices of a simplex of the necklace, as a monotone map. -/
def labels {k : SimplexCategoryᵒᵖ} (s : (necklace T).obj k) :
    Index.{u} k.unop.len →o Index.{u} T.dim :=
  (stdSimplex.objEquiv s.1).toOrderHom.uliftMap

theorem isBeadMap_labels {k : SimplexCategoryᵒᵖ} (s : (necklace T).obj k) :
    IsBeadMap T (labels s) := by
  induction k using Opposite.rec with | op k
  induction k using SimplexCategory.rec with | _ d
  have h := (mem_necklaceSubcomplex_iff T.beads s.1).1 s.2
  intro x y
  exact h.mono (stdSimplex.monotone_apply s.1 (Fin.zero_le _))
    (stdSimplex.monotone_apply s.1 (Fin.le_last _))

variable (T) in
/-- **The unit of the cube model**: each simplex of the necklace, which lies in a single bead,
gives a simplicial functor from its ordinal thickening to the necklace thickening. -/
def necklaceUnit : necklace T ⟶ simplicialNerveFunctor.obj (necklaceThickening T) where
  app _ := ↾fun s ↦ fromBead (labels s) (isBeadMap_labels s)
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro s
    exact fromBead_comp (labels s) (isBeadMap_labels s) f.unop.toOrderHom.uliftMap

/-- The simplex of the necklace whose vertices are given by a bead map. -/
def necklaceSimplex {d : ℕ} (f : Index.{u} d →o Index.{u} T.dim) (hf : IsBeadMap T f) :
    (necklace T : SSet.{u}) _⦋d⦌ :=
  ⟨stdSimplex.objMk ⟨fun i ↦ (f ⟨i⟩).down, fun _ _ h ↦ f.monotone h⟩,
    (mem_necklaceSubcomplex_iff T.beads _).2 (hf _ _)⟩

theorem labels_necklaceSimplex {d : ℕ} (f : Index.{u} d →o Index.{u} T.dim)
    (hf : IsBeadMap T f) : labels (necklaceSimplex f hf) = f :=
  rfl

theorem necklaceSimplex_labels {d : ℕ} (s : (necklace T : SSet.{u}) _⦋d⦌) :
    necklaceSimplex (labels s) (isBeadMap_labels s) = s :=
  Subtype.ext (stdSimplex.ext _ _ fun _ ↦ rfl)

/-! ### Charts of a map into a simplicial nerve -/

section Chart

variable {D : SmallSimplicialCategory.{u}} (θ : necklace T ⟶ simplicialNerveFunctor.obj D)

/-- The simplicial functor that a map into a simplicial nerve assigns to the simplex of a bead
map. -/
def chart {d : ℕ} (f : Index.{u} d →o Index.{u} T.dim) (hf : IsBeadMap T f) : Thick.{u} d ⟶ D :=
  θ.app (op ⦋d⦌) (necklaceSimplex f hf)

theorem chart_comp {m n : ℕ} (f : Index.{u} n →o Index.{u} T.dim) (hf : IsBeadMap T f)
    (g : Index.{u} m →o Index.{u} n) :
    chart θ (f.comp g) (hf.comp_orderHom g) = thickMap g ≫ chart θ f hf := by
  let α : ⦋m⦌ ⟶ ⦋n⦌ := SimplexCategory.mkHom ⟨fun i ↦ (g ⟨i⟩).down, fun _ _ h ↦ g.monotone h⟩
  have hα : necklaceSimplex (f.comp g) (hf.comp_orderHom g) =
      (necklace T).map α.op (necklaceSimplex f hf) :=
    rfl
  unfold chart
  rw [hα]
  exact θ.naturality_apply α.op (necklaceSimplex f hf)

/-- The object that a map into a simplicial nerve assigns to a vertex. -/
def vtx (a : Index.{u} T.dim) : D :=
  (chart θ (OrderHom.const (Index.{u} 0) a) (fun _ _ ↦ inNecklaceBead_self _ _)).obj ⟨⟨0⟩⟩

theorem chart_obj {d : ℕ} (f : Index.{u} d →o Index.{u} T.dim) (hf : IsBeadMap T f)
    (i : Thick.{u} d) : (chart θ f hf).obj i = vtx θ (f i.as) :=
  congrArg (fun F : Thick.{u} 0 ⟶ D ↦ F.obj ⟨⟨0⟩⟩) (chart_comp θ f hf (OrderHom.const _ i.as)).symm

end Chart

/-! ### Clamping -/

section Clamp

variable {J : Type*} [LinearOrder J]

/-- The retraction `r ↦ max a (min r b)` of a linear order onto the interval `[a, b]`. -/
def clampHom (a b : J) : J →o J where
  toFun r := max a (min r b)
  monotone' _ _ h := max_le_max le_rfl (min_le_min h le_rfl)

theorem clampHom_apply (a b r : J) : clampHom a b r = max a (min r b) :=
  rfl

theorem clampHom_apply_of_le {a b r : J} (h₁ : a ≤ r) (h₂ : r ≤ b) : clampHom a b r = r := by
  rw [clampHom_apply, min_eq_left h₂, max_eq_right h₁]

theorem clampHom_apply_left (a b : J) : clampHom a b a = a :=
  max_eq_left (min_le_left _ _)

theorem clampHom_apply_right {a b : J} (h : a ≤ b) : clampHom a b b = b :=
  clampHom_apply_of_le h le_rfl

theorem le_clampHom (a b r : J) : a ≤ clampHom a b r :=
  le_max_left _ _

theorem clampHom_le {a b : J} (h : a ≤ b) (r : J) : clampHom a b r ≤ b :=
  max_le h (min_le_right _ _)

theorem clampHom_comp_clampHom {a b a' b' : J} (ha : a ≤ a') (hb : b' ≤ b) (h : a' ≤ b') :
    (clampHom a b).comp (clampHom a' b') = clampHom a' b' := by
  ext r
  exact clampHom_apply_of_le (ha.trans (le_clampHom _ _ _)) ((clampHom_le h r).trans hb)

theorem clampHom_comp {K : Type*} [LinearOrder K] (s : J →o K) {i j : J} (h : i ≤ j) :
    (clampHom (s i) (s j)).comp s = s.comp (clampHom i j) := by
  ext r
  change clampHom (s i) (s j) (s r) = s (clampHom i j r)
  rcases le_total r i with hr | hr
  · have h₁ : clampHom i j r = i := by
      rw [clampHom_apply, min_eq_left (hr.trans h), max_eq_left hr]
    have h₂ : clampHom (s i) (s j) (s r) = s i := by
      rw [clampHom_apply, min_eq_left ((s.monotone hr).trans (s.monotone h)),
        max_eq_left (s.monotone hr)]
    rw [h₁, h₂]
  · rcases le_total r j with hr' | hr'
    · rw [clampHom_apply_of_le hr hr', clampHom_apply_of_le (s.monotone hr) (s.monotone hr')]
    · have h₁ : clampHom i j r = j := by
        rw [clampHom_apply, min_eq_right hr', max_eq_right h]
      have h₂ : clampHom (s i) (s j) (s r) = s j := by
        rw [clampHom_apply, min_eq_right (s.monotone hr'), max_eq_right (s.monotone h)]
      rw [h₁, h₂]

end Clamp

theorem isBeadMap_clampHom {a b : Index.{u} T.dim} (h : InNecklaceBead T.beads a.down b.down) :
    IsBeadMap T (clampHom a b) := by
  intro x y
  by_cases hab : a ≤ b
  · exact h.mono (le_clampHom a b x) (clampHom_le hab y)
  · have hc : ∀ r, clampHom a b r = a := fun r ↦
      max_eq_left ((min_le_right r b).trans (le_of_not_ge hab))
    rw [hc, hc]
    exact inNecklaceBead_self _ _

/-! ### Cells -/

/-- The vertex set at level `t` of a cell of an ordinal thickening. -/
def thickSet {d : ℕ} {k : SimplexCategoryᵒᵖ} (p : Cell (Thick.{u} d) k)
    (t : Fin (k.unop.len + 1)) : Set (Index.{u} d) :=
  ((show (nerve (SimplicialThickening.Path p.src.as p.tgt.as)).obj k from p.val).obj t).I

theorem thickSet_bounds {d : ℕ} {k : SimplexCategoryᵒᵖ} (p : Cell (Thick.{u} d) k)
    {t : Fin (k.unop.len + 1)} {x : Index.{u} d} (hx : x ∈ thickSet p t) :
    p.src.as ≤ x ∧ x ≤ p.tgt.as :=
  ⟨SimplicialThickening.Path.left_le _ x hx, SimplicialThickening.Path.le_right _ x hx⟩

theorem thickCell_le {d : ℕ} {k : SimplexCategoryᵒᵖ} (p : Cell (Thick.{u} d) k) :
    p.src.as ≤ p.tgt.as :=
  SimplicialThickening.Path.le
    ((show (nerve (SimplicialThickening.Path p.src.as p.tgt.as)).obj k from p.val).obj 0)

theorem thickCell_ext {d : ℕ} {k : SimplexCategoryᵒᵖ} {p q : Cell (Thick.{u} d) k}
    (hs : p.src.as = q.src.as) (ht : p.tgt.as = q.tgt.as)
    (h : ∀ t, thickSet p t = thickSet q t) : p = q := by
  obtain ⟨⟨i⟩, ⟨j⟩, x⟩ := p
  obtain ⟨⟨i'⟩, ⟨j'⟩, y⟩ := q
  obtain rfl : i = i' := hs
  obtain rfl : j = j' := ht
  exact congrArg (Cell.mk _ _) (pathNerve_ext h)

theorem thickSet_push {d e : ℕ} (g : Index.{u} d →o Index.{u} e) {k : SimplexCategoryᵒᵖ}
    (p : Cell (Thick.{u} d) k) (t : Fin (k.unop.len + 1)) :
    thickSet (Cell.push (thickMap g) p) t = g '' thickSet p t :=
  rfl

/-- A monotone map that fixes the interval of a cell fixes the cell. -/
theorem push_thickMap_eq_self {d : ℕ} (g : Index.{u} d →o Index.{u} d) {k : SimplexCategoryᵒᵖ}
    (p : Cell (Thick.{u} d) k) (hg : ∀ r, p.src.as ≤ r → r ≤ p.tgt.as → g r = r) :
    Cell.push (thickMap g) p = p := by
  have hle := thickCell_le p
  refine thickCell_ext (hg _ le_rfl hle) (hg _ hle le_rfl) fun t ↦ ?_
  rw [thickSet_push]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [hg y (thickSet_bounds p hy).1 (thickSet_bounds p hy).2]
  · intro hx
    exact ⟨x, hx, hg x (thickSet_bounds p hx).1 (thickSet_bounds p hx).2⟩

/-- The vertex set at level `t` of a cell of the necklace thickening. -/
def cellSet {k : SimplexCategoryᵒᵖ} (p : Cell (necklaceThickening T) k)
    (t : Fin (k.unop.len + 1)) : Set (Index.{u} T.dim) :=
  ((show (nerve (NecklacePath T p.src.as p.tgt.as)).obj k from p.val).obj t).I

theorem cell_ext {k : SimplexCategoryᵒᵖ} {p q : Cell (necklaceThickening T) k}
    (hs : p.src.as = q.src.as) (ht : p.tgt.as = q.tgt.as)
    (h : ∀ t, cellSet p t = cellSet q t) : p = q := by
  obtain ⟨⟨i⟩, ⟨j⟩, x⟩ := p
  obtain ⟨⟨i'⟩, ⟨j'⟩, y⟩ := q
  obtain rfl : i = i' := hs
  obtain rfl : j = j' := ht
  exact congrArg (Cell.mk _ _) (nerve.ext_of_isThin (funext fun t ↦ NecklacePath.ext (h t)))

/-- The cell of the necklace thickening given by a flag of paths. -/
def cellOf {a b : Index.{u} T.dim} {k : SimplexCategoryᵒᵖ}
    (x : (nerve (NecklacePath T a b)).obj k) : Cell (necklaceThickening T) k :=
  ⟨⟨a⟩, ⟨b⟩, x⟩

theorem thickSet_push_inclusion {k : SimplexCategoryᵒᵖ} (p : Cell (necklaceThickening T) k)
    (t : Fin (k.unop.len + 1)) :
    thickSet (Cell.push (necklaceThickeningInclusion T) p) t = cellSet p t :=
  rfl

theorem cellSet_push_fromBead {d : ℕ} (f : Index.{u} d →o Index.{u} T.dim) (hf : IsBeadMap T f)
    {k : SimplexCategoryᵒᵖ} (p : Cell (Thick.{u} d) k) (t : Fin (k.unop.len + 1)) :
    cellSet (Cell.push (beadFunctor f hf) p) t =
      f '' thickSet p t :=
  rfl

/-! ### Interior joints and cutting -/

variable (T) in
/-- Some joint of `T` lies strictly between `a` and `b`. -/
def HasInteriorJoint (a b : Index.{u} T.dim) : Prop :=
  ∃ q, IsJoint T q ∧ a < q ∧ q < b

theorem inNecklaceBead_of_not_hasInteriorJoint {a b : Index.{u} T.dim}
    (h : ¬ HasInteriorJoint T a b) : InNecklaceBead T.beads a.down b.down := by
  intro p hp hab
  have hp' : p < T.dim + 1 := Nat.lt_succ_of_le hp.le_sum
  exact h ⟨⟨⟨p, hp'⟩⟩, hp, hab.1, hab.2⟩

/-- The restriction of paths to the part before an interior joint, as a functor. -/
def restrictLeftFunctor {a b q : Index.{u} T.dim} (hq : IsJoint T q ∧ a < q ∧ q < b) :
    NecklacePath T a b ⥤ NecklacePath T a q :=
  Monotone.functor (f := fun P ↦ P.restrictLeft q (P.joint_mem q hq.1 hq.2.1 hq.2.2))
    fun _ _ h ↦ Set.inter_subset_inter_left _ h

/-- The restriction of paths to the part after an interior joint, as a functor. -/
def restrictRightFunctor {a b q : Index.{u} T.dim} (hq : IsJoint T q ∧ a < q ∧ q < b) :
    NecklacePath T a b ⥤ NecklacePath T q b :=
  Monotone.functor (f := fun P ↦ P.restrictRight q (P.joint_mem q hq.1 hq.2.1 hq.2.2))
    fun _ _ h ↦ Set.inter_subset_inter_left _ h

/-- Cutting flags of paths at an interior joint. -/
def cutHom {a b q : Index.{u} T.dim} (hq : IsJoint T q ∧ a < q ∧ q < b) :
    nerve (NecklacePath T a b) ⟶ nerve (NecklacePath T a q) ⊗ nerve (NecklacePath T q b) where
  app n := ↾fun x ↦
    ((nerveMap (restrictLeftFunctor hq)).app n x, (nerveMap (restrictRightFunctor hq)).app n x)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Prod.ext <;> exact nerve.ext_of_isThin rfl

/-- The map out of the nerve of the paths from `a` to `b`, which is empty when `b < a`. -/
def emptyHom {a b : Index.{u} T.dim} (h : ¬ a ≤ b) (X : SSet.{u}) :
    nerve (NecklacePath T a b) ⟶ X where
  app _ := ↾fun x ↦ (h (x.obj 0).le).elim
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact (h (x.obj 0).le).elim

/-- The part of a flag of paths before an interior joint. -/
abbrev leftPart {a b q : Index.{u} T.dim} (hq : IsJoint T q ∧ a < q ∧ q < b)
    {k : SimplexCategoryᵒᵖ} (x : (nerve (NecklacePath T a b)).obj k) :
    (nerve (NecklacePath T a q)).obj k :=
  (nerveMap (restrictLeftFunctor hq)).app k x

/-- The part of a flag of paths after an interior joint. -/
abbrev rightPart {a b q : Index.{u} T.dim} (hq : IsJoint T q ∧ a < q ∧ q < b)
    {k : SimplexCategoryᵒᵖ} (x : (nerve (NecklacePath T a b)).obj k) :
    (nerve (NecklacePath T q b)).obj k :=
  (nerveMap (restrictRightFunctor hq)).app k x

/-- Composition of flags of paths in the necklace thickening. -/
abbrev joinFlag {a b c : Index.{u} T.dim} {k : SimplexCategoryᵒᵖ}
    (x : (nerve (NecklacePath T a b)).obj k) (y : (nerve (NecklacePath T b c)).obj k) :
    (nerve (NecklacePath T a c)).obj k :=
  (eComp SSet.{u} (⟨a⟩ : Vertex T) ⟨b⟩ ⟨c⟩).app k (x, y)

theorem joinFlag_obj_I {a b c : Index.{u} T.dim} {k : SimplexCategoryᵒᵖ}
    (x : (nerve (NecklacePath T a b)).obj k) (y : (nerve (NecklacePath T b c)).obj k) (t) :
    ((joinFlag x y).obj t).I = (x.obj t).I ∪ (y.obj t).I :=
  rfl

theorem joinFlag_leftPart_rightPart {a b q : Index.{u} T.dim} (hq : IsJoint T q ∧ a < q ∧ q < b)
    {k : SimplexCategoryᵒᵖ} (x : (nerve (NecklacePath T a b)).obj k) :
    joinFlag (leftPart hq x) (rightPart hq x) = x := by
  refine nerve.ext_of_isThin (funext fun t ↦ NecklacePath.ext ?_)
  change ((x.obj t).I ∩ Set.Iic q) ∪ ((x.obj t).I ∩ Set.Ici q) = (x.obj t).I
  rw [← Set.inter_union_distrib_left, Set.Iic_union_Ici, Set.inter_univ]

section Cut

variable {a b c q : Index.{u} T.dim} {k : SimplexCategoryᵒᵖ}
  (x : (nerve (NecklacePath T a c)).obj k) (y : (nerve (NecklacePath T c b)).obj k)

theorem leftPart_joinFlag_self (hq : IsJoint T c ∧ a < c ∧ c < b) :
    leftPart hq (joinFlag x y) = x := by
  refine nerve.ext_of_isThin (funext fun t ↦ NecklacePath.ext (Set.ext fun z ↦ ?_))
  change (z ∈ (x.obj t).I ∨ z ∈ (y.obj t).I) ∧ z ≤ c ↔ z ∈ (x.obj t).I
  exact ⟨fun ⟨h₁, h₂⟩ ↦ h₁.elim id fun hz ↦
      (le_antisymm h₂ ((y.obj t).left_le z hz)) ▸ (x.obj t).right,
    fun h ↦ ⟨Or.inl h, (x.obj t).le_right z h⟩⟩

theorem rightPart_joinFlag_self (hq : IsJoint T c ∧ a < c ∧ c < b) :
    rightPart hq (joinFlag x y) = y := by
  refine nerve.ext_of_isThin (funext fun t ↦ NecklacePath.ext (Set.ext fun z ↦ ?_))
  change (z ∈ (x.obj t).I ∨ z ∈ (y.obj t).I) ∧ c ≤ z ↔ z ∈ (y.obj t).I
  exact ⟨fun ⟨h₁, h₂⟩ ↦ h₁.elim (fun hz ↦
      (le_antisymm ((x.obj t).le_right z hz) h₂) ▸ (y.obj t).left) id,
    fun h ↦ ⟨Or.inr h, (y.obj t).left_le z h⟩⟩

theorem leftPart_joinFlag_of_lt (hq : IsJoint T q ∧ a < q ∧ q < b) (hcq : c < q) :
    leftPart hq (joinFlag x y) = joinFlag x (leftPart ⟨hq.1, hcq, hq.2.2⟩ y) := by
  refine nerve.ext_of_isThin (funext fun t ↦ NecklacePath.ext (Set.ext fun z ↦ ?_))
  change (z ∈ (x.obj t).I ∨ z ∈ (y.obj t).I) ∧ z ≤ q ↔
    z ∈ (x.obj t).I ∨ (z ∈ (y.obj t).I ∧ z ≤ q)
  exact ⟨fun h ↦ h.1.imp id fun hz ↦ ⟨hz, h.2⟩,
    fun h ↦ h.elim (fun hz ↦ ⟨Or.inl hz, ((x.obj t).le_right z hz).trans hcq.le⟩)
      fun hz ↦ ⟨Or.inr hz.1, hz.2⟩⟩

theorem rightPart_joinFlag_of_lt (hq : IsJoint T q ∧ a < q ∧ q < b) (hcq : c < q) :
    rightPart hq (joinFlag x y) = rightPart ⟨hq.1, hcq, hq.2.2⟩ y := by
  refine nerve.ext_of_isThin (funext fun t ↦ NecklacePath.ext (Set.ext fun z ↦ ?_))
  change (z ∈ (x.obj t).I ∨ z ∈ (y.obj t).I) ∧ q ≤ z ↔ z ∈ (y.obj t).I ∧ q ≤ z
  exact ⟨fun h ↦ ⟨h.1.resolve_left fun hz ↦
      absurd (((x.obj t).le_right z hz).trans_lt hcq) (not_lt.2 h.2), h.2⟩,
    fun h ↦ ⟨Or.inr h.1, h.2⟩⟩

theorem leftPart_joinFlag_of_gt (hq : IsJoint T q ∧ a < q ∧ q < b) (hqc : q < c) :
    leftPart hq (joinFlag x y) = leftPart ⟨hq.1, hq.2.1, hqc⟩ x := by
  refine nerve.ext_of_isThin (funext fun t ↦ NecklacePath.ext (Set.ext fun z ↦ ?_))
  change (z ∈ (x.obj t).I ∨ z ∈ (y.obj t).I) ∧ z ≤ q ↔ z ∈ (x.obj t).I ∧ z ≤ q
  exact ⟨fun h ↦ ⟨h.1.resolve_right fun hz ↦
      absurd (hqc.trans_le ((y.obj t).left_le z hz)) (not_lt.2 h.2), h.2⟩,
    fun h ↦ ⟨Or.inl h.1, h.2⟩⟩

theorem rightPart_joinFlag_of_gt (hq : IsJoint T q ∧ a < q ∧ q < b) (hqc : q < c) :
    rightPart hq (joinFlag x y) = joinFlag (rightPart ⟨hq.1, hq.2.1, hqc⟩ x) y := by
  refine nerve.ext_of_isThin (funext fun t ↦ NecklacePath.ext (Set.ext fun z ↦ ?_))
  change (z ∈ (x.obj t).I ∨ z ∈ (y.obj t).I) ∧ q ≤ z ↔
    (z ∈ (x.obj t).I ∧ q ≤ z) ∨ z ∈ (y.obj t).I
  exact ⟨fun h ↦ h.1.imp (fun hz ↦ ⟨hz, h.2⟩) id,
    fun h ↦ h.elim (fun hz ↦ ⟨Or.inl hz.1, hz.2⟩)
      fun hz ↦ ⟨Or.inr hz, hqc.le.trans ((y.obj t).left_le z hz)⟩⟩

end Cut

theorem flag_eq_eId {a : Index.{u} T.dim} {k : SimplexCategoryᵒᵖ}
    (x : (nerve (NecklacePath T a a)).obj k) :
    x = (eId SSet.{u} (⟨a⟩ : Vertex T)).app k PUnit.unit :=
  nerve.ext_of_isThin (funext fun t ↦ NecklacePath.eq_single (x.obj t))

theorem not_hasInteriorJoint_self (a : Index.{u} T.dim) : ¬ HasInteriorJoint T a a :=
  fun ⟨_, _, h₁, h₂⟩ ↦ lt_irrefl _ (h₁.trans h₂)

theorem not_hasInteriorJoint_of_le {a b a' b' : Index.{u} T.dim} (h : ¬ HasInteriorJoint T a b)
    (ha : a ≤ a') (hb : b' ≤ b) : ¬ HasInteriorJoint T a' b' :=
  fun ⟨q, hq, h₁, h₂⟩ ↦ h ⟨q, hq, ha.trans_lt h₁, h₂.trans_le hb⟩

section Enriched

variable {C : Type*} [EnrichedCategory SSet.{u} C] {k : SimplexCategoryᵒᵖ}

-- These private laws duplicate `eComp_app_eId_app`, `eComp_app_app_eId` and `eComp_app_eComp_app`
-- of `HigherToposTheory.Chapter4.NecklaceHomCategory` (Book PR #265). Use those once both land.

private theorem eComp_app_eId_left (X Y : C) (v : (X ⟶[SSet.{u}] Y).obj k) :
    (eComp SSet.{u} X X Y).app k ((eId SSet.{u} X).app k PUnit.unit, v) = v :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet.{u} X Y) k) v

private theorem eComp_app_eId_right (X Y : C) (v : (X ⟶[SSet.{u}] Y).obj k) :
    (eComp SSet.{u} X Y Y).app k (v, (eId SSet.{u} Y).app k PUnit.unit) = v :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet.{u} X Y) k) v

private theorem eComp_app_assoc (W X Y Z : C) (u : (W ⟶[SSet.{u}] X).obj k)
    (v : (X ⟶[SSet.{u}] Y).obj k) (w : (Y ⟶[SSet.{u}] Z).obj k) :
    (eComp SSet.{u} W Y Z).app k ((eComp SSet.{u} W X Y).app k (u, v), w) =
      (eComp SSet.{u} W X Z).app k (u, (eComp SSet.{u} X Y Z).app k (v, w)) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (e_assoc SSet.{u} W X Y Z) k)
    ((u, (v, w)) : (W ⟶[SSet.{u}] X).obj k × ((X ⟶[SSet.{u}] Y).obj k × (Y ⟶[SSet.{u}] Z).obj k))

end Enriched

theorem joinFlag_eId_left {a b : Index.{u} T.dim} {k : SimplexCategoryᵒᵖ}
    (y : (nerve (NecklacePath T a b)).obj k) :
    joinFlag ((eId SSet.{u} (⟨a⟩ : Vertex T)).app k PUnit.unit) y = y :=
  eComp_app_eId_left (⟨a⟩ : Vertex T) ⟨b⟩ y

theorem joinFlag_eId_right {a b : Index.{u} T.dim} {k : SimplexCategoryᵒᵖ}
    (x : (nerve (NecklacePath T a b)).obj k) :
    joinFlag x ((eId SSet.{u} (⟨b⟩ : Vertex T)).app k PUnit.unit) = x :=
  eComp_app_eId_right (⟨a⟩ : Vertex T) ⟨b⟩ x

/-! ### Evaluation -/

/-- Transporting a hom simplex along equalities of its endpoints does not change the cell. -/
theorem cell_mk_eqToHom_app
    {C : SmallSimplicialCategory.{u}} {X Y X' Y' : C} (hX : X = X') (hY : Y = Y')
    (e : (X ⟶[SSet.{u}] Y) = (X' ⟶[SSet.{u}] Y')) {k : SimplexCategoryᵒᵖ}
    (v : (X ⟶[SSet.{u}] Y).obj k) : Cell.mk X' Y' ((eqToHom e).app k v) = Cell.mk X Y v := by
  subst hX hY
  rfl

section Evaluation

variable {D : SmallSimplicialCategory.{u}} (θ : necklace T ⟶ simplicialNerveFunctor.obj D)

theorem chart_clampHom_obj_left {a b : Index.{u} T.dim} (hf : IsBeadMap T (clampHom a b)) :
    (chart θ (clampHom a b) hf).obj ⟨a⟩ = vtx θ a :=
  (chart_obj θ _ hf ⟨a⟩).trans (congrArg (vtx θ) (clampHom_apply_left a b))

theorem chart_clampHom_obj_right {a b : Index.{u} T.dim} (hab : a ≤ b)
    (hf : IsBeadMap T (clampHom a b)) : (chart θ (clampHom a b) hf).obj ⟨b⟩ = vtx θ b :=
  (chart_obj θ _ hf ⟨b⟩).trans (congrArg (vtx θ) (clampHom_apply_right hab))

/-- **Evaluation on the necklace thickening.** A map from the necklace to the simplicial nerve of
`D` acts on the hom from `a` to `b` of the necklace thickening: by its value on the clamping
simplex onto `[a, b]` when no joint lies strictly between `a` and `b`, and otherwise by cutting at
an interior joint and composing in `D`. -/
def valMap (a b : Index.{u} T.dim) :
    ((⟨a⟩ : Vertex T) ⟶[SSet.{u}] ⟨b⟩) ⟶ (vtx θ a ⟶[SSet.{u}] vtx θ b) :=
  if h : HasInteriorJoint T a b then
    cutHom h.choose_spec ≫ (valMap a h.choose ⊗ₘ valMap h.choose b) ≫
      eComp SSet.{u} (vtx θ a) (vtx θ h.choose) (vtx θ b)
  else if hab : a ≤ b then
    (necklaceThickeningInclusion T).map ⟨a⟩ ⟨b⟩ ≫
      (chart θ (clampHom a b) (isBeadMap_clampHom (inNecklaceBead_of_not_hasInteriorJoint h))).map
        ⟨a⟩ ⟨b⟩ ≫ eqToHom (congrArg₂ (fun X Y : D ↦ (X ⟶[SSet.{u}] Y))
          (chart_clampHom_obj_left θ _) (chart_clampHom_obj_right θ hab _))
  else
    emptyHom hab _
termination_by (b.down : ℕ) - a.down
decreasing_by
  all_goals
    have h₁ : (a.down : ℕ) < h.choose.down := h.choose_spec.2.1
    have h₂ : (h.choose.down : ℕ) < b.down := h.choose_spec.2.2
    omega

theorem exists_valMap_eq_cut {a b : Index.{u} T.dim} (h : HasInteriorJoint T a b) :
    ∃ (q : Index.{u} T.dim) (hq : IsJoint T q ∧ a < q ∧ q < b),
      valMap θ a b = cutHom hq ≫ (valMap θ a q ⊗ₘ valMap θ q b) ≫
        eComp SSet.{u} (vtx θ a) (vtx θ q) (vtx θ b) := by
  refine ⟨h.choose, h.choose_spec, ?_⟩
  rw [valMap, dite_eq_left h]

theorem valMap_bead {a b : Index.{u} T.dim} (h : ¬ HasInteriorJoint T a b) (hab : a ≤ b)
    {k : SimplexCategoryᵒᵖ} (x : ((⟨a⟩ : Vertex T) ⟶[SSet.{u}] ⟨b⟩).obj k) :
    Cell.mk (vtx θ a) (vtx θ b) ((valMap θ a b).app k x) =
      Cell.push (chart θ (clampHom a b)
        (isBeadMap_clampHom (inNecklaceBead_of_not_hasInteriorJoint h)))
        (Cell.push (necklaceThickeningInclusion T) (cellOf x)) := by
  rw [valMap, dite_eq_right h, dite_eq_left hab]
  exact cell_mk_eqToHom_app (chart_clampHom_obj_left θ _) (chart_clampHom_obj_right θ hab _) _ _

theorem valMap_app_of_cut {a b q : Index.{u} T.dim} (hq : IsJoint T q ∧ a < q ∧ q < b)
    (hval : valMap θ a b = cutHom hq ≫ (valMap θ a q ⊗ₘ valMap θ q b) ≫
        eComp SSet.{u} (vtx θ a) (vtx θ q) (vtx θ b))
    {k : SimplexCategoryᵒᵖ} (x : (nerve (NecklacePath T a b)).obj k) :
    (valMap θ a b).app k x = (eComp SSet.{u} (vtx θ a) (vtx θ q) (vtx θ b)).app k
      ((valMap θ a q).app k (leftPart hq x), (valMap θ q b).app k (rightPart hq x)) := by
  rw [hval]
  rfl

/-- The identities of the necklace thickening are sent to identities. -/
theorem valMap_eId (a : Index.{u} T.dim) {k : SimplexCategoryᵒᵖ} :
    (valMap θ a a).app k ((eId SSet.{u} (⟨a⟩ : Vertex T)).app k PUnit.unit) =
      (eId SSet.{u} (vtx θ a)).app k PUnit.unit := by
  apply Cell.mk_injective
  rw [valMap_bead θ (not_hasInteriorJoint_self a) le_rfl]
  refine (congrArg (Cell.push _) (Cell.push_identity (k := k) (necklaceThickeningInclusion T)
    (⟨a⟩ : necklaceThickening T))).trans ((Cell.push_identity _ _).trans ?_)
  exact congrArg (Cell.identity k) (chart_clampHom_obj_left θ _)

theorem chart_congr {d : ℕ} {f g : Index.{u} d →o Index.{u} T.dim} (h : f = g)
    (hf : IsBeadMap T f) (hg : IsBeadMap T g) : chart θ f hf = chart θ g hg := by
  subst h
  rfl

/-- Clamping onto a smaller interval does not change the value on a cell of that interval. -/
theorem push_chart_clampHom {a b a' b' : Index.{u} T.dim} (ha : a ≤ a') (hb : b' ≤ b)
    (h' : a' ≤ b') (hf : IsBeadMap T (clampHom a b)) (hf' : IsBeadMap T (clampHom a' b'))
    {k : SimplexCategoryᵒᵖ} (p : Cell (Thick.{u} T.dim) k) (hs : p.src.as = a')
    (ht : p.tgt.as = b') :
    Cell.push (chart θ (clampHom a' b') hf') p = Cell.push (chart θ (clampHom a b) hf) p := by
  rw [chart_congr θ (clampHom_comp_clampHom ha hb h').symm hf' (hf.comp_orderHom _), chart_comp,
    ← Cell.push_push, push_thickMap_eq_self]
  intro r h₁ h₂
  exact clampHom_apply_of_le (hs ▸ h₁) (ht ▸ h₂)

theorem valMap_bead' {a b a' b' : Index.{u} T.dim} (h : ¬ HasInteriorJoint T a b)
    (ha : a ≤ a') (hb : b' ≤ b) (h' : a' ≤ b') {k : SimplexCategoryᵒᵖ}
    (x : ((⟨a'⟩ : Vertex T) ⟶[SSet.{u}] ⟨b'⟩).obj k) :
    Cell.mk (vtx θ a') (vtx θ b') ((valMap θ a' b').app k x) =
      Cell.push (chart θ (clampHom a b)
        (isBeadMap_clampHom (inNecklaceBead_of_not_hasInteriorJoint h)))
        (Cell.push (necklaceThickeningInclusion T) (cellOf x)) := by
  rw [valMap_bead θ (not_hasInteriorJoint_of_le h ha hb) h']
  exact push_chart_clampHom θ ha hb h' _ _ _ rfl rfl

private theorem valMap_comp_aux (n : ℕ) : ∀ (a c b : Index.{u} T.dim),
    (b.down : ℕ) - a.down = n → ∀ {k : SimplexCategoryᵒᵖ}
      (x : (nerve (NecklacePath T a c)).obj k) (y : (nerve (NecklacePath T c b)).obj k),
      (valMap θ a b).app k (joinFlag x y) =
        (eComp SSet.{u} (vtx θ a) (vtx θ c) (vtx θ b)).app k
          ((valMap θ a c).app k x, (valMap θ c b).app k y) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a c b hn k x y
  have hac : a ≤ c := (x.obj 0).le
  have hcb : c ≤ b := (y.obj 0).le
  rcases hac.eq_or_lt with rfl | hac
  · rw [flag_eq_eId x, joinFlag_eId_left, valMap_eId, eComp_app_eId_left]
  rcases hcb.eq_or_lt with rfl | hcb
  · rw [flag_eq_eId y, joinFlag_eId_right, valMap_eId, eComp_app_eId_right]
  have hac' : (a.down : ℕ) < c.down := hac
  have hcb' : (c.down : ℕ) < b.down := hcb
  by_cases h : HasInteriorJoint T a b
  · obtain ⟨q, hq, hval⟩ := exists_valMap_eq_cut θ h
    have haq : (a.down : ℕ) < q.down := hq.2.1
    have hqb : (q.down : ℕ) < b.down := hq.2.2
    rw [valMap_app_of_cut θ hq hval]
    rcases lt_trichotomy c q with hcq | rfl | hqc
    · have hcq' : (c.down : ℕ) < q.down := hcq
      rw [leftPart_joinFlag_of_lt x y hq hcq, rightPart_joinFlag_of_lt x y hq hcq,
        ih _ (by omega) a c q rfl, eComp_app_assoc,
        ← ih _ (by omega) c q b rfl, joinFlag_leftPart_rightPart]
    · rw [leftPart_joinFlag_self x y hq, rightPart_joinFlag_self x y hq]
    · have hqc' : (q.down : ℕ) < c.down := hqc
      rw [leftPart_joinFlag_of_gt x y hq hqc, rightPart_joinFlag_of_gt x y hq hqc,
        ih _ (by omega) q c b rfl, ← eComp_app_assoc,
        ← ih _ (by omega) a q c rfl, joinFlag_leftPart_rightPart]
  · apply Cell.mk_injective
    rw [valMap_bead θ h (hac.le.trans hcb.le)]
    refine (congrArg (Cell.push _) (Cell.push_composite (k := k) (necklaceThickeningInclusion T)
      (X := (⟨a⟩ : necklaceThickening T)) (Y := ⟨c⟩) (Z := ⟨b⟩) x y)).trans
        ((Cell.push_composite _ _ _).trans ?_)
    exact Cell.composite_congr (valMap_bead' θ h le_rfl hcb.le hac.le x).symm
      (valMap_bead' θ h hac.le le_rfl hcb.le y).symm

/-- **The evaluation preserves composition.** -/
theorem valMap_comp (a c b : Index.{u} T.dim) {k : SimplexCategoryᵒᵖ}
    (x : (nerve (NecklacePath T a c)).obj k) (y : (nerve (NecklacePath T c b)).obj k) :
    (valMap θ a b).app k (joinFlag x y) =
      (eComp SSet.{u} (vtx θ a) (vtx θ c) (vtx θ b)).app k
        ((valMap θ a c).app k x, (valMap θ c b).app k y) :=
  valMap_comp_aux θ _ a c b rfl x y

/-- **Descent to the necklace thickening.** The simplicial functor out of the necklace thickening
determined by a map from the necklace to a simplicial nerve. -/
def descend : necklaceThickening T ⟶ D where
  obj x := vtx θ x.as
  map x y := valMap θ x.as y.as
  map_id x := by
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro _
    exact valMap_eId θ x.as
  map_comp x y z := by
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro p
    exact valMap_comp θ x.as y.as z.as p.1 p.2

theorem not_hasInteriorJoint_of_isBeadMap {J : Type*} {f : J → Index.{u} T.dim}
    (hf : IsBeadMap T f) (x y : J) : ¬ HasInteriorJoint T (f x) (f y) :=
  fun ⟨q, hq, h₁, h₂⟩ ↦ hf x y q.down hq ⟨h₁, h₂⟩

/-- On the ordinal thickening of a simplex of the necklace, the descended functor is the given
one. -/
theorem fromBead_comp_descend {d : ℕ} (f : Index.{u} d →o Index.{u} T.dim) (hf : IsBeadMap T f) :
    beadFunctor f hf ≫ descend θ = chart θ f hf := by
  apply Cell.functor_ext
  intro k p
  have hij : p.src.as ≤ p.tgt.as := thickCell_le p
  have hc := valMap_bead θ (not_hasInteriorJoint_of_isBeadMap hf p.src.as p.tgt.as)
    (f.monotone hij) (Cell.push (beadFunctor f hf) p).val
  have e : (beadFunctor f hf ≫ necklaceThickeningInclusion T) ≫ chart θ (clampHom (f p.src.as)
      (f p.tgt.as)) (isBeadMap_clampHom (inNecklaceBead_of_not_hasInteriorJoint
        (not_hasInteriorJoint_of_isBeadMap hf p.src.as p.tgt.as))) =
      thickMap (clampHom p.src.as p.tgt.as) ≫ chart θ f hf := by
    rw [fromBead_comp_inclusion, ← chart_comp,
      chart_congr θ (clampHom_comp f hij) _ (hf.comp_orderHom _), chart_comp]
  refine hc.trans ((congrArg (fun F ↦ Cell.push F p) e).trans ?_)
  exact congrArg (Cell.push _) (push_thickMap_eq_self _ _ fun r h₁ h₂ ↦ clampHom_apply_of_le h₁ h₂)

/-- **The factorization.** The unit followed by the descended functor is the given map. -/
theorem necklaceUnit_comp_descend :
    necklaceUnit T ≫ simplicialNerveFunctor.map (descend θ) = θ := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro s
  induction k using Opposite.rec with | op k
  induction k using SimplexCategory.rec with | _ d
  change beadFunctor (labels s) (isBeadMap_labels s) ≫ descend θ = θ.app (op ⦋d⦌) s
  rw [fromBead_comp_descend]
  exact congrArg (θ.app (op ⦋d⦌)) (necklaceSimplex_labels s)

end Evaluation

/-- A cell of the necklace thickening without interior joints is the image of its underlying
cell of the ordinal thickening under the clamping simplex. -/
theorem push_fromBead_clampHom {a b : Index.{u} T.dim} (hab : a ≤ b)
    (hf : IsBeadMap T (clampHom a b)) {k : SimplexCategoryᵒᵖ}
    (x : (nerve (NecklacePath T a b)).obj k) :
    Cell.push (beadFunctor (clampHom a b) hf)
        (Cell.push (necklaceThickeningInclusion T) (cellOf x)) = cellOf x := by
  refine cell_ext (clampHom_apply_left a b) (clampHom_apply_right hab) fun t ↦ ?_
  rw [cellSet_push_fromBead, thickSet_push_inclusion]
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [clampHom_apply_of_le ((x.obj t).left_le y hy) ((x.obj t).le_right y hy)]
  · intro hz
    exact ⟨z, hz, clampHom_apply_of_le ((x.obj t).left_le z hz) ((x.obj t).le_right z hz)⟩

private theorem hom_ext_aux {D : SmallSimplicialCategory.{u}} {F G : necklaceThickening T ⟶ D}
    (h : ∀ (f : Index.{u} T.dim →o Index.{u} T.dim) (hf : IsBeadMap T f),
      beadFunctor f hf ≫ F = beadFunctor f hf ≫ G)
    (n : ℕ) : ∀ (a b : Index.{u} T.dim), (b.down : ℕ) - a.down = n →
      ∀ {k : SimplexCategoryᵒᵖ} (x : (nerve (NecklacePath T a b)).obj k),
        Cell.push F (cellOf x) = Cell.push G (cellOf x) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hn k x
  by_cases hj : HasInteriorJoint T a b
  · obtain ⟨q, hq⟩ := hj
    have haq : (a.down : ℕ) < q.down := hq.2.1
    have hqb : (q.down : ℕ) < b.down := hq.2.2
    rw [← joinFlag_leftPart_rightPart hq x]
    refine (Cell.push_composite F (X := (⟨a⟩ : necklaceThickening T)) (Y := ⟨q⟩) (Z := ⟨b⟩)
      _ _).trans ((Cell.composite_congr ?_ ?_).trans
        (Cell.push_composite G (X := (⟨a⟩ : necklaceThickening T)) (Y := ⟨q⟩) (Z := ⟨b⟩)
          _ _).symm)
    · exact ih _ (by omega) a q rfl _
    · exact ih _ (by omega) q b rfl _
  · by_cases hab : a ≤ b
    · have hb := push_fromBead_clampHom hab
        (isBeadMap_clampHom (inNecklaceBead_of_not_hasInteriorJoint hj)) x
      rw [← hb]
      exact congrArg (fun F' ↦ Cell.push F' (Cell.push (necklaceThickeningInclusion T) (cellOf x)))
        (h _ _)
    · exact (hab (x.obj 0).le).elim

/-- **Uniqueness.** Simplicial functors out of the necklace thickening are determined by their
composites with the unit. -/
theorem necklaceThickening_hom_ext {D : SmallSimplicialCategory.{u}}
    {F G : necklaceThickening T ⟶ D}
    (h : necklaceUnit T ≫ simplicialNerveFunctor.map F =
      necklaceUnit T ≫ simplicialNerveFunctor.map G) : F = G := by
  have hc (f : Index.{u} T.dim →o Index.{u} T.dim) (hf : IsBeadMap T f) :
      beadFunctor f hf ≫ F = beadFunctor f hf ≫ G :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋T.dim⦌)) (necklaceSimplex f hf)
  apply Cell.functor_ext
  intro k p
  obtain ⟨⟨a⟩, ⟨b⟩, x⟩ := p
  exact hom_ext_aux hc _ a b rfl x

end NecklaceCubes

open NecklaceCubes

/-- **The cube model** (Dugger–Spivak, Proposition 3.7). The coherent realization of a
necklace is its necklace thickening. The isomorphism is the descent of the unit of the coherent
realization; its inverse is adjoint to `NecklaceCubes.necklaceUnit`. -/
def necklaceThickeningIso (T : NecklaceShape.{u}) :
    necklaceThickening T ≅ coherentRealization.obj (necklace T) where
  hom := descend (coherentRealizationAdjunction.unit.app (necklace T))
  inv := (coherentRealizationAdjunction.homEquiv _ _).symm (necklaceUnit T)
  hom_inv_id := by
    apply necklaceThickening_hom_ext
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, necklaceUnit_comp_descend,
      ← Adjunction.homEquiv_unit, Equiv.apply_symm_apply, CategoryTheory.Functor.map_id,
      Category.comp_id]
  inv_hom_id := by
    apply (coherentRealizationAdjunction.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply,
      necklaceUnit_comp_descend, Adjunction.homEquiv_id]

namespace NecklaceCubes

variable {T : NecklaceShape.{u}}

theorem necklaceSimplex_const (a : Index.{u} T.dim) :
    necklaceSimplex (OrderHom.const (Index.{u} 0) a) (fun _ _ ↦ inNecklaceBead_self _ _) =
      necklaceVertex T.beads a.down :=
  Subtype.ext (stdSimplex.ext _ _ fun _ ↦ rfl)

/-- The isomorphism of the cube model sends the vertex `a` of the necklace thickening to the object
of the coherent realization labelled by the vertex `a` of the necklace. -/
theorem necklaceThickeningIso_hom_obj (a : Index.{u} T.dim) :
    (necklaceThickeningIso T).hom.obj (⟨a⟩ : Vertex T) =
      coherentRealizationObjectsIso.inv.app (necklace T) (necklaceVertex T.beads a.down) := by
  have h := EndpointChain.unitVertex_eq (X := necklace T) (necklaceVertex T.beads a.down)
  change EndpointChain.unitVertex (necklaceSimplex (OrderHom.const _ a) _) = _
  rw [necklaceSimplex_const]
  exact (ConcreteCategory.congr_hom
    (coherentRealizationObjectsIso.hom_inv_id_app (necklace T)) _).symm.trans
      (congrArg (coherentRealizationObjectsIso.inv.app (necklace T)) h)

theorem necklaceThickeningIso_inv_obj (a : Index.{u} T.dim) :
    (necklaceThickeningIso T).inv.obj
        (coherentRealizationObjectsIso.inv.app (necklace T) (necklaceVertex T.beads a.down)) =
      (⟨a⟩ : Vertex T) := by
  rw [← necklaceThickeningIso_hom_obj]
  exact congrArg (fun F : necklaceThickening T ⟶ necklaceThickening T ↦ F.obj ⟨a⟩)
    (necklaceThickeningIso T).hom_inv_id

theorem isIso_homMap_necklaceThickeningIso_inv (a b : Fin (T.dim + 1)) :
    IsIso (homMap (necklaceThickeningIso T).inv (necklaceThickeningIso_inv_obj ⟨a⟩)
      (necklaceThickeningIso_inv_obj ⟨b⟩)) := by
  have h := EndpointChain.homMap_isIso (necklaceThickeningIso T).symm
    (coherentRealizationObjectsIso.inv.app (necklace T) (necklaceVertex T.beads a))
    (coherentRealizationObjectsIso.inv.app (necklace T) (necklaceVertex T.beads b))
  unfold homMap
  exact IsIso.comp_isIso' h inferInstance

/-- The order isomorphism between the paths from the first to the last vertex and the joint
sets. -/
def necklacePathEquiv (T : NecklaceShape.{u}) :
    NecklacePath T ⟨0⟩ ⟨Fin.last _⟩ ≃o JointSets T where
  toFun P := ⟨{i | (⟨i⟩ : Index.{u} T.dim) ∈ P.I}, fun p hp ↦ by
    by_cases h₀ : p = 0
    · subst h₀
      exact P.left
    by_cases hl : p = Fin.last _
    · subst hl
      exact P.right
    exact P.joint_mem ⟨p⟩ hp (Fin.pos_iff_ne_zero.2 h₀) (Fin.lt_last_iff_ne_last.2 hl)⟩
  invFun S :=
    { I := {x | x.down ∈ S.carrier}
      left := S.joint_mem 0 (by simpa using isNecklaceJoint_zero T.beads)
      right := S.joint_mem (Fin.last _) (isNecklaceJoint_sum T.beads)
      left_le _ _ := Fin.zero_le _
      le_right _ _ := Fin.le_last _
      joint_mem p hp _ _ := S.joint_mem p.down hp }
  left_inv _ := NecklacePath.ext rfl
  right_inv _ := JointSets.ext rfl
  map_rel_iff' := ⟨fun h x hx ↦ h hx, fun h _ hi ↦ h hi⟩

/-- The nerves of isomorphic partial orders are isomorphic: the nerve of the isomorphism of
categories given by an order isomorphism. -/
def nerveIsoOfOrderIso {α β : Type u} [Preorder α] [Preorder β] (e : α ≃o β) :
    nerve α ≅ nerve β :=
  nerveFunctor.mapIso (Cat.isoOfEquiv (C := Cat.of α) (D := Cat.of β) e.equivalence
    e.symm_apply_apply e.apply_symm_apply)

@[simp]
theorem nerveIsoOfOrderIso_hom {α β : Type u} [Preorder α] [Preorder β] (e : α ≃o β) :
    (nerveIsoOfOrderIso e).hom = nerveMap e.monotone.functor :=
  rfl

@[simp]
theorem nerveIsoOfOrderIso_inv {α β : Type u} [Preorder α] [Preorder β] (e : α ≃o β) :
    (nerveIsoOfOrderIso e).inv = nerveMap e.symm.monotone.functor :=
  rfl

end NecklaceCubes

open NecklaceCubes

/-- **The coherent homs of a necklace** (Dugger–Spivak, Proposition 3.7, on homs). The hom from
the vertex `a` to the vertex `b` in the coherent realization of a necklace is the nerve of the
poset of sets of vertices from `a` to `b` that contain `a`, `b` and every joint between them. -/
def necklaceRealizedHomIso (T : NecklaceShape.{u}) (a b : Fin (T.dim + 1)) :
    realizedHom coherentRealization coherentRealizationObjectsIso (necklaceVertex T.beads a)
        (necklaceVertex T.beads b) ≅
      nerve (NecklacePath T ⟨a⟩ ⟨b⟩) :=
  @asIso _ _ _ _ (homMap (necklaceThickeningIso T).inv (necklaceThickeningIso_inv_obj ⟨a⟩)
    (necklaceThickeningIso_inv_obj ⟨b⟩)) (isIso_homMap_necklaceThickeningIso_inv a b)

/-- **The cube model** (Dugger–Spivak, Proposition 3.7 and Corollary 3.8; Hebestreit–Heuts–Ruit,
the display before Proposition 6.2 and item (i) after it). The coherent hom of a necklace from its
first to its last vertex is the nerve of its joint sets, a cube with one coordinate for each vertex
that is not a joint. HHR Proposition 6.2 itself is the colimit formula over necklaces, which is
not formalized here. -/
def necklaceJointSetsIso (T : NecklaceShape.{u}) :
    realizedHom coherentRealization coherentRealizationObjectsIso (necklaceShape T).src
        (necklaceShape T).tgt ≅ nerve (JointSets T) :=
  necklaceRealizedHomIso T 0 (Fin.last _) ≪≫ nerveIsoOfOrderIso (necklacePathEquiv T)

/-- **Coherent homs of necklaces are weakly contractible** (Dugger–Spivak, Corollary 3.8, last
sentence). For vertices `a ≤ b` of a necklace, the coherent hom from `a` to `b` is weakly
contractible, because the paths from `a` to `b` have a largest element (`NecklacePath.top`). -/
theorem isWeaklyContractible_realizedHom_necklace_of_le (T : NecklaceShape.{u})
    {a b : Fin (T.dim + 1)} (h : a ≤ b) :
    IsWeaklyContractible (realizedHom coherentRealization coherentRealizationObjectsIso
      (necklaceVertex.{u} T.beads a) (necklaceVertex.{u} T.beads b)) :=
  (isWeaklyContractible_iff_of_iso (necklaceRealizedHomIso T a b)).2
    (isWeaklyContractible_nerve_of_isTerminal (NecklacePath.isTerminalTop (T := T) (a := ⟨a⟩)
      (b := ⟨b⟩) h))

/-- **The coherent hom of a necklace from the first to the last vertex is weakly contractible**.
This is the case `0 ≤ Fin.last _` of `isWeaklyContractible_realizedHom_necklace_of_le`. It also
follows from `isCategoricalInterval_necklaceShape`. -/
theorem isWeaklyContractible_realizedHom_necklace (T : NecklaceShape.{u}) :
    IsWeaklyContractible (realizedHom coherentRealization coherentRealizationObjectsIso
      (necklaceShape T).src (necklaceShape T).tgt) :=
  isWeaklyContractible_realizedHom_necklace_of_le T (Fin.zero_le _)

/-! ### Naturality in maps of necklaces -/

namespace NecklaceCubes

variable {T T' : NecklaceShape.{u}} (φ : NecklaceVertexMap T T')

/-- A vertex map on the vertex labels. -/
abbrev vmap : Index.{u} T.dim →o Index.{u} T'.dim :=
  φ.toOrderHom.uliftMap

/-- The image of a path under a vertex map. It contains the joints of `T'` because every joint of
`T'` is the image of a joint of `T` (`NecklaceVertexMap.exists_isNecklaceJoint_apply_eq`). -/
def NecklacePath.map {a b : Index.{u} T.dim} (P : NecklacePath T a b) :
    NecklacePath T' (vmap φ a) (vmap φ b) where
  I := vmap φ '' P.I
  left := ⟨a, P.left, rfl⟩
  right := ⟨b, P.right, rfl⟩
  left_le := by
    rintro _ ⟨x, hx, rfl⟩
    exact (vmap φ).monotone (P.left_le x hx)
  le_right := by
    rintro _ ⟨x, hx, rfl⟩
    exact (vmap φ).monotone (P.le_right x hx)
  joint_mem p' hp' h₁ h₂ := by
    obtain ⟨p, hp, hpp⟩ := φ.exists_isNecklaceJoint_apply_eq (p' := p'.down) hp'
    have hp'' : vmap φ ⟨p⟩ = p' := ULift.ext hpp
    have ha : a < ⟨p⟩ := lt_of_not_ge fun h ↦
      (h₁.trans_le (hp'' ▸ (vmap φ).monotone h)).false
    have hb : (⟨p⟩ : Index.{u} T.dim) < b := lt_of_not_ge fun h ↦
      (h₂.trans_le (hp'' ▸ (vmap φ).monotone h)).false
    exact ⟨⟨p⟩, P.joint_mem ⟨p⟩ hp ha hb, hp''⟩

/-- The image of paths under a vertex map, as a functor. -/
def pathMapFunctor (a b : Index.{u} T.dim) :
    NecklacePath T a b ⥤ NecklacePath T' (vmap φ a) (vmap φ b) :=
  Monotone.functor (f := fun P ↦ P.map φ) fun _ _ h ↦ Set.image_mono h

end NecklaceCubes

open NecklaceCubes

/-- **The necklace thickening is functorial in vertex maps**: a vertex map sends a set of vertices
containing the joints to its image. -/
def necklaceThickeningMap {T T' : NecklaceShape.{u}} (φ : NecklaceVertexMap T T') :
    necklaceThickening T ⟶ necklaceThickening T' where
  obj x := ⟨vmap φ x.as⟩
  map x y := nerveMap (pathMapFunctor φ x.as y.as)
  map_id x := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro s
    apply nerve.ext_of_isThin
    funext k
    apply NecklacePath.ext
    exact Set.image_singleton
  map_comp x y z := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro p
    apply nerve.ext_of_isThin
    funext l
    apply NecklacePath.ext
    exact Set.image_union _ _ _

@[simp]
theorem necklaceThickeningMap_id (T : NecklaceShape.{u}) :
    necklaceThickeningMap (NecklaceVertexMap.id T) = 𝟙 (necklaceThickening T) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro s
  apply nerve.ext_of_isThin
  funext l
  apply NecklacePath.ext
  exact Set.image_id _

@[simp]
theorem necklaceThickeningMap_comp {T T' T'' : NecklaceShape.{u}} (φ : NecklaceVertexMap T T')
    (ψ : NecklaceVertexMap T' T'') :
    necklaceThickeningMap (ψ.comp φ) = necklaceThickeningMap φ ≫ necklaceThickeningMap ψ := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro s
  apply nerve.ext_of_isThin
  funext l
  apply NecklacePath.ext
  exact Set.image_comp (vmap ψ) (vmap φ) _

/-- If a map of necklaces sends the vertex `a` to the vertex `s`, then its map of necklace
thickenings sends the object `a` to the object `s`. -/
theorem necklaceThickeningMap_ofHom_obj {T T' : NecklaceShape.{u}}
    (f : necklaceShape T ⟶ necklaceShape T') {a : Fin (T.dim + 1)} {s : Fin (T'.dim + 1)}
    (hx : f.hom.app (op ⦋0⦌) (necklaceVertex T.beads a) = necklaceVertex T'.beads s) :
    (necklaceThickeningMap (NecklaceVertexMap.ofHom f)).obj (⟨⟨a⟩⟩ : Vertex T) = ⟨⟨s⟩⟩ :=
  congrArg (fun i ↦ (⟨⟨i⟩⟩ : Vertex T'))
    (necklaceVertex_injective _ ((NecklaceVertexMap.hom_app_necklaceVertex f a).symm.trans hx))

namespace NecklaceCubes

variable {T T' : NecklaceShape.{u}}

theorem beadFunctor_comp_necklaceThickeningMap (φ : NecklaceVertexMap T T') {d : ℕ}
    (f : Index.{u} d →o Index.{u} T.dim) (hf : IsBeadMap T f)
    (hf' : IsBeadMap T' ((vmap φ).comp f)) :
    beadFunctor f hf ≫ necklaceThickeningMap φ = beadFunctor ((vmap φ).comp f) hf' := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun i j ↦ ?_)
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro s
  apply nerve.ext_of_isThin
  funext l
  apply NecklacePath.ext
  exact Set.image_image _ _ _

theorem IsBeadMap.comp_vmap {J : Type*} [Preorder J] {g : J →o Index.{u} T.dim} (hg : IsBeadMap T g)
    (φ : NecklaceVertexMap T T') : IsBeadMap T' ((vmap φ).comp g) := by
  intro x y
  rcases le_total (g x) (g y) with h | h
  · exact φ.inNecklaceBead h (hg x y)
  · intro p _ hxy
    exact absurd (hxy.1.trans hxy.2) (not_lt.2 ((vmap φ).monotone h))

theorem labels_hom_app (f : necklaceShape T ⟶ necklaceShape T') {d : ℕ}
    (s : (necklace T : SSet.{u}) _⦋d⦌) :
    labels (f.hom.app (op ⦋d⦌) s) = (vmap (NecklaceVertexMap.ofHom f)).comp (labels s) := by
  refine OrderHom.ext _ _ (funext fun i ↦ ULift.ext ?_)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (NecklaceVertexMap.hom_ι f) (op ⦋d⦌)) s
  exact congrArg (fun y : (Δ[T'.dim] : SSet.{u}) _⦋d⦌ ↦ y i.down) h

theorem beadFunctor_congr {d : ℕ} {f g : Index.{u} d →o Index.{u} T.dim} (h : f = g)
    (hf : IsBeadMap T f) (hg : IsBeadMap T g) : beadFunctor f hf = beadFunctor g hg := by
  subst h
  rfl

/-- **Naturality of the unit** in maps of necklaces. -/
theorem hom_comp_necklaceUnit (f : necklaceShape T ⟶ necklaceShape T') :
    f.hom ≫ necklaceUnit T' =
      necklaceUnit T ≫ simplicialNerveFunctor.map
        (necklaceThickeningMap (NecklaceVertexMap.ofHom f)) := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro s
  induction k using Opposite.rec with | op k
  induction k using SimplexCategory.rec with | _ d
  change beadFunctor (labels (f.hom.app (op ⦋d⦌) s)) (isBeadMap_labels _) =
    beadFunctor (labels s) (isBeadMap_labels s) ≫
      necklaceThickeningMap (NecklaceVertexMap.ofHom f)
  rw [beadFunctor_comp_necklaceThickeningMap _ _ _ ((isBeadMap_labels s).comp_vmap _)]
  exact beadFunctor_congr (labels_hom_app f s) _ _

end NecklaceCubes

/-- **Naturality of the cube model**: under the isomorphisms `necklaceThickeningIso`, the coherent
realization of a map of necklaces is the map of necklace thickenings given by its vertex map. -/
theorem necklaceThickeningIso_inv_naturality {T T' : NecklaceShape.{u}}
    (f : necklaceShape T ⟶ necklaceShape T') :
    coherentRealization.map f.hom ≫ (necklaceThickeningIso T').inv =
      (necklaceThickeningIso T).inv ≫ necklaceThickeningMap (NecklaceVertexMap.ofHom f) := by
  exact (coherentRealizationAdjunction.homEquiv_naturality_left_symm f.hom
    (necklaceUnit T')).symm.trans ((congrArg (coherentRealizationAdjunction.homEquiv _ _).symm
      (hom_comp_necklaceUnit f)).trans
        (coherentRealizationAdjunction.homEquiv_naturality_right_symm _ _))

/-- **Naturality on coherent homs** (Dugger–Spivak, Proposition 3.7). For a map of necklaces
`f : T ⟶ T'` with vertex map `φ`, the map of coherent homs from `a` to `b` corresponds to taking
images of paths under `φ`, followed by the identification of the endpoints `φ a = s` and
`φ b = t`. The hypotheses `h₁` and `h₂` follow from `hx` and `hy`
(`necklaceThickeningMap_ofHom_obj`); `necklaceRealizedHomIso_naturality'` omits them. -/
theorem necklaceRealizedHomIso_naturality {T T' : NecklaceShape.{u}}
    (f : necklaceShape T ⟶ necklaceShape T') {a b : Fin (T.dim + 1)} {s t : Fin (T'.dim + 1)}
    (hx : f.hom.app (op ⦋0⦌) (necklaceVertex T.beads a) = necklaceVertex T'.beads s)
    (hy : f.hom.app (op ⦋0⦌) (necklaceVertex T.beads b) = necklaceVertex T'.beads t)
    (h₁ : (necklaceThickeningMap (NecklaceVertexMap.ofHom f)).obj (⟨⟨a⟩⟩ : Vertex T) = ⟨⟨s⟩⟩)
    (h₂ : (necklaceThickeningMap (NecklaceVertexMap.ofHom f)).obj (⟨⟨b⟩⟩ : Vertex T) = ⟨⟨t⟩⟩) :
    realizedHomMap coherentRealization coherentRealizationObjectsIso f.hom hx hy ≫
        (necklaceRealizedHomIso T' s t).hom =
      (necklaceRealizedHomIso T a b).hom ≫
        homMap (necklaceThickeningMap (NecklaceVertexMap.ofHom f)) h₁ h₂ := by
  have hs : ((necklaceThickeningIso T).inv ≫ necklaceThickeningMap (NecklaceVertexMap.ofHom f)).obj
      (coherentRealizationObjectsIso.inv.app (necklace T) (necklaceVertex T.beads a)) = ⟨⟨s⟩⟩ :=
    (congrArg (necklaceThickeningMap (NecklaceVertexMap.ofHom f)).obj
      (necklaceThickeningIso_inv_obj ⟨a⟩)).trans h₁
  have ht : ((necklaceThickeningIso T).inv ≫ necklaceThickeningMap (NecklaceVertexMap.ofHom f)).obj
      (coherentRealizationObjectsIso.inv.app (necklace T) (necklaceVertex T.beads b)) = ⟨⟨t⟩⟩ :=
    (congrArg (necklaceThickeningMap (NecklaceVertexMap.ofHom f)).obj
      (necklaceThickeningIso_inv_obj ⟨b⟩)).trans h₂
  have hL : realizedHomMap coherentRealization coherentRealizationObjectsIso f.hom hx hy ≫
      (necklaceRealizedHomIso T' s t).hom =
        homMap ((necklaceThickeningIso T).inv ≫
          necklaceThickeningMap (NecklaceVertexMap.ofHom f)) hs ht :=
    homMap_comp (necklaceThickeningIso_inv_naturality f) _ _ (necklaceThickeningIso_inv_obj ⟨s⟩)
      (necklaceThickeningIso_inv_obj ⟨t⟩) hs ht
  have hR : (necklaceRealizedHomIso T a b).hom ≫
      homMap (necklaceThickeningMap (NecklaceVertexMap.ofHom f)) h₁ h₂ =
        homMap ((necklaceThickeningIso T).inv ≫
          necklaceThickeningMap (NecklaceVertexMap.ofHom f)) hs ht :=
    homMap_comp rfl (necklaceThickeningIso_inv_obj ⟨a⟩) (necklaceThickeningIso_inv_obj ⟨b⟩) h₁ h₂
      hs ht
  exact hL.trans hR.symm

/-- **Naturality on coherent homs** (Dugger–Spivak, Proposition 3.7), the form of
`necklaceRealizedHomIso_naturality` whose identifications of the endpoints `φ a = s` and
`φ b = t` are derived from `hx` and `hy`. -/
theorem necklaceRealizedHomIso_naturality' {T T' : NecklaceShape.{u}}
    (f : necklaceShape T ⟶ necklaceShape T') {a b : Fin (T.dim + 1)} {s t : Fin (T'.dim + 1)}
    (hx : f.hom.app (op ⦋0⦌) (necklaceVertex T.beads a) = necklaceVertex T'.beads s)
    (hy : f.hom.app (op ⦋0⦌) (necklaceVertex T.beads b) = necklaceVertex T'.beads t) :
    realizedHomMap coherentRealization coherentRealizationObjectsIso f.hom hx hy ≫
        (necklaceRealizedHomIso T' s t).hom =
      (necklaceRealizedHomIso T a b).hom ≫
        homMap (necklaceThickeningMap (NecklaceVertexMap.ofHom f))
          (necklaceThickeningMap_ofHom_obj f hx) (necklaceThickeningMap_ofHom_obj f hy) :=
  necklaceRealizedHomIso_naturality f hx hy _ _

/-- A vertex map sends joint sets to joint sets, by taking images. Every joint of `T'` is the image
of a joint of `T` (`NecklaceVertexMap.exists_isNecklaceJoint_apply_eq`). -/
def jointSetsMap {T T' : NecklaceShape.{u}} (φ : NecklaceVertexMap T T') :
    JointSets T →o JointSets T' where
  toFun S := ⟨φ '' S.carrier, fun _ hp' ↦
    let ⟨p, hp, hpp⟩ := φ.exists_isNecklaceJoint_apply_eq hp'
    ⟨p, S.joint_mem p hp, hpp⟩⟩
  monotone' _ _ h := Set.image_mono h

@[simp]
theorem jointSetsMap_carrier {T T' : NecklaceShape.{u}} (φ : NecklaceVertexMap T T')
    (S : JointSets T) : (jointSetsMap φ S).carrier = φ '' S.carrier :=
  rfl

@[simp]
theorem jointSetsMap_id (T : NecklaceShape.{u}) :
    jointSetsMap (NecklaceVertexMap.id T) = OrderHom.id :=
  OrderHom.ext _ _ (funext fun _ ↦ JointSets.ext (Set.image_id _))

@[simp]
theorem jointSetsMap_comp {T T' T'' : NecklaceShape.{u}} (φ : NecklaceVertexMap T T')
    (ψ : NecklaceVertexMap T' T'') :
    jointSetsMap (ψ.comp φ) = (jointSetsMap ψ).comp (jointSetsMap φ) :=
  OrderHom.ext _ _ (funext fun S ↦ JointSets.ext (Set.image_comp ψ φ S.carrier))

namespace NecklaceCubes

variable {T T' : NecklaceShape.{u}}

/-- The vertex set at level `i` of a flag of paths. -/
abbrev flagSet {a b : Index.{u} T'.dim} {k : SimplexCategoryᵒᵖ}
    (x : (nerve (NecklacePath T' a b)).obj k) (i : Fin (k.unop.len + 1)) : Set (Index.{u} T'.dim) :=
  (x.obj i).I

theorem homMap_necklaceThickeningMap_app (φ : NecklaceVertexMap T T') {a b : Index.{u} T.dim}
    {s t : Index.{u} T'.dim} (h₁ : (necklaceThickeningMap φ).obj (⟨a⟩ : Vertex T) = ⟨s⟩)
    (h₂ : (necklaceThickeningMap φ).obj (⟨b⟩ : Vertex T) = ⟨t⟩) {k : SimplexCategoryᵒᵖ}
    (x : (nerve (NecklacePath T a b)).obj k) (i : Fin (k.unop.len + 1)) :
    flagSet (T' := T') (a := s) (b := t) ((homMap (necklaceThickeningMap φ) h₁ h₂).app k x) i =
      vmap φ '' (x.obj i).I := by
  have hs : vmap φ a = s := congrArg Vertex.as h₁
  have ht : vmap φ b = t := congrArg Vertex.as h₂
  subst hs ht
  rfl

end NecklaceCubes

/-- **Naturality of the cube model on joint sets** (Dugger–Spivak, Proposition 3.7). For a map of
necklaces `f : T ⟶ T'`, the map of coherent homs from the first to the last vertex corresponds to
`S ↦ φ(S)` on joint sets, where `φ` is the vertex map of `f`. -/
theorem necklaceJointSetsIso_naturality {T T' : NecklaceShape.{u}}
    (f : necklaceShape T ⟶ necklaceShape T') :
    realizedHomMap coherentRealization coherentRealizationObjectsIso f.hom f.map_src f.map_tgt ≫
        (necklaceJointSetsIso T').hom =
      (necklaceJointSetsIso T).hom ≫
        nerveMap (jointSetsMap (NecklaceVertexMap.ofHom f)).monotone.functor := by
  have h₁ : (necklaceThickeningMap (NecklaceVertexMap.ofHom f)).obj (⟨⟨0⟩⟩ : Vertex T) =
      ⟨⟨0⟩⟩ :=
    congrArg (fun i ↦ (⟨⟨i⟩⟩ : Vertex T')) (NecklaceVertexMap.ofHom f).apply_zero
  have h₂ : (necklaceThickeningMap (NecklaceVertexMap.ofHom f)).obj
      (⟨⟨Fin.last _⟩⟩ : Vertex T) = ⟨⟨Fin.last _⟩⟩ :=
    congrArg (fun i ↦ (⟨⟨i⟩⟩ : Vertex T')) (NecklaceVertexMap.ofHom f).apply_last
  have key : realizedHomMap coherentRealization coherentRealizationObjectsIso f.hom f.map_src
      f.map_tgt ≫ (necklaceRealizedHomIso T' 0 (Fin.last _)).hom =
        (necklaceRealizedHomIso T 0 (Fin.last _)).hom ≫
          homMap (necklaceThickeningMap (NecklaceVertexMap.ofHom f)) h₁ h₂ :=
    necklaceRealizedHomIso_naturality f f.map_src f.map_tgt h₁ h₂
  have sq : homMap (necklaceThickeningMap (NecklaceVertexMap.ofHom f)) h₁ h₂ ≫
      (nerveIsoOfOrderIso (necklacePathEquiv T')).hom =
        (nerveIsoOfOrderIso (necklacePathEquiv T)).hom ≫
          nerveMap (jointSetsMap (NecklaceVertexMap.ofHom f)).monotone.functor := by
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro x
    apply nerve.ext_of_isThin
    funext i
    apply JointSets.ext
    ext j
    refine (iff_of_eq (congrArg ((⟨j⟩ : Index.{u} T'.dim) ∈ ·)
      (homMap_necklaceThickeningMap_app _ h₁ h₂ x i))).trans ?_
    constructor
    · rintro ⟨y, hy, hyj⟩
      exact ⟨y.down, hy, congrArg ULift.down hyj⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y⟩, hy, rfl⟩
  show realizedHomMap coherentRealization coherentRealizationObjectsIso f.hom f.map_src
      f.map_tgt ≫ ((necklaceRealizedHomIso T' 0 (Fin.last _)).hom ≫
        (nerveIsoOfOrderIso (necklacePathEquiv T')).hom) =
    ((necklaceRealizedHomIso T 0 (Fin.last _)).hom ≫
      (nerveIsoOfOrderIso (necklacePathEquiv T)).hom) ≫
        nerveMap (jointSetsMap (NecklaceVertexMap.ofHom f)).monotone.functor
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (nerveIsoOfOrderIso (necklacePathEquiv T')).hom) key).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg ((necklaceRealizedHomIso T 0 (Fin.last _)).hom ≫ ·) sq).trans ?_
  exact (Category.assoc _ _ _).symm

end

end HigherToposTheory

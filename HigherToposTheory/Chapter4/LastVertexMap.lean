module

public import HigherToposTheory.Chapter4.CategoryOfSimplices
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import LeanFormalizations.Quasicategories.SubdivisionQuotientDeformation
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveAdjunction
import LeanFormalizations.Quasicategories.SimplicialLeftAdjointMonomorphisms

/-!
# The last-vertex map of the category of simplices

For a simplicial set `K`, the last-vertex map `N(Δ/K) ⟶ K` sends a chain `σ₀ ⟶ ⋯ ⟶ σₙ` of
simplices of `K` to the `n`-simplex of `K` whose `i`-th vertex is the last vertex of `σᵢ`.
Each `σᵢ ⟶ σₙ` is a map of standard simplices over `K`, so the last vertex of `σᵢ` lands at a
vertex of `σₙ`, and these vertices increase with `i`. The simplex is `σₙ` restricted along this
monotone map `⦋n⦌ ⟶ ⦋dim σₙ⦌` (`categoryOfSimplicesLastVertex`,
`categoryOfSimplicesLastVertex_app_vertex`). The maps are natural in `K`
(`categoryOfSimplicesLastVertexNatTrans`).

## Main results

* `categoryOfSimplicesNerveIsPointwiseLeftKanExtension`: the functor `K ↦ N(Δ/K)` is the
  pointwise left Kan extension of the weights `⦋n⦌ ↦ N(Δ/Δ[n])` along the standard simplices.
  A chain `c` of `Δ/K` whose last simplex is `σ : Δ[d] ⟶ K` lifts to the chain `overLast c`
  of `Δ/Δ[d]`, made of the maps of its objects to the last one, and composing with `σ`
  recovers `c` (`overLast_comp_map`). So `overLast` applies the identification of `(Δ/K)/σ`
  with `Δ/Δ[d]` to each object of the chain. Hence `categoryOfSimplicesNerveIso` identifies
  `K ↦ N(Δ/K)` with the realization of the weights, the functor is a left adjoint
  (`categoryOfSimplicesNerveAdjunction`), and it preserves colimits and monomorphisms.
* `simplicialGeometricWeakEquivalences_categoryOfSimplicesLastVertex`: the last-vertex map is
  a weak homotopy equivalence for every simplicial set `K`.
* `isWeaklyContractible_nerve_categoryOfSimplices_iff`: consequently `N(Δ/K)` is weakly
  contractible exactly when `K` is.

## The proof

Under `categoryOfSimplicesNerveIso`, the last-vertex map becomes the projection of the
realization induced by the last-vertex maps `N(Δ/Δ[n]) ⟶ Δ[n]` of the standard simplices
(`categoryOfSimplicesNerveIso_hom_comp_lastVertex`). The shared theorem
`LeanFormalizations.Quasicategories.isIso_map_simplicialWeightRealizationProjection` shows
that Kan replacement inverts such a projection as soon as it inverts it on every standard
simplex. It applies the shared simplex tests, which attach the cells of a simplicial set one
dimension at a time. On `Δ[n]` both sides are weakly contractible: `Δ/Δ[n]` has the terminal
object `𝟙 Δ[n]`. The shared theorems are imported, not copied.

## Source

HTT does not print this statement as such, but the map is the map `f` in the proof of HTT
Proposition 4.2.3.14 (April 9, 2017, printed p. 254, PDF p. 272). There `I` is the category of
simplices of `K`, and `f` is the inclusion `N(I) ⊆ K_F` of HTT Notation 4.2.3.1 followed by the
retraction `r : K_F ⟶ K` of HTT Lemma 4.2.3.13. On a chain `σ₀ ⟶ ⋯ ⟶ σₙ`, this composite sends
vertex `j` to the image of the final vertex of `σⱼ` in `σₙ`, just as the map here does. HTT
proves that `f` is cofinal, and HTT Proposition 4.1.1.3(3) then makes `f` a weak homotopy
equivalence. The Book states 4.1.1.3(3) as `simplicialGeometricWeakEquivalences_of_isCofinal`.

This module proves the weak homotopy equivalence directly, by a different argument from HTT:
the realization of the weights and the shared projection theorem described above. The proof is
a **non-source route**. The later module `HigherToposTheory.Chapter4.CofinalNerve` proves that
the map here is also cofinal (`isCofinal_categoryOfSimplicesLastVertex`) and deduces HTT
Proposition 4.2.3.14 (`exists_isCofinal_nerve`). So the map here, which is the map `f` of HTT's
proof (see above), has the property proved there, cofinality, and hence by 4.1.1.3(3) is a weak
homotopy equivalence. The cofinality proof is a non-source route as well: it checks cofinality on
standard simplices and glues along skeleta.

The weak homotopy equivalence therefore also follows from cofinality by
`simplicialGeometricWeakEquivalences_of_isCofinal`. Both proofs are kept. The one here does not
depend on the section-space gluing behind the cofinality proof. Keeping only one of them is a
consolidation candidate for Hub issue #1898.

HTT Lemma 4.2.3.13 is a statement about `K_F` and its retraction `r`, neither of which is
formalized. Only the restriction of `r` to `N(I)` is matched with the map here, by inspection.

The weak homotopy equivalence is unit U3(ii) of the Hebestreit–Heuts–Ruit §6 route to HTT
Proposition 2.2.4.1, tracked in Hub issue #1871 of
`higher-category-formalization/synthetic-and-analytic-higher-categories`. In *Kerodon*,
Tag 02QS states that the last vertex map `λ_S⁺ : N(Δ_S) → S` of Construction Tag 01NA, which
has the orientation used here, is a weak homotopy equivalence. Kerodon derives this from its
localization theorem for `λ_S⁺` (Tag 01NC, in the retired Subsection Tag 01N8), since
localizations are weak homotopy equivalences (Tag 01MU). Nothing in the proof here depends on
HTT, so it is a candidate for moving to lean-formalizations (Hub issue #1898). The variant for
Grothendieck constructions `∫_{Δ/K} G` is not formalized here.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (toKanHomotopyCategory)
open scoped Simplicial

universe w w' u

namespace HigherToposTheory

noncomputable section

namespace CategoryOfSimplices

variable {K L : SSet.{u}}

/-! ### Last vertices -/

/-- The vertex of `Δ[d]` to which a map `f : Δ[m] ⟶ Δ[d]` sends the last vertex of `Δ[m]`. -/
@[expose]
def lastVertexImage {m d : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[d]) : Fin (d + 1) :=
  (stdSimplex.fullyFaithful.preimage f).toOrderHom (Fin.last m)

/-- The image of the last vertex under `f ≫ g` is the image under `g` of its image under `f`. -/
theorem lastVertexImage_comp {m d e : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[d])
    (g : (Δ[d] : SSet.{u}) ⟶ Δ[e]) :
    lastVertexImage (f ≫ g) =
      (stdSimplex.fullyFaithful.preimage g).toOrderHom (lastVertexImage f) := by
  simp [lastVertexImage, Functor.FullyFaithful.preimage_comp]

/-- Precomposition can only lower the image of the last vertex. -/
theorem lastVertexImage_comp_le {m d e : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[d])
    (g : (Δ[d] : SSet.{u}) ⟶ Δ[e]) : lastVertexImage (f ≫ g) ≤ lastVertexImage g := by
  rw [lastVertexImage_comp]
  exact (stdSimplex.fullyFaithful.preimage g).toOrderHom.monotone (Fin.le_last _)

variable {n : ℕ}

/-- The map from the `i`-th object of a chain to its last object. -/
abbrev toLast {C : Type*} [Category* C] (c : ComposableArrows C n) (i : Fin (n + 1)) :
    c.obj i ⟶ c.right :=
  c.map (homOfLE (Fin.le_last i))

/-- The maps of a chain to its last object are compatible with the maps of the chain. -/
@[reassoc]
theorem map_comp_toLast {C : Type*} [Category* C] (c : ComposableArrows C n) {i j : Fin (n + 1)}
    (f : i ⟶ j) : c.map f ≫ toLast c j = toLast c i := by
  rw [← Functor.map_comp]
  exact congrArg c.map (Subsingleton.elim _ _)

/-- The last vertices of a chain `σ₀ ⟶ ⋯ ⟶ σₙ` of `Δ/K`, as vertices of the last simplex `σₙ`:
the image of the last vertex of `σᵢ` under the map `σᵢ ⟶ σₙ`. It is monotone. -/
@[expose]
def chainLastVertices (c : ComposableArrows (CategoryOfSimplices K) n) :
    Fin (n + 1) →o Fin (c.right.dim + 1) where
  toFun i := lastVertexImage (toLast c i).hom.left
  monotone' i j hij := by
    dsimp only
    rw [← map_comp_toLast c (homOfLE hij), comp_hom_left]
    exact lastVertexImage_comp_le _ _

/-- The `n`-simplex `Δ[n] ⟶ Δ[d] ⟶ K` of the last vertices of a chain of `Δ/K` ending at
`σ : Δ[d] ⟶ K`. -/
@[expose]
def lastVertexSimplex (c : ComposableArrows (CategoryOfSimplices K) n) : (Δ[n] : SSet.{u}) ⟶ K :=
  stdSimplex.map (SimplexCategory.mkHom (chainLastVertices c)) ≫ c.right.simplex

/-- Restricting a chain along a monotone map `φ : Fin (m + 1) ⥤ Fin (n + 1)` restricts its simplex
of last vertices along `φ`. -/
theorem lastVertexSimplex_whiskerLeft {m : ℕ} (c : ComposableArrows (CategoryOfSimplices K) n)
    (φ : Fin (m + 1) ⥤ Fin (n + 1)) :
    lastVertexSimplex (c.whiskerLeft φ) =
      stdSimplex.map (SimplexCategory.mkHom ⟨φ.obj, φ.monotone⟩) ≫ lastVertexSimplex c := by
  have hρ : (SimplexCategory.mkHom (chainLastVertices (c.whiskerLeft φ)) :
      ⦋m⦌ ⟶ ⦋(c.obj (φ.obj (Fin.last m))).dim⦌) ≫
        stdSimplex.fullyFaithful.preimage (toLast c (φ.obj (Fin.last m))).hom.left =
      SimplexCategory.mkHom ⟨φ.obj, φ.monotone⟩ ≫ SimplexCategory.mkHom (chainLastVertices c) := by
    ext i : 3
    change (stdSimplex.fullyFaithful.preimage (toLast c (φ.obj (Fin.last m))).hom.left).toOrderHom
      (lastVertexImage (c.map (φ.map (homOfLE (Fin.le_last i)))).hom.left) =
        lastVertexImage (toLast c (φ.obj i)).hom.left
    rw [← lastVertexImage_comp, ← comp_hom_left, map_comp_toLast]
  change stdSimplex.map (SimplexCategory.mkHom (chainLastVertices (c.whiskerLeft φ)) :
      ⦋m⦌ ⟶ ⦋(c.obj (φ.obj (Fin.last m))).dim⦌) ≫ (c.obj (φ.obj (Fin.last m))).simplex = _
  rw [← w (toLast c (φ.obj (Fin.last m))),
    ← stdSimplex.fullyFaithful.map_preimage (toLast c (φ.obj (Fin.last m))).hom.left,
    ← Functor.map_comp_assoc, hρ, lastVertexSimplex, Functor.map_comp_assoc]

/-- Composing a chain with `f : K ⟶ L` composes its simplex of last vertices with `f`. -/
theorem lastVertexSimplex_map (f : K ⟶ L) (c : ComposableArrows (CategoryOfSimplices K) n) :
    lastVertexSimplex (((map f).mapComposableArrows n).obj c) = lastVertexSimplex c ≫ f :=
  (Category.assoc _ _ _).symm

/-! ### Chains over their last object -/

/-- A chain `σ₀ ⟶ ⋯ ⟶ σₙ` of `Δ/K` as a chain of `Δ/Δ[d]`, where `σₙ : Δ[d] ⟶ K`: the `i`-th
object is the map `Δ[dᵢ] ⟶ Δ[d]` underlying `σᵢ ⟶ σₙ`, and the morphisms are those of the chain.
It applies the identification of `(Δ/K)/σₙ` with `Δ/Δ[d]` to each object of the chain; that
identification is not itself stated as an equivalence of categories here. -/
@[expose]
def overLast (c : ComposableArrows (CategoryOfSimplices K) n) :
    ComposableArrows (CategoryOfSimplices (Δ[c.right.dim] : SSet.{u})) n where
  obj i := mk (toLast c i).hom.left
  map f := homMk (c.map f).hom.left (by rw [← comp_hom_left, map_comp_toLast])
  map_id i := hom_ext (by simp)
  map_comp f g := hom_ext (by simp)

/-- The `i`-th object of `overLast c` is the map underlying `cᵢ ⟶ cₙ`. -/
theorem overLast_obj (c : ComposableArrows (CategoryOfSimplices K) n) (i : Fin (n + 1)) :
    (overLast c).obj i = mk (toLast c i).hom.left :=
  rfl

/-- The morphisms of `overLast c` are those of `c`. -/
@[simp]
theorem overLast_map_hom_left (c : ComposableArrows (CategoryOfSimplices K) n)
    {i j : Fin (n + 1)} (f : i ⟶ j) : ((overLast c).map f).hom.left = (c.map f).hom.left :=
  rfl

/-- Morphisms of `Δ/K` between equal objects are equal as soon as their maps of standard
simplices are. -/
theorem hom_heq_of_hom_left_heq {x x' y y' : CategoryOfSimplices K} (hx : x = x') (hy : y = y')
    {f : x ⟶ y} {g : x' ⟶ y'} (h : f.hom.left ≍ g.hom.left) : f ≍ g := by
  subst hx hy
  exact heq_of_eq (hom_ext (eq_of_heq h))

/-- A chain of `Δ/K` is recovered from its last simplex `σ : Δ[d] ⟶ K` and the chain
`overLast c` of `Δ/Δ[d]`, by composing with `σ`. -/
theorem overLast_comp_map (c : ComposableArrows (CategoryOfSimplices K) n) :
    overLast c ⋙ map c.right.simplex = c :=
  have h (i : Fin (n + 1)) : (overLast c ⋙ map c.right.simplex).obj i = c.obj i :=
    congrArg mk (w (toLast c i))
  CategoryTheory.Functor.hext h fun i j _ ↦ hom_heq_of_hom_left_heq (h i) (h j) HEq.rfl

/-- Composing a chain of `Δ/Δ[d]` with `σ : Δ[d] ⟶ K` does not change the chain over the last
object. -/
theorem overLast_map {d : ℕ} (σ : (Δ[d] : SSet.{u}) ⟶ K)
    (c : ComposableArrows (CategoryOfSimplices (Δ[d] : SSet.{u})) n) :
    overLast (((map σ).mapComposableArrows n).obj c) = overLast c :=
  rfl

/-- The identity of `Δ[n]` is a terminal object of `Δ/Δ[n]`. -/
def isTerminalMkId (n : ℕ) : IsTerminal (mk (𝟙 (Δ[n] : SSet.{u}))) :=
  IsTerminal.ofUniqueHom (fun x ↦ homMk x.simplex (Category.comp_id _))
    (fun _ f ↦ hom_ext ((Category.comp_id _).symm.trans (w f)))

end CategoryOfSimplices

open CategoryOfSimplices

/-- The last-vertex map `N(Δ/K) ⟶ K`. It sends a chain `σ₀ ⟶ ⋯ ⟶ σₙ` of simplices of `K` to the
`n`-simplex of `K` whose `i`-th vertex is the last vertex of `σᵢ`. This simplex is `σₙ` restricted
along the monotone map that sends `i` to the image of the last vertex of `σᵢ` under `σᵢ ⟶ σₙ`. -/
@[expose]
def categoryOfSimplicesLastVertex (K : SSet.{u}) : nerve (CategoryOfSimplices K) ⟶ K where
  app k := ↾fun c ↦ yonedaEquiv (lastVertexSimplex c)
  naturality k k' θ := by
    ext c
    refine (congrArg yonedaEquiv (lastVertexSimplex_whiskerLeft (m := k'.unop.len)
      (n := k.unop.len) c (SimplexCategory.toCat.map θ.unop).toFunctor)).trans ?_
    change _ = K.map θ.unop.op (yonedaEquiv (lastVertexSimplex c))
    rw [yonedaEquiv_naturality]
    rfl

/-- The last-vertex map on an `n`-simplex is the simplex of last vertices. -/
theorem categoryOfSimplicesLastVertex_app (K : SSet.{u}) (n : ℕ)
    (c : ComposableArrows (CategoryOfSimplices K) n) :
    (categoryOfSimplicesLastVertex K).app (op ⦋n⦌) c = yonedaEquiv (lastVertexSimplex c) :=
  rfl

/-- The `i`-th vertex of the image of a chain `σ₀ ⟶ ⋯ ⟶ σₙ` under the last-vertex map is the last
vertex of `σᵢ`. -/
theorem categoryOfSimplicesLastVertex_app_vertex (K : SSet.{u}) (n : ℕ)
    (c : ComposableArrows (CategoryOfSimplices K) n) (i : Fin (n + 1)) :
    K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op ((categoryOfSimplicesLastVertex K).app (op ⦋n⦌) c) =
      K.map (SimplexCategory.const ⦋0⦌ ⦋(c.obj i).dim⦌ (Fin.last _)).op
        (yonedaEquiv (c.obj i).simplex) := by
  rw [categoryOfSimplicesLastVertex_app, yonedaEquiv_naturality, yonedaEquiv_naturality,
    lastVertexSimplex, ← w (toLast c i),
    ← stdSimplex.fullyFaithful.map_preimage (toLast c i).hom.left, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc]
  congr 2

/-- The last-vertex map is natural in the simplicial set. -/
@[reassoc]
theorem categoryOfSimplicesLastVertex_naturality {K L : SSet.{u}} (f : K ⟶ L) :
    nerveMap (CategoryOfSimplices.map f) ≫ categoryOfSimplicesLastVertex L =
      categoryOfSimplicesLastVertex K ≫ f := by
  ext k c
  exact congrArg yonedaEquiv (lastVertexSimplex_map f c)

/-! ### The nerve of the category of simplices as a functor -/

/-- The functor `K ↦ N(Δ/K)` on simplicial sets. -/
@[expose, simps]
def categoryOfSimplicesNerve : SSet.{u} ⥤ SSet.{u} where
  obj K := nerve (CategoryOfSimplices K)
  map f := nerveMap (CategoryOfSimplices.map f)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The last-vertex maps form a natural transformation from `K ↦ N(Δ/K)` to the identity. -/
@[expose, simps]
def categoryOfSimplicesLastVertexNatTrans : categoryOfSimplicesNerve.{u} ⟶ 𝟭 SSet.{u} where
  app := categoryOfSimplicesLastVertex
  naturality _ _ f := categoryOfSimplicesLastVertex_naturality f

/-- The cosimplicial simplicial set `⦋n⦌ ↦ N(Δ/Δ[n])`. -/
abbrev categoryOfSimplicesWeights : CosimplicialObject SSet.{u} :=
  stdSimplex ⋙ categoryOfSimplicesNerve

open Functor in
/-- `N(Δ/K)` is the colimit of the nerves `N(Δ/Δ[d])` over the simplices `σ : Δ[d] ⟶ K`, with
the maps induced by composition with `σ`. In other words, `K ↦ N(Δ/K)` is a pointwise left Kan
extension of its restriction `⦋n⦌ ↦ N(Δ/Δ[n])` to the standard simplices. An `n`-chain `c` of
`Δ/K` comes from the chain `overLast c` of `Δ/Δ[d]` over its last simplex, and every chain of
`Δ/Δ[d]` is identified in the colimit with the chain over its own last simplex. -/
def categoryOfSimplicesNerveIsPointwiseLeftKanExtension :
    (LeftExtension.mk categoryOfSimplicesNerve.{u}
      (𝟙 categoryOfSimplicesWeights.{u})).IsPointwiseLeftKanExtension := fun K ↦
  evaluationJointlyReflectsColimits _ fun k ↦
    { desc s := ↾fun c ↦ s.ι.app (CostructuredArrow.mk c.right.simplex) (overLast c)
      fac s g := ConcreteCategory.hom_ext _ _ fun c ↦ by
        change s.ι.app (CostructuredArrow.mk (c.right.simplex ≫ g.hom)) (overLast c) =
          s.ι.app g c
        let φ : CostructuredArrow.mk (c.right.simplex ≫ g.hom) ⟶ g :=
          CostructuredArrow.homMk (stdSimplex.fullyFaithful.preimage c.right.simplex) (by simp)
        have h : overLast c ⋙ map (stdSimplex.map (stdSimplex.fullyFaithful.preimage
            c.right.simplex)) = c := by
          rw [stdSimplex.fullyFaithful.map_preimage]
          exact overLast_comp_map c
        exact (ConcreteCategory.congr_hom (s.w φ) (overLast c)).symm.trans
          (congrArg (fun x ↦ s.ι.app g x) h)
      uniq s m hm := ConcreteCategory.hom_ext _ _ fun c ↦ by
        change m c = s.ι.app (CostructuredArrow.mk c.right.simplex) (overLast c)
        rw [← ConcreteCategory.congr_hom (hm (CostructuredArrow.mk c.right.simplex)) (overLast c)]
        exact congrArg (fun x ↦ m x) (overLast_comp_map c).symm }

/-- The functor `K ↦ N(Δ/K)` is a left Kan extension of `⦋n⦌ ↦ N(Δ/Δ[n])` along the standard
simplices. -/
instance categoryOfSimplicesNerve_isLeftKanExtension :
    categoryOfSimplicesNerve.{u}.IsLeftKanExtension (𝟙 categoryOfSimplicesWeights.{u}) :=
  categoryOfSimplicesNerveIsPointwiseLeftKanExtension.isLeftKanExtension

/-- The nerve of the category of simplices is the realization of `⦋n⦌ ↦ N(Δ/Δ[n])`: the left
Kan extension of these weights along the standard simplices is `K ↦ N(Δ/K)`, naturally in `K`.
Its component at `K` identifies the colimit of the `N(Δ/Δ[d])` over the simplices of `K` with
`N(Δ/K)`. -/
@[expose]
def categoryOfSimplicesNerveIso :
    stdSimplex.leftKanExtension categoryOfSimplicesWeights.{u} ≅ categoryOfSimplicesNerve.{u} :=
  Functor.leftKanExtensionUnique _ (stdSimplex.leftKanExtensionUnit _) _ (𝟙 _)

/-- On the standard simplices, the identification of the realization with `K ↦ N(Δ/K)` inverts the
unit of the left Kan extension. -/
@[reassoc (attr := simp)]
theorem leftKanExtensionUnit_comp_categoryOfSimplicesNerveIso_hom (d : SimplexCategory) :
    (stdSimplex.leftKanExtensionUnit categoryOfSimplicesWeights.{u}).app d ≫
      categoryOfSimplicesNerveIso.hom.app (stdSimplex.obj d) = 𝟙 _ := by
  simp [categoryOfSimplicesNerveIso]

/-- The functor `K ↦ N(Δ/K)` is a left adjoint. Its right adjoint sends `X` to the simplicial set
`⦋n⦌ ↦ (N(Δ/Δ[n]) ⟶ X)`. -/
def categoryOfSimplicesNerveAdjunction :
    categoryOfSimplicesNerve.{u} ⊣ Presheaf.restrictedULiftYoneda.{u} categoryOfSimplicesWeights :=
  (LeanFormalizations.CompleteSegalSpaces.simplicialWeightsYonedaAdjunction
    categoryOfSimplicesWeights).ofNatIsoLeft categoryOfSimplicesNerveIso

/-- The functor `K ↦ N(Δ/K)` preserves colimits. -/
instance categoryOfSimplicesNerve_preservesColimitsOfSize :
    PreservesColimitsOfSize.{w, w'} categoryOfSimplicesNerve.{u} :=
  categoryOfSimplicesNerveAdjunction.leftAdjoint_preservesColimits

/-- The last-vertex maps of the standard simplices, a map of cosimplicial simplicial sets from
`⦋n⦌ ↦ N(Δ/Δ[n])` to `⦋n⦌ ↦ Δ[n]`. -/
@[expose, simps]
def categoryOfSimplicesWeightsLastVertex : categoryOfSimplicesWeights.{u} ⟶ stdSimplex where
  app d := categoryOfSimplicesLastVertex (stdSimplex.obj d)
  naturality _ _ f := categoryOfSimplicesLastVertex_naturality (stdSimplex.map f)

/-- The functor `K ↦ N(Δ/K)` preserves monomorphisms, since it is a left adjoint with a natural
transformation to the identity. -/
instance categoryOfSimplicesNerve_preservesMonomorphisms :
    categoryOfSimplicesNerve.{u}.PreservesMonomorphisms :=
  LeanFormalizations.Quasicategories.preservesMonomorphisms_of_projection
    categoryOfSimplicesNerveAdjunction categoryOfSimplicesLastVertexNatTrans

/-- Under the identification of `K ↦ N(Δ/K)` with the realization of `⦋n⦌ ↦ N(Δ/Δ[n])`, the
last-vertex map is the projection of the realization induced by the last-vertex maps of the
standard simplices. -/
theorem categoryOfSimplicesNerveIso_hom_comp_lastVertex :
    categoryOfSimplicesNerveIso.hom ≫ categoryOfSimplicesLastVertexNatTrans.{u} =
      LeanFormalizations.Quasicategories.simplicialWeightRealizationProjection
        categoryOfSimplicesWeightsLastVertex := by
  apply Functor.hom_ext_of_isLeftKanExtension
    (stdSimplex.{u}.leftKanExtension categoryOfSimplicesWeights.{u})
    (stdSimplex.{u}.leftKanExtensionUnit categoryOfSimplicesWeights.{u})
  refine NatTrans.ext (funext fun d ↦ ?_)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app]
  rw [leftKanExtensionUnit_comp_categoryOfSimplicesNerveIso_hom_assoc,
    LeanFormalizations.Quasicategories.simplicialWeightRealizationProjection_simplex,
    categoryOfSimplicesLastVertexNatTrans_app, categoryOfSimplicesWeightsLastVertex_app]

/-! ### The last-vertex map is a weak homotopy equivalence -/

/-- The nerve of `Δ/Δ[n]` is weakly contractible, since `Δ/Δ[n]` has a terminal object. -/
theorem isWeaklyContractible_nerve_categoryOfSimplices_stdSimplex (n : ℕ) :
    IsWeaklyContractible (nerve (CategoryOfSimplices (Δ[n] : SSet.{u}))) :=
  isWeaklyContractible_nerve_of_isTerminal (CategoryOfSimplices.isTerminalMkId n)

/-- On a standard simplex, the last-vertex map `N(Δ/Δ[n]) ⟶ Δ[n]` is a weak homotopy
equivalence, as a map between weakly contractible simplicial sets. -/
theorem simplicialGeometricWeakEquivalences_categoryOfSimplicesLastVertex_stdSimplex (n : ℕ) :
    simplicialGeometricWeakEquivalences (categoryOfSimplicesLastVertex (Δ[n] : SSet.{u})) :=
  simplicialGeometricWeakEquivalences_of_isWeaklyContractible _
    (isWeaklyContractible_nerve_categoryOfSimplices_stdSimplex n)
    (isWeaklyContractible_stdSimplex _)

/-- **The last-vertex map `N(Δ/K) ⟶ K` is a weak homotopy equivalence** for every simplicial
set `K`. -/
theorem simplicialGeometricWeakEquivalences_categoryOfSimplicesLastVertex (K : SSet.{u}) :
    simplicialGeometricWeakEquivalences (categoryOfSimplicesLastVertex K) := by
  have h := LeanFormalizations.Quasicategories.isIso_map_simplicialWeightRealizationProjection
    categoryOfSimplicesWeightsLastVertex (fun n ↦
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
        (simplicialGeometricWeakEquivalences_categoryOfSimplicesLastVertex_stdSimplex n)) K
  rw [← categoryOfSimplicesNerveIso_hom_comp_lastVertex, NatTrans.comp_app, Functor.map_comp,
    categoryOfSimplicesLastVertexNatTrans_app] at h
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  exact (isIso_comp_left_iff
    (toKanHomotopyCategory.map (categoryOfSimplicesNerveIso.hom.app K)) _).1 h

/-- The nerve of the category of simplices `Δ/K` is weakly contractible exactly when `K` is,
since the last-vertex map `N(Δ/K) ⟶ K` is a weak homotopy equivalence. -/
theorem isWeaklyContractible_nerve_categoryOfSimplices_iff (K : SSet.{u}) :
    IsWeaklyContractible (nerve (CategoryOfSimplices K)) ↔ IsWeaklyContractible K :=
  isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_categoryOfSimplicesLastVertex K)

end

end HigherToposTheory

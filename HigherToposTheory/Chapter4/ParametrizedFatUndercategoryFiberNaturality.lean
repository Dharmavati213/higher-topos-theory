module

public import HigherToposTheory.Chapter2.InfinityColimits
import all HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter4.FatUndercategoryEquivalence
public import HigherToposTheory.Chapter4.ParametrizedFatUndercategoryProduct
public import HigherToposTheory.Chapter4.ParametrizedFatUndercategoryFiber
import all HigherToposTheory.Chapter4.ParametrizedFatUndercategoryFiber

/-!
# Naturality of fibers of parametrized fat undercategories

In the proof of [HTT Lemma 4.3.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=299),
printed p. 281, the postcomposition map of parametrized fat undercategories
restricts over the first parameter vertex. The comparison with the ordinary
undercategories commutes with this restriction and identifies the postcomposed
cone with its actual composite.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

section Absolute

variable {K C D T : SSet.{u}}

/-- Postcomposition on the ordinary fat undercategory with the indexing diagram fixed. -/
abbrev fatUndercategoryPostcomp (q : K ⟶ C) (p : C ⟶ D) :
    fatUndercategory q ⟶ fatUndercategory (q ≫ p) :=
  fatUndercategoryChange q (𝟙 K) p (Category.id_comp _)

/-- Postcomposition on probes is postcomposition of the represented fat join extension. -/
theorem fatUndercategoryHomEquiv_postcomp (q : K ⟶ C) (p : C ⟶ D)
    (a : T ⟶ fatUndercategory q) :
    (fatUndercategoryHomEquiv (q ≫ p) T (a ≫ fatUndercategoryPostcomp q p)).val =
      (fatUndercategoryHomEquiv q T a).val ≫ p := by
  rw [fatUndercategoryPostcomp, fatUndercategoryHomEquiv_change,
    fatJoin.map_id, Category.id_comp]

/-- The target projection commutes with ordinary fat postcomposition. -/
@[reassoc]
theorem fatUndercategoryPostcomp_projection (q : K ⟶ C) (p : C ⟶ D) :
    fatUndercategoryPostcomp q p ≫ fatUndercategoryProjection (q ≫ p) =
      fatUndercategoryProjection q ≫ p :=
  fatUndercategoryChange_projection q (𝟙 K) p (Category.id_comp _)

/-- The thin-to-fat comparison commutes with diagram restriction and
postcomposition. -/
@[reassoc]
theorem fatUndercategoryComparison_change {A : SSet.{u}} (q : K ⟶ C)
    {r : A ⟶ D} (i : A ⟶ K) (p : C ⟶ D) (h : i ≫ q ≫ p = r) :
    fatUndercategoryComparison q ≫ fatUndercategoryChange q i p h =
      simplicialUndercategoryChange q i p h ≫ fatUndercategoryComparison r := by
  apply (fatUndercategoryHomEquiv r _).injective
  apply Subtype.ext
  let a := (𝟙 (simplicialUndercategory q))
  change (fatUndercategoryHomEquiv r _
      ((a ≫ fatUndercategoryComparison q) ≫ fatUndercategoryChange q i p h)).val =
    (fatUndercategoryHomEquiv r _
      ((a ≫ simplicialUndercategoryChange q i p h) ≫ fatUndercategoryComparison r)).val
  rw [fatUndercategoryHomEquiv_change, fatUndercategoryHomEquiv_comparison,
    fatUndercategoryHomEquiv_comparison, simplicialUndercategoryHomEquiv_change]
  simp only [Category.assoc]
  rw [fatJoinComparison_naturality_assoc]

/-- The thin-to-fat comparison commutes strictly with postcomposition. -/
@[reassoc]
theorem fatUndercategoryComparison_postcomp (q : K ⟶ C) (p : C ⟶ D) :
    fatUndercategoryComparison q ≫ fatUndercategoryPostcomp q p =
      simplicialUndercategoryPostcomp q p ≫ fatUndercategoryComparison (q ≫ p) :=
  fatUndercategoryComparison_change q (𝟙 K) p (Category.id_comp _)

/-- A vertex of the ordinary fat undercategory is its fat cone. -/
def fatUndercategoryVertexEquiv (q : K ⟶ C) :
    (fatUndercategory q) _⦋0⦌ ≃
      { c : fatJoin K (Δ[0] : SSet.{u}) ⟶ C // fatJoinInl K Δ[0] ≫ c = q } :=
  SSet.yonedaEquiv.symm.trans (fatUndercategoryHomEquiv q Δ[0])

/-- The vertex image of ordinary fat postcomposition is the composed cone. -/
theorem fatUndercategoryVertexEquiv_postcomp (q : K ⟶ C) (p : C ⟶ D)
    (c : (fatUndercategory q) _⦋0⦌) :
    (fatUndercategoryVertexEquiv (q ≫ p) ((fatUndercategoryPostcomp q p).app (op ⦋0⦌) c)).val =
      (fatUndercategoryVertexEquiv q c).val ≫ p := by
  simp only [fatUndercategoryVertexEquiv, Equiv.trans_apply]
  rw [← SSet.yonedaEquiv_symm_comp, fatUndercategoryHomEquiv_postcomp]

/-- The thin-to-fat comparison of cone vertices precomposes with the actual
fat-join comparison. -/
theorem fatUndercategoryVertexEquiv_comparison (q : K ⟶ C)
    (c : (simplicialUndercategory q) _⦋0⦌) :
    (fatUndercategoryVertexEquiv q ((fatUndercategoryComparison q).app (op ⦋0⦌) c)).val =
      fatJoinComparison K Δ[0] ≫ (simplicialUndercategoryVertexEquiv q c).val := by
  simp only [fatUndercategoryVertexEquiv, simplicialUndercategoryVertexEquiv, Equiv.trans_apply]
  rw [← SSet.yonedaEquiv_symm_comp, fatUndercategoryHomEquiv_comparison]

/-- Consecutive changes of diagram and target commute with composition of
the two changes. -/
theorem fatUndercategoryChange_comp {A B E : SSet.{u}} (q : K ⟶ C)
    {r : B ⟶ D} {t : A ⟶ E}
    (i : B ⟶ K) (p : C ⟶ D) (h : i ≫ q ≫ p = r)
    (j : A ⟶ B) (p' : D ⟶ E) (h' : j ≫ r ≫ p' = t) :
    fatUndercategoryChange q i p h ≫ fatUndercategoryChange r j p' h' =
      fatUndercategoryChange q (j ≫ i) (p ≫ p') (by simpa only [← h, Category.assoc] using h') := by
  apply (fatUndercategoryHomEquiv t (fatUndercategory q)).injective
  apply Subtype.ext
  have heat := fatUndercategoryHomEquiv_change q (j ≫ i) (p ≫ p') (r := t)
    (by simpa only [← h, Category.assoc] using h') (𝟙 _)
  rw [Category.id_comp] at heat
  rw [fatUndercategoryHomEquiv_change, heat]
  have hq := fatUndercategoryHomEquiv_change q i p h (𝟙 _)
  rw [Category.id_comp] at hq
  rw [hq]
  simp only [← Category.assoc, ← fatJoin.map_comp, Category.id_comp]

private theorem fatUndercategoryChange_id (q : K ⟶ C) :
    fatUndercategoryChange q (𝟙 K) (𝟙 C) (by simp) = 𝟙 _ := by
  apply (fatUndercategoryHomEquiv q _).injective
  apply Subtype.ext
  have h := fatUndercategoryHomEquiv_change q (𝟙 K) (𝟙 C) (r := q) (by simp) (𝟙 _)
  simpa only [Category.id_comp, fatJoin.map_id, Category.comp_id] using h

/-- Isomorphic changes of the diagram and ambient simplicial set identify
their ordinary fat undercategories. -/
def fatUndercategoryIsoOfDiagramIso {A : SSet.{u}} (q : K ⟶ C) (i : A ≅ K) (p : C ≅ D)
    {r : A ⟶ D} (h : i.hom ≫ q ≫ p.hom = r) :
    fatUndercategory q ≅ fatUndercategory r where
  hom := fatUndercategoryChange q i.hom p.hom h
  inv := fatUndercategoryChange r i.inv p.inv (by
    rw [← h]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id])
  hom_inv_id := by
    rw [fatUndercategoryChange_comp]
    simpa only [i.inv_hom_id, p.hom_inv_id] using fatUndercategoryChange_id q
  inv_hom_id := by
    rw [fatUndercategoryChange_comp]
    simpa only [i.hom_inv_id, p.inv_hom_id] using fatUndercategoryChange_id r

private theorem fatUndercategoryPostcomp_transport (q : K ⟶ C) (p : C ⟶ D)
    {r : K ⟶ D} (h : q ≫ p = r) :
    fatUndercategoryPostcomp q p ≫ eqToHom (congrArg fatUndercategory h) =
      fatUndercategoryChange q (𝟙 K) p ((Category.id_comp _).trans h) := by
  subst r
  simp [fatUndercategoryPostcomp]

end Absolute

namespace ParametrizedFatUndercategory

variable {S T : SSet.{u}} {K X Y : Over S}

private theorem extend_eqToHom {q r : K ⟶ X} (h : q = r) {A : Over S}
    (a : A ⟶ obj q) :
    extend r (a ≫ eqToHom (congrArg obj h)) = extend q a := by
  subst r
  simp

/-- The parametrized postcomposition commutes with pullback along any map of
bases. The transport records the composition equation of the pullback functor. -/
@[reassoc]
theorem baseChangeIso_postcomp (s : T ⟶ S) (q : K ⟶ X) (p : X ⟶ Y) :
    (Over.pullback s).map (postcomp q p) ≫ (baseChangeIso s (q ≫ p)).hom =
      (baseChangeIso s q).hom ≫ postcomp ((Over.pullback s).map q) ((Over.pullback s).map p) ≫
        eqToHom (congrArg obj ((Over.pullback s).map_comp q p).symm) := by
  let F := Over.pullback s
  apply (homEquiv (F.map (q ≫ p)) (F.obj (obj q))).injective
  apply Subtype.ext
  simp only [homEquiv_apply_val]
  have h := extend_baseChange s q (𝟙 (obj q))
  rw [F.map_id, Category.id_comp] at h
  have hp : extend (q ≫ p) (postcomp q p) = extend q (𝟙 _) ≫ p := by
    simpa only [Category.id_comp] using extend_postcomp q p (𝟙 _)
  rw [← Category.assoc, extend_eqToHom, extend_postcomp, extend_baseChange, hp]
  rw [F.map_comp, ← Category.assoc, h]
  exact (F.map_comp q p).symm

/-- The comparison over a terminal base also commutes strictly with
postcomposition. -/
@[reassoc]
theorem terminalIso_postcomp (hS : IsTerminal S) (q : K ⟶ X) (p : X ⟶ Y) :
    (postcomp q p).left ≫ (terminalIso hS (q ≫ p)).hom =
      (terminalIso hS q).hom ≫ fatUndercategoryPostcomp q.left p.left := by
  apply (fatUndercategoryHomEquiv (q.left ≫ p.left) _).injective
  apply Subtype.ext
  change (fatUndercategoryHomEquiv (q.left ≫ p.left) _
      ((postcomp q p).left ≫ terminalComparison hS (q ≫ p) _ (𝟙 _))).val =
    (fatUndercategoryHomEquiv (q.left ≫ p.left) _
      (terminalComparison hS q _ (𝟙 _) ≫ fatUndercategoryPostcomp q.left p.left)).val
  rw [← terminalComparison_naturality, Category.comp_id, fatUndercategoryHomEquiv_postcomp,
    terminalComparison_spec]
  change (fatUndercategoryHomEquiv (q ≫ p).left _
    (terminalComparison hS (q ≫ p) _ (postcomp q p).left)).val = _
  rw [terminalComparison_spec]
  have ha : (liftOver hS (postcomp q p).left : unitOver hS (obj q).left ⟶ obj (q ≫ p)) =
      (liftOver hS (𝟙 (obj q).left) : unitOver hS _ ⟶ obj q) ≫ postcomp q p := by
    apply Over.OverMorphism.ext
    simp [liftOver]
  rw [ha, extend_postcomp, Over.comp_left, Category.assoc]

private theorem terminalIso_eqToHom (hS : IsTerminal S) {q r : K ⟶ X} (h : q = r) :
    (eqToHom (congrArg obj h)).left ≫ (terminalIso hS r).hom =
      (terminalIso hS q).hom ≫ eqToHom (congrArg (fun a : K ⟶ X ↦ fatUndercategory a.left) h) := by
  subst r
  simp

/-- On the strict fiber over a vertex, the actual parametrized map becomes
ordinary fat postcomposition of the pulled-back diagram. -/
@[reassoc]
theorem vertexIso_postcomp (q : K ⟶ X) (p : X ⟶ Y) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    ((Over.pullback s).map (postcomp q p)).left ≫ (vertexIso (q ≫ p) s).hom =
      (vertexIso q s).hom ≫
        fatUndercategoryChange ((Over.pullback s).map q).left (𝟙 _) ((Over.pullback s).map p).left
          (by rw [Category.id_comp, ← Over.comp_left, ← Functor.map_comp]) := by
  let F := Over.pullback s
  let e : F.map q ≫ F.map p = F.map (q ≫ p) := (F.map_comp q p).symm
  have h := congrArg (·.left) (baseChangeIso_postcomp s q p)
  have ht := terminalIso_eqToHom SSet.stdSimplex.isTerminalObj₀ e
  simp only [Over.comp_left] at h
  simp only [vertexIso, Iso.trans_hom, Functor.mapIso_hom, Over.forget_map]
  rw [← Category.assoc, h]
  simp only [Category.assoc]
  rw [ht, ← Category.assoc (postcomp _ _).left, terminalIso_postcomp, Category.assoc,
    ← Category.assoc (terminalIso _ (F.map q)).hom]
  have w : (F.map q).left ≫ (F.map p).left = (F.map (q ≫ p)).left :=
    congrArg (·.left) e
  have htail := fatUndercategoryPostcomp_transport (F.map q).left (F.map p).left w
  simp only [Category.assoc]
  change (baseChangeIso s q).hom.left ≫
      (terminalIso SSet.stdSimplex.isTerminalObj₀ (F.map q)).hom ≫
        fatUndercategoryPostcomp (F.map q).left (F.map p).left ≫
          eqToHom (congrArg fatUndercategory w) = _
  rw [htail]

/-- The cone on the strict fiber is sent to its literal composite, including
at vertices of the pulled-back undercategory. -/
theorem vertexIso_postcomp_cone (q : K ⟶ X) (p : X ⟶ Y) (s : (Δ[0] : SSet.{u}) ⟶ S)
    (a : ((Over.pullback s).obj (obj q)).left _⦋0⦌) :
    (fatUndercategoryVertexEquiv ((Over.pullback s).map (q ≫ p)).left
        ((vertexIso (q ≫ p) s).hom.app (op ⦋0⦌)
          (((Over.pullback s).map (postcomp q p)).left.app (op ⦋0⦌) a))).val =
      (fatUndercategoryVertexEquiv ((Over.pullback s).map q).left
        ((vertexIso q s).hom.app (op ⦋0⦌) a)).val ≫ ((Over.pullback s).map p).left := by
  let F := Over.pullback s
  let h : 𝟙 _ ≫ (F.map q).left ≫ (F.map p).left = (F.map (q ≫ p)).left := by
    rw [Category.id_comp, ← Over.comp_left, ← Functor.map_comp]
  have ha := ConcreteCategory.congr_hom (congr_app (vertexIso_postcomp q p s) (op ⦋0⦌)) a
  change (vertexIso (q ≫ p) s).hom.app (op ⦋0⦌)
      ((F.map (postcomp q p)).left.app (op ⦋0⦌) a) =
    (fatUndercategoryChange (F.map q).left (𝟙 _) (F.map p).left h).app (op ⦋0⦌)
      ((vertexIso q s).hom.app (op ⦋0⦌) a) at ha
  rw [ha]
  simp only [fatUndercategoryVertexEquiv, Equiv.trans_apply]
  rw [← SSet.yonedaEquiv_symm_comp, fatUndercategoryHomEquiv_change,
    fatJoin.map_id, Category.id_comp]

section ConstantShapes

open MonoidalCategory
open CartesianMonoidalCategory (fst snd lift)

variable {L C D : SSet.{u}}

/-- Pullback of a constant object along an actual vertex forgets the
parameter coordinate. -/
def constantShapeVertexIso (L : SSet.{u}) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    ((Over.pullback s).obj (constantShape L S)).left ≅ L where
  hom := pullback.fst (constantShape L S).hom s ≫ fst L S
  inv := pullback.lift (lift (𝟙 L) (SSet.stdSimplex.isTerminalObj₀.from L ≫ s))
    (SSet.stdSimplex.isTerminalObj₀.from L) (CartesianMonoidalCategory.lift_snd _ _)
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc]
        change _ = pullback.fst (constantShape L S).hom s ≫ (constantShape L S).hom
        rw [pullback.condition]
        exact congrArg (· ≫ s) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by rw [pullback.lift_fst_assoc, CartesianMonoidalCategory.lift_fst]

/-- Evaluation of a diagram between constant objects at the specified
parameter vertex, in the original shape and target simplicial sets. -/
@[expose]
def constantShapeDiagramAtVertex (q : constantShape L S ⟶ constantShape C S)
    (s : (Δ[0] : SSet.{u}) ⟶ S) : L ⟶ C :=
  lift (𝟙 L) (SSet.stdSimplex.isTerminalObj₀.from L ≫ s) ≫ q.left ≫ fst C S

/-- The fiber diagram evaluates the given map at the specified parameter
while retaining its original indexing shape. -/
theorem constantShapeDiagramAtVertex_eq (q : constantShape L S ⟶ constantShape C S)
    (s : (Δ[0] : SSet.{u}) ⟶ S) :
    constantShapeDiagramAtVertex q s =
      lift (𝟙 L) (SSet.stdSimplex.isTerminalObj₀.from L ≫ s) ≫ q.left ≫ fst C S := rfl

private theorem constantShapeVertexIso_diagram (q : constantShape L S ⟶ constantShape C S)
    (s : (Δ[0] : SSet.{u}) ⟶ S) :
    (constantShapeVertexIso L s).inv ≫ ((Over.pullback s).map q).left ≫
        (constantShapeVertexIso C s).hom =
      constantShapeDiagramAtVertex q s := by
  simp only [constantShapeVertexIso, constantShapeDiagramAtVertex,
    Over.pullback_map_left, Category.assoc, pullback.lift_fst_assoc]

/-- Constant-target postcomposition pulls back to the original map of
the targets under the strict fiber isomorphisms. -/
@[reassoc]
theorem constantShapeVertexIso_postcomp (p : C ⟶ D) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    ((Over.pullback s).map (constantShapeMap S p)).left ≫ (constantShapeVertexIso D s).hom =
      (constantShapeVertexIso C s).hom ≫ p := by
  simp only [constantShapeVertexIso, constantShapeMap_left, Over.pullback_map_left,
    Category.assoc, pullback.lift_fst_assoc, CartesianMonoidalCategory.whiskerRight_fst]

@[reassoc]
theorem constantShapeDiagramAtVertex_postcomp (q : constantShape L S ⟶ constantShape C S)
    (p : C ⟶ D) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    constantShapeDiagramAtVertex (q ≫ constantShapeMap S p) s =
      constantShapeDiagramAtVertex q s ≫ p := by
  simp only [constantShapeDiagramAtVertex, constantShapeMap_left, Over.comp_left,
    Category.assoc, CartesianMonoidalCategory.whiskerRight_fst]

/-- Over a parameter vertex, the actual parametrized fat undercategory
is the ordinary fat undercategory of the evaluated diagram. -/
def constantShapeVertexUndercategoryIso (q : constantShape L S ⟶ constantShape C S)
    (s : (Δ[0] : SSet.{u}) ⟶ S) :
    ((Over.pullback s).obj (obj q)).left ≅ fatUndercategory (constantShapeDiagramAtVertex q s) :=
  vertexIso q s ≪≫ fatUndercategoryIsoOfDiagramIso ((Over.pullback s).map q).left
    (constantShapeVertexIso L s).symm (constantShapeVertexIso C s) (constantShapeVertexIso_diagram q s)

/-- The constant-shape identification retains the actual cone-point
projection to the target of the vertex diagram. -/
@[reassoc]
theorem constantShapeVertexUndercategoryIso_projection
    (q : constantShape L S ⟶ constantShape C S) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    (constantShapeVertexUndercategoryIso q s).hom ≫
        fatUndercategoryProjection (constantShapeDiagramAtVertex q s) =
      ((Over.pullback s).map (projection q)).left ≫ (constantShapeVertexIso C s).hom := by
  simp only [constantShapeVertexUndercategoryIso, Iso.trans_hom, fatUndercategoryIsoOfDiagramIso,
    Category.assoc, fatUndercategoryChange_projection, vertexIso_projection_assoc]

/-- In the original source and target simplicial sets, the strict fiber
of parametrized postcomposition is postcomposition by the prescribed map. -/
@[reassoc]
theorem constantShapeVertexUndercategoryIso_postcomp
    (q : constantShape L S ⟶ constantShape C S) (p : C ⟶ D) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    ((Over.pullback s).map (postcomp q (constantShapeMap S p))).left ≫
        (constantShapeVertexUndercategoryIso (q ≫ constantShapeMap S p) s).hom =
      (constantShapeVertexUndercategoryIso q s).hom ≫ fatUndercategoryChange
        (constantShapeDiagramAtVertex q s) (𝟙 L) p
        (by rw [Category.id_comp, constantShapeDiagramAtVertex_postcomp]) := by
  simp only [constantShapeVertexUndercategoryIso, Iso.trans_hom,
    fatUndercategoryIsoOfDiagramIso, Iso.symm_hom, Category.assoc]
  rw [vertexIso_postcomp_assoc, fatUndercategoryChange_comp, fatUndercategoryChange_comp]
  apply (cancel_epi (vertexIso q s).hom).2
  simp only [Category.comp_id, Category.id_comp, constantShapeVertexIso_postcomp]

/-- With a constant shape and target, the actual fiber vertex maps to the
postcomposed cone on the evaluated diagram. -/
theorem constantShapeVertexUndercategoryIso_postcomp_cone
    (q : constantShape L S ⟶ constantShape C S) (p : C ⟶ D) (s : (Δ[0] : SSet.{u}) ⟶ S)
    (a : ((Over.pullback s).obj (obj q)).left _⦋0⦌) :
    (fatUndercategoryVertexEquiv (constantShapeDiagramAtVertex (q ≫ constantShapeMap S p) s)
        ((constantShapeVertexUndercategoryIso (q ≫ constantShapeMap S p) s).hom.app (op ⦋0⦌)
          (((Over.pullback s).map (postcomp q (constantShapeMap S p))).left.app (op ⦋0⦌) a))).val =
      (fatUndercategoryVertexEquiv (constantShapeDiagramAtVertex q s)
        ((constantShapeVertexUndercategoryIso q s).hom.app (op ⦋0⦌) a)).val ≫ p := by
  let h : 𝟙 L ≫ constantShapeDiagramAtVertex q s ≫ p =
      constantShapeDiagramAtVertex (q ≫ constantShapeMap S p) s := by
    rw [Category.id_comp, constantShapeDiagramAtVertex_postcomp]
  have ha := ConcreteCategory.congr_hom
    (congr_app (constantShapeVertexUndercategoryIso_postcomp q p s) (op ⦋0⦌)) a
  change (constantShapeVertexUndercategoryIso (q ≫ constantShapeMap S p) s).hom.app (op ⦋0⦌)
      (((Over.pullback s).map (postcomp q (constantShapeMap S p))).left.app (op ⦋0⦌) a) =
    (fatUndercategoryChange (constantShapeDiagramAtVertex q s) (𝟙 _) p h).app (op ⦋0⦌)
      ((constantShapeVertexUndercategoryIso q s).hom.app (op ⦋0⦌) a) at ha
  rw [ha]
  simp only [fatUndercategoryVertexEquiv, Equiv.trans_apply]
  rw [← SSet.yonedaEquiv_symm_comp, fatUndercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp]

/-- The comparison from the ordinary thin undercategory of the evaluated
diagram to the actual parametrized fiber. -/
def constantShapeVertexThinComparison (q : constantShape L S ⟶ constantShape C S)
    (s : (Δ[0] : SSet.{u}) ⟶ S) :
    simplicialUndercategory (constantShapeDiagramAtVertex q s) ⟶
      ((Over.pullback s).obj (obj q)).left :=
  fatUndercategoryComparison (constantShapeDiagramAtVertex q s) ≫
    (constantShapeVertexUndercategoryIso q s).inv

/-- The comparison through the actual fiber recovers the ordinary
thin-to-fat map. -/
@[reassoc (attr := simp)]
theorem constantShapeVertexThinComparison_iso
    (q : constantShape L S ⟶ constantShape C S) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    constantShapeVertexThinComparison q s ≫ (constantShapeVertexUndercategoryIso q s).hom =
      fatUndercategoryComparison (constantShapeDiagramAtVertex q s) := by
  rw [constantShapeVertexThinComparison, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The ordinary thin undercategory maps by a categorical equivalence to the
actual parametrized fiber. -/
theorem categoricalEquivalences_constantShapeVertexThinComparison [C.Quasicategory]
    (q : constantShape L S ⟶ constantShape C S) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    SSet.categoricalEquivalences (constantShapeVertexThinComparison q s) :=
  SSet.categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_fatUndercategoryComparison (constantShapeDiagramAtVertex q s))
    (SSet.categoricalEquivalences.of_isIso _)

/-- The fat cone represented by a thin cone in the actual fiber is obtained
by precomposing with the comparison from the fat join. -/
theorem constantShapeVertexThinComparison_cone
    (q : constantShape L S ⟶ constantShape C S) (s : (Δ[0] : SSet.{u}) ⟶ S)
    (a : (simplicialUndercategory (constantShapeDiagramAtVertex q s)) _⦋0⦌) :
    (fatUndercategoryVertexEquiv (constantShapeDiagramAtVertex q s)
        ((constantShapeVertexUndercategoryIso q s).hom.app (op ⦋0⦌)
          ((constantShapeVertexThinComparison q s).app (op ⦋0⦌) a))).val =
      fatJoinComparison L Δ[0] ≫ (simplicialUndercategoryVertexEquiv (constantShapeDiagramAtVertex q s) a).val := by
  have h := ConcreteCategory.congr_hom (congr_app (constantShapeVertexThinComparison_iso q s) (op ⦋0⦌)) a
  change (constantShapeVertexUndercategoryIso q s).hom.app (op ⦋0⦌)
      ((constantShapeVertexThinComparison q s).app (op ⦋0⦌) a) =
    (fatUndercategoryComparison (constantShapeDiagramAtVertex q s)).app (op ⦋0⦌) a at h
  rw [h, fatUndercategoryVertexEquiv_comparison]

/-- The thin undercategory square at the parameter vertex commutes with the
actual postcomposition on the parametrized fibers. -/
@[reassoc]
theorem constantShapeVertexThinComparison_postcomp
    (q : constantShape L S ⟶ constantShape C S) (p : C ⟶ D) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    constantShapeVertexThinComparison q s ≫
        ((Over.pullback s).map (postcomp q (constantShapeMap S p))).left =
      simplicialUndercategoryChange (constantShapeDiagramAtVertex q s) (𝟙 L) p
        (by rw [Category.id_comp, constantShapeDiagramAtVertex_postcomp]) ≫
        constantShapeVertexThinComparison (q ≫ constantShapeMap S p) s := by
  let r := q ≫ constantShapeMap S p
  apply (cancel_mono (constantShapeVertexUndercategoryIso r s).hom).1
  simp only [constantShapeVertexThinComparison, Category.assoc, r]
  rw [constantShapeVertexUndercategoryIso_postcomp, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id, fatUndercategoryComparison_change]


end ConstantShapes

end ParametrizedFatUndercategory

end

end HigherToposTheory

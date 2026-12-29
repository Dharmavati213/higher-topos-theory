module

public import LeanFormalizations.Quasicategories.LeftFibrationTransportNaturalTransformation
import LeanFormalizations.Quasicategories.Cofinality
import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Transport in a square of left fibrations

The comparison on strict vertex fibres of a commuting square is compatible
with transport along the actual edge in each base. In particular this
comparison is natural on the homotopy category even when the bases differ.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The actual vertex-fibre comparison in a square of simplicial maps. -/
@[expose]
def fibreMapOfSquare {E E' S S' : SSet.{u}} {p : E ⟶ S} {q : E' ⟶ S'}
    {s : S ⟶ S'} {f : E ⟶ E'} (h : f ≫ q = p ≫ s)
    {a : Δ[0] ⟶ S} {a' : Δ[0] ⟶ S'} (ha : a ≫ s = a') : pullback p a ⟶ pullback q a' :=
  pullback.lift (pullback.fst p a ≫ f) (pullback.snd p a) (by
    rw [Category.assoc, h, ← Category.assoc, pullback.condition, Category.assoc, ha])

/-- The fibre comparison acts by the given map on the total-space projection. -/
@[reassoc]
theorem fibreMapOfSquare_fst {E E' S S' : SSet.{u}} {p : E ⟶ S} {q : E' ⟶ S'}
    {s : S ⟶ S'} {f : E ⟶ E'} (h : f ≫ q = p ≫ s)
    {a : Δ[0] ⟶ S} {a' : Δ[0] ⟶ S'} (ha : a ≫ s = a') :
    fibreMapOfSquare h ha ≫ pullback.fst q a' = pullback.fst p a ≫ f :=
  pullback.lift_fst _ _ _

private def sectionMapOfSquare {E E' S S' B : SSet.{u}} {p : E ⟶ S} {q : E' ⟶ S'}
    {s : S ⟶ S'} {f : E ⟶ E'} (h : f ≫ q = p ≫ s)
    {b : B ⟶ S} {b' : B ⟶ S'} (hb : b ≫ s = b') : sectionSpace p b ⟶ sectionSpace q b' :=
  (sectionSpaceHomEquiv q b' _).symm
    ⟨(sectionSpaceHomEquiv p b _ (𝟙 _)).val ≫ f, by
      rw [Category.assoc, h, ← Category.assoc, (sectionSpaceHomEquiv p b _ (𝟙 _)).property,
        Category.assoc, hb]⟩

private theorem sectionMapOfSquare_family {E E' S S' B T : SSet.{u}} {p : E ⟶ S} {q : E' ⟶ S'}
    {s : S ⟶ S'} {f : E ⟶ E'} (h : f ≫ q = p ≫ s)
    {b : B ⟶ S} {b' : B ⟶ S'} (hb : b ≫ s = b') (a : T ⟶ sectionSpace p b) :
    (sectionSpaceHomEquiv q b' T (a ≫ sectionMapOfSquare h hb)).val =
      (sectionSpaceHomEquiv p b T a).val ≫ f := by
  rw [sectionSpaceHomEquiv_comp_parameter, sectionMapOfSquare, Equiv.apply_symm_apply,
    ← Category.assoc, ← sectionSpaceHomEquiv_comp_parameter, Category.comp_id]

private abbrev pointEvaluationTo {E S B : SSet.{u}} (p : E ⟶ S) {b : B ⟶ S}
    (i : Δ[0] ⟶ B) {a : Δ[0] ⟶ S} (ha : i ≫ b = a) : sectionSpace p b ⟶ pullback p a :=
  pointSectionEvaluation p b i ≫ eqToHom (congrArg (fun t ↦ pullback p t) ha)

@[reassoc]
private theorem pointEvaluationTo_fst {E S B T : SSet.{u}} (p : E ⟶ S) {b : B ⟶ S}
    (i : Δ[0] ⟶ B) {a : Δ[0] ⟶ S} (ha : i ≫ b = a) (f : T ⟶ sectionSpace p b) :
    f ≫ pointEvaluationTo p i ha ≫ pullback.fst p a =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 T) ≫ i ▷ T ≫
        (sectionSpaceHomEquiv p b T f).val := by
  rw [pointEvaluationTo, Category.assoc, pullback_fst_after_point_cast p ha,
    pointSectionEvaluation_fst_eq_family]

private theorem sectionMapOfSquare_pointEvaluation {E E' S S' B : SSet.{u}} {p : E ⟶ S} {q : E' ⟶ S'}
    {s : S ⟶ S'} {f : E ⟶ E'} (h : f ≫ q = p ≫ s) {b : B ⟶ S} {b' : B ⟶ S'} (hb : b ≫ s = b')
    (i : Δ[0] ⟶ B) {a : Δ[0] ⟶ S} {a' : Δ[0] ⟶ S'}
    (ha : i ≫ b = a) (ha' : i ≫ b' = a') (hsa : a ≫ s = a') :
    sectionMapOfSquare h hb ≫ pointEvaluationTo q i ha' =
      pointEvaluationTo p i ha ≫ fibreMapOfSquare h hsa := by
  apply pullback.hom_ext
  · rw [Category.assoc, pointEvaluationTo_fst, ← Category.id_comp (sectionMapOfSquare h hb),
      sectionMapOfSquare_family, Category.assoc, fibreMapOfSquare_fst,
      ← Category.id_comp (pointEvaluationTo p i ha), ← Category.assoc (𝟙 _ ≫ pointEvaluationTo p i ha),
      Category.assoc (𝟙 _) (pointEvaluationTo p i ha), pointEvaluationTo_fst]
    simp only [Category.assoc]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The simplex representing a mapped simplex is the original probe followed by the map. -/
theorem yonedaSimplexMap {S S' : SSet.{u}} (s : S ⟶ S') (n : SimplexCategory)
    (a : S.obj (op n)) : SSet.yonedaEquiv.symm a ≫ s = SSet.yonedaEquiv.symm (s.app _ a) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
open KanHomotopyCategory in
private theorem transportOnEdge_eq_inv_source_comp_target {E S : SSet.{u}} (p : E ⟶ S)
    (hp : leftFibrations p) {x y : S _⦋0⦌} (e : Edge x y) :
    let T : KanHomotopyCategory.{u} := ⟨_, kanComplex_sectionSpace_left hp (SSet.yonedaEquiv.symm e.edge)⟩
    let a := classOf (X := T) (Y := vertexFiber p hp (SSet.yonedaEquiv.symm x)) (edgeSourceEvaluation p e)
    let t := classOf (X := T) (Y := vertexFiber p hp (SSet.yonedaEquiv.symm y)) (edgeTargetEvaluation p e)
    ∃ _ : IsIso a, transportOnEdge p hp e = inv a ≫ t := by
  intro T a t
  have h : (monomorphisms SSet.{u}).rlp (edgeSourceEvaluation p e) := by
    unfold edgeSourceEvaluation
    exact ((monomorphisms SSet.{u}).rlp).comp_mem _ _
      (rlp_monomorphisms_edgeSectionEvaluation_source p hp _) (rlp_of_isIso _ _)
  have ha : IsIso a := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ h)
  refine ⟨ha, ?_⟩
  obtain ⟨r, _, hr, _, _, _⟩ := exists_coherentSection_of_rlp_monomorphisms h
  have hClass : classOf (X := vertexFiber p hp (SSet.yonedaEquiv.symm x)) (Y := T) r ≫ a = 𝟙 _ := by
    change classOf (X := vertexFiber p hp (SSet.yonedaEquiv.symm x)) (Y := T) r ≫
      classOf (X := T) (Y := vertexFiber p hp (SSet.yonedaEquiv.symm x)) (edgeSourceEvaluation p e) = 𝟙 _
    rw [← classOf_comp, hr]
    exact classOf_id _
  rw [← transportOnEdge_eq_of_sourceSection p hp e r hr]
  exact (classOf_comp (X := vertexFiber p hp (SSet.yonedaEquiv.symm x)) (Y := T)
    (Z := vertexFiber p hp (SSet.yonedaEquiv.symm y)) r (edgeTargetEvaluation p e)).trans
    (congrArg (· ≫ t) (IsIso.eq_inv_of_inv_hom_id hClass))

set_option backward.isDefEq.respectTransparency false in
open KanHomotopyCategory in
private theorem transportOnEdge_square {E E' S S' : SSet.{u}} {p : E ⟶ S} (hp : leftFibrations p)
    {q : E' ⟶ S'} (hq : leftFibrations q) {s : S ⟶ S'} {f : E ⟶ E'} (h : f ≫ q = p ≫ s)
    {x y : S _⦋0⦌} (e : Edge x y) :
    transportOnEdge p hp e ≫ classOf (X := vertexFiber p hp (SSet.yonedaEquiv.symm y))
        (Y := vertexFiber q hq (SSet.yonedaEquiv.symm (s.app _ y)))
        (fibreMapOfSquare h (yonedaSimplexMap s ⦋0⦌ y)) =
      classOf (X := vertexFiber p hp (SSet.yonedaEquiv.symm x))
        (Y := vertexFiber q hq (SSet.yonedaEquiv.symm (s.app _ x)))
        (fibreMapOfSquare h (yonedaSimplexMap s ⦋0⦌ x)) ≫ transportOnEdge q hq (e.map s) := by
  let e' := e.map s
  let P : KanHomotopyCategory.{u} := ⟨_, kanComplex_sectionSpace_left hp (SSet.yonedaEquiv.symm e.edge)⟩
  let Q : KanHomotopyCategory.{u} := ⟨_, kanComplex_sectionSpace_left hq (SSet.yonedaEquiv.symm e'.edge)⟩
  let px := vertexFiber p hp (SSet.yonedaEquiv.symm x)
  let py := vertexFiber p hp (SSet.yonedaEquiv.symm y)
  let qx := vertexFiber q hq (SSet.yonedaEquiv.symm (s.app _ x))
  let qy := vertexFiber q hq (SSet.yonedaEquiv.symm (s.app _ y))
  let m : P ⟶ Q := classOf (sectionMapOfSquare h (yonedaSimplexMap s ⦋1⦌ e.edge))
  let a : P ⟶ px := classOf (edgeSourceEvaluation p e)
  let b : Q ⟶ qx := classOf (edgeSourceEvaluation q e')
  let c : P ⟶ py := classOf (edgeTargetEvaluation p e)
  let d : Q ⟶ qy := classOf (edgeTargetEvaluation q e')
  let fx : px ⟶ qx := classOf (fibreMapOfSquare h (yonedaSimplexMap s ⦋0⦌ x))
  let fy : py ⟶ qy := classOf (fibreMapOfSquare h (yonedaSimplexMap s ⦋0⦌ y))
  have h₀ : m ≫ b = a ≫ fx := by
    simp only [m, b, a, fx, ← classOf_comp]
    exact congrArg (classOf (X := P) (Y := qx)) (sectionMapOfSquare_pointEvaluation h
      (yonedaSimplexMap s ⦋1⦌ e.edge) (SSet.stdSimplex.δ (1 : Fin 2)) (edgeMap_source e)
      (edgeMap_source e') (yonedaSimplexMap s ⦋0⦌ x))
  have h₁ : m ≫ d = c ≫ fy := by
    simp only [m, d, c, fy, ← classOf_comp]
    exact congrArg (classOf (X := P) (Y := qy)) (sectionMapOfSquare_pointEvaluation h
      (yonedaSimplexMap s ⦋1⦌ e.edge) (SSet.stdSimplex.δ (0 : Fin 2)) (edgeMap_target e)
      (edgeMap_target e') (yonedaSimplexMap s ⦋0⦌ y))
  obtain ⟨ha, hpa⟩ := transportOnEdge_eq_inv_source_comp_target p hp e
  obtain ⟨hb, hqb⟩ := transportOnEdge_eq_inv_source_comp_target q hq e'
  change IsIso a at ha
  change IsIso b at hb
  change transportOnEdge p hp e = inv a ≫ c at hpa
  change transportOnEdge q hq e' = inv b ≫ d at hqb
  have mid : inv a ≫ m = fx ≫ inv b := by
    apply (cancel_mono b).1
    rw [Category.assoc, h₀, IsIso.inv_hom_id_assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  change transportOnEdge p hp e ≫ fy = fx ≫ transportOnEdge q hq e'
  rw [hpa, hqb, Category.assoc, ← h₁, ← Category.assoc, mid, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
open KanHomotopyCategory in
/-- A square of left fibrations over varying bases induces a natural
transformation with the actual strict vertex-fibre maps as its components. -/
@[expose] def leftFibrationTransportSquare {E E' S S' : SSet.{u}} {p : E ⟶ S} (hp : leftFibrations p)
    {q : E' ⟶ S'} (hq : leftFibrations q) {s : S ⟶ S'} {f : E ⟶ E'} (h : f ≫ q = p ≫ s) :
    leftFibrationTransportFunctor p hp ⟶ SSet.mapHomotopyCategory s ⋙ leftFibrationTransportFunctor q hq :=
  SSet.Truncated.HomotopyCategory.mkNatTrans
    (fun x ↦ classOf (X := vertexFiber p hp (SSet.yonedaEquiv.symm x))
      (Y := vertexFiber q hq (SSet.yonedaEquiv.symm (s.app _ x)))
      (fibreMapOfSquare h (yonedaSimplexMap s ⦋0⦌ x))) (by
      intro x y e
      change (leftFibrationTransportFunctor p hp).map (SSet.HomotopyCategory.homMk (Edge.ofTruncated e)) ≫ _ =
        _ ≫ (leftFibrationTransportFunctor q hq).map (SSet.HomotopyCategory.homMk ((Edge.ofTruncated e).map s))
      rw [leftFibrationTransportFunctor_map_homMk, leftFibrationTransportFunctor_map_homMk]
      exact transportOnEdge_square hp hq h (Edge.ofTruncated e))

open KanHomotopyCategory in
/-- The component of transport for a commuting square at a vertex. -/
theorem leftFibrationTransportSquare_app {E E' S S' : SSet.{u}} {p : E ⟶ S} (hp : leftFibrations p)
    {q : E' ⟶ S'} (hq : leftFibrations q) {s : S ⟶ S'} {f : E ⟶ E'} (h : f ≫ q = p ≫ s)
    (x : S _⦋0⦌) :
    (leftFibrationTransportSquare hp hq h).app (SSet.HomotopyCategory.mk x) =
      classOf (X := vertexFiber p hp (SSet.yonedaEquiv.symm x))
        (Y := vertexFiber q hq (SSet.yonedaEquiv.symm (s.app _ x)))
        (fibreMapOfSquare h (yonedaSimplexMap s ⦋0⦌ x)) := rfl

end

end HigherToposTheory

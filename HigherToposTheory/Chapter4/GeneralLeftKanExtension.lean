module

public import HigherToposTheory.Chapter2.ArrowBifibrations
public import HigherToposTheory.Chapter4.GeneralLeftExtension
public import HigherToposTheory.Chapter4.PointwiseKanExtensionTheorem
import HigherToposTheory.Chapter4.RelativeColimits

/-!
# Left Kan extensions along a simplicial map

[HTT Definition 4.3.3.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=303)
(April 9, 2017, printed pp. 285–286) uses a categorical equivalence from the
mapping cylinder to a quasicategory over the interval. In that quasicategory
the extended diagram is pointwise left Kan from the strict fiber at zero.
-/

public section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

open PointwiseKanExtension

noncomputable section

variable {Q D : SSet.{u}}

namespace LeftKanExtension

/-- The inclusion of the vertex at time zero in the interval. -/
abbrev zeroEndpoint : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)

theorem zeroEndpoint_eq_face : zeroEndpoint.{u} = SSet.stdSimplex.δ (1 : Fin 2) :=
  SSet.stdSimplex.δ_one_eq_const.symm

/-- The strict pullback of the zero endpoint. -/
abbrev zeroFiber (p : Q ⟶ Δ[1]) : SSet.{u} := correspondenceFiber p 0

/-- The inclusion of the strict zero fiber. -/
abbrev zeroFiberInclusion (p : Q ⟶ Δ[1]) : zeroFiber p ⟶ Q := pullback.fst p zeroEndpoint

/-- The objects mapped by `p` to the zero vertex of the interval. -/
@[expose]
def zeroVertices (p : Q ⟶ Δ[1]) : ObjectProperty Q.HomotopyCategory :=
  fun q ↦ p.app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv q) = SSet.stdSimplex.obj₀Equiv.symm 0

private theorem zeroEndpoint_app_vertex {d : SimplexCategoryᵒᵖ}
    (z : (Δ[0] : SSet.{u}).obj d) (i : Fin (d.unop.len + 1)) :
    (SSet.stdSimplex.objEquiv (zeroEndpoint.app d z)).toOrderHom i = 0 := by
  rfl

private theorem range_zeroFiberInclusion_le (p : Q ⟶ Δ[1]) :
    SSet.Subcomplex.range (zeroFiberInclusion p) ≤ fullSubcategory Q (zeroVertices p) := by
  apply range_le_fullSubcategory_of_vertices
  intro x
  have h := congrArg (fun f : zeroFiber p ⟶ Δ[1] ↦ f.app (op ⦋0⦌) x)
    (pullback.condition (f := p) (g := zeroEndpoint))
  change p.app (op ⦋0⦌) ((zeroFiberInclusion p).app (op ⦋0⦌) x) = _ at h ⊢
  rw [h]
  rfl

private theorem zeroFullSubcategory_projection (p : Q ⟶ Δ[1]) :
    (fullSubcategory Q (zeroVertices p)).ι ≫ p =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ zeroEndpoint := by
  ext d x
  obtain ⟨⟨n⟩⟩ := d
  apply SSet.stdSimplex.ext
  intro i
  let t := SSet.stdSimplex.isTerminalObj₀.from (fullSubcategory Q (zeroVertices p) : SSet.{u})
  change (p.app (op ⦋n⦌) x.val) i =
    (SSet.stdSimplex.objEquiv (zeroEndpoint.app (op ⦋n⦌) (t.app (op ⦋n⦌) x))).toOrderHom i
  rw [zeroEndpoint_app_vertex]
  let v : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.const _ _ i
  have hx := (mem_fullSubcategory_obj (zeroVertices p) x.val).1 x.property v
  change p.app (op ⦋0⦌) (Q.map v.op x.val) = SSet.stdSimplex.obj₀Equiv.symm 0 at hx
  rw [p.naturality_apply] at hx
  have hv := congrArg SSet.stdSimplex.obj₀Equiv hx
  rw [Equiv.apply_symm_apply] at hv
  exact hv

/-- The actual strict zero fiber is the full subcategory on the zero vertices. -/
def zeroFiberIsoFullSubcategory (p : Q ⟶ Δ[1]) :
    zeroFiber p ≅ (fullSubcategory Q (zeroVertices p) : SSet.{u}) where
  hom := SSet.Subcomplex.lift (zeroFiberInclusion p) (range_zeroFiberInclusion_le p)
  inv := pullback.lift (fullSubcategory Q (zeroVertices p)).ι
    (SSet.stdSimplex.isTerminalObj₀.from _) (zeroFullSubcategory_projection p)
  hom_inv_id := by
    apply pullback.hom_ext
    · simp
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    apply (cancel_mono (fullSubcategory Q (zeroVertices p)).ι).mp
    simp

@[reassoc (attr := simp)]
theorem zeroFiberIsoFullSubcategory_hom_ι (p : Q ⟶ Δ[1]) :
    (zeroFiberIsoFullSubcategory p).hom ≫ (fullSubcategory Q (zeroVertices p)).ι =
      zeroFiberInclusion p := by
  simp [zeroFiberIsoFullSubcategory]

@[reassoc (attr := simp)]
theorem zeroFiberIsoFullSubcategory_inv_inclusion (p : Q ⟶ Δ[1]) :
    (zeroFiberIsoFullSubcategory p).inv ≫ zeroFiberInclusion p =
      (fullSubcategory Q (zeroVertices p)).ι := by
  simp [zeroFiberIsoFullSubcategory]

/-- The comparison of the actual zero-fiber comma shape and the full-subcategory comma shape. -/
def zeroFiberCommaIso (p : Q ⟶ Δ[1]) (x : Q _⦋0⦌) :
    relativeLink (zeroFiberInclusion p) (SSet.yonedaEquiv.symm x) ≅ commaLink (zeroVertices p) x where
  hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (zeroFiberIsoFullSubcategory p).hom)
    (by rw [Category.assoc, zeroFiberIsoFullSubcategory_hom_ι, pullback.condition])
  inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (zeroFiberIsoFullSubcategory p).inv)
    (by rw [Category.assoc, zeroFiberIsoFullSubcategory_inv_inclusion, pullback.condition])
  hom_inv_id := by apply pullback.hom_ext <;> simp
  inv_hom_id := by apply pullback.hom_ext <;> simp

@[reassoc (attr := simp)]
theorem zeroFiberCommaIso_hom_fst (p : Q ⟶ Δ[1]) (x : Q _⦋0⦌) :
    (zeroFiberCommaIso p x).hom ≫ pullback.fst _ _ =
      pullback.fst (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x)) (zeroFiberInclusion p) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem zeroFiberCommaIso_hom_projection (p : Q ⟶ Δ[1]) (x : Q _⦋0⦌) :
    (zeroFiberCommaIso p x).hom ≫
        linkProjection (fullSubcategory Q (zeroVertices p)).ι (SSet.yonedaEquiv.symm x) =
      linkProjection (zeroFiberInclusion p) (SSet.yonedaEquiv.symm x) ≫
        (zeroFiberIsoFullSubcategory p).hom :=
  pullback.lift_snd _ _ _

/-- The actual evaluation cone at a vertex on the comma shape of the strict zero fiber. -/
abbrev zeroFiberCone (p : Q ⟶ Δ[1]) (G : Q ⟶ D) (x : Q _⦋0⦌) :
    simplicialJoin (relativeLink (zeroFiberInclusion p) (SSet.yonedaEquiv.symm x)) Δ[0] ⟶ D :=
  linkEvaluation (zeroFiberInclusion p) (SSet.yonedaEquiv.symm x) ≫ G

@[reassoc (attr := simp)]
theorem zeroFiberCone_inl (p : Q ⟶ Δ[1]) (G : Q ⟶ D) (x : Q _⦋0⦌) :
    simplicialJoinInl _ _ ≫ zeroFiberCone p G x =
      linkProjection (zeroFiberInclusion p) (SSet.yonedaEquiv.symm x) ≫ (zeroFiberInclusion p ≫ G) := by
  simp

@[reassoc (attr := simp)]
theorem zeroFiberCone_inr (p : Q ⟶ Δ[1]) (G : Q ⟶ D) (x : Q _⦋0⦌) :
    simplicialJoinInr _ _ ≫ zeroFiberCone p G x = SSet.yonedaEquiv.symm x ≫ G := by
  simp

@[reassoc]
theorem zeroFiberCommaIso_evaluation (p : Q ⟶ Δ[1]) (G : Q ⟶ D) (x : Q _⦋0⦌) :
    simplicialJoinBifunctor.map ((zeroFiberCommaIso p x).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      inducedCommaCone (zeroVertices p) G x = zeroFiberCone p G x := by
  rw [inducedCommaCone, ← Category.assoc, linkEvaluation_on_probe, zeroFiberCommaIso_hom_fst]
  have h := linkEvaluation_on_probe (zeroFiberInclusion p) (SSet.yonedaEquiv.symm x)
    (𝟙 (relativeLink (zeroFiberInclusion p) (SSet.yonedaEquiv.symm x)))
  simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at h
  rw [zeroFiberCone, h]

/-- The diagram extends its strict zero-fiber restriction by pointwise colimits. -/
@[expose]
def IsLeftKanFromZeroFiber (p : Q ⟶ Δ[1]) (G : Q ⟶ D) : Prop :=
  ∀ x : Q _⦋0⦌, IsColimitDiagram (zeroFiberCone p G x)

/-- The literal zero-fiber condition agrees with the Book's pointwise Kan-extension
criterion on the full subcategory of zero vertices, relative to the terminal base. -/
theorem isLeftKanFromZeroFiber_iff_pointwise [D.Quasicategory] (p : Q ⟶ Δ[1]) (G : Q ⟶ D) :
    IsLeftKanFromZeroFiber p G ↔
      IsPointwiseRelativeLeftKanExtension (zeroVertices p)
        ((fullSubcategory Q (zeroVertices p)).ι ≫ G) (terminal.from D) (terminal.from Q) G := by
  have h (x : Q _⦋0⦌) : IsColimitDiagram (zeroFiberCone p G x) ↔
      PointwiseKanExtension.IsRelativeColimitDiagram (terminal.from D)
        (inducedCommaCone (zeroVertices p) G x) := by
    rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
      isRelativeColimitDiagram_terminal_iff, ← zeroFiberCommaIso_evaluation p G x]
    exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso (zeroFiberCommaIso p x).hom) _).symm
  exact ⟨fun H ↦ ⟨rfl, terminalIsTerminal.hom_ext _ _, fun x ↦ (h x).1 (H x)⟩,
    fun H x ↦ (h x).2 (H.pointwise x)⟩

end LeftKanExtension

variable {K K' : SSet.{u}} {δ : K ⟶ K'}

/-- The factorization of a cylinder diagram through a quasicategory over the interval,
with its induced diagram left Kan from the literal zero fiber. -/
structure LeftKanExtension.Factorization (F : LeftExtensionCylinder δ ⟶ D) where
  shape : SSet.{u}
  quasicategory : shape.Quasicategory
  projection : shape ⟶ Δ[1]
  fromCylinder : LeftExtensionCylinder δ ⟶ shape
  categoricalEquivalence : SSet.categoricalEquivalences fromCylinder
  overInterval : fromCylinder ≫ projection = LeftExtensionCylinder.projection δ
  diagram : shape ⟶ D
  fac : fromCylinder ≫ diagram = F
  isLeftKan : IsLeftKanFromZeroFiber projection diagram

namespace LeftKanExtension.Factorization

variable {F : LeftExtensionCylinder δ ⟶ D} (w : Factorization F)

/-- The cylinder's source factors through the actual zero fiber of the witness. -/
def sourceToZeroFiber : K ⟶ zeroFiber w.projection :=
  pullback.lift (LeftExtensionCylinder.sourceIn δ ≫ w.fromCylinder)
    (SSet.stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, w.overInterval, LeftExtensionCylinder.sourceIn_projection, SSet.comp_const])

@[reassoc (attr := simp)]
theorem sourceToZeroFiber_inclusion :
    w.sourceToZeroFiber ≫ zeroFiberInclusion w.projection =
      LeftExtensionCylinder.sourceIn δ ≫ w.fromCylinder :=
  pullback.lift_fst _ _ _

/-- Pulling the witness's zero-fiber diagram back to the original source gives the literal
restriction of the cylinder diagram. -/
theorem restrict_diagram :
    w.sourceToZeroFiber ≫ (zeroFiberInclusion w.projection ≫ w.diagram) =
      LeftExtensionCylinder.sourceIn δ ≫ F := by
  rw [← Category.assoc, sourceToZeroFiber_inclusion, Category.assoc, w.fac]

end LeftKanExtension.Factorization

/-- **HTT Definition 4.3.3.2.** The cylinder diagram is a left Kan extension
of its time-zero restriction along `δ` if it admits the indicated interval factorization. -/
@[expose]
def IsLeftKanExtensionAlong [D.Quasicategory] (F : LeftExtensionCylinder δ ⟶ D) : Prop :=
  Nonempty (LeftKanExtension.Factorization F)

/-- Apply the cylinder criterion to a left extension given by its oriented edge. -/
abbrev LeftExtension.IsLeftKan [D.Quasicategory] {f : K ⟶ D} (e : LeftExtension δ f) : Prop :=
  IsLeftKanExtensionAlong e.toCylinder

end

end HigherToposTheory

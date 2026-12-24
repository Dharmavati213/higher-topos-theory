module

public import HigherToposTheory.Chapter4.HomotopyColimitRecognitionTheorem
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
public import HigherToposTheory.Chapter2.CoherentIsomorphismGluing
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
public import LeanFormalizations.Quasicategories.FilteredUniverse

/-!
# HTT Theorem 4.2.4.1 for a simplicial index with non-discrete Homs

The index here is a genuinely simplicial category, not an ordinary category
regarded as a discrete one. `LiftedKan` is the simplicial category of small Kan
complexes (HTT Definition 1.2.16.1), with mapping complexes lifted to the next
universe so that it is small there. Its mapping complexes are Kan complexes
(`liftedKan_hom_kanComplex`). They are not discrete: the mapping complex from the
point to the coherent isomorphism `J` has an edge whose two endpoints differ
(`exists_edge_ne`).

The diagram is the identity functor of `LiftedKan`, and the compatible family is
the unique family of maps to the point, a terminal object
(`terminalCocone`). `terminalCocone_exhibitsHomotopyColimit_iff` applies
`homotopyColimitRecognition` with `I = C = LiftedKan`: the point is a homotopy
colimit of the identity diagram in the sense of Remark A.3.3.13 exactly when the
cone on the nerve of `LiftedKan` that it determines is a colimit diagram in that
nerve.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed SSet
open CartesianMonoidalCategory (snd lift)
open LeanFormalizations.Quasicategories (kanComplex_standardPoint)
open scoped Simplicial

namespace HigherToposTheory.Examples.HomotopyColimitRecognition

universe u

noncomputable section

local instance : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint

local instance : (coherentIso.{u}).KanComplex := coherentIso_kanComplex

/-- The simplicial category of small Kan complexes, with mapping complexes lifted
to `SSet.{u + 1}`. It is a small simplicial category in `Type (u + 1)`. -/
abbrev LiftedKan : Type (u + 1) :=
  ForgetEnrichment SSet.{u + 1} (simplicialEnrichmentULift.{u, u + 1} KanCat.{u})

/-- A Kan complex regarded as an object of `LiftedKan`. -/
abbrev LiftedKan.of (X : SSet.{u}) [X.KanComplex] : LiftedKan.{u} :=
  ForgetEnrichment.of SSet.{u + 1} (KanCat.of X)

/-- The Kan complex underlying an object of `LiftedKan`. -/
abbrev LiftedKan.kan (X : LiftedKan.{u}) : KanCat.{u} :=
  ForgetEnrichment.to SSet.{u + 1} (C := simplicialEnrichmentULift.{u, u + 1} KanCat.{u}) X

/-- A mapping complex of `LiftedKan` is the universe lift of the corresponding
mapping complex `Y^X` of Kan complexes. -/
theorem liftedKan_sHom (X Y : LiftedKan.{u}) :
    (X ⟶[SSet.{u + 1}] Y) = SSet.uliftFunctor.{u + 1, u}.obj ((ihom X.kan.obj).obj Y.kan.obj) :=
  rfl

/-- `LiftedKan` is a fibrant simplicial category. -/
instance liftedKan_hom_kanComplex (X Y : LiftedKan.{u}) : (X ⟶[SSet.{u + 1}] Y).KanComplex := by
  rw [liftedKan_sHom]
  have : Y.kan.obj.KanComplex := Y.kan.property
  infer_instance

/-- The mapping complex of Kan complexes from the point to the coherent isomorphism
has an edge with distinct endpoints. Its universe lift is a mapping complex of
`LiftedKan` (`liftedKan_sHom`), so `LiftedKan` is not a discrete simplicial
category. -/
theorem exists_edge_ne :
    ∃ e : Δ[1] ⟶ (KanCat.of (Δ[0] : SSet.{u}) ⟶[SSet.{u}] KanCat.of coherentIso.{u}),
      stdSimplex.δ 1 ≫ e ≠ stdSimplex.δ 0 ≫ e := by
  refine ⟨curry (snd _ _ ≫ SSet.yonedaEquiv.symm coherentIso.hom.edge), fun h ↦ ?_⟩
  change stdSimplex.δ 1 ≫ curry _ = stdSimplex.δ 0 ≫ curry _ at h
  rw [← curry_natural_left, ← curry_natural_left] at h
  have h₁ := congrArg (fun f ↦ lift (𝟙 _) (𝟙 _) ≫ f) (curry_injective h)
  simp only [CartesianMonoidalCategory.whiskerLeft_snd_assoc,
    CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp,
    stdSimplex.δ_comp_yonedaEquiv_symm] at h₁
  have h₂ := SSet.yonedaEquiv.symm.injective h₁
  rw [coherentIso.hom.src_eq, coherentIso.hom.tgt_eq] at h₂
  have h₃ := congrArg (fun x : ComposableArrows WalkingIso.{u} 0 ↦ x.obj 0) h₂
  cases h₃

/-- The point, as an object of `LiftedKan`. -/
abbrev point : LiftedKan.{u} := LiftedKan.of (Δ[0] : SSet.{u})

/-- Every mapping complex into the point is terminal. -/
def isTerminal_sHom_point (X : LiftedKan.{u}) : IsTerminal (X ⟶[SSet.{u + 1}] point.{u}) := by
  change IsTerminal (SSet.uliftFunctor.{u + 1, u}.obj ((ihom X.kan.obj).obj (Δ[0] : SSet.{u})))
  exact IsTerminal.isTerminalObj SSet.uliftFunctor.{u + 1, u} _
    (IsTerminal.isTerminalObj (ihom X.kan.obj) _ stdSimplex.isTerminalObj₀)

/-- The identity diagram of `LiftedKan`, with the unique maps to the point. -/
def terminalCocone : StrictEnrichedCocone (EnrichedFunctor.id SSet.{u + 1} LiftedKan.{u}) where
  pt := point
  leg X := (isTerminal_sHom_point X).from _
  compatibility X _ := (isTerminal_sHom_point X).hom_ext _ _

/-- **HTT Theorem 4.2.4.1** for the simplicial index `LiftedKan`, whose mapping
complexes are not discrete. The point is a homotopy colimit of the identity diagram
of `LiftedKan` (Remark A.3.3.13) exactly when the cone it determines on the nerve
of `LiftedKan` is a colimit diagram. -/
theorem terminalCocone_exhibitsHomotopyColimit_iff :
    letI : HasTerminal (StrictEnrichedCocone.Presheaves (EnrichedCat.of SSet.{u + 1} LiftedKan.{u})) :=
      hasTerminal_nativePresheaves _
    terminalCocone.{u}.ExhibitsHomotopyColimit ↔ IsColimitDiagram terminalCocone.{u}.nerve :=
  homotopyColimitRecognition.{u + 1} terminalCocone liftedKan_hom_kanComplex
    liftedKan_hom_kanComplex

end

end HigherToposTheory.Examples.HomotopyColimitRecognition

import HigherToposTheory.Chapter2.OvercategoryOuterHornExtension

/-! A nonconstant source horn whose initial edge becomes constant at the terminal simplicial set. -/

open CategoryTheory Limits SSet
open HigherToposTheory (boundaryConeInitialEdge boundaryConeInitialEdge_comp_prefixPointJoinBoundaryIso
  firstOuterHornInitialEdge_ι exists_overcategoryJoin_extension_of_image_initialEquivalence)
open scoped CategoryTheory.Prod Simplicial
open LeanFormalizations.Quasicategories (prefixPointJoinBoundaryIso simplicialJoin simplicialJoinBifunctor)

example :
    let a : simplicialJoin (Δ[0] : SSet.{0}) ∂Δ[1] ⟶ coherentIso.{0} :=
      (prefixPointJoinBoundaryIso 1).hom ≫ (horn 2 (0 : Fin 3)).ι ≫
        SSet.yonedaEquiv.symm coherentIso.homInvId.simplex
    ∃ f : simplicialJoin (Δ[0] : SSet.{0}) Δ[1] ⟶ coherentIso.{0},
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{0}) ×ₘ (boundary 1).ι) ≫ f = a ∧
      SSet.yonedaEquiv (boundaryConeInitialEdge 0 ≫ a) = coherentIso.hom.edge := by
  intro a
  let : Quasicategory coherentIso.{0} := inferInstanceAs (Quasicategory (nerve WalkingIso))
  let : Quasicategory (⊤_ SSet.{0}) := by
    constructor
    intro _ _ h _ _
    exact ⟨terminal.from _, terminal.hom_ext _ _⟩
  let p := terminal.from coherentIso.{0}
  have hp : HigherToposTheory.SimplicialMap.IsCategoricalEquivalence p :=
    .of_categoricalEquivalences _ (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from)
  have hδ : SimplexCategory.mkOfLe (0 : Fin 3) 1 (Fin.zero_le _) = SimplexCategory.δ (2 : Fin 3) := by
    decide
  have ha : SSet.yonedaEquiv (boundaryConeInitialEdge 0 ≫ a) = coherentIso.hom.edge := by
    dsimp only [a]
    rw [← Category.assoc (boundaryConeInitialEdge 0),
      boundaryConeInitialEdge_comp_prefixPointJoinBoundaryIso, ← Category.assoc,
      firstOuterHornInitialEdge_ι, show stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin 3) 1
        (Fin.zero_le _)) = stdSimplex.δ (2 : Fin 3) from congrArg stdSimplex.map hδ,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, coherentIso.homInvId.d₂]
  have hImg : (coherentIso.hom.map p).edge =
      (Edge.mk' (SSet.yonedaEquiv (boundaryConeInitialEdge 0 ≫ a ≫ p))).edge := by
    change p.app _ coherentIso.hom.edge = SSet.yonedaEquiv (boundaryConeInitialEdge 0 ≫ a ≫ p)
    rw [← Category.assoc, SSet.yonedaEquiv_comp, ha]
  obtain ⟨f, hf⟩ := exists_overcategoryJoin_extension_of_image_initialEquivalence 0 p hp a
    ⟨(coherentIso.invStructHom.map p).ofEq hImg⟩
  exact ⟨f, hf, ha⟩

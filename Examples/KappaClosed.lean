import HigherToposTheory.Chapter5.KappaClosed
import HigherToposTheory.Chapter5.RightExactColimits

/-! The walking isomorphism admits small colimits. Its Book overcategory
over the edge between the two vertices admits an empty colimit and the
projection preserves that colimit. -/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped CategoryTheory.Prod Simplicial

universe u v

private theorem extendIntoCoherentIso {A B : SSet.{u}} (i : A ⟶ B) (hi : Mono i)
    (f : A ⟶ coherentIso.{u}) : ∃ g : B ⟶ coherentIso.{u}, i ≫ g = f := by
  let := coherentIso.rlp_terminal_from i hi
  let sq : CommSq f i (terminal.from coherentIso) (terminal.from B) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

private theorem coherentIso_closed {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsKappaClosed coherentIso.{u} κ := by
  let : coherentIso.{u}.KanComplex := (modelCategoryQuillen.fibration_iff _).2
    (fun _ _ j hj ↦ coherentIso.rlp_terminal_from j (modelCategoryQuillen.J_le_monomorphisms _ hj))
  refine ⟨inferInstance, hκ, fun {K} _ p ↦ ?_⟩
  obtain ⟨f, hf⟩ := extendIntoCoherentIso (simplicialJoinInl K Δ[0])
    (LeanFormalizations.Quasicategories.mono_rightConeInclusion K) p
  refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨f, hf⟩,
    LeanFormalizations.Quasicategories.isInitial_iff_boundary.2 ?_⟩
  intro n b _
  let B := (∂Δ[n + 1] : SSet.{u})
  let j : B ⟶ Δ[n + 1] := (∂Δ[n + 1]).ι
  let e := simplicialUndercategoryHomEquiv p B b
  obtain ⟨g, hg⟩ := extendIntoCoherentIso (simplicialJoinBifunctor.map (𝟙 K ×ₘ j))
    (LeanFormalizations.Quasicategories.simplicialJoin_map_mono (𝟙 K) j) e.val
  have hgK : simplicialJoinInl K Δ[n + 1] ≫ g = p := by
    have h := congrArg (fun z ↦ simplicialJoinInl K B ≫ z) hg
    simpa only [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, e.property] using h
  refine ⟨(simplicialUndercategoryHomEquiv p Δ[n + 1]).symm ⟨g, hgK⟩, ?_⟩
  apply (simplicialUndercategoryHomEquiv p B).injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply, hg]

private noncomputable def walkingIsoEdge : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} :=
  yonedaEquiv.symm coherentIso.hom.edge

example {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    ∃ f : simplicialJoin (∂Δ[0] : SSet.{u}) Δ[0] ⟶ simplicialOvercategory walkingIsoEdge,
      IsColimitDiagram f ∧
        IsColimitDiagram (f ≫ simplicialOvercategoryProjection walkingIsoEdge) := by
  let K := (∂Δ[0] : SSet.{u})
  have hInitial : IsInitial K := by
    dsimp [K]
    rw [boundary_zero]
    exact Subcomplex.isInitialBot
  have hK : HasCardinalLT K.N κ :=
    ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).2 inferInstance).of_le hκ.aleph0_le
  have hClosed := coherentIso_closed.{u} hκ
  obtain ⟨f, _, hf⟩ :=
    (hClosed.overcategory walkingIsoEdge).exists_colimitDiagram hK (hInitial.to _)
  exact ⟨f, hf, (hClosed.isColimitDiagram_iff_comp_projection walkingIsoEdge hK f).1 hf⟩

-- The projection from the slice over the walking arrow preserves finite
-- colimit diagrams by the slice theorem, so it is right exact.
example : IsRightExact (simplicialOvercategoryProjection walkingIsoEdge.{u}) := by
  let hClosed : IsKappaClosed coherentIso.{u} Cardinal.aleph0.{u} :=
    coherentIso_closed Cardinal.fact_isRegular_aleph0.out
  let := hClosed.quasicategory
  apply (isRightExact_iff_preservesFiniteColimits (hClosed.overcategory walkingIsoEdge) _).2
  intro K hK c hc
  have hSmall : HasCardinalLT K.N Cardinal.aleph0.{u} :=
    (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).2 hK
  exact (hClosed.isColimitDiagram_iff_comp_projection walkingIsoEdge hSmall c).1 hc

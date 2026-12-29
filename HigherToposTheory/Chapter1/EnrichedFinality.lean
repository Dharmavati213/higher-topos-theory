module

public import HigherToposTheory.Chapter1.CoherentPosetHom
public import HigherToposTheory.Chapter1.GeometricEnrichedComparison

/-!
# Final objects of the H-enriched homotopy category

[HTT Definition 1.2.12.1, printed pp. 44–45](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=62)
calls an object of a topological category, simplicial category or simplicial
set final if it is final in hC regarded as a category enriched over H: every
mapping space into it is a final object of H. We state this over an arbitrary
monoidal base and specialize it to the Book's H-enrichments. For a simplicial
set this is the enrichment of its actual coherent realization from
[Definition 1.1.5.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=43).

Every localization sends a terminal object to a terminal object. So the point
and the monoidal unit of H are final, and finality of each hom object agrees
with the enriched condition that it be isomorphic to the unit. Hom objects
weakly equivalent to the point are final, and the condition does not depend
on the chosen localization. In the other direction this file only obtains that
each hom object into an H-final object is connected and that an H-final vertex
is terminal in the ordinary homotopy category. Full weak contractibility for the
simplicial forms uses the identification of the geometric weak equivalences with
the maps inverted by Kan replacement. It is proved in
`HigherToposTheory.Chapter2.HFinalContractibility`, together with the comparison
with strong finality in Corollary 1.2.12.5 conditional on Proposition 2.2.4.1.
`HigherToposTheory.Chapter4.RightMappingComparisonConsequences` states that
corollary without the hypothesis (`SimplicialMap.isHFinal_of_isFinal` and
`SimplicialMap.isHFinal_iff_isFinal`). The two vertices of Δ[1] show that the
notion is not symmetric.
-/

public section

open CategoryTheory Limits MonoidalCategory SSet Opposite
open LeanFormalizations.Quasicategories.RightMappingComparison
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial

universe u v w v₁ v₂ w₁ w₂

namespace HigherToposTheory

noncomputable section

section Localization

variable {C : Type v₁} {D₁ : Type v₂} {D₂ : Type w₂} [Category.{w₁} C]
  [Category D₁] [Category D₂] (L : C ⥤ D₁) (W : MorphismProperty C) [L.IsLocalization W]

include W

/-- Every localization functor sends a terminal object to a terminal object.
The unique maps lift to a natural transformation into the constant functor. -/
def isTerminalLocalizedObj {T : C} (hT : IsTerminal T) : IsTerminal (L.obj T) := by
  let K : D₁ ⥤ D₁ := (Functor.const D₁).obj (L.obj T)
  let τ : L ⟶ L ⋙ K :=
    { app X := L.map (hT.from X)
      naturality X Y f := by
        change L.map f ≫ L.map (hT.from Y) = L.map (hT.from X) ≫ 𝟙 _
        rw [← L.map_comp, Category.comp_id]
        exact congrArg L.map (hT.hom_ext _ _) }
  let t : 𝟭 D₁ ⟶ K := Localization.liftNatTrans L W L (L ⋙ K) (𝟭 D₁) K τ
  have ht : t.app (L.obj T) = 𝟙 _ := by
    simp only [t, Localization.liftNatTrans_app]
    change 𝟙 _ ≫ L.map (hT.from T) ≫ 𝟙 _ = 𝟙 _
    rw [Category.id_comp, Category.comp_id, hT.hom_ext (hT.from T) (𝟙 T), L.map_id]
  refine IsTerminal.ofUniqueHom (fun d ↦ t.app d) (fun d f ↦ ?_)
  have h := t.naturality f
  change f ≫ t.app (L.obj T) = t.app d ≫ 𝟙 _ at h
  rw [ht] at h
  exact (Category.comp_id f).symm.trans (h.trans (Category.comp_id _))

/-- An object with a map in `W` to a terminal object becomes terminal. -/
def isTerminalLocalizedObjOfHom {A T : C} (hT : IsTerminal T) (f : A ⟶ T) (hf : W f) :
    IsTerminal (L.obj A) :=
  IsTerminal.ofIso (isTerminalLocalizedObj L W hT) (Localization.isoOfHom L W f hf).symm

private theorem nonempty_isTerminal_localized_imp {E₁ : Type v₂} {E₂ : Type w₂}
    [Category E₁] [Category E₂] (M₁ : C ⥤ E₁) (M₂ : C ⥤ E₂)
    [M₁.IsLocalization W] [M₂.IsLocalization W] (A : C) :
    Nonempty (IsTerminal (M₁.obj A)) → Nonempty (IsTerminal (M₂.obj A)) := by
  rintro ⟨h⟩
  exact ⟨IsTerminal.ofIso (h.isTerminalObj (Localization.uniq M₁ M₂ W).functor)
    ((Localization.compUniqFunctor M₁ M₂ W).app A)⟩

variable (L₂ : C ⥤ D₂) [L₂.IsLocalization W]

/-- Terminality of a localized object does not depend on the localization. -/
theorem nonempty_isTerminal_localized_iff (A : C) :
    Nonempty (IsTerminal (L.obj A)) ↔ Nonempty (IsTerminal (L₂.obj A)) :=
  ⟨nonempty_isTerminal_localized_imp W L L₂ A, nonempty_isTerminal_localized_imp W L₂ L A⟩

end Localization

/-- The image of the point is a final object of the simplicial presentation of H. -/
def isTerminalLocalizedPoint : IsTerminal (toSimplicialGeometricHomotopyCategory.{u}.obj Δ[0]) :=
  isTerminalLocalizedObj _ simplicialGeometricWeakEquivalences stdSimplex.isTerminalObj₀

/-- The monoidal unit of H is final. -/
def isTerminalSimplicialGeometricUnit : IsTerminal (𝟙_ SimplicialGeometricHomotopyCategory.{u}) :=
  IsTerminal.ofIso (isTerminalLocalizedObj _ simplicialGeometricWeakEquivalences
    CartesianMonoidalCategory.isTerminalTensorUnit)
    (Functor.Monoidal.εIso toSimplicialGeometricHomotopyCategory.{u}).symm

/-- The monoidal unit of the topological presentation of H, the image of the point, is final. -/
def isTerminalGeometricUnit : IsTerminal (𝟙_ GeometricHomotopyCategory.{u}) :=
  IsTerminal.ofIso (isTerminalLocalizedObj _ cgWeakEquivalences
    CartesianMonoidalCategory.isTerminalTensorUnit)
    (Functor.Monoidal.εIso toGeometricHomotopyCategory.{u}).symm

/-- **HTT Definition 1.2.12.1**, over an arbitrary monoidal base `V`.
An object is final if every hom object into it is a final object of `V`. -/
@[expose] def IsEnrichedFinal (V : Type v) [Category.{w} V] [MonoidalCategory V]
    {C : Type v₁} [EnrichedCategory V C] (c : C) : Prop :=
  ∀ d : C, Nonempty (IsTerminal (d ⟶[V] c))

/-- When the unit of `V` is final, this is the enriched notion of a final object:
every hom object into `c` is isomorphic to the unit. -/
theorem isEnrichedFinal_iff_nonempty_iso_unit {V : Type v} [Category.{w} V] [MonoidalCategory V]
    (hV : IsTerminal (𝟙_ V)) {C : Type v₁} [EnrichedCategory V C] (c : C) :
    IsEnrichedFinal V c ↔ ∀ d : C, Nonempty ((d ⟶[V] c) ≅ 𝟙_ V) :=
  forall_congr' fun _ ↦ ⟨fun ⟨t⟩ ↦ ⟨t.uniqueUpToIso hV⟩, fun ⟨e⟩ ↦ ⟨hV.ofIso e.symm⟩⟩

namespace TopologicalCategory

/-- HTT Definition 1.2.12.1 for a topological category, in the geometric model of H. -/
abbrev IsHFinal {C : TopologicalCategory.{u, v}} (x : C) : Prop :=
  IsEnrichedFinal GeometricHomotopyCategory.{u} (C := geometricHomotopyEnrichment C) x

/-- Hom spaces weakly equivalent to the point give a final object. -/
theorem isHFinal_of_weakEquivalence {C : TopologicalCategory.{u, v}} {x : C}
    (h : ∀ d : C, ∃ f : (d ⟶[CompactlyGeneratedWeakHausdorff.{u}] x) ⟶
      𝟙_ CompactlyGeneratedWeakHausdorff.{u}, cgWeakEquivalences f) :
    IsHFinal x := fun d ↦ by
  obtain ⟨f, hf⟩ := h d
  exact ⟨isTerminalLocalizedObjOfHom toGeometricHomotopyCategory cgWeakEquivalences
    CartesianMonoidalCategory.isTerminalTensorUnit f hf⟩

end TopologicalCategory

section SimplicialCategory

variable {C : Type v} [EnrichedCategory SSet.{u} C]

/-- HTT Definition 1.2.12.1 for a simplicial category: every hom object into
the object is final in the simplicial presentation of H. -/
abbrev IsHFinal (x : C) : Prop :=
  IsEnrichedFinal SimplicialGeometricHomotopyCategory.{u}
    (C := simplicialGeometricHomotopyEnrichment C) x

/-- The definition may be tested in any localization at geometric weak equivalences. -/
theorem isHFinal_iff {H : Type w} [Category H] (L : SSet.{u} ⥤ H)
    [L.IsLocalization simplicialGeometricWeakEquivalences] (x : C) :
    IsHFinal x ↔ ∀ d : C, Nonempty (IsTerminal (L.obj (d ⟶[SSet.{u}] x))) :=
  forall_congr' fun d ↦ nonempty_isTerminal_localized_iff toSimplicialGeometricHomotopyCategory
    simplicialGeometricWeakEquivalences L ((show C from d) ⟶[SSet.{u}] x)

/-- Terminal hom objects give a final object. -/
theorem isHFinal_of_isTerminal {x : C} (h : ∀ d : C, Nonempty (IsTerminal (d ⟶[SSet.{u}] x))) :
    IsHFinal x := fun d ↦ by
  obtain ⟨t⟩ := h d
  exact ⟨isTerminalLocalizedObj toSimplicialGeometricHomotopyCategory
    simplicialGeometricWeakEquivalences t⟩

/-- Hom objects weakly equivalent to the point give a final object. -/
theorem isHFinal_of_weakEquivalence {x : C}
    (h : ∀ d : C, ∃ f : (d ⟶[SSet.{u}] x) ⟶ Δ[0], simplicialGeometricWeakEquivalences f) :
    IsHFinal x := fun d ↦ by
  obtain ⟨f, hf⟩ := h d
  exact ⟨isTerminalLocalizedObjOfHom toSimplicialGeometricHomotopyCategory
    simplicialGeometricWeakEquivalences stdSimplex.isTerminalObj₀ f hf⟩

/-- Each hom object into an H-final object has exactly one simplicial component. -/
theorem IsHFinal.bijective_mapπ₀ {x : C} (h : IsHFinal x) (d : C) :
    Function.Bijective (mapπ₀ (stdSimplex.isTerminalObj₀.from (d ⟶[SSet.{u}] x))) := by
  obtain ⟨t⟩ := h d
  exact bijective_mapπ₀_of_localized_isIso toSimplicialGeometricHomotopyCategory _
    (isIso_of_isTerminal t isTerminalLocalizedPoint _)

/-- Every hom object into an H-final object has a vertex. -/
theorem IsHFinal.nonempty_hom {x : C} (h : IsHFinal x) (d : C) :
    Nonempty ((d ⟶[SSet.{u}] x) _⦋0⦌) := by
  obtain ⟨t⟩ := h d
  obtain ⟨a, -⟩ := (localizedSimplexEquiv toSimplicialGeometricHomotopyCategory ⦋0⦌
    (d ⟶[SSet.{u}] x)).surjective (t.from _)
  obtain ⟨p, -⟩ := π₀.mk_surjective a
  exact ⟨p⟩

end SimplicialCategory

namespace SimplicialMap

variable {X Y : SSet.{u}}

/-- **HTT Definition 1.2.12.1** for a simplicial set. A vertex is final if its
object is final in the H-enriched homotopy category of Definition 1.1.5.14. -/
abbrev IsHFinal (y : X _⦋0⦌) : Prop :=
  IsEnrichedFinal SimplicialGeometricHomotopyCategory.{u} (homotopyEnrichmentVertex X y)

private theorem vertex_surjective (X : SSet.{u}) :
    Function.Surjective (vertex coherentRealization coherentRealizationObjectsIso (X := X)) := by
  intro a
  exact ⟨coherentRealizationObjectsIso.hom.app X a,
    ConcreteCategory.congr_hom (coherentRealizationObjectsIso.hom_inv_id_app X) a⟩

/-- It suffices to test the coherent homs between original vertices, in any
localization at geometric weak equivalences. -/
theorem isHFinal_iff {H : Type w} [Category H] (L : SSet.{u} ⥤ H)
    [L.IsLocalization simplicialGeometricWeakEquivalences] (y : X _⦋0⦌) :
    IsHFinal y ↔ ∀ x : X _⦋0⦌, Nonempty (IsTerminal
      (L.obj (realizedHom coherentRealization coherentRealizationObjectsIso x y))) := by
  change HigherToposTheory.IsHFinal (C := coherentRealization.obj X)
    (vertex coherentRealization coherentRealizationObjectsIso y) ↔ _
  rw [HigherToposTheory.isHFinal_iff L]
  constructor
  · exact fun h x ↦ h _
  · intro h a
    obtain ⟨x, rfl⟩ := vertex_surjective X a
    exact h x

/-- Coherent homs weakly equivalent to the point give a final vertex. -/
theorem isHFinal_of_weakEquivalence {y : X _⦋0⦌}
    (h : ∀ x : X _⦋0⦌, ∃ f : realizedHom coherentRealization coherentRealizationObjectsIso x y ⟶
      Δ[0], simplicialGeometricWeakEquivalences f) :
    IsHFinal y := by
  rw [isHFinal_iff toSimplicialGeometricHomotopyCategory]
  intro x
  obtain ⟨f, hf⟩ := h x
  exact ⟨isTerminalLocalizedObjOfHom toSimplicialGeometricHomotopyCategory
    simplicialGeometricWeakEquivalences stdSimplex.isTerminalObj₀ f hf⟩

/-- Every coherent hom into an H-final vertex has a vertex. -/
theorem IsHFinal.nonempty_realizedHom {y : X _⦋0⦌} (h : IsHFinal y) (x : X _⦋0⦌) :
    Nonempty ((realizedHom coherentRealization coherentRealizationObjectsIso x y) _⦋0⦌) :=
  HigherToposTheory.IsHFinal.nonempty_hom (C := coherentRealization.obj X) h _

/-- An H-final vertex is terminal in the ordinary homotopy category. -/
theorem IsHFinal.isTerminal_homotopyCategory {y : X _⦋0⦌} (h : IsHFinal y) :
    Nonempty (IsTerminal (HomotopyCategory.mk y)) := by
  rw [isHFinal_iff toSimplicialGeometricHomotopyCategory] at h
  have u (x : X _⦋0⦌) : Unique (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) := by
    have : Unique (toSimplicialGeometricHomotopyCategory.obj Δ[0] ⟶
        toSimplicialGeometricHomotopyCategory.obj
          (realizedHom coherentRealization coherentRealizationObjectsIso x y)) :=
      isTerminalEquivUnique _ _ (h x).some _
    exact (localizedCoherentHomEquiv toSimplicialGeometricHomotopyCategory x y).symm.unique
  have hom (a : X.HomotopyCategory) : Nonempty (a ⟶ HomotopyCategory.mk y) := by
    induction a using HomotopyCategory.rec with
    | mk x => exact ⟨(u x).default⟩
  have sub (a : X.HomotopyCategory) (f g : a ⟶ HomotopyCategory.mk y) : f = g := by
    induction a using HomotopyCategory.rec with
    | mk x => exact (u x).uniq f |>.trans ((u x).uniq g).symm
  exact ⟨IsTerminal.ofUniqueHom (fun a ↦ Classical.choice (hom a)) fun a f ↦ sub a _ _⟩

/-- H-finality is invariant under isomorphisms of simplicial sets. -/
theorem isHFinal_iff_of_iso (e : X ≅ Y) (y : X _⦋0⦌) :
    IsHFinal (e.hom.app _ y) ↔ IsHFinal y := by
  rw [isHFinal_iff toSimplicialGeometricHomotopyCategory,
    isHFinal_iff toSimplicialGeometricHomotopyCategory]
  have hiso (x : X _⦋0⦌) : IsIso (realizedHomMap coherentRealization coherentRealizationObjectsIso
      e.hom (x := x) (y := y) rfl rfl) := by
    have : IsIso ((coherentRealization.map e.hom).map
        (vertex coherentRealization coherentRealizationObjectsIso x)
        (vertex coherentRealization coherentRealizationObjectsIso y)) :=
      EndpointChain.homMap_isIso (coherentRealization.mapIso e) _ _
    unfold realizedHomMap homMap
    infer_instance
  have hsurj : Function.Surjective (e.hom.app (op ⦋0⦌)) :=
    ((isIso_iff_bijective _).1 (inferInstance : IsIso (e.hom.app (op ⦋0⦌)))).2
  constructor
  · intro h x
    obtain ⟨t⟩ := h (e.hom.app _ x)
    exact ⟨IsTerminal.ofIso t (asIso (toSimplicialGeometricHomotopyCategory.map
      (realizedHomMap coherentRealization coherentRealizationObjectsIso e.hom rfl rfl))).symm⟩
  · intro h x'
    obtain ⟨x, rfl⟩ := hsurj x'
    obtain ⟨t⟩ := h x
    exact ⟨IsTerminal.ofIso t (asIso (toSimplicialGeometricHomotopyCategory.map
      (realizedHomMap coherentRealization coherentRealizationObjectsIso e.hom rfl rfl)))⟩

end SimplicialMap

section Interval

open EndpointChain

variable {A : Type u} [PartialOrder A]

/-- The coherent realization of a nerve labels the vertex of `a` by its endpoint. -/
theorem vertex_nerveEquiv_symm (a : A) :
    vertex coherentRealization coherentRealizationObjectsIso (nerveEquiv.symm a) = endpoint a := by
  rw [← endpoint_vertex]
  exact (coherentRealizationObjectsIso.app (nerve A)).hom_inv_id_apply (endpoint a)

private theorem subsingleton_endpointChain {a b : A}
    (h : ∀ x, a ≤ x → x ≤ b → x = a ∨ x = b) : Subsingleton (EndpointChain a b) := by
  refine ⟨fun s t ↦ EndpointChain.ext fun x ↦ ?_⟩
  have key (s t : EndpointChain a b) : x ∈ s.chain.finset → x ∈ t.chain.finset := fun hx ↦ by
    obtain ⟨h₁, h₂⟩ := s.bounds hx
    rcases h x h₁ h₂ with rfl | rfl
    · exact t.left
    · exact t.right
  exact ⟨key s t, key t s⟩

/-- If the interval from `a` to `b` consists of its endpoints, the actual hom is terminal. -/
def isTerminalEndpointHom {a b : A} (hab : a ≤ b) (h : ∀ x, a ≤ x → x ≤ b → x = a ∨ x = b) :
    IsTerminal (endpoint a ⟶[SSet.{u}] endpoint b) := by
  have : Subsingleton (EndpointChain a b) := subsingleton_endpointChain h
  apply IsTerminal.ofIso _ (homIso a b).symm
  apply CategoryTheory.Functor.isTerminal
  intro k
  exact (Types.isTerminalEquivUnique _).symm
    { default := (Functor.const _).obj (edge hab)
      uniq := fun _ ↦ nerve.ext_of_isThin (funext fun _ ↦ Subsingleton.elim _ _) }

/-- In the nerve of the two-element chain, the upper vertex is H-final. -/
theorem isHFinal_nerve_one :
    SimplicialMap.IsHFinal (X := nerve (ULift.{u} (Fin 2))) (nerveEquiv.symm (ULift.up 1)) := by
  refine (SimplicialMap.isHFinal_iff toSimplicialGeometricHomotopyCategory _).2 fun x ↦ ?_
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  have t := isTerminalEndpointHom.{u} (a := a) (b := ULift.up 1) (by revert a; decide)
    (by revert a; decide)
  rw [← vertex_nerveEquiv_symm, ← vertex_nerveEquiv_symm] at t
  exact ⟨isTerminalLocalizedObj _ simplicialGeometricWeakEquivalences t⟩

/-- In the nerve of the two-element chain, the lower vertex is not H-final. -/
theorem not_isHFinal_nerve_zero :
    ¬ SimplicialMap.IsHFinal (X := nerve (ULift.{u} (Fin 2))) (nerveEquiv.symm (ULift.up 0)) := by
  intro h
  obtain ⟨p⟩ := SimplicialMap.IsHFinal.nonempty_realizedHom h
    (nerveEquiv.symm (ULift.up 1) : (nerve (ULift.{u} (Fin 2))) _⦋0⦌)
  have q : (endpoint (ULift.up 1 : ULift.{u} (Fin 2)) ⟶[SSet.{u}] endpoint (ULift.up 0)) _⦋0⦌ := by
    rw [← vertex_nerveEquiv_symm, ← vertex_nerveEquiv_symm]
    exact p
  exact absurd (nerveEquiv ((homIso _ _).hom.app _ q)).le (by decide)

private theorem isoNerve_vertex (i : Fin 2) :
    (stdSimplex.isoNerve.{u} 1).hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      nerveEquiv.symm (ULift.up i) :=
  ComposableArrows.ext₀ rfl

/-- **Witness for HTT Definition 1.2.12.1.** The vertex 1 of Δ[1] is H-final. -/
theorem isHFinal_stdSimplex_one :
    SimplicialMap.IsHFinal (stdSimplex.obj₀Equiv.{u}.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) := by
  have h := isHFinal_nerve_one.{u}
  rw [← isoNerve_vertex] at h
  exact (SimplicialMap.isHFinal_iff_of_iso (stdSimplex.isoNerve 1) _).1 h

/-- **Witness for HTT Definition 1.2.12.1.** The vertex 0 of Δ[1] is not H-final. -/
theorem not_isHFinal_stdSimplex_zero :
    ¬ SimplicialMap.IsHFinal (stdSimplex.obj₀Equiv.{u}.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) := by
  intro h
  apply not_isHFinal_nerve_zero.{u}
  rw [← isoNerve_vertex]
  exact (SimplicialMap.isHFinal_iff_of_iso (stdSimplex.isoNerve 1) _).2 h

end Interval

end

end HigherToposTheory

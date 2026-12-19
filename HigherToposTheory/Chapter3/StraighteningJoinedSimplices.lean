module

public import HigherToposTheory.Chapter1.SimplicialJoin
public import HigherToposTheory.Chapter2.CoherentUnstraighteningFiber

/-!
# The joined simplices of straightening

The vertex and edge diagrams in
[HTT Notation 3.2.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=188)
(April 9, 2017, printed pp. 170–171) come from adjoining the last vertex to
a simplex of the original simplicial set and realizing the result in the
relative cone. The target `B` of the simplicial functor `φ` is the category
denoted `Cᵒᵖ` in the source. The two inclusions and the naturality statements
identify the actual coherent diagram in the relative cone.
-/

@[expose] public section

open CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex vertex_map)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

open AugmentedSimplexCategory (inl' inr' tensorHomOf)

noncomputable section

variable {X Y S : SSet.{u}} {B : SmallSimplicialCategory.{u}} {m n : ℕ}

private abbrev joinedSimplex (f : (Δ[n] : SSet.{u}) ⟶ X) :
    (Δ[n + 1] : SSet.{u}) ⟶ simplicialJoin X Δ[0] :=
  (simplicialJoinStdIso n 0).inv ≫ simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))

private theorem simplexJoin_old (f : (Δ[n] : SSet.{u}) ⟶ X) :
    stdSimplex.map (inl' ⦋n⦌ ⦋0⦌) ≫ joinedSimplex (n := n) f = f ≫ simplicialJoinInl X Δ[0] := by
  rw [← simplicialJoinStdIso_inl, joinedSimplex, Category.assoc, Iso.hom_inv_id_assoc,
    simplicialJoinInl_naturality]

private theorem simplexJoin_apex (f : (Δ[n] : SSet.{u}) ⟶ X) :
    stdSimplex.map (inr' ⦋n⦌ ⦋0⦌) ≫ joinedSimplex (n := n) f = simplicialJoinInr X Δ[0] := by
  rw [← simplicialJoinStdIso_inr, joinedSimplex, Category.assoc, Iso.hom_inv_id_assoc,
    simplicialJoinInr_naturality, Category.id_comp]

private theorem simplexJoin_comp (f : (Δ[n] : SSet.{u}) ⟶ X) (g : X ⟶ Y) :
    joinedSimplex f ≫ simplicialJoinBifunctor.map (g ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
      joinedSimplex (f ≫ g) := by
  simp only [joinedSimplex, Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp]

private theorem simplexJoin_restrict (a : ⦋m⦌ ⟶ ⦋n⦌) (f : (Δ[n] : SSet.{u}) ⟶ X) :
    stdSimplex.map (tensorHomOf a (𝟙 ⦋0⦌)) ≫ joinedSimplex (n := n) f =
      joinedSimplex (n := m) (stdSimplex.map a ≫ f) := by
  apply (cancel_epi (simplicialJoinStdIso m 0).hom).1
  simp only [joinedSimplex, ← Category.assoc, ← simplicialJoinStdIso_naturality]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Functor.map_comp, prod_comp]
  change simplicialJoinBifunctor.map
      ((stdSimplex.map a ≫ f) ×ₘ (stdSimplex.map (𝟙 ⦋0⦌) ≫ 𝟙 (Δ[0] : SSet.{u}))) = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

private abbrev straighteningConeLeg (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) :
    coherentRealization.obj (simplicialJoin X (Δ[0] : SSet.{u})) ⟶ coherentRelativeCone p φ :=
  pushout.inl (coherentRealization.map (simplicialJoinInl X (Δ[0] : SSet.{u})))
    (coherentRealization.map p ≫ φ)

/-- The actual joined diagram `C[Δ[n+1]] ⟶ C_X` determined by the simplex `f`.
In HTT Notation 3.2.1.1 the cases `n = 0` and `n = 1` give the vertex and edge diagrams,
respectively. -/
def straighteningJoinedSimplex (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[n] : SSet.{u}) ⟶ X) :
    coherentRealization.obj (Δ[n + 1] : SSet.{u}) ⟶ coherentRelativeCone p φ :=
  coherentRealization.map ((simplicialJoinStdIso n 0).inv ≫
      simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
    pushout.inl (coherentRealization.map (simplicialJoinInl X (Δ[0] : SSet.{u})))
      (coherentRealization.map p ≫ φ)

/-- The old face of the joined diagram is the original simplex mapped to the chosen base. -/
@[reassoc]
theorem straighteningJoinedSimplex_oldFace (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[n] : SSet.{u}) ⟶ X) :
    coherentRealization.map (stdSimplex.map (inl' ⦋n⦌ ⦋0⦌)) ≫
        straighteningJoinedSimplex (n := n) p φ f =
      coherentRealization.map (f ≫ p) ≫ φ ≫ coherentRelativeConeBase p φ := by
  change coherentRealization.map (stdSimplex.map (inl' ⦋n⦌ ⦋0⦌)) ≫
      (coherentRealization.map (joinedSimplex (n := n) f) ≫ straighteningConeLeg p φ) = _
  rw [← Category.assoc, ← coherentRealization.map_comp, simplexJoin_old,
    coherentRealization.map_comp, Category.assoc]
  rw [show coherentRealization.map (simplicialJoinInl X (Δ[0] : SSet.{u})) ≫
      straighteningConeLeg p φ = (coherentRealization.map p ≫ φ) ≫ coherentRelativeConeBase p φ
      from pushout.condition]
  simp only [coherentRealization.map_comp, Category.assoc]

/-- The last vertex of the joined diagram is the actual apex of the relative cone. -/
theorem straighteningJoinedSimplex_apex (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[n] : SSet.{u}) ⟶ X) :
    (straighteningJoinedSimplex (n := n) p φ f).obj
        (vertex coherentRealization coherentRealizationObjectsIso
          (SSet.yonedaEquiv (stdSimplex.map (inr' ⦋n⦌ ⦋0⦌)))) =
      coherentRelativeConeApex p φ := by
  have h := vertex_map coherentRealization coherentRealizationObjectsIso (joinedSimplex f)
    (SSet.yonedaEquiv (stdSimplex.map (inr' ⦋n⦌ ⦋0⦌)))
  rw [← SSet.yonedaEquiv_comp, simplexJoin_apex] at h
  exact congrArg (straighteningConeLeg p φ).obj h

/-- A simplex operator restricts the joined diagram while retaining the last vertex. -/
@[reassoc]
theorem straighteningJoinedSimplex_restrict (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (a : ⦋m⦌ ⟶ ⦋n⦌) (f : (Δ[n] : SSet.{u}) ⟶ X) :
    coherentRealization.map (stdSimplex.map (tensorHomOf a (𝟙 ⦋0⦌))) ≫
        straighteningJoinedSimplex (n := n) p φ f =
      straighteningJoinedSimplex p φ (stdSimplex.map a ≫ f) := by
  change coherentRealization.map (stdSimplex.map (tensorHomOf a (𝟙 ⦋0⦌))) ≫
      (coherentRealization.map (joinedSimplex (n := n) f) ≫ straighteningConeLeg p φ) = _
  rw [← Category.assoc, ← coherentRealization.map_comp, simplexJoin_restrict]
  rfl

/-- A morphism over the base acts on the joined diagram by its induced relative cone map. -/
@[reassoc]
theorem straighteningJoinedSimplex_naturality {p : X ⟶ S} {q : Y ⟶ S}
    (φ : coherentRealization.obj S ⟶ B) (f : (Δ[n] : SSet.{u}) ⟶ X)
    (g : X ⟶ Y) (h : g ≫ q = p) :
    straighteningJoinedSimplex (n := n) p φ f ≫ coherentRelativeConeMap g h φ =
      straighteningJoinedSimplex q φ (f ≫ g) := by
  change (coherentRealization.map (joinedSimplex f) ≫ straighteningConeLeg p φ) ≫
      coherentRelativeConeMap g h φ = _
  rw [Category.assoc]
  rw [show straighteningConeLeg p φ ≫ coherentRelativeConeMap g h φ =
      coherentRealization.map (simplicialJoinBifunctor.map (g ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
        straighteningConeLeg q φ from coherentRelativeConeMap_coneLeg g h φ,
    ← Category.assoc, ← coherentRealization.map_comp, simplexJoin_comp]
  rfl

end

end HigherToposTheory

module

public import HigherToposTheory.Chapter3.CartesianEquivalences
public import HigherToposTheory.Chapter3.MarkedStrongHomotopy

import HigherToposTheory.Chapter3.MarkedMappingComposition
import HigherToposTheory.Chapter3.MarkedMappingFunctoriality
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts

/-!
# Cartesian equivalences and strong homotopy inverses

The mapping-space criterion of HTT Proposition 3.1.3.5 yields actual strongly homotopy inverse
maps over the base, with the natural markings of the Cartesian fibrations. Conversely,
composing with the strong inverse gives coherent inverse homotopies on the flat mapping spaces.
See the April 9, 2017 edition, printed p. 156, [PDF p. 174](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=174).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

variable {S : SSet.{u}} {X Y Z : MarkedSSetOver S}

private theorem markedMapOverEquiv_vertex (f : X ⟶ Y) :
    (markedMapOverEquiv X Y (flat.obj (Δ[0] : SSet.{u}))
      ((flatHomEquiv Δ[0] _).symm (flatMapOverVertexEquiv X Y f))).1 = fst _ _ ≫ f.left := by
  have h := flatMapOverEquiv_vertex f
  change (β_ X.left (flat.obj (Δ[0] : SSet.{u}))).inv ≫ _ ≫ 𝟙 _ = _ at h
  rw [Category.comp_id] at h
  apply (cancel_epi (β_ X.left (flat.obj (Δ[0] : SSet.{u}))).inv).1
  rw [h, braiding_inv_fst_assoc]

private theorem flatMapOverVertexEquiv_precomp (f : X ⟶ Y) (g : Y ⟶ Z) :
    flatMapOverVertexEquiv Y Z g ≫ flatMapOverPrecomp f Z = flatMapOverVertexEquiv X Z (f ≫ g) := by
  apply (flatMapOverEquiv (Δ[0] : SSet.{u}) X Z).injective
  apply Subtype.ext
  rw [flatMapOverEquiv_comp_precomp, flatMapOverEquiv_vertex, flatMapOverEquiv_vertex,
    whiskerLeft_snd_assoc, Over.comp_left]

private theorem flatMapOverVertexEquiv_postcomp (f : X ⟶ Y) (g : Y ⟶ Z) :
    flatMapOverVertexEquiv X Y f ≫ (markedMapOverPostcomp X g).hom = flatMapOverVertexEquiv X Z (f ≫ g) := by
  apply (flatHomEquiv (Δ[0] : SSet.{u}) (markedMapOver X Z)).symm.injective
  have h : (flatHomEquiv (Δ[0] : SSet.{u}) (markedMapOver X Z)).symm
      (flatMapOverVertexEquiv X Y f ≫ (markedMapOverPostcomp X g).hom) =
      (flatHomEquiv Δ[0] _).symm (flatMapOverVertexEquiv X Y f) ≫ markedMapOverPostcomp X g :=
    hom_ext rfl
  rw [h]
  apply (markedMapOverEquiv X Z _).injective
  apply Subtype.ext
  rw [markedMapOverEquiv_comp_postcomp, markedMapOverEquiv_vertex, markedMapOverEquiv_vertex,
    Over.comp_left, Category.assoc]

private theorem stronglyHomotopic_postcomp {f g : X ⟶ Y} (h : StronglyHomotopic f g) (k : Y ⟶ Z) :
    StronglyHomotopic (f ≫ k) (g ≫ k) := by
  obtain ⟨a, hx, hy⟩ := (stronglyHomotopic_iff_coherentIso _ _).1 h
  exact (stronglyHomotopic_iff_coherentIso _ _).2
    ⟨a ≫ (markedMapOverPostcomp X k).hom,
      by rw [← Category.assoc, hx, flatMapOverVertexEquiv_postcomp],
      by rw [← Category.assoc, hy, flatMapOverVertexEquiv_postcomp]⟩

private theorem stronglyHomotopic_precomp (k : X ⟶ Y) {f g : Y ⟶ Z} (h : StronglyHomotopic f g) :
    StronglyHomotopic (k ≫ f) (k ≫ g) := by
  obtain ⟨a, hx, hy⟩ := (stronglyHomotopic_iff_coherentIso _ _).1 h
  exact (stronglyHomotopic_iff_coherentIso _ _).2
    ⟨a ≫ flatMapOverPrecomp k Z,
      by rw [← Category.assoc, hx, flatMapOverVertexEquiv_precomp],
      by rw [← Category.assoc, hy, flatMapOverVertexEquiv_precomp]⟩

/-- If a chosen strong left inverse itself has a strong left inverse, then
the first chosen inverse also gives the other strong homotopy. The target
flat mapping object is a quasicategory for a naturally marked Cartesian
fibration. This is the final composition step in HTT Proposition 3.1.3.5. -/
theorem stronglyHomotopic_right_of_successive_leftInverses
    [(flatMapOver Y Y : SSet.{u}).Quasicategory]
    {f : X ⟶ Y} {r : Y ⟶ X} {s : X ⟶ Y}
    (hLeft : StronglyHomotopic (f ≫ r) (𝟙 X))
    (hNext : StronglyHomotopic (r ≫ s) (𝟙 Y)) :
    StronglyHomotopic (r ≫ f) (𝟙 Y) := by
  have hToComposite : StronglyHomotopic ((r ≫ f) ≫ (r ≫ s)) (r ≫ f) := by
    simpa only [Category.comp_id] using stronglyHomotopic_precomp (r ≫ f) hNext
  have hToNext : StronglyHomotopic ((r ≫ f) ≫ (r ≫ s)) (r ≫ s) := by
    simpa only [Category.assoc, Category.id_comp] using
      stronglyHomotopic_postcomp (stronglyHomotopic_precomp r hLeft) s
  obtain ⟨eToComposite⟩ := (stronglyHomotopic_iff_isomorphic_vertices _ _).1 hToComposite
  obtain ⟨eToNext⟩ := (stronglyHomotopic_iff_isomorphic_vertices _ _).1 hToNext
  obtain ⟨eToId⟩ := (stronglyHomotopic_iff_isomorphic_vertices _ _).1 hNext
  exact (stronglyHomotopic_iff_isomorphic_vertices _ _).2 ⟨eToComposite.symm ≪≫ eToNext ≪≫ eToId⟩

private noncomputable abbrev vertexObject (f : X ⟶ Y) : (flatMapOver X Y : SSet.{u}).HomotopyCategory :=
  HomotopyCategory.mk (SSet.yonedaEquiv (flatMapOverVertexEquiv X Y f))

private theorem mapHomotopyCategory_precomp_obj (f : X ⟶ Y) (g : Y ⟶ Z) :
    (mapHomotopyCategory (flatMapOverPrecomp f Z)).obj (vertexObject g) = vertexObject (f ≫ g) := by
  change HomotopyCategory.mk ((flatMapOverPrecomp f Z).app (op ⦋0⦌)
    (SSet.yonedaEquiv (flatMapOverVertexEquiv Y Z g))) = _
  rw [← SSet.yonedaEquiv_comp, flatMapOverVertexEquiv_precomp]

/-- A Cartesian equivalence between naturally marked Cartesian fibrations has a strong
homotopy inverse in the marked slice. -/
theorem exists_strongInverse_of_isCartesianEquivalence {A B : SSet.{u}}
    {p : A ⟶ S} {q : B ⟶ S} (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    {f : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hq) q}
    (h : IsCartesianEquivalence f) :
    ∃ r : MarkedSSetOver.mk (natural q hq) q ⟶ MarkedSSetOver.mk (natural p hp) p,
      StronglyHomotopic (f ≫ r) (𝟙 _) ∧ StronglyHomotopic (r ≫ f) (𝟙 _) := by
  let A' := MarkedSSetOver.mk (natural p hp) p
  let B' := MarkedSSetOver.mk (natural q hq) q
  let : (flatMapOver B' A' : SSet.{u}).Quasicategory := quasicategory_flatMapOver_natural B' hp
  let : (flatMapOver A' A' : SSet.{u}).Quasicategory := quasicategory_flatMapOver_natural A' hp
  let : (flatMapOver B' B' : SSet.{u}).Quasicategory := quasicategory_flatMapOver_natural B' hq
  let : (flatMapOver A' B' : SSet.{u}).Quasicategory := quasicategory_flatMapOver_natural A' hq
  let F := mapHomotopyCategory (flatMapOverPrecomp f A')
  let G := mapHomotopyCategory (flatMapOverPrecomp f B')
  have hA : SSet.categoricalEquivalences (flatMapOverPrecomp f A') :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 (h p hp)
  have hB : SSet.categoricalEquivalences (flatMapOverPrecomp f B') :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 (h q hq)
  let : F.IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences hA
  let : G.IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences hB
  obtain ⟨a, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := F) (vertexObject (𝟙 A'))
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective a
  let r : B' ⟶ A' := (flatMapOverVertexEquiv B' A').symm (SSet.yonedaEquiv.symm x)
  have hr : vertexObject r = HomotopyCategory.objEquiv.symm x := by
    change HomotopyCategory.mk (SSet.yonedaEquiv (flatMapOverVertexEquiv B' A' r)) = _
    rw [show flatMapOverVertexEquiv B' A' r = SSet.yonedaEquiv.symm x from Equiv.apply_symm_apply _ _]
    rw [Equiv.apply_symm_apply]
    rfl
  have hLeft : StronglyHomotopic (f ≫ r) (𝟙 A') := by
    apply (stronglyHomotopic_iff_isomorphic_vertices _ _).2
    change Nonempty (vertexObject (f ≫ r) ≅ vertexObject (𝟙 A'))
    change F.obj (HomotopyCategory.objEquiv.symm x) ≅ vertexObject (𝟙 A') at e
    rw [← hr, show F.obj (vertexObject r) = vertexObject (f ≫ r) from mapHomotopyCategory_precomp_obj f r] at e
    exact ⟨e⟩
  refine ⟨r, hLeft, (stronglyHomotopic_iff_isomorphic_vertices _ _).2 ?_⟩
  have hPost := stronglyHomotopic_postcomp hLeft f
  have hTarget : StronglyHomotopic (f ≫ (r ≫ f)) (f ≫ 𝟙 B') := by
    change StronglyHomotopic ((f ≫ r) ≫ f) (𝟙 A' ≫ f) at hPost
    rw [Category.assoc, Category.id_comp] at hPost
    rw [Category.comp_id]
    exact hPost
  obtain ⟨e'⟩ := (stronglyHomotopic_iff_isomorphic_vertices _ _).1 hTarget
  change vertexObject (f ≫ (r ≫ f)) ≅ vertexObject (f ≫ 𝟙 B') at e'
  have hSrc : G.obj (vertexObject (r ≫ f)) = vertexObject (f ≫ (r ≫ f)) :=
    mapHomotopyCategory_precomp_obj f (r ≫ f)
  have hDst : G.obj (vertexObject (𝟙 B')) = vertexObject (f ≫ 𝟙 B') :=
    mapHomotopyCategory_precomp_obj f (𝟙 B')
  exact ⟨G.preimageIso (eqToIso hSrc ≪≫ e' ≪≫ eqToIso hDst.symm)⟩


private def constToFlat (N : MarkedSSet.{u}) {K : SSet.{u}} (v : K _⦋0⦌) : N ⟶ flat.obj K where
  hom := SSet.const v
  map_mem := by
    intro e _
    rw [SSet.comp_const]
    exact (flat.obj K).const_mem v

private noncomputable def precompAlong {K : SSet.{u}} (a : K ⟶ (flatMapOver X Y : SSet.{u}))
    (Z : MarkedSSetOver S) : markedMapOver Y Z ⊗ flat.obj K ⟶ markedMapOver X Z :=
  lift (snd _ _ ≫ (flatHomEquiv K _).symm a) (fst _ _) ≫ markedMapOverComp X Y Z

private theorem precompAlong_vertex {K : SSet.{u}} (a : K ⟶ (flatMapOver X Y : SSet.{u}))
    (Z : MarkedSSetOver S) (v : K _⦋0⦌) (f : X ⟶ Y)
    (h : SSet.const v ≫ a = flatMapOverVertexEquiv X Y f) :
    lift (𝟙 _) (constToFlat (markedMapOver Y Z) v) ≫ precompAlong a Z = markedMapOverPrecomp f Z := by
  let N := markedMapOver Y Z
  let c := constToFlat N v
  let b := (flatHomEquiv K (markedMapOver X Y)).symm a
  let pt := isTerminalFlatStdSimplexZero.from N
  let fpt := (flatHomEquiv (Δ[0] : SSet.{u}) (markedMapOver X Y)).symm (flatMapOverVertexEquiv X Y f)
  have hc : c ≫ b = pt ≫ fpt := by
    apply hom_ext
    change SSet.const v ≫ a = pt.hom ≫ flatMapOverVertexEquiv X Y f
    calc
      _ = pt.hom ≫ ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ K) ≫ a) := by
        rw [← Category.assoc, SSet.comp_const]
      _ = _ := by rw [h]
  have hPair : lift (𝟙 N) c ≫ lift (snd N (flat.obj K) ≫ b) (fst N (flat.obj K)) =
      lift (pt ≫ fpt) (𝟙 N) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_snd_assoc, hc, lift_fst]
    · rw [Category.assoc, lift_snd, lift_fst, lift_snd]
  have hFamily : (markedMapOverEquiv X Y N (pt ≫ fpt)).1 = fst _ _ ≫ f.left := by
    have ht : (markedMapOverEquiv X Y _ fpt).1 = fst _ _ ≫ f.left := markedMapOverEquiv_vertex f
    rw [markedMapOverEquiv_comp, ht, whiskerLeft_fst_assoc]
  change lift (𝟙 N) c ≫ lift (snd _ _ ≫ b) (fst _ _) ≫ markedMapOverComp X Y Z = _
  rw [← Category.assoc, hPair]
  apply (markedMapOverEquiv X Z N).injective
  apply Subtype.ext
  have hPrecomp := markedMapOverEquiv_comp_precomp f Z (𝟙 N)
  rw [Category.id_comp] at hPrecomp
  have hLift : lift (fst X.left N ≫ f.left) (snd X.left N) = f.left ▷ N := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, whiskerRight_fst]
    · rw [lift_snd, whiskerRight_snd]
  rw [markedMapOverEquiv_comp_families, hPrecomp, hFamily, hLift]

private theorem functionSpaceIsoClass_precomp_eq_of_stronglyHomotopic {f g : X ⟶ Y}
    (h : StronglyHomotopic f g) (Z : MarkedSSetOver S) [(flatMapOver X Z : SSet.{u}).Quasicategory] :
    functionSpaceIsoClass (flatMapOverPrecomp f Z) =
      functionSpaceIsoClass (flatMapOverPrecomp g Z) := by
  obtain ⟨a, h₀, h₁⟩ := (stronglyHomotopic_iff_coherentIso _ _).1 h
  apply LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder (precompAlong a Z).hom
  · have e := congrArg Hom.hom (precompAlong_vertex a Z coherentIso.x₀ f h₀)
    simp only [comp_hom, lift_hom, id_hom, constToFlat] at e
    exact e
  · have e := congrArg Hom.hom (precompAlong_vertex a Z coherentIso.x₁ g h₁)
    simp only [comp_hom, lift_hom, id_hom, constToFlat] at e
    exact e

/-- A strong homotopy inverse in the marked slice gives categorical equivalences of the
actual flat mapping spaces into naturally marked Cartesian fibrations. -/
theorem isCartesianEquivalence_of_strongInverse (f : X ⟶ Y) (r : Y ⟶ X)
    (hX : StronglyHomotopic (f ≫ r) (𝟙 X)) (hY : StronglyHomotopic (r ≫ f) (𝟙 Y)) :
    IsCartesianEquivalence f := by
  intro T p hp
  let Z := MarkedSSetOver.mk (natural p hp) p
  let : (flatMapOver X Z : SSet.{u}).Quasicategory := quasicategory_flatMapOver_natural X hp
  let : (flatMapOver Y Z : SSet.{u}).Quasicategory := quasicategory_flatMapOver_natural Y hp
  apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
  apply (categoricalEquivalences_iff_exists_inverse _).2
  refine ⟨flatMapOverPrecomp r Z, ?_, ?_⟩
  · have h := functionSpaceIsoClass_precomp_eq_of_stronglyHomotopic hY Z
    change functionSpaceIsoClass ((markedMapOverPrecomp (r ≫ f) Z).hom) =
      functionSpaceIsoClass ((markedMapOverPrecomp (𝟙 Y) Z).hom) at h
    simpa only [markedMapOverPrecomp_comp, markedMapOverPrecomp_id, comp_hom, id_hom] using h
  · have h := functionSpaceIsoClass_precomp_eq_of_stronglyHomotopic hX Z
    change functionSpaceIsoClass ((markedMapOverPrecomp (f ≫ r) Z).hom) =
      functionSpaceIsoClass ((markedMapOverPrecomp (𝟙 X) Z).hom) at h
    simpa only [markedMapOverPrecomp_comp, markedMapOverPrecomp_id, comp_hom, id_hom] using h

/-- HTT Proposition 3.1.3.5, clauses (1) and (2). A map between naturally marked Cartesian
fibrations over an arbitrary simplicial base is a Cartesian equivalence exactly when it
has a marked inverse up to strong homotopy over the same base. -/
theorem isCartesianEquivalence_iff_exists_strongInverse {A B : SSet.{u}}
    {p : A ⟶ S} {q : B ⟶ S} (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (f : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hq) q) :
    IsCartesianEquivalence f ↔
      ∃ r : MarkedSSetOver.mk (natural q hq) q ⟶ MarkedSSetOver.mk (natural p hp) p,
        StronglyHomotopic (f ≫ r) (𝟙 _) ∧ StronglyHomotopic (r ≫ f) (𝟙 _) :=
  ⟨exists_strongInverse_of_isCartesianEquivalence hp hq, fun ⟨r, hX, hY⟩ ↦
    isCartesianEquivalence_of_strongInverse f r hX hY⟩

end HigherToposTheory.MarkedSSet

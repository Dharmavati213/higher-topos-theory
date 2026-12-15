module

public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import Mathlib.AlgebraicTopology.SimplicialSet.Op

/-!
# Presheaf ∞-categories

[HTT §5.1.0](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=333)
(April 9, 2017, printed p. 315, PDF p. 333) opens the study of presheaves with
values in the ∞-category of spaces of §1.2.16.

* Definition 5.1.0.1. For a simplicial set `S`, `presheaves S` is the functor
  simplicial set of Notation 1.2.7.2 (`functorSimplicialSet`, Mathlib's
  internal hom) from the opposite of `S` to `spaces`. By Proposition
  1.2.7.3 (1) it is a quasicategory (`presheaves.quasicategory`). Its vertices
  are the maps from the lifted opposite of `S` to `spaces`
  (`presheaves.vertexEquiv`).
  Composing the unique map to `Δ[0]` with the vertex of a Kan complex `X` gives
  the constant presheaf at `X` (`presheaves.const`).
* Remark 5.1.0.2. For a quasicategory `C`, the `C`-valued presheaves on `S` are
  the vertices of `presheavesWith C S`, the functor simplicial set from the
  opposite of `S` to `C`. It is again a quasicategory
  (`presheavesWith.quasicategory`). Following the source, the word presheaf
  without a qualifier means a presheaf of spaces, and indeed `presheaves S` is
  `presheavesWith spaces S` by definition (`presheaves_eq_presheavesWith`).
  This terminological convention has no further formal content.

The opposite of a simplicial set is Mathlib's `S.op`, the image of `S` under
`SSet.opFunctor`. It has the same simplices as `S`, and its `i`-th face and
degeneracy in degree `n` are the `(n - i)`-th ones of `S` (`SSet.op_δ`,
`SSet.op_σ`), as in HTT §1.2.1.

## Universes

Following the reading of §1.2.15 in Remark 1.2.16.4, a small simplicial set
`S` lies in `SSet.{u}`, while the ∞-category `spaces.{u}` of small spaces lies
in `SSet.{u + 1}`. Mathlib's internal hom only relates simplicial sets in a
single universe. So `presheaves S` first transports the opposite of `S` to
`SSet.{u + 1}` along `SSet.uliftFunctor.{u + 1, u}`, which wraps every set of
simplices in `ULift` and keeps the faces and degeneracies. Lifting and passing
to the opposite commute by definition. The result `presheaves S` lies in
`SSet.{u + 1}`, the universe of `spaces.{u}`. The universe of the values
follows that of `S`: for `S : SSet.{u + 1}`, `presheaves S` takes values in
`spaces.{u + 1} = largeSpaces.{u}`, which is P̂(S), while HTT's P(S) with
small-space values is `presheavesWith.{u + 1, u + 1} spaces.{u} S`.

More generally `presheavesWith C S` takes `S` in `SSet.{u}` and `C` in
`SSet.{max u v}` and lifts the opposite of `S` along `SSet.uliftFunctor.{v, u}`.
Lean cannot always solve for `v`, so it may have to be given explicitly, as in
`presheavesWith.{u + 1} spaces.{u} S`. A simplicial set `S` in `SSet.{u + 1}`,
for instance a large one, also has a quasicategory of presheaves of small
spaces, namely `presheavesWith.{u + 1, u + 1} spaces.{u} S`. When `C` and `S`
lie in the same universe, the lift by `ULift` is not the identity on the nose,
but `presheavesWithIsoFunctorSimplicialSet` identifies `presheavesWith C S` with
the functor simplicial set from `S.op` to `C` itself.

## The point

The lifted opposite of `Δ[0]` is terminal (`isTerminalUliftOpPoint`). Since
the internal hom out of the monoidal unit is naturally isomorphic to the
identity, `presheaves Δ[0]` is isomorphic to `spaces` (`presheaves.pointIso`).
On vertices the isomorphism evaluates a presheaf on the unique vertex
(`presheaves.pointIso_hom_app`, `presheaves.pointVertexEquiv`), and it sends
the constant presheaf at a Kan complex `X` to `X` itself
(`presheaves.pointVertexEquiv_const`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open scoped Simplicial

universe v u

namespace HigherToposTheory

/-- HTT Definition 5.1.0.1: the ∞-category `P(S)` of presheaves on a simplicial
set `S`. It is the functor simplicial set from the opposite of `S` to the
∞-category `spaces.{u}` of small spaces. Since `spaces.{u}` lies in
`SSet.{u + 1}`, the opposite of `S` is first lifted from `SSet.{u}` to
`SSet.{u + 1}` along `SSet.uliftFunctor`. The value universe follows the
universe of `S`: for `S : SSet.{u + 1}`, `presheaves S` takes values in
`spaces.{u + 1} = largeSpaces.{u}`, which is P̂(S), while HTT's P(S) with
small-space values is `presheavesWith.{u + 1, u + 1} spaces.{u} S`. -/
def presheaves (S : SSet.{u}) : SSet.{u + 1} :=
  functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj S.op) spaces.{u}

namespace presheaves

/-- The presheaves on any simplicial set form a quasicategory, by HTT
Proposition 1.2.7.3 (1) and Remark 1.2.16.2. -/
instance quasicategory (S : SSet.{u}) : (presheaves S).Quasicategory :=
  functorSimplicialSet_quasicategory _ _

/-- A presheaf on `S`, that is a vertex of `presheaves S`, is a map from the
lifted opposite of `S` to `spaces`. -/
noncomputable def vertexEquiv (S : SSet.{u}) :
    (presheaves S) _⦋0⦌ ≃ ((SSet.uliftFunctor.{u + 1, u}).obj S.op ⟶ spaces.{u}) :=
  functorSimplicialSetVertexEquiv _ _

/-- The constant presheaf on `S` at a Kan complex `X`: the unique map from the
opposite of `S` to `Δ[0]`, followed by the vertex of `spaces` given by `X`. -/
noncomputable def const (S : SSet.{u}) (X : KanCat.{u}) : (presheaves S) _⦋0⦌ :=
  (vertexEquiv S).symm
    (SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.yonedaEquiv.symm (spaces.ofKan X))

/-- The constant presheaf at `X` is the constant map at the vertex `X` of
`spaces`. -/
@[simp]
theorem vertexEquiv_const (S : SSet.{u}) (X : KanCat.{u}) :
    vertexEquiv S (const S X) = SSet.const (spaces.ofKan X) := by
  simp [const]

end presheaves

/-- HTT Remark 5.1.0.2: the ∞-category of `C`-valued presheaves on a simplicial
set `S`, the functor simplicial set from the opposite of `S` to `C`. The
opposite of `S` is lifted along `SSet.uliftFunctor` to the universe of `C`,
which must contain the universe of `S`. An unqualified presheaf is a presheaf
of spaces: `presheaves S` is `presheavesWith spaces S`. -/
def presheavesWith (C : SSet.{max u v}) (S : SSet.{u}) : SSet.{max u v} :=
  functorSimplicialSet ((SSet.uliftFunctor.{v, u}).obj S.op) C

/-- HTT Remark 5.1.0.2: for a quasicategory `C`, the `C`-valued presheaves form a
quasicategory, by HTT Proposition 1.2.7.3 (1). -/
instance presheavesWith.quasicategory (C : SSet.{max u v}) [C.Quasicategory]
    (S : SSet.{u}) : (presheavesWith C S).Quasicategory :=
  functorSimplicialSet_quasicategory _ _

/-- HTT Remark 5.1.0.2: presheaves are the `spaces`-valued presheaves. -/
theorem presheaves_eq_presheavesWith (S : SSet.{u}) :
    presheaves S = presheavesWith.{u + 1} spaces.{u} S :=
  rfl

/-- Lifting a simplicial set along `SSet.uliftFunctor` to its own universe
gives an isomorphic simplicial set. -/
def uliftFunctorSelfIso (X : SSet.{u}) : (SSet.uliftFunctor.{u, u}).obj X ≅ X :=
  NatIso.ofComponents (fun _ ↦ Equiv.ulift.toIso) fun _ ↦ rfl

/-- When `C` and `S` lie in the same universe, the `C`-valued presheaves on `S`
are the functor simplicial set from `S.op` to `C`, without a lift. -/
noncomputable def presheavesWithIsoFunctorSimplicialSet (C S : SSet.{u}) :
    presheavesWith.{u, u} C S ≅ functorSimplicialSet S.op C :=
  (internalHom.mapIso (uliftFunctorSelfIso S.op).symm.op).app C

/-! ### Presheaves on the point -/

/-- The lift of the opposite of `Δ[0]` is a terminal simplicial set. -/
def isTerminalUliftOpPoint : IsTerminal ((SSet.uliftFunctor.{v, u}).obj (Δ[0] : SSet.{u}).op) :=
  IsTerminal.ofUniqueHom
    (fun _ ↦ SSet.const (ULift.up (SSet.opObjEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm 0))))
    (fun _ _ ↦ by
      ext n x
      apply ULift.ext
      apply SSet.opObjEquiv.injective
      exact SSet.stdSimplex.objEquiv.injective (by ext; simp))

/-- The identification of `X` with the internal hom out of the unit uncurries
to the left unitor. -/
private theorem uncurry_unitNatIso_hom_app (X : SSet.{u}) :
    uncurry ((unitNatIso (C := SSet.{u})).hom.app X) = (λ_ X).hom := by
  rw [uncurry_eq]
  exact conjugateEquiv_counit Adjunction.id (ihom.adjunction (𝟙_ SSet.{u}))
    (leftUnitorNatIso SSet.{u}).hom X

/-- Following a map into the internal hom out of the unit by the
identification with the target uncurries the map. -/
private theorem comp_unitNatIso_inv_app {X Y : SSet.{u}}
    (h : Y ⟶ (ihom (𝟙_ SSet.{u})).obj X) :
    h ≫ (unitNatIso (C := SSet.{u})).inv.app X = (λ_ Y).inv ≫ uncurry h := by
  rw [← Iso.app_inv, Iso.comp_inv_eq, Iso.app_hom]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_unitNatIso_hom_app, leftUnitor_naturality,
    Iso.hom_inv_id_assoc]

/-- The vertex of the functor simplicial set classified by `f` is the
uncurried form of `f`, restricted along `K ≅ K ⊗ Δ[0]`. -/
private theorem functorSimplicialSetVertexEquiv_yonedaEquiv (K C : SSet.{u})
    (f : Δ[0] ⟶ (ihom K).obj C) :
    functorSimplicialSetVertexEquiv K C (SSet.yonedaEquiv f) =
      (ρ_ K).inv ≫ (K ◁ (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso
        CartesianMonoidalCategory.isTerminalTensorUnit).inv) ≫ uncurry f := by
  change (((Iso.refl _ ⊗ᵢ _) ≪≫ ρ_ _).homCongr (Iso.refl _))
    (((ihom.adjunction K).homEquiv _ _).symm (SSet.yonedaEquiv.symm (SSet.yonedaEquiv f))) = _
  rw [Equiv.symm_apply_apply, Iso.homCongr_apply]
  simp [uncurry]

namespace presheaves

/-- The presheaves on `Δ[0]` are isomorphic to `spaces`: the lifted opposite
of `Δ[0]` is terminal, hence isomorphic to the monoidal unit, and the internal
hom out of the unit is isomorphic to the identity. -/
noncomputable def pointIso : presheaves (Δ[0] : SSet.{u}) ≅ spaces.{u} :=
  (internalHom.mapIso (isTerminalUliftOpPoint.{u + 1, u}.uniqueUpToIso
    CartesianMonoidalCategory.isTerminalTensorUnit).symm.op).app spaces.{u} ≪≫
      unitIsoSelf spaces.{u}

/-- The presheaves on `Δ[0]` and the Kan complexes, that is the vertices of
`spaces`, correspond by evaluating a presheaf at the unique vertex. -/
noncomputable def pointVertexEquiv : (presheaves (Δ[0] : SSet.{u})) _⦋0⦌ ≃ spaces.{u} _⦋0⦌ :=
  (vertexEquiv _).trans
    (((isTerminalUliftOpPoint.{u + 1, u}.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀).homCongr
      (Iso.refl _)).trans SSet.yonedaEquiv)

/-- The constant presheaf on `Δ[0]` at `X` corresponds to `X`. -/
@[simp]
theorem pointVertexEquiv_const (X : KanCat.{u}) :
    pointVertexEquiv (const Δ[0] X) = spaces.ofKan X := by
  simp [pointVertexEquiv, SSet.yonedaEquiv_const]

/-- On vertices, the isomorphism `pointIso` is `pointVertexEquiv`. -/
theorem pointIso_hom_app (x : (presheaves (Δ[0] : SSet.{u})) _⦋0⦌) :
    pointIso.hom.app _ x = pointVertexEquiv x := by
  let L := (SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u}).op
  obtain ⟨f, rfl⟩ := (SSet.yonedaEquiv (X := (ihom L).obj spaces.{u}) (n := ⦋0⦌)).surjective x
  let e := isTerminalUliftOpPoint.{u + 1, u}.uniqueUpToIso
    CartesianMonoidalCategory.isTerminalTensorUnit
  have h₁ : f ≫ (pre e.inv).app spaces ≫ unitNatIso.inv.app spaces =
      (λ_ Δ[0]).inv ≫ (e.inv ▷ Δ[0]) ≫ uncurry f := by
    rw [← Category.assoc, comp_unitNatIso_inv_app, uncurry_pre_app]
  change ((pre e.inv).app spaces ≫ unitNatIso.inv.app spaces).app _ (SSet.yonedaEquiv f) =
    SSet.yonedaEquiv ((isTerminalUliftOpPoint.{u + 1, u}.uniqueUpToIso
      SSet.stdSimplex.isTerminalObj₀).inv ≫
        functorSimplicialSetVertexEquiv L spaces.{u} (SSet.yonedaEquiv f) ≫ 𝟙 _)
  rw [functorSimplicialSetVertexEquiv_yonedaEquiv, ← SSet.yonedaEquiv_comp, h₁]
  congr 1
  simp only [Category.comp_id, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · exact isTerminalUliftOpPoint.{u + 1, u}.hom_ext _ _
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

end presheaves

end HigherToposTheory

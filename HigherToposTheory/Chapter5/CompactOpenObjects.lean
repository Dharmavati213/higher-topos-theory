module

public import Mathlib.CategoryTheory.Presentable.Basic
public import Mathlib.Topology.Sets.Opens
import Mathlib.CategoryTheory.Limits.Lattice

/-!
# Compact open objects

This is the ordinary categorical comparison in
[HTT Example 5.3.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=414), April 9, 2017,
printed p. 396. The covariant hom functor of an open subset preserves filtered
colimits of small ordinary diagrams exactly when the subset is compact.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace HigherToposTheory

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- In the category of a complete lattice, finite presentability agrees with
order-theoretic compactness. The small indexing categories lie in the universe
of the lattice. -/
theorem isCardinalPresentable_aleph0_iff_isCompactElement {L : Type u} [CompleteLattice L]
    (a : L) : IsCardinalPresentable a Cardinal.aleph0.{u} ↔ IsCompactElement a := by
  rw [isCompactElement_iff_le_of_directed_sSup_le]
  constructor
  · intro ha s hs hd hle
    let : IsCardinalPresentable a Cardinal.aleph0.{u} := ha
    let : Nonempty s := hs.to_subtype
    let : IsDirectedOrder s := ⟨fun x y ↦ by
      obtain ⟨z, hz, hx, hy⟩ := hd x x.property y y.property
      exact ⟨⟨z, hz⟩, hx, hy⟩⟩
    let : IsCardinalFiltered s Cardinal.aleph0.{u} :=
      (isCardinalFiltered_aleph0_iff s).2 inferInstance
    let F : s ⥤ L := (show Monotone (Subtype.val : s → L) from fun _ _ h ↦ h).functor
    have h : a ⟶ (CompleteLattice.colimitCocone F).cocone.pt := by
      apply homOfLE
      change a ≤ ⨆ x : s, (x : L)
      simpa only [sSup_eq_iSup'] using hle
    obtain ⟨x, f, -⟩ := IsCardinalPresentable.exists_hom_of_isColimit
      Cardinal.aleph0.{u} (CompleteLattice.colimitCocone F).isColimit h
    exact ⟨x, x.property, leOfHom f⟩
  · intro ha
    apply IsCardinalPresentable.mk
    intro J _ _ F c hc
    let : IsFiltered J := (isCardinalFiltered_aleph0_iff J).1 inferInstance
    let : Nonempty J := IsFiltered.nonempty
    constructor
    · intro g
      have hle : a ≤ sSup (Set.range F.obj) :=
        leOfHom (g ≫ hc.desc (CompleteLattice.colimitCocone F).cocone)
      have hdir : DirectedOn (· ≤ ·) (Set.range F.obj) := by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
        exact ⟨_, Set.mem_range_self (IsFiltered.max i j),
          leOfHom (F.map (IsFiltered.leftToMax i j)), leOfHom (F.map (IsFiltered.rightToMax i j))⟩
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := ha _ (Set.range_nonempty _) hdir hle
      exact ⟨j, homOfLE hj, Subsingleton.elim _ _⟩
    · intro j f₁ f₂ _
      exact ⟨j, 𝟙 j, Subsingleton.elim _ _⟩

/-- For the ordinary category of opens and inclusions, `Hom(U, -)` preserves
filtered colimits of small diagrams exactly when the open set `U` is compact. -/
theorem isCardinalPresentable_aleph0_opens_iff_isCompact {X : Type u} [TopologicalSpace X]
    (U : TopologicalSpace.Opens X) :
    IsCardinalPresentable U Cardinal.aleph0.{u} ↔ IsCompact (U : Set X) :=
  (isCardinalPresentable_aleph0_iff_isCompactElement U).trans
    (TopologicalSpace.Opens.isCompactElement_iff U)

end HigherToposTheory

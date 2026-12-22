module

import HigherToposTheory.Chapter7.LocalSurjectivityOnSections
import HigherToposTheory.Chapter7.SkyscraperSheaves

/-!
# Local surjectivity on sections for skyscraper sheaves

1. Let `φ : A → B` be a function and let `x` be a point of a space `X`. It induces a morphism `g`
   from the skyscraper sheaf at `x` with values `A` to the one with values `B`. The components of
   the sections of the target near `x` are the elements of `B`. Those which come from the source,
   on any neighborhood of `x`, are the values of `φ`. So if `g` is an effective epimorphism, then
   `φ` is surjective.
2. In particular the morphism for a map from a point to a set with two elements is not an effective
   epimorphism, and the component of the second element is not locally in its image. So the
   conclusion of `IsEffectiveEpimorphism.exists_restriction_mem_range` can fail for a morphism that
   is not an effective epimorphism.
3. The hypotheses on the sphere cotensor of a connective morphism can be met: there is a limit cone
   in the slice and a morphism to it from the constant cone, and with these every component of the
   sections of the cotensor is locally a constant sphere.
-/

open CategoryTheory HigherToposTheory SSet TopologicalSpace Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.LocalSurjectivityOnSections

variable {X : Type (u + 1)} [TopologicalSpace X] {A B : Type u}

/-- The morphism `g` of skyscraper sheaves is given by the function `φ`. -/
def Induces (x : X) (φ : A → B) (g : Edge (skyscraperSheaf x A) (skyscraperSheaf x B)) : Prop :=
  ∀ (V : Opens X) (hx : x ∈ V) (c : π₀ (sheafSections (skyscraperSheaf x A) V)),
    skyscraperSectionsEquiv x B V (mapπ₀ (sheafSectionsMap g V) c) ⟨hx⟩ =
      φ (skyscraperSectionsEquiv x A V c ⟨hx⟩)

/-- Every function induces a morphism of skyscraper sheaves. -/
theorem exists_induces (x : X) (φ : A → B) : ∃ g, Induces x φ g :=
  exists_edge_skyscraperSheaf (skyscraperSheaf x A) x B
    (fun V hx c ↦ φ (skyscraperSectionsEquiv x A V c ⟨hx⟩)) fun _ _ h hx c ↦
      congrArg φ (skyscraperSectionsEquiv_restriction x A h c ⟨hx⟩)

/-- If the constant section `b` is in the image of `g` near `x`, then `b` is a value of `φ`. -/
theorem mem_range_of_local {x : X} {φ : A → B} {g} (hg : Induces x φ g) (b : B)
    (h : ∃ (W : Opens X) (hW : W ≤ ⊤), x ∈ W ∧
      mapπ₀ (sheafSectionsRestriction (skyscraperSheaf x B) hW)
        ((skyscraperSectionsEquiv x B ⊤).symm fun _ ↦ b) ∈
          Set.range (mapπ₀ (sheafSectionsMap g W))) : b ∈ Set.range φ := by
  obtain ⟨W, hW, hxW, d, hd⟩ := h
  refine ⟨_, (hg W hxW d).symm.trans ?_⟩
  rw [hd, skyscraperSectionsEquiv_restriction, Equiv.apply_symm_apply]

/-- 1. An effective epimorphism of skyscraper sheaves is given by a surjective function. -/
theorem surjective_of_isEffectiveEpimorphism {x : X} {φ : A → B} {g} (hg : Induces x φ g)
    (h : IsEffectiveEpimorphism g) : Function.Surjective φ := fun b ↦
  mem_range_of_local hg b (h.exists_restriction_mem_range trivial _)

/-- 2. A morphism of skyscraper sheaves which is not an effective epimorphism, and a component of
the global sections of its target which is not in its image near the point. -/
example (x : X) : ∃ (g : Edge (skyscraperSheaf x PUnit.{u + 1})
    (skyscraperSheaf x (ULift.{u} Bool))) (c : π₀ (sheafSections (skyscraperSheaf x _) ⊤)),
      ¬ IsEffectiveEpimorphism g ∧ ¬ ∃ (W : Opens X) (hW : W ≤ ⊤), x ∈ W ∧
        mapπ₀ (sheafSectionsRestriction _ hW) c ∈ Set.range (mapπ₀ (sheafSectionsMap g W)) := by
  obtain ⟨g, hg⟩ := exists_induces x fun _ : PUnit.{u + 1} ↦ ULift.up.{u} true
  have hb : ULift.up false ∉ Set.range fun _ : PUnit.{u + 1} ↦ ULift.up.{u} true := by simp
  exact ⟨g, _, fun h ↦ hb (surjective_of_isEffectiveEpimorphism hg h _),
    fun h ↦ hb (mem_range_of_local hg _ h)⟩

/-- 3. A limit cone and a morphism to it from the constant cone exist for every connective
morphism, and the sections of the cotensor are locally constant spheres. -/
example {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} {f : Edge F G}
    (hf : IsNConnective ⊤ f) (j : ℕ) :
    ∃ (q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[j + 1] : SSet.{u + 1}) ⟶
        simplicialOvercategory (SSet.const G : (Δ[0] : SSet.{u + 1}) ⟶
          (sheavesOfSpace X spaces.{u} : SSet.{u + 1})))
      (s : Edge F ((simplicialOvercategoryProjection _).app (op ⦋0⦌)
        (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)))), IsLimitDiagram q ∧
      ∀ (V : Opens X) (x : X), x ∈ V → ∀ c : π₀ (sheafSections _ V),
        ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧ mapπ₀ (sheafSectionsRestriction _ hWV) c ∈
          Set.range (mapπ₀ (sheafSectionsMap s W)) := by
  let := quasicategory_simplicialOvercategory (SSet.const G : (Δ[0] : SSet.{u + 1}) ⟶
    (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))
  have hj : ((j : WithTop ℕ) : WithBot (WithTop ℕ)) < ⊤ :=
    WithBot.coe_lt_coe.2 (WithTop.coe_lt_top j)
  obtain ⟨q, κ, hq, hlim, hκ⟩ := (hf.hasTrivialHomotopyGroup hj).exists_isConstantConeMorphism
  exact ⟨q, _, hlim, fun V x hx c ↦
    hf.exists_restriction_mem_range_constantSpheres hj hq hlim hκ hx c⟩

end HigherToposTheory.Examples.LocalSurjectivityOnSections

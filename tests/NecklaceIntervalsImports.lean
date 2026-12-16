module

import HigherToposTheory.Chapter4.NecklaceIntervals

/-!
Narrow-import witnesses for the simplices and intervals of necklaces. Run with
`lake env lean -DwarningAsError=true tests/NecklaceIntervalsImports.lean` after building the Book.

The module alone supplies the simplices of a necklace given by maps of simplices, the intervals
between vertices in a common bead, the factorization of maps through segments, and the
determination of maps out of a necklace by its beads. This file is itself a module, so it sees
only what the module exports.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open SimplexCategory (subinterval)
open scoped Simplicial

universe u

namespace NecklaceIntervalsImportTests
noncomputable section

example (T : NecklaceShape.{u}) (a m : ℕ) (h : a + m ≤ T.dim)
    (hb : InNecklaceBead T.beads a (a + m)) :
    necklaceInterval T a m h hb = necklaceSimplex T (subinterval a m h) (by simpa using hb) :=
  necklaceInterval_eq_necklaceSimplex a m h hb

example {T : NecklaceShape.{u}} {k : ℕ} (x : (necklaceShape T).toSSet _⦋k⦌) :
    x = necklaceSimplex T (stdSimplex.objEquiv x.1) (inNecklaceBead_objEquiv x) :=
  eq_necklaceSimplex x

example {T : NecklaceShape.{u}} {k : ℕ} (f : ⦋k⦌ ⟶ ⦋T.dim⦌)
    (h : InNecklaceBead T.beads (f.toOrderHom 0) (f.toOrderHom (Fin.last k))) (c m : ℕ)
    (hm : c + m ≤ T.dim) (hb : InNecklaceBead T.beads c (c + m))
    (hlo : c ≤ (f.toOrderHom 0 : ℕ)) (hhi : (f.toOrderHom (Fin.last k) : ℕ) ≤ c + m) :
    necklaceSimplex T f h =
      (necklaceShape T).toSSet.map (toSegment f c m hhi).op (necklaceInterval T c m hm hb) :=
  necklaceSimplex_eq_map_necklaceInterval f h c m hm hb hlo hhi

example {T : NecklaceShape.{u}} {K : SSet.{u}} {q₁ q₂ : (necklaceShape T).toSSet ⟶ K}
    (h : ∀ (c m : ℕ) (hm : c + m ≤ T.dim) (hb : InNecklaceBead T.beads c (c + m)),
      IsNecklaceJoint T.beads c → IsNecklaceJoint T.beads (c + m) → (0 < T.dim → 0 < m) →
        q₁.app _ (necklaceInterval T c m hm hb) = q₂.app _ (necklaceInterval T c m hm hb)) :
    q₁ = q₂ :=
  necklace_hom_ext h

end

end NecklaceIntervalsImportTests

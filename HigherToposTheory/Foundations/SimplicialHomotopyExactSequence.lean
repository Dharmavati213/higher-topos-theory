module

public import HigherToposTheory.Foundations.SimplicialHomotopyFibration

/-!
# The boundary map of a Kan fibration

Let `p : E ⟶ B` be a Kan fibration, `b` a vertex of `B` and `e` a vertex of `E` over `b`.
A pointed `(n+1)`-simplex `β` of `B` lifts to an `(n+1)`-simplex of `E` whose faces
`d_1, …, d_{n+1}` are at `e` (lift against the horn `Λ[n+1, 0]`); its face `d_0` then lies in
the fiber `p⁻¹(b)` and is a pointed `n`-simplex there (`BoundaryLift`, `BoundaryLift.face`).
Its class does not depend on the lift or on the homotopy class of `β`
(`BoundaryLift.mk_face_eq`), which defines the boundary map
`∂ : π_{n+1}(B, b) → π_n(p⁻¹(b), e)` (`boundaryMap`). It is a group homomorphism for
`n ≥ 1` (`boundaryMap_mul`, `boundaryMonoidHom`).
-/

@[expose] public section

universe u

open CategoryTheory Simplicial SSet HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherToposTheory

namespace SimplicialHomotopyGroup

variable {E B : SSet.{u}} {p : E ⟶ B} {b : B _⦋0⦌}

/-- The total space of a Kan fibration over a Kan complex is a Kan complex. -/
lemma kanComplex_of_fibration (p : E ⟶ B) [Fibration p] [KanComplex B] : KanComplex E := by
  rw [KanComplex.iff]
  intro n i f hf
  have hf' : horn.IsCompatible (fun j hj ↦ f j hj ≫ p) := by
    rcases n with _ | n
    · trivial
    · rw [horn.isCompatible_iff] at hf ⊢
      intro j k hj hk hjk
      rw [← Category.assoc, ← Category.assoc, hf j k hj hk hjk]
  obtain ⟨φ, hφ, -⟩ := hf.exists_lift p hf'.liftOfKanComplex
    (fun j hj ↦ (hf'.δ_liftOfKanComplex j hj).symm)
  exact ⟨φ, hφ⟩

lemma δ_comp_δ_zero_comp {X : SSet.{u}} {N : ℕ} (Ω : Δ[N + 2] ⟶ X) (k : Fin (N + 2)) :
    stdSimplex.δ k ≫ stdSimplex.δ 0 ≫ Ω = stdSimplex.δ 0 ≫ stdSimplex.δ k.succ ≫ Ω := by
  rw [← Category.assoc, ← Category.assoc, stdSimplex.δ_comp_δ (Fin.zero_le k)]
  rfl

variable (p b) in
/-- A map into `E` lying over the vertex `b`, as a map into the fiber `p⁻¹(b)`. -/
def liftFiber {Z : SSet.{u}} (f : Z ⟶ E) (hf : f ≫ p = const b) : Z ⟶ (fiber p b : SSet.{u}) :=
  Subcomplex.lift f (range_le_fiber f hf)

@[reassoc (attr := simp)]
lemma liftFiber_ι {Z : SSet.{u}} (f : Z ⟶ E) (hf : f ≫ p = const b) :
    liftFiber p b f hf ≫ (fiber p b).ι = f :=
  Subcomplex.lift_ι _ _

/-- A pointed simplex of `E` lying over `b`, as a pointed simplex of the fiber. -/
def _root_.SSet.PtSimplex.toFiber {e : E _⦋0⦌} (he : p.app _ e = b) {n : ℕ}
    (α : E.PtSimplex n e) (hα : α.map ≫ p = const b) :
    (fiber p b : SSet.{u}).PtSimplex n (fiberPt he) where
  map := liftFiber p b α.map hα
  comm := by
    rw [← cancel_mono (fiber p b).ι, Category.assoc, liftFiber_ι, α.comm]
    rfl

@[simp]
lemma _root_.SSet.PtSimplex.toFiber_map_ι {e : E _⦋0⦌} (he : p.app _ e = b) {n : ℕ}
    (α : E.PtSimplex n e) (hα : α.map ≫ p = const b) :
    (α.toFiber he hα).map ≫ (fiber p b).ι = α.map :=
  liftFiber_ι _ hα

variable (p) in
/-- A lift of a pointed `(n+1)`-simplex `β` of `B` along `p` whose faces `d_1, …, d_{n+1}` are
at the vertex `e`. Only the face `d_0` may be nondegenerate; it lies in the fiber. -/
structure BoundaryLift (e : E _⦋0⦌) {n : ℕ} (β : B.PtSimplex (n + 1) b) where
  /-- The lifted simplex. -/
  map : Δ[n + 1] ⟶ E
  comp : map ≫ p = β.map
  δ_map (j : Fin (n + 2)) (hj : j ≠ 0) : stdSimplex.δ j ≫ map = const e

namespace BoundaryLift

variable {e : E _⦋0⦌} (he : p.app _ e = b) {n : ℕ} {β : B.PtSimplex (n + 1) b}

lemma δ_zero_comp (φ : BoundaryLift p e β) : (stdSimplex.δ 0 ≫ φ.map) ≫ p = const b := by
  rw [Category.assoc, φ.comp, PtSimplex.δ_map]

/-- The face `d_0` of a boundary lift, as a pointed simplex of `E`. -/
def faceE (φ : BoundaryLift p e β) : E.PtSimplex n e where
  map := stdSimplex.δ 0 ≫ φ.map
  comm := by
    rcases n with _ | n
    · exact boundary.hom_ext₀
    · ext j : 1
      simp only [boundary.ι_ι_assoc]
      rw [δ_comp_δ_zero_comp, φ.δ_map _ (Fin.succ_ne_zero j)]
      rfl

@[simp]
lemma faceE_map (φ : BoundaryLift p e β) : φ.faceE.map = stdSimplex.δ 0 ≫ φ.map := rfl

/-- The face `d_0` of a boundary lift, as a pointed simplex of the fiber `p⁻¹(b)`. -/
def face (φ : BoundaryLift p e β) : (fiber p b : SSet.{u}).PtSimplex n (fiberPt he) :=
  φ.faceE.toFiber he φ.δ_zero_comp

@[simp]
lemma face_map_ι (φ : BoundaryLift p e β) :
    (φ.face he).map ≫ (fiber p b).ι = stdSimplex.δ 0 ≫ φ.map :=
  PtSimplex.toFiber_map_ι _ _ _

include he in
/-- Boundary lifts exist for a Kan fibration. -/
lemma nonempty [Fibration p] (β : B.PtSimplex (n + 1) b) : Nonempty (BoundaryLift p e β) := by
  let α (j : Fin (n + 2)) (_ : j ≠ 0) : Δ[n] ⟶ E := const e
  have hα : horn.IsCompatible α := by
    rcases n with _ | n
    · trivial
    · intro _ _ _ _ _
      simp [α]
  obtain ⟨φ, hφ, hφp⟩ := hα.exists_lift p β.map (fun j hj ↦ by simp [α, he])
  exact ⟨⟨φ, hφp, hφ⟩⟩

end BoundaryLift

/-- **Lifting an `(n+2)`-simplex with faces in the fiber.** Let `H` be an `(n+2)`-simplex of
`B` with `d_0 H = b`, and let `Φ j` (`j ≠ 0`) be `(n+1)`-simplices of `E` over `d_j H` whose
faces `d_1, …` are at `e`. Then there is an `(n+1)`-simplex `T` of the fiber with
`d_k T = d_0 (Φ (k+1))` for all `k`. -/
lemma exists_fiber_simplex [Fibration p] {e : E _⦋0⦌} {n : ℕ}
    (H : Δ[n + 2] ⟶ B) (hH : stdSimplex.δ 0 ≫ H = const b)
    (Φ : Fin (n + 3) → (Δ[n + 1] ⟶ E))
    (hΦ : ∀ j, j ≠ 0 → ∀ k : Fin (n + 2), k ≠ 0 → stdSimplex.δ k ≫ Φ j = const e)
    (hΦp : ∀ j, j ≠ 0 → Φ j ≫ p = stdSimplex.δ j ≫ H) :
    ∃ T : Δ[n + 1] ⟶ (fiber p b : SSet.{u}),
      ∀ k : Fin (n + 2), stdSimplex.δ k ≫ T ≫ (fiber p b).ι = stdSimplex.δ 0 ≫ Φ k.succ := by
  have hα : horn.IsCompatible (i := 0) (fun j (_ : j ≠ 0) ↦ Φ j) := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    rw [hΦ j hj _ ?_, hΦ k hk _ ?_] <;>
    · intro h
      rw [Fin.lt_def] at hjk
      simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_pred, Fin.coe_castPred] at h hj hk
      omega
  obtain ⟨Ω, hΩ, hΩp⟩ := hα.exists_lift p H (fun j hj ↦ hΦp j hj)
  refine ⟨liftFiber p b (stdSimplex.δ 0 ≫ Ω) (by rw [Category.assoc, hΩp, hH]), fun k ↦ ?_⟩
  rw [liftFiber_ι, δ_comp_δ_zero_comp, hΩ _ (Fin.succ_ne_zero k)]

@[simp]
lemma const_map_fiber_ι {e : E _⦋0⦌} (he : p.app _ e = b) {n : ℕ} :
    ((.const) : (fiber p b : SSet.{u}).PtSimplex n (fiberPt he)).map ≫ (fiber p b).ι =
      const e := by
  simp
  rfl

namespace BoundaryLift

variable {e : E _⦋0⦌} (he : p.app _ e = b) {n : ℕ}

/-- **Well-definedness of the boundary map.** Boundary lifts of homotopic pointed simplices
have homotopic faces `d_0` in the fiber. -/
lemma mk_face_eq [Fibration p] {β β' : B.PtSimplex (n + 1) b}
    (φ : BoundaryLift p e β) (φ' : BoundaryLift p e β')
    (h : β.RelStruct β' (Fin.last (n + 1))) :
    SimplicialHomotopyGroup.mk (φ.face he) = SimplicialHomotopyGroup.mk (φ'.face he) := by
  let Φ (j : Fin (n + 3)) : Δ[n + 1] ⟶ E :=
    if j = (Fin.last (n + 1)).castSucc then φ.map
    else if j = (Fin.last (n + 1)).succ then φ'.map else const e
  have hΦ : ∀ j, j ≠ 0 → ∀ k, k ≠ 0 → stdSimplex.δ k ≫ Φ j = const e := by
    intro j hj k hk
    simp only [Φ]
    split_ifs
    · exact φ.δ_map k hk
    · exact φ'.δ_map k hk
    · simp
  have hΦp : ∀ j, j ≠ 0 → Φ j ≫ p = stdSimplex.δ j ≫ h.map := by
    intro j hj
    simp only [Φ]
    split_ifs with h₁ h₂
    · rw [h₁, φ.comp, h.δ_castSucc_map]
    · rw [h₂, φ'.comp, h.δ_succ_map]
    · rw [const_comp, he, h.δ_map_of_lt j]
      rw [Fin.lt_def]
      have := j.isLt
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_last, Fin.val_succ] at h₁ h₂ ⊢
      omega
  obtain ⟨T, hT⟩ := exists_fiber_simplex (p := p) (e := e) h.map
    (h.δ_map_of_lt 0 (by simp [Fin.lt_def])) Φ hΦ hΦp
  apply mk_eq_mk_of_relStruct
  exact
    { map := T
      δ_castSucc_map := by
        rw [← cancel_mono (fiber p b).ι, Category.assoc, hT, face_map_ι]
        simp [Φ, Fin.ext_iff]
      δ_succ_map := by
        rw [← cancel_mono (fiber p b).ι, Category.assoc, hT, face_map_ι]
        simp [Φ, Fin.ext_iff]
      δ_map_of_lt j hj := by
        rw [← cancel_mono (fiber p b).ι, Category.assoc, hT]
        rw [Fin.lt_def] at hj
        simp only [Fin.val_castSucc, Fin.val_last] at hj
        simp [Φ, Fin.ext_iff, show (j : ℕ) ≠ n by omega, show (j : ℕ) ≠ n + 1 by omega]
        rfl
      δ_map_of_gt j hj := by
        rw [Fin.lt_def] at hj
        have := j.isLt
        simp at hj
        omega }

end BoundaryLift

section BoundaryMap

variable [Fibration p] {e : E _⦋0⦌} (he : p.app _ e = b) {n : ℕ}

/-- **The boundary map** `∂ : π_{n+1}(B, b) → π_n(p⁻¹(b), e)` of a Kan fibration `p`: the class
of a pointed simplex `β` goes to the class of the face `d_0` of any lift of `β` whose other
faces are at `e`. -/
noncomputable def boundaryMap :
    SimplicialHomotopyGroup B (n + 1) b →
      SimplicialHomotopyGroup (fiber p b : SSet.{u}) n (fiberPt he) :=
  Quot.lift (fun β ↦ mk ((BoundaryLift.nonempty he β).some.face he))
    (fun _ _ ⟨h⟩ ↦ BoundaryLift.mk_face_eq he _ _ h)

/-- The boundary map can be computed with any boundary lift. -/
lemma boundaryMap_mk {β : B.PtSimplex (n + 1) b} (φ : BoundaryLift p e β) :
    boundaryMap he (mk β) = mk (φ.face he) :=
  BoundaryLift.mk_face_eq he _ _ (PtSimplex.RelStruct.refl β _)

/-- The boundary map is a homomorphism (for `n ≥ 1`). -/
lemma boundaryMap_mul [KanComplex B] {m : ℕ} (g g' : SimplicialHomotopyGroup B (m + 2) b) :
    boundaryMap he (g * g') = boundaryMap he g * boundaryMap he g' := by
  induction g using induction_on with | h β => ?_
  induction g' using induction_on with | h β' => ?_
  obtain ⟨φ⟩ := BoundaryLift.nonempty (p := p) he (e := e) β
  obtain ⟨φ'⟩ := BoundaryLift.nonempty (p := p) he (e := e) β'
  set γ := mulSimplex β β' (Fin.last (m + 1))
  have h : PtSimplex.MulStruct β β' γ (Fin.last (m + 1)) := mulStruct β β' _
  obtain ⟨ψ⟩ := BoundaryLift.nonempty (p := p) he (e := e) γ
  rw [mk_mul_mk, boundaryMap_mk he φ, boundaryMap_mk he φ', boundaryMap_mk he ψ]
  let Φ (j : Fin (m + 4)) : Δ[m + 2] ⟶ E :=
    if j = (Fin.last (m + 1)).castSucc.castSucc then φ'.map
    else if j = (Fin.last (m + 1)).castSucc.succ then ψ.map
    else if j = (Fin.last (m + 1)).succ.succ then φ.map else const e
  have hΦ : ∀ j, j ≠ 0 → ∀ k, k ≠ 0 → stdSimplex.δ k ≫ Φ j = const e := by
    intro j hj k hk
    simp only [Φ]
    split_ifs
    · exact φ'.δ_map k hk
    · exact ψ.δ_map k hk
    · exact φ.δ_map k hk
    · simp
  have hΦp : ∀ j, j ≠ 0 → Φ j ≫ p = stdSimplex.δ j ≫ h.map := by
    intro j hj
    simp only [Φ]
    split_ifs with h₁ h₂ h₃
    · rw [h₁, φ'.comp, h.δ_castSucc_castSucc_map]
    · rw [h₂, ψ.comp, h.δ_succ_castSucc_map]
    · rw [h₃, φ.comp, h.δ_succ_succ_map]
    · rw [const_comp, he, h.δ_map_of_lt j]
      rw [Fin.lt_def]
      have := j.isLt
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_last, Fin.val_succ] at h₁ h₂ h₃ ⊢
      omega
  obtain ⟨T, hT⟩ := exists_fiber_simplex (p := p) (e := e) (n := m + 1) h.map
    (h.δ_map_of_lt 0 (by simp [Fin.lt_def])) Φ hΦ hΦp
  symm
  apply mk_mul_mk_of_mulStruct
  exact
    { map := T
      δ_castSucc_castSucc_map := by
        rw [← cancel_mono (fiber p b).ι, Category.assoc, hT, BoundaryLift.face_map_ι]
        simp [Φ, Fin.ext_iff]
      δ_succ_castSucc_map := by
        rw [← cancel_mono (fiber p b).ι, Category.assoc, hT, BoundaryLift.face_map_ι]
        simp [Φ, Fin.ext_iff]
      δ_succ_succ_map := by
        rw [← cancel_mono (fiber p b).ι, Category.assoc, hT, BoundaryLift.face_map_ι]
        simp [Φ, Fin.ext_iff]
      δ_map_of_lt j hj := by
        rw [← cancel_mono (fiber p b).ι, Category.assoc, hT]
        rw [Fin.lt_def] at hj
        simp only [Fin.val_castSucc, Fin.val_last] at hj
        simp [Φ, Fin.ext_iff, show (j : ℕ) ≠ m by omega, show (j : ℕ) ≠ m + 1 by omega,
          show (j : ℕ) ≠ m + 2 by omega]
        rfl
      δ_map_of_gt j hj := by
        rw [Fin.lt_def] at hj
        have := j.isLt
        simp at hj
        omega }

/-- The boundary map `π_{m+2}(B, b) → π_{m+1}(p⁻¹(b), e)` as a group homomorphism. -/
noncomputable def boundaryMonoidHom [KanComplex B] {m : ℕ} :
    SimplicialHomotopyGroup B (m + 2) b →*
      SimplicialHomotopyGroup (fiber p b : SSet.{u}) (m + 1) (fiberPt he) :=
  MonoidHom.mk' (boundaryMap he) (boundaryMap_mul he)

@[simp]
lemma boundaryMonoidHom_apply [KanComplex B] {m : ℕ} (g : SimplicialHomotopyGroup B (m + 2) b) :
    boundaryMonoidHom he g = boundaryMap he g := rfl

end BoundaryMap

end SimplicialHomotopyGroup

end HigherToposTheory

module

public import HigherToposTheory.Chapter5.EnrichedProductReflection
public import HigherToposTheory.Chapter5.FiniteSimplexSubsetContractibility
import all HigherToposTheory.Chapter5.EnrichedProductReflection
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter4.SimplexPullbackWeakEquivalence
import all HigherToposTheory.Chapter5.FiniteSimplexSubsetContractibility
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# The comparison of the original product extensions

[HTT Lemma 5.5.9.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=537).
The nonempty surjective envelope preserves the set of images of the coordinates
in the terminal value. Appending ignored terminal coordinates acts on the
restricted coend by finite sets of labels. Two restricted simplices have the
same full image exactly when a common enlargement makes them equal.

Over each standard simplex of the full coend, lift the simplex to obtain a
section of the strict pullback. Finite sets of labels that equalize the
identity and the section composite form an upward-closed family over the
strict pullback. Lemma 5.5.9.13 makes its projection a weak equivalence.
Interpolation in the terminal value then identifies the identity and the
section composite in the Kan homotopy category.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.EnrichedCategory Opposite
open scoped Classical Simplicial MonoidalCategory SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.EnrichedProductReflection

variable {C : SmallSimplicialCategory.{u}}

namespace Products

/-- The chosen empty product in the original category. -/
abbrev terminalFamily : Family C := ⟨0, Fin.elim0⟩

/-- The actual chosen terminal object, in the original variance. -/
abbrev terminalObj (P : Products C) : C := P.obj terminalFamily

/-- The opposite of the unique map to the chosen terminal object. -/
abbrev fromTerminal (P : Products C) (x : C) (n : SimplexCategoryᵒᵖ) :
    H P.terminalObj x n :=
  P.desc (fun i ↦ i.elim0)

theorem fromTerminal_unique (P : Products C) (x : C) (n : SimplexCategoryᵒᵖ)
    (f : H P.terminalObj x n) : f = P.fromTerminal x n :=
  P.hom_ext fun i ↦ i.elim0

end Products

namespace Diagram

open SimplicialPresheafDiagram
open CategoryTheory.CartesianMonoidalCategory

set_option backward.isDefEq.respectTransparency false

variable (P : Products C) (F : SimplicialPresheafDiagram C)

abbrev terminalValue := F.presheaf.value P.terminalObj

/-- The images of the coordinates of a nonempty representative in the actual
terminal value. -/
def tupleSupport {n : SimplexCategoryᵒᵖ} (X : Family.NonemptyFamily C)
    (v : ∀ i, (F.presheaf.value (X.val.obj i)).obj n) :
    (finiteSimplexSubsets (terminalValue P F)).obj n := by
  classical
  exact ⟨Finset.univ.image (fun i ↦ act F (P.fromTerminal (X.val.obj i) n) (v i)),
    Finset.image_nonempty.mpr (Finset.univ_nonempty_iff.mpr ⟨⟨0, X.property⟩⟩)⟩

theorem mem_tupleSupport {n : SimplexCategoryᵒᵖ} (X : Family.NonemptyFamily C)
    (v : ∀ i, (F.presheaf.value (X.val.obj i)).obj n) (s : (terminalValue P F).obj n) :
    s ∈ (tupleSupport P F X v).val ↔ ∃ i, act F (P.fromTerminal (X.val.obj i) n) (v i) = s := by
  classical
  simp [tupleSupport]

theorem tupleSupport_balance {n : SimplexCategoryᵒᵖ} {X Y : Family.NonemptyFamily C}
    (f : Family.SurjArrow X Y n) (v : ∀ i, (F.presheaf.value (Y.val.obj i)).obj n) :
    tupleSupport P F X (act (EPlus F) f.val v) = tupleSupport P F Y v := by
  apply Subtype.ext
  ext s
  simp only [mem_tupleSupport, EPlus_act_tuple, ← act_comp,
    P.fromTerminal_unique _ _ (comp (P.fromTerminal _ _) (f.val.hom _))]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨f.val.index i, hi⟩, fun ⟨j, hj⟩ ↦ by
    obtain ⟨i, rfl⟩ := f.property j
    exact ⟨i, hj⟩⟩

private def supportAt (d : C) (n : SimplexCategoryᵒᵖ) :
    ((L P F).presheaf.value d).obj n → (finiteSimplexSubsets (terminalValue P F)).obj n :=
  Quot.lift (fun z ↦ tupleSupport P F z.1 z.2.2) (by
    intro a b r
    cases r with
    | step h f v =>
      change tupleSupport P F _ (act (E F) f v) = tupleSupport P F _ v
      rw [show act (E F) f v = act (EPlus F) f.val v from
        restrict_act (Family.inclusion C) (EPlus F) f v]
      exact tupleSupport_balance P F f v)

/-- The finite nonempty support map on the original restricted coend. -/
@[no_expose] def support (d : C) :
    (L P F).presheaf.value d ⟶ finiteSimplexSubsets (terminalValue P F) where
  app n := ↾supportAt P F d n
  naturality m n a := by
    classical
    apply ConcreteCategory.hom_ext
    intro z
    refine Quot.inductionOn z ?_
    rintro ⟨X, h, v⟩
    change tupleSupport P F X (fun i ↦ (F.presheaf.value (X.val.obj i)).map a (v i)) =
      (nonemptyFiniteSubsetFunctor.map ((terminalValue P F).map a)) (tupleSupport P F X v)
    symm
    apply Subtype.ext
    change ((tupleSupport P F X v).val.image ((terminalValue P F).map a)) = _
    ext s
    simp only [Finset.mem_image, mem_tupleSupport]
    have hmap (i : Fin X.val.size) :
        (terminalValue P F).map a (act F (P.fromTerminal (X.val.obj i) m) (v i)) =
          act F (P.fromTerminal (X.val.obj i) n)
            ((F.presheaf.value (X.val.obj i)).map a (v i)) :=
      (act_map F a _ _).trans (congrArg (fun f ↦ act F f _) (P.fromTerminal_unique _ _ _))
    constructor
    · rintro ⟨t, ⟨i, rfl⟩, hi⟩
      exact ⟨i, (hmap i).symm.trans hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨_, ⟨i, rfl⟩, (hmap i).trans hi⟩

theorem support_app {d : C} {n : SimplexCategoryᵒᵖ} (X : Family.NonemptyFamily C)
    (h : H d (P.obj X.val) n) (v : ∀ i, (F.presheaf.value (X.val.obj i)).obj n) :
    (support P F d).app n (restrictedMk P F X h v) = tupleSupport P F X v := by
  rfl

/-- The map to the terminal support and the original unrestricted coend. -/
def supportBeta (d : C) : (L P F).presheaf.value d ⟶
    finiteSimplexSubsets (terminalValue P F) ⊗ (LPlus P F).presheaf.value d :=
  lift (support P F d) (component (beta P F) d)

private def withTerminal (X : Family C) (k : ℕ) : Family C :=
  ⟨X.size + k, Fin.addCases X.obj (fun _ ↦ P.terminalObj)⟩

private theorem withTerminal_left (X : Family C) (k : ℕ) (i : Fin X.size) :
    (withTerminal P X k).obj (Fin.castAdd k i) = X.obj i :=
  Fin.addCases_left (motive := fun _ : Fin (X.size + k) ↦ C) (right := fun _ ↦ P.terminalObj) (left := X.obj) i

private theorem withTerminal_right (X : Family C) (k : ℕ) (j : Fin k) :
    (withTerminal P X k).obj (Fin.natAdd X.size j) = P.terminalObj :=
  Fin.addCases_right (motive := fun _ : Fin (X.size + k) ↦ C) (right := fun _ ↦ P.terminalObj) (left := X.obj) j

private def addTerminalValues {n : SimplexCategoryᵒᵖ} {X : Family C} {k : ℕ}
    (v : ∀ i, (F.presheaf.value (X.obj i)).obj n) (w : Fin k → (terminalValue P F).obj n) :
    ∀ i, (F.presheaf.value ((withTerminal P X k).obj i)).obj n :=
  Fin.addCases
    (fun i ↦ cast (congrArg (fun x ↦ (F.presheaf.value x).obj n) (withTerminal_left P X k i).symm) (v i))
    (fun j ↦ cast (congrArg (fun x ↦ (F.presheaf.value x).obj n) (withTerminal_right P X k j).symm) (w j))

private def keepInputs (X : Family C) (k : ℕ) (n : SimplexCategoryᵒᵖ) :
    Family.Arrow X (withTerminal P X k) n where
  index := Fin.castAdd k
  hom i := (withTerminal_left P X k i).symm ▸ identity (X.obj i) n

private theorem act_cast_identity {x y : C} {n : SimplexCategoryᵒᵖ}
    (e : x = y) (v : (F.presheaf.value x).obj n) :
    act F (e ▸ identity x n) (cast (congrArg (fun z ↦ (F.presheaf.value z).obj n) e) v) = v := by
  subst y
  exact act_id _ _ _

private theorem act_fromTerminal_cast {x y : C} {n : SimplexCategoryᵒᵖ}
    (e : x = y) (v : (F.presheaf.value x).obj n) :
    act F (P.fromTerminal y n) (cast (congrArg (fun z ↦ (F.presheaf.value z).obj n) e) v) =
      act F (P.fromTerminal x n) v := by
  subst y
  rfl

private theorem plusMk_addTerminalValues {d : C} {n : SimplexCategoryᵒᵖ} {X : Family C} {k : ℕ}
    (h : H d (P.obj X) n) (v : ∀ i, (F.presheaf.value (X.obj i)).obj n)
    (w : Fin k → (terminalValue P F).obj n) :
    plusMk P F (withTerminal P X k) (comp h (P.mapArrow (keepInputs P X k n)))
      (addTerminalValues P F v w) = plusMk P F X h v := by
  rw [← plusMk_balance]
  congr 1
  funext i
  simp only [keepInputs, addTerminalValues, Fin.addCases_left]
  exact act_cast_identity F (withTerminal_left P X k i).symm (v i)

private theorem tupleSupport_addTerminalValues {n : SimplexCategoryᵒᵖ}
    (X : Family C) {k : ℕ} (hk : 0 < X.size + k)
    (v : ∀ i, (F.presheaf.value (X.obj i)).obj n)
    (w : Fin k → (terminalValue P F).obj n) (s : (terminalValue P F).obj n) :
    s ∈ (tupleSupport P F ⟨withTerminal P X k, hk⟩ (addTerminalValues P F v w)).val ↔
      (∃ i, act F (P.fromTerminal (X.obj i) n) (v i) = s) ∨ ∃ j, w j = s := by
  rw [mem_tupleSupport]
  have left (i : Fin X.size) :
      act F (P.fromTerminal ((withTerminal P X k).obj (Fin.castAdd k i)) n)
        (addTerminalValues P F v w (Fin.castAdd k i)) =
        act F (P.fromTerminal (X.obj i) n) (v i) := by
    simp only [addTerminalValues, Fin.addCases_left]
    exact act_fromTerminal_cast P F (withTerminal_left P X k i).symm (v i)
  have right (j : Fin k) :
      act F (P.fromTerminal ((withTerminal P X k).obj (Fin.natAdd X.size j)) n)
        (addTerminalValues P F v w (Fin.natAdd X.size j)) = w j := by
    simp only [addTerminalValues, Fin.addCases_right]
    exact (act_fromTerminal_cast P F (withTerminal_right P X k j).symm (w j)).trans
      ((congrArg (fun f ↦ act F f (w j)) (P.fromTerminal_unique _ _ _).symm).trans
        (act_id _ _ _))
  constructor
  · rintro ⟨i, hi⟩
    refine Fin.addCases (motive := fun i ↦
      act F (P.fromTerminal ((withTerminal P X k).obj i) n) (addTerminalValues P F v w i) = s → _) ?_ ?_ i hi
    · exact fun i hi ↦ Or.inl ⟨i, (left i).symm.trans hi⟩
    · exact fun j hj ↦ Or.inr ⟨j, (right j).symm.trans hj⟩
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · exact ⟨Fin.castAdd k i, (left i).trans hi⟩
    · exact ⟨Fin.natAdd X.size j, (right j).trans hj⟩

/-! ### Appending terminal coordinates -/

private theorem mapArrow_comp {X Y Z : Family C} {n : SimplexCategoryᵒᵖ}
    (f : Family.Arrow X Y n) (g : Family.Arrow Y Z n) :
    P.mapArrow (Family.arrowComp f g) = comp (P.mapArrow f) (P.mapArrow g) :=
  congrArg (fun t : (Family.mapping X Y ⊗ Family.mapping Y Z) ⟶
    (P.obj X ⟶[SSet.{u}] P.obj Z) ↦ t.app n (f, g)) (P.product.map_comp X Y Z)

private def transportHom {x x' y y' : C} {n : SimplexCategoryᵒᵖ}
    (e : x = x') (q : y = y') (f : H x y n) : H x' y' n :=
  e ▸ q ▸ f

private theorem comp_transport_identity {x x' y y' : C} {n : SimplexCategoryᵒᵖ}
    (e : x = x') (q : y = y') (f : H x y n) :
    HEq (comp (show H x x' n from e ▸ identity x n) (transportHom e q f)) f := by
  subst x' y'
  exact heq_of_eq (identity_comp f)

private theorem act_transport {x x' : C} {ι : Type} (Y : ι → C) {i j : ι}
    {n : SimplexCategoryᵒᵖ} (e : x = x') (q : i = j) (f : H x (Y i) n)
    (v : ∀ i, (F.presheaf.value (Y i)).obj n) :
    act F (transportHom e (congrArg Y q) f) (v j) =
      cast (congrArg (fun x ↦ (F.presheaf.value x).obj n) e) (act F f (v i)) := by
  subst x' j
  rfl

/-- Extend a family arrow by sending the new terminal inputs to specified
coordinates. The component maps out of the terminal object in the opposite
category are unique. -/
private def extendInputs {X Y : Family C} {k : ℕ} {n : SimplexCategoryᵒᵖ}
    (f : Family.Arrow X Y n) (g : Fin k → Fin Y.size) :
    Family.Arrow (withTerminal P X k) Y n where
  index := Fin.addCases f.index g
  hom := Fin.addCases
    (fun i ↦ transportHom (withTerminal_left P X k i).symm
      (congrArg Y.obj (Fin.addCases_left (motive := fun _ : Fin (X.size + k) ↦ Fin Y.size) (left := f.index) (right := g) i).symm) (f.hom i))
    (fun j ↦ transportHom (withTerminal_right P X k j).symm
      (congrArg Y.obj (Fin.addCases_right (motive := fun _ : Fin (X.size + k) ↦ Fin Y.size) (left := f.index) (right := g) j).symm)
      (P.fromTerminal (Y.obj (g j)) n))

private theorem keep_extend {X Y : Family C} {k : ℕ} {n : SimplexCategoryᵒᵖ}
    (f : Family.Arrow X Y n) (g : Fin k → Fin Y.size) :
    Family.arrowComp (keepInputs P X k n) (extendInputs P f g) = f := by
  have hi : (Family.arrowComp (keepInputs P X k n) (extendInputs P f g)).index =
      f.index := by
    funext i
    change Fin.addCases f.index g (Fin.castAdd k i) = f.index i
    exact Fin.addCases_left (motive := fun _ : Fin (X.size + k) ↦ Fin Y.size) i
  have hh (i : Fin X.size) :
      HEq ((Family.arrowComp (keepInputs P X k n) (extendInputs P f g)).hom i) (f.hom i) := by
    simp only [Family.arrowComp, keepInputs, extendInputs, Fin.addCases_left]
    exact comp_transport_identity (withTerminal_left P X k i).symm
      (congrArg Y.obj (Fin.addCases_left (motive := fun _ : Fin (X.size + k) ↦ Fin Y.size)
        (left := f.index) (right := g) i).symm) (f.hom i)
  apply Family.Arrow.ext_same_index hi
  generalize (Family.arrowComp (keepInputs P X k n) (extendInputs P f g)) = a at *
  cases a with
  | mk index hom =>
    cases f with
    | mk index' hom' =>
      cases hi
      exact funext fun i ↦ eq_of_heq (hh i)

private theorem keep_extend_operation {X Y : Family C} {k : ℕ}
    {d : C} {n : SimplexCategoryᵒᵖ} (h : H d (P.obj X) n)
    (f : Family.Arrow X Y n) (g : Fin k → Fin Y.size) :
    comp (comp h (P.mapArrow (keepInputs P X k n))) (P.mapArrow (extendInputs P f g)) =
      comp h (P.mapArrow f) := by
  rw [comp_assoc, ← mapArrow_comp, keep_extend]

private theorem act_extendInputs {X Y : Family C} {k : ℕ} {n : SimplexCategoryᵒᵖ}
    (f : Family.Arrow X Y n) (g : Fin k → Fin Y.size)
    (v : ∀ i, (F.presheaf.value (Y.obj i)).obj n) :
    act (EPlus F) (extendInputs P f g) v =
      addTerminalValues P F (act (EPlus F) f v)
        (fun j ↦ act F (P.fromTerminal (Y.obj (g j)) n) (v (g j))) := by
  rw [EPlus_act_tuple, EPlus_act_tuple]
  funext i
  refine Fin.addCases (motive := fun i ↦
    act F ((extendInputs P f g).hom i) (v ((extendInputs P f g).index i)) =
      addTerminalValues P F (fun i ↦ act F (f.hom i) (v (f.index i)))
        (fun j ↦ act F (P.fromTerminal (Y.obj (g j)) n) (v (g j))) i) ?_ ?_ i
  · intro j
    simp only [extendInputs, addTerminalValues, Fin.addCases_left]
    exact act_transport F Y.obj _ (Fin.addCases_left
      (motive := fun _ : Fin (X.size + k) ↦ Fin Y.size) (left := f.index) (right := g) j).symm _ v
  · intro j
    simp only [extendInputs, addTerminalValues, Fin.addCases_right]
    exact act_transport F Y.obj _ (Fin.addCases_right
      (motive := fun _ : Fin (X.size + k) ↦ Fin Y.size) (left := f.index) (right := g) j).symm _ v

private def appendTuple {d : C} {n : SimplexCategoryᵒᵖ} {X : Family C} {k : ℕ}
    (hk : 0 < X.size + k) (h : H d (P.obj X) n)
    (v : ∀ i, (F.presheaf.value (X.obj i)).obj n) (w : Fin k → (terminalValue P F).obj n) :
    ((L P F).presheaf.value d).obj n :=
  restrictedMk P F ⟨withTerminal P X k, hk⟩
    (comp h (P.mapArrow (keepInputs P X k n))) (addTerminalValues P F v w)

private theorem extendInputs_balance {d : C} {n : SimplexCategoryᵒᵖ}
    {X : Family C} {Y : Family.NonemptyFamily C} {k : ℕ} (hk : 0 < X.size + k)
    (h : H d (P.obj X) n) (f : Family.Arrow X Y.val n) (g : Fin k → Fin Y.val.size)
    (hg : Function.Surjective (extendInputs P f g).index)
    (v : ∀ i, (F.presheaf.value (Y.val.obj i)).obj n) :
    appendTuple P F hk h (act (EPlus F) f v)
        (fun j ↦ act F (P.fromTerminal (Y.val.obj (g j)) n) (v (g j))) =
      restrictedMk P F Y (comp h (P.mapArrow f)) v := by
  unfold appendTuple
  rw [← act_extendInputs P F f g v]
  have he := restrictedMk_balance P F
    (comp h (P.mapArrow (keepInputs P X k n)))
    (⟨extendInputs P f g, hg⟩ : Family.SurjArrow ⟨withTerminal P X k, hk⟩ Y n) v
  rw [keep_extend_operation] at he
  exact he

private theorem act_keepInputs {X : Family C} {k : ℕ} {n : SimplexCategoryᵒᵖ}
    (v : ∀ i, (F.presheaf.value (X.obj i)).obj n)
    (w : Fin k → (terminalValue P F).obj n) :
    act (EPlus F) (keepInputs P X k n) (addTerminalValues P F v w) = v := by
  rw [EPlus_act_tuple]
  funext i
  simp only [keepInputs, addTerminalValues, Fin.addCases_left]
  exact act_cast_identity F (withTerminal_left P X k i).symm (v i)

private def terminalImage {X : Family C} {n : SimplexCategoryᵒᵖ}
    (v : ∀ i, (F.presheaf.value (X.obj i)).obj n) (i : Fin X.size) :
    (terminalValue P F).obj n :=
  act F (P.fromTerminal (X.obj i) n) (v i)

private theorem terminalImage_left {X : Family C} {k : ℕ} {n : SimplexCategoryᵒᵖ}
    (v : ∀ i, (F.presheaf.value (X.obj i)).obj n) (w : Fin k → (terminalValue P F).obj n)
    (i : Fin X.size) :
    terminalImage P F (addTerminalValues P F v w) (Fin.castAdd k i) = terminalImage P F v i := by
  simp only [terminalImage, addTerminalValues, Fin.addCases_left]
  exact act_fromTerminal_cast P F (withTerminal_left P X k i).symm (v i)

private theorem terminalImage_right {X : Family C} {k : ℕ} {n : SimplexCategoryᵒᵖ}
    (v : ∀ i, (F.presheaf.value (X.obj i)).obj n) (w : Fin k → (terminalValue P F).obj n)
    (j : Fin k) :
    terminalImage P F (addTerminalValues P F v w) (Fin.natAdd X.size j) = w j := by
  simp only [terminalImage, addTerminalValues, Fin.addCases_right]
  rw [act_fromTerminal_cast P F (withTerminal_right P X k j).symm,
    ← P.fromTerminal_unique _ _ (identity P.terminalObj n), act_id]

private theorem mapArrow_id (X : Family C) (n : SimplexCategoryᵒᵖ) :
    P.mapArrow (Family.arrowId X n) = identity (P.obj X) n :=
  congrArg (fun t : 𝟙_ SSet.{u} ⟶ (P.obj X ⟶[SSet.{u}] P.obj X) ↦ t.app n PUnit.unit)
    (P.product.map_id X)

private theorem extendInputs_surjective {X Y : Family C} {k : ℕ} {n : SimplexCategoryᵒᵖ}
    (f : Family.Arrow X Y n) (g : Fin k → Fin Y.size)
    (hg : ∀ j, (∃ i, f.index i = j) ∨ (∃ t, g t = j)) :
    Function.Surjective (extendInputs P f g).index := by
  intro j
  rcases hg j with ⟨i, rfl⟩ | ⟨t, rfl⟩
  · refine ⟨Fin.castAdd k i, ?_⟩
    change Fin.addCases f.index g (Fin.castAdd k i) = f.index i
    exact Fin.addCases_left (motive := fun _ : Fin (X.size + k) ↦ Fin Y.size) i
  · refine ⟨Fin.natAdd X.size t, ?_⟩
    change Fin.addCases f.index g (Fin.natAdd X.size t) = g t
    exact Fin.addCases_right (motive := fun _ : Fin (X.size + k) ↦ Fin Y.size) t

private theorem appendTuple_of_terminalImage {d : C} {n : SimplexCategoryᵒᵖ}
    (X : Family.NonemptyFamily C) {k : ℕ}
    (h : H d (P.obj X.val) n) (v : ∀ i, (F.presheaf.value (X.val.obj i)).obj n)
    (w : Fin k → (terminalValue P F).obj n)
    (hw : ∀ j, ∃ i, terminalImage P F v i = w j) :
    appendTuple P F (X.property.trans_le (Nat.le_add_right _ _)) h v w =
      restrictedMk P F X h v := by
  choose g hg using hw
  have eq := extendInputs_balance P F (X.property.trans_le (Nat.le_add_right _ k)) h
    (Family.arrowId X.val n) g
    (extendInputs_surjective P _ _ (fun j ↦ Or.inl ⟨j, rfl⟩)) v
  have hv : act (EPlus F) (Family.arrowId X.val n) v = v := act_id (EPlus F) X.val v
  change appendTuple P F _ _ _ (fun j ↦ terminalImage P F v (g j)) = _ at eq
  rw [hv, funext hg, mapArrow_id, comp_identity] at eq
  exact eq

/-- Appending a tuple to a representative commutes with balancing by an
arrow that already covers every original target index. -/
private theorem appendTuple_balance {d : C} {n : SimplexCategoryᵒᵖ}
    {X Y : Family.NonemptyFamily C} {k : ℕ}
    (h : H d (P.obj X.val) n) (f : Family.SurjArrow X Y n)
    (v : ∀ i, (F.presheaf.value (Y.val.obj i)).obj n)
    (w : Fin k → (terminalValue P F).obj n) :
    appendTuple P F (X.property.trans_le (Nat.le_add_right _ _)) h (act (EPlus F) f.val v) w =
      appendTuple P F (Y.property.trans_le (Nat.le_add_right _ _)) (comp h (P.mapArrow f.val)) v w := by
  let Y' : Family.NonemptyFamily C :=
    ⟨withTerminal P Y.val k, Y.property.trans_le (Nat.le_add_right _ _)⟩
  let f' : Family.Arrow X.val Y'.val n := Family.arrowComp f.val (keepInputs P Y.val k n)
  let v' := addTerminalValues P F v w
  have hsurj := extendInputs_surjective P f' (Fin.natAdd Y.val.size) (by
    intro j
    refine Fin.addCases (motive := fun j ↦ (∃ i, f'.index i = j) ∨
      (∃ t, Fin.natAdd Y.val.size t = j)) ?_ ?_ j
    · intro i
      obtain ⟨a, ha⟩ := f.property i
      exact Or.inl ⟨a, congrArg (Fin.castAdd k) ha⟩
    · exact fun t ↦ Or.inr ⟨t, rfl⟩)
  have eq := extendInputs_balance P F (X.property.trans_le (Nat.le_add_right _ k))
    (Y := Y') h f' (Fin.natAdd Y.val.size) hsurj v'
  change appendTuple P F _ h (act (EPlus F) f' v')
    (fun j ↦ terminalImage P F v' (Fin.natAdd Y.val.size j)) =
      restrictedMk P F Y' (comp h (P.mapArrow f')) v' at eq
  have hv : act (EPlus F) f' v' = act (EPlus F) f.val v := by
    change act (EPlus F) (comp f.val (keepInputs P Y.val k n)) v' = _
    rw [act_comp, act_keepInputs]
  rw [hv, funext (terminalImage_right P F v w)] at eq
  unfold appendTuple
  rw [mapArrow_comp, ← comp_assoc] at eq
  exact eq

private def appendTupleAt {d : C} {n : SimplexCategoryᵒᵖ} {k : ℕ}
    (w : Fin k → (terminalValue P F).obj n) :
    ((L P F).presheaf.value d).obj n → ((L P F).presheaf.value d).obj n :=
  Quot.lift (fun z ↦ appendTuple P F (z.1.property.trans_le (Nat.le_add_right _ _)) z.2.1 z.2.2 w)
    (by
      intro a b e
      cases e with
      | @step X Y h f v =>
        change appendTuple P F (X.property.trans_le (Nat.le_add_right _ k)) h (act (E F) f v) w =
          appendTuple P F (Y.property.trans_le (Nat.le_add_right _ k))
            (comp h (P.mapArrow f.val)) v w
        have e := restrict_act (Family.inclusion C) (EPlus F) f v
        change act (E F) f v = act (EPlus F) f.val v at e
        rw [e]
        exact appendTuple_balance P F h f v w)

private theorem appendTuple_reindex {d : C} {n : SimplexCategoryᵒᵖ} {X : Family C} {k l : ℕ}
    (hk : 0 < X.size + k) (hl : 0 < X.size + l)
    (h : H d (P.obj X) n) (v : ∀ i, (F.presheaf.value (X.obj i)).obj n)
    (w : Fin l → (terminalValue P F).obj n) (g : Fin k → Fin l)
    (hg : Function.Surjective g) :
    appendTuple P F hk h v (w ∘ g) = appendTuple P F hl h v w := by
  let Y : Family.NonemptyFamily C := ⟨withTerminal P X l, hl⟩
  let f : Family.Arrow X Y.val n := keepInputs P X l n
  let g' : Fin k → Fin Y.val.size := Fin.natAdd X.size ∘ g
  have hsurj := extendInputs_surjective P f g' (by
    intro j
    refine Fin.addCases (motive := fun j ↦ (∃ i, f.index i = j) ∨ ∃ t, g' t = j)
      (fun i ↦ Or.inl ⟨i, rfl⟩) ?_ j
    intro i
    obtain ⟨t, rfl⟩ := hg i
    exact Or.inr ⟨t, rfl⟩)
  have eq := extendInputs_balance P F hk (Y := Y) h f g' hsurj (addTerminalValues P F v w)
  change appendTuple P F hk h (act (EPlus F) f (addTerminalValues P F v w))
    (fun j ↦ terminalImage P F (addTerminalValues P F v w) (Fin.natAdd X.size (g j))) =
      appendTuple P F hl h v w at eq
  rw [show act (EPlus F) f (addTerminalValues P F v w) = v from act_keepInputs P F v w,
    show (fun j ↦ terminalImage P F (addTerminalValues P F v w) (Fin.natAdd X.size (g j))) =
      w ∘ g from funext fun j ↦ terminalImage_right P F v w (g j)] at eq
  exact eq

private theorem appendTuple_range {d : C} {n : SimplexCategoryᵒᵖ} {X : Family C} {k l : ℕ}
    (hk : 0 < X.size + k) (hl : 0 < X.size + l)
    (h : H d (P.obj X) n) (v : ∀ i, (F.presheaf.value (X.obj i)).obj n)
    (w : Fin k → (terminalValue P F).obj n) (z : Fin l → (terminalValue P F).obj n)
    (hz : Set.range w = Set.range z) :
    appendTuple P F hk h v w = appendTuple P F hl h v z := by
  classical
  let J := {p : Fin k × Fin l // w p.1 = z p.2}
  let e := Fintype.equivFin J
  let a := fun i ↦ (e.symm i).val.1
  let b := fun i ↦ (e.symm i).val.2
  have ha : Function.Surjective a := by
    intro i
    obtain ⟨j, hj⟩ : w i ∈ Set.range z := hz ▸ Set.mem_range_self i
    exact ⟨e ⟨(i, j), hj.symm⟩, congrArg (fun p : J ↦ p.val.1) (e.symm_apply_apply _)⟩
  have hb : Function.Surjective b := by
    intro j
    obtain ⟨i, hi⟩ : z j ∈ Set.range w := hz.symm ▸ Set.mem_range_self j
    exact ⟨e ⟨(i, j), hi⟩, congrArg (fun p : J ↦ p.val.2) (e.symm_apply_apply _)⟩
  have hJ : 0 < X.size + Fintype.card J := by
    by_contra! hh
    have hX : X.size = 0 := by omega
    have hcard : Fintype.card J = 0 := by omega
    have hi : 0 < k := by omega
    obtain ⟨i, _⟩ := ha ⟨0, hi⟩
    exact Nat.not_lt_zero i.val (hcard ▸ i.isLt)
  have hwz : w ∘ a = z ∘ b := funext fun i ↦ (e.symm i).property
  rw [← appendTuple_reindex P F hJ hk h v w a ha, hwz, appendTuple_reindex P F hJ hl h v z b hb]

private theorem appendTuple_concat {d : C} {n : SimplexCategoryᵒᵖ}
    (X : Family C) {k l : ℕ} (hk : 0 < X.size + k) (h : H d (P.obj X) n)
    (v : ∀ i, (F.presheaf.value (X.obj i)).obj n)
    (w : Fin k → (terminalValue P F).obj n) (z : Fin l → (terminalValue P F).obj n) :
    appendTupleAt P F z (appendTuple P F hk h v w) =
      appendTuple P F (by omega : 0 < X.size + (k + l)) h v (Fin.addCases w z) := by
  let Y := withTerminal P X k
  let Z : Family.NonemptyFamily C := ⟨withTerminal P Y l,
    hk.trans_le (Nat.le_add_right _ l)⟩
  let f : Family.Arrow X Z.val n :=
    Family.arrowComp (keepInputs P X k n) (keepInputs P Y l n)
  let g : Fin (k+l) → Fin Z.val.size :=
    Fin.addCases (fun i ↦ Fin.castAdd l (Fin.natAdd X.size i)) (Fin.natAdd Y.size)
  have hs := extendInputs_surjective P f g (by
    intro i
    refine Fin.addCases (motive := fun i ↦ (∃ j, f.index j = i) ∨ ∃ t, g t = i) ?_ ?_ i
    · intro a
      refine Fin.addCases (motive := fun a ↦ (∃ j, f.index j = Fin.castAdd l a) ∨
        ∃ t, g t = Fin.castAdd l a) ?_ ?_ a
      · exact fun j ↦ Or.inl ⟨j, rfl⟩
      · intro j
        exact Or.inr ⟨Fin.castAdd l j, by simp [g]⟩
    · intro j
      exact Or.inr ⟨Fin.natAdd k j, by simp [g]⟩)
  let v' := addTerminalValues P F (addTerminalValues P F v w) z
  have hv : act (EPlus F) f v' = v := by
    change act (EPlus F) (comp (keepInputs P X k n) (keepInputs P Y l n)) v' = _
    dsimp [v']
    rw [act_comp, act_keepInputs, act_keepInputs]
  have hw : (fun j ↦ terminalImage P F v' (g j)) = Fin.addCases w z := by
    funext j
    refine Fin.addCases (motive := fun j ↦ terminalImage P F v' (g j) = Fin.addCases w z j)
      ?_ ?_ j
    · intro i
      simp only [g, Fin.addCases_left, v', terminalImage_left, terminalImage_right]
    · intro i
      simp only [g, Fin.addCases_right]
      exact terminalImage_right P F (addTerminalValues P F v w) z i
  have eq := extendInputs_balance P F (by omega : 0 < X.size + (k + l))
    (Y := Z) h f g hs v'
  change appendTuple P F _ h (act (EPlus F) f v') (fun j ↦ terminalImage P F v' (g j)) =
    restrictedMk P F Z (comp h (P.mapArrow f)) v' at eq
  rw [hv, hw] at eq
  change _ = _ at eq
  unfold f at eq
  rw [mapArrow_comp, ← comp_assoc] at eq
  exact eq.symm

private def finiteLabels {n : SimplexCategoryᵒᵖ} (s : Finset ((terminalValue P F).obj n)) :
    Fin (Fintype.card {a // a ∈ s}) → (terminalValue P F).obj n :=
  fun j ↦ ((Fintype.equivFin {a // a ∈ s}).symm j).val

private theorem range_finiteLabels {n : SimplexCategoryᵒᵖ} (s : Finset ((terminalValue P F).obj n)) :
    Set.range (finiteLabels P F s) = ↑s := by
  ext a
  exact ⟨fun ⟨j, e⟩ ↦ e ▸ ((Fintype.equivFin {a // a ∈ s}).symm j).property,
    fun h ↦ ⟨Fintype.equivFin {a // a ∈ s} ⟨a, h⟩,
      congrArg Subtype.val ((Fintype.equivFin {a // a ∈ s}).symm_apply_apply _)⟩⟩

/-- Adjoin ignored terminal factors labelled by a finite set of simplices. -/
@[no_expose] def append {d : C} {n : SimplexCategoryᵒᵖ}
    (s : Finset ((terminalValue P F).obj n)) (x : ((L P F).presheaf.value d).obj n) :
    ((L P F).presheaf.value d).obj n :=
  appendTupleAt P F (finiteLabels P F s) x

private theorem append_eq_tuple {d : C} {n : SimplexCategoryᵒᵖ}
    (X : Family.NonemptyFamily C) {k : ℕ} (h : H d (P.obj X.val) n)
    (v : ∀ i, (F.presheaf.value (X.val.obj i)).obj n)
    (w : Fin k → (terminalValue P F).obj n)
    (s : Finset ((terminalValue P F).obj n)) (hs : Set.range w = ↑s) :
    append P F s (restrictedMk P F X h v) =
      appendTuple P F (X.property.trans_le (Nat.le_add_right _ _)) h v w := by
  change appendTuple P F _ h v _ = _
  exact appendTuple_range P F _ _ h v _ _ ((range_finiteLabels P F s).trans hs.symm)

theorem append_empty {d : C} {n : SimplexCategoryᵒᵖ} (x : ((L P F).presheaf.value d).obj n) :
    append P F ∅ x = x := by
  refine Quot.inductionOn x ?_
  rintro ⟨X, h, v⟩
  exact appendTuple_of_terminalImage P F X h v _ (fun j ↦
    False.elim (Finset.notMem_empty _ ((range_finiteLabels P F ∅).le (Set.mem_range_self j))))

/-- Adding any labels already recorded in the terminal support fixes the
restricted simplex itself. -/
theorem append_of_subset_support {d : C} {n : SimplexCategoryᵒᵖ}
    (s : Finset ((terminalValue P F).obj n)) (x : ((L P F).presheaf.value d).obj n)
    (hs : s ⊆ ((support P F d).app n x).val) : append P F s x = x := by
  refine Quot.inductionOn x ?_ hs
  rintro ⟨X, h, v⟩ hs
  exact appendTuple_of_terminalImage P F X h v _ (fun j ↦
    (mem_tupleSupport P F X v _).1 (hs ((range_finiteLabels P F s).le (Set.mem_range_self j))))

theorem append_union {d : C} {n : SimplexCategoryᵒᵖ}
    (s t : Finset ((terminalValue P F).obj n)) (x : ((L P F).presheaf.value d).obj n) :
    append P F t (append P F s x) = append P F (s ∪ t) x := by
  classical
  refine Quot.inductionOn x ?_
  rintro ⟨X, h, v⟩
  change appendTupleAt P F (finiteLabels P F t)
    (appendTuple P F (X.property.trans_le (Nat.le_add_right _ _)) h v (finiteLabels P F s)) = _
  rw [appendTuple_concat P F X.val]
  symm
  apply append_eq_tuple P F X
  ext a
  simp only [Set.mem_range, Finset.coe_union, Set.mem_union, ← range_finiteLabels P F s,
    ← range_finiteLabels P F t]
  constructor
  · rintro ⟨i, hi⟩
    refine Fin.addCases (motive := fun i ↦ Fin.addCases (finiteLabels P F s)
      (finiteLabels P F t) i = a → _) ?_ ?_ i hi
    · exact fun j hj ↦ Or.inl ⟨j, (Fin.addCases_left j).symm.trans hj⟩
    · exact fun j hj ↦ Or.inr ⟨j, (Fin.addCases_right j).symm.trans hj⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd _ j, Fin.addCases_left j⟩
    · exact ⟨Fin.natAdd _ j, Fin.addCases_right j⟩

theorem beta_append {d : C} {n : SimplexCategoryᵒᵖ}
    (s : Finset ((terminalValue P F).obj n)) (x : ((L P F).presheaf.value d).obj n) :
    (component (beta P F) d).app n (append P F s x) =
      (component (beta P F) d).app n x := by
  refine Quot.inductionOn x ?_
  rintro ⟨X, h, v⟩
  change (component (beta P F) d).app n (restrictedMk P F ⟨_, _⟩ _ _) =
    (component (beta P F) d).app n (restrictedMk P F X h v)
  rw [beta_app, beta_app]
  exact plusMk_addTerminalValues P F h v (finiteLabels P F s)

private theorem map_cast_identity {x y : C} {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n)
    (e : x = y) :
    (x ⟶[SSet.{u}] y).map a (e ▸ identity x m) = (e ▸ identity x n) := by
  cases e
  exact map_identity _ a

private theorem map_keepInputs (X : Family C) (k : ℕ) {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n) :
    Family.arrowMap a (keepInputs P X k m) = keepInputs P X k n := by
  refine Family.Arrow.ext_same_index (a := Family.arrowMap a (keepInputs P X k m))
    (b := keepInputs P X k n) rfl ?_
  funext i
  exact map_cast_identity a (withTerminal_left P X k i).symm

private theorem map_cast_label {x y : C} {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n)
    (e : x = y) (v : (F.presheaf.value x).obj m) :
    (F.presheaf.value y).map a (cast (congrArg (fun z ↦ (F.presheaf.value z).obj m) e) v) =
      cast (congrArg (fun z ↦ (F.presheaf.value z).obj n) e) ((F.presheaf.value x).map a v) := by
  cases e
  rfl

private theorem map_addTerminalValues {X : Family C} {k : ℕ} {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n)
    (v : ∀ i, (F.presheaf.value (X.obj i)).obj m)
    (w : Fin k → (terminalValue P F).obj m) :
    (fun i ↦ (F.presheaf.value ((withTerminal P X k).obj i)).map a (addTerminalValues P F v w i)) =
      addTerminalValues P F (fun i ↦ (F.presheaf.value (X.obj i)).map a (v i))
        (fun j ↦ (terminalValue P F).map a (w j)) := by
  funext i
  refine Fin.addCases (motive := fun i ↦
    (F.presheaf.value ((withTerminal P X k).obj i)).map a (addTerminalValues P F v w i) =
      addTerminalValues P F (fun i ↦ (F.presheaf.value (X.obj i)).map a (v i))
        (fun j ↦ (terminalValue P F).map a (w j)) i) ?_ ?_ i
  · intro i
    simp only [addTerminalValues, Fin.addCases_left]
    exact map_cast_label F a (withTerminal_left P X k i).symm (v i)
  · intro i
    simp only [addTerminalValues, Fin.addCases_right]
    exact map_cast_label F a (withTerminal_right P X k i).symm (w i)

theorem append_map {d : C} {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n)
    (s : Finset ((terminalValue P F).obj m)) (x : ((L P F).presheaf.value d).obj m) :
    ((L P F).presheaf.value d).map a (append P F s x) =
      append P F (s.image ((terminalValue P F).map a)) (((L P F).presheaf.value d).map a x) := by
  refine Quot.inductionOn x ?_
  rintro ⟨X, h, v⟩
  change ((L P F).presheaf.value d).map a (appendTuple P F _ h v (finiteLabels P F s)) =
    append P F _ (((L P F).presheaf.value d).map a (restrictedMk P F X h v))
  unfold appendTuple
  rw [restrictedMk_map, restrictedMk_map, map_comp, P.mapArrow_naturality, map_keepInputs,
    map_addTerminalValues]
  symm
  apply append_eq_tuple P F X
  ext t
  simp only [Set.mem_range, Finset.mem_coe, Finset.mem_image]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨_, (range_finiteLabels P F s).le (Set.mem_range_self j), hj⟩,
    fun ⟨y, hy, hj⟩ ↦ by
      obtain ⟨j, rfl⟩ := (range_finiteLabels P F s).ge hy
      exact ⟨j, hj⟩⟩

/-- Finite subsets, including the empty subset, with direct image on functions. -/
@[no_expose] def finiteSubsetFunctor : Type u ⥤ Type u where
  obj X := Finset X
  map f := ↾fun s ↦ s.image f
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro s
    exact Finset.image_id
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro s
    exact (Finset.image_image (f := f) (g := g)).symm

/-- The simplicial action of finite subsets, including the empty subset. -/
@[no_expose] def appendAction (d : C) :
    (L P F).presheaf.value d ⊗ ((terminalValue P F) ⋙ finiteSubsetFunctor) ⟶
      (L P F).presheaf.value d where
  app _ := ↾fun p ↦ append P F p.2 p.1
  naturality _ _ a := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x, s⟩
    exact (append_map P F a s x).symm

/-! ### Full balancing and common enlargement -/

private def normalizeRep {d : C} {n : SimplexCategoryᵒᵖ} (w : (terminalValue P F).obj n)
    (z : Reps P F d n) : ((L P F).presheaf.value d).obj n :=
  appendTuple P F (k := 1) (Nat.zero_lt_succ _) z.2.1 z.2.2 (fun _ ↦ w)

private theorem append_normalizeRep {d : C} {n : SimplexCategoryᵒᵖ} (w : (terminalValue P F).obj n)
    (X : Family.NonemptyFamily C) (h : H d (P.obj X.val) n)
    (v : ∀ i, (F.presheaf.value (X.val.obj i)).obj n) :
    normalizeRep P F w ⟨X.val, h, v⟩ = append P F {w} (restrictedMk P F X h v) := by
  symm
  apply append_eq_tuple P F X
  ext z
  simp only [Set.mem_range, Finset.mem_coe, Finset.mem_singleton]
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩

private theorem common_enlargement_step {d : C} {n : SimplexCategoryᵒᵖ}
    (w : (terminalValue P F).obj n) {X Y : Family C}
    (h : H d (P.obj X) n) (f : Family.Arrow X Y n)
    (v : ∀ i, (F.presheaf.value (Y.obj i)).obj n) :
    ∃ s : Finset ((terminalValue P F).obj n),
      append P F s (normalizeRep P F w ⟨X, h, act (EPlus F) f v⟩) =
        append P F s (normalizeRep P F w ⟨Y, comp h (P.mapArrow f), v⟩) := by
  let Y' : Family.NonemptyFamily C := ⟨withTerminal P Y 1, Nat.zero_lt_succ _⟩
  let f' : Family.Arrow X Y'.val n := Family.arrowComp f (keepInputs P Y 1 n)
  let g : Fin (1 + Y.size) → Fin Y'.val.size :=
    Fin.addCases (Fin.natAdd Y.size) (Fin.castAdd 1)
  let u := fun _ : Fin 1 ↦ w
  let v' := addTerminalValues P F v u
  have hs := extendInputs_surjective P f' g (by
    intro j
    refine Fin.addCases (motive := fun j ↦ (∃ i, f'.index i = j) ∨ ∃ t, g t = j)
      ?_ ?_ j
    · exact fun i ↦ Or.inr ⟨Fin.natAdd 1 i, by simp [g]⟩
    · exact fun j ↦ Or.inr ⟨Fin.castAdd Y.size j, by simp [g]⟩)
  have hv : act (EPlus F) f' v' = act (EPlus F) f v := by
    change act (EPlus F) (comp f (keepInputs P Y 1 n)) v' = _
    rw [act_comp, act_keepInputs]
  have hw : (fun j ↦ terminalImage P F v' (g j)) = Fin.addCases u (terminalImage P F v) := by
    funext j
    refine Fin.addCases (motive := fun j ↦ terminalImage P F v' (g j) =
      Fin.addCases u (terminalImage P F v) j) ?_ ?_ j
    · intro i
      simp only [g, Fin.addCases_left, v', terminalImage_right]
    · intro i
      simp only [g, Fin.addCases_right, v', terminalImage_left]
  have eq := extendInputs_balance P F (by omega : 0 < X.size + (1 + Y.size)) (Y := Y') h f' g hs v'
  change appendTuple P F _ h (act (EPlus F) f' v') (fun j ↦ terminalImage P F v' (g j)) =
    restrictedMk P F Y' (comp h (P.mapArrow f')) v' at eq
  rw [hv, hw] at eq
  unfold f' at eq
  rw [mapArrow_comp, ← comp_assoc, ← appendTuple_concat P F X (Nat.zero_lt_succ _)] at eq
  let s := Finset.univ.image (terminalImage P F v)
  refine ⟨s, ?_⟩
  have hright : append P F s (normalizeRep P F w ⟨Y, comp h (P.mapArrow f), v⟩) =
      normalizeRep P F w ⟨Y, comp h (P.mapArrow f), v⟩ := by
    apply append_of_subset_support P F
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    apply (mem_tupleSupport P F Y' v' _).2
    exact ⟨Fin.castAdd 1 i, terminalImage_left P F v u i⟩
  rw [hright]
  refine Eq.trans (append_eq_tuple P F ⟨withTerminal P X 1, Nat.zero_lt_succ _⟩
    _ _ (terminalImage P F v) s ?_) eq
  ext a
  simp [s]

/-- Equality in the full coend is exactly equality after a common finite
enlargement in the restricted coend, provided the terminal value has a
simplex in the degree under consideration. -/
theorem beta_eq_iff_common_enlargement {d : C} {n : SimplexCategoryᵒᵖ}
    (w : (terminalValue P F).obj n) (x y : ((L P F).presheaf.value d).obj n) :
    (component (beta P F) d).app n x = (component (beta P F) d).app n y ↔
      ∃ s : Finset ((terminalValue P F).obj n), append P F s x = append P F s y := by
  constructor
  · refine Quot.inductionOn x ?_
    rintro ⟨X, h, v⟩
    refine Quot.inductionOn y ?_
    rintro ⟨Y, g, u⟩ e
    change (component (beta P F) d).app n (restrictedMk P F X h v) =
      (component (beta P F) d).app n (restrictedMk P F Y g u) at e
    rw [beta_app, beta_app] at e
    have H (a b : Reps P F d n) (e' : Relation.EqvGen (Balance P.product (EPlus F).presheaf d n) a b) :
        ∃ s : Finset ((terminalValue P F).obj n),
          append P F s (normalizeRep P F w a) = append P F s (normalizeRep P F w b) := by
      induction e' with
      | rel a b r =>
        cases r with
        | step h f v =>
          exact common_enlargement_step P F w h f v
      | refl a => exact ⟨∅, rfl⟩
      | symm a b _ ih =>
        obtain ⟨s, hs⟩ := ih
        exact ⟨s, hs.symm⟩
      | trans a b c _ _ ih₁ ih₂ =>
        obtain ⟨s, hs⟩ := ih₁
        obtain ⟨t, ht⟩ := ih₂
        refine ⟨s ∪ t, ?_⟩
        calc
          _ = append P F (s ∪ t) (normalizeRep P F w b) := by
            rw [← append_union P F s t, ← append_union P F s t, hs]
          _ = _ := by rw [Finset.union_comm s t, ← append_union P F t s,
              ← append_union P F t s, ht]
    obtain ⟨s, hs⟩ := H _ _ (Quot.eqvGen_exact e)
    rw [append_normalizeRep, append_normalizeRep, append_union, append_union] at hs
    exact ⟨{w} ∪ s, hs⟩
  · rintro ⟨s, hs⟩
    rw [← beta_append P F s x, ← beta_append P F s y, hs]

private theorem append_eq_of_subset {d : C} {n : SimplexCategoryᵒᵖ}
    {s t : Finset ((terminalValue P F).obj n)} (hst : s ⊆ t)
    {x y : ((L P F).presheaf.value d).obj n}
    (e : append P F s x = append P F s y) : append P F t x = append P F t y := by
  have hs : s ∪ t = t := Finset.union_eq_right.mpr hst
  simpa only [append_union, hs] using congrArg (append P F t) e

/-- Every finite enlargement of the support of an actual restricted simplex
is realized by adjoining terminal coordinates, with its original beta image fixed. -/
theorem exists_enlarged_support {d : C} {n : SimplexCategoryᵒᵖ}
    (x : ((L P F).presheaf.value d).obj n) (s : (finiteSimplexSubsets (terminalValue P F)).obj n)
    (hs : ((support P F d).app n x).val ⊆ s.val) :
    ∃ y : ((L P F).presheaf.value d).obj n, (support P F d).app n y = s ∧
      (component (beta P F) d).app n y = (component (beta P F) d).app n x := by
  classical
  induction x using Quot.ind with
  | mk r =>
    rcases r with ⟨X, h, v⟩
    change ((tupleSupport P F X v).val ⊆ s.val) at hs
    let e := Fintype.equivFin {a // a ∈ s.val}
    let k := Fintype.card {a // a ∈ s.val}
    let w : Fin k → (terminalValue P F).obj n := fun j ↦ (e.symm j).val
    let Y : Family.NonemptyFamily C := ⟨withTerminal P X.val k,
      Nat.lt_of_lt_of_le X.property (Nat.le_add_right _ _)⟩
    change ∃ y, (support P F d).app n y = s ∧ (component (beta P F) d).app n y =
      (component (beta P F) d).app n (restrictedMk P F X h v)
    refine ⟨restrictedMk P F Y (comp h (P.mapArrow (keepInputs P X.val k n)))
      (addTerminalValues P F v w), ?_, ?_⟩
    · rw [support_app]
      apply Subtype.ext
      ext t
      rw [tupleSupport_addTerminalValues]
      constructor
      · rintro (⟨i, hi⟩ | ⟨j, rfl⟩)
        · exact hs ((mem_tupleSupport P F X v t).2 ⟨i, hi⟩)
        · exact (e.symm j).property
      · intro ht
        exact Or.inr ⟨e ⟨t, ht⟩, congrArg Subtype.val (e.symm_apply_apply ⟨t, ht⟩)⟩
    · rw [beta_app, beta_app]
      exact plusMk_addTerminalValues P F h v w

/-- A simplex of the actual terminal value supplies a restricted representative
even when the starting family was empty. -/
theorem beta_surjective {d : C} {n : SimplexCategoryᵒᵖ} (w : (terminalValue P F).obj n) :
    Function.Surjective ((component (beta P F) d).app n) := by
  intro z
  obtain ⟨X, h, v, rfl⟩ := plusMk_surjective P F z
  let Y : Family.NonemptyFamily C := ⟨withTerminal P X 1, Nat.zero_lt_succ _⟩
  refine ⟨restrictedMk P F Y (comp h (P.mapArrow (keepInputs P X 1 n)))
    (addTerminalValues P F v (fun _ ↦ w)), ?_⟩
  rw [beta_app]
  exact plusMk_addTerminalValues P F h v (fun _ ↦ w)

open CategoryTheory.Limits SSet

variable {d : C} {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ (LPlus P F).presheaf.value d)

/-- The support map of the actual pullback of beta along a standard simplex,
paired with the pullback's map to that simplex. -/
def fiberSupportMap :
    pullback (component (beta P F) d) σ ⟶ finiteSimplexSubsets (terminalValue P F) ⊗ Δ[m] :=
  lift (pullback.fst (component (beta P F) d) σ ≫ support P F d) (pullback.snd (component (beta P F) d) σ)

/-- The image of the actual strict pullback in the finite-subset family. -/
def fiberSupportFamily : (finiteSimplexSubsets (terminalValue P F) ⊗ Δ[m]).Subcomplex :=
  Subcomplex.range (fiberSupportMap P F σ)

private theorem mem_fiberSupportFamily {n : SimplexCategoryᵒᵖ}
    (s : (finiteSimplexSubsets (terminalValue P F)).obj n) (z : (Δ[m] : SSet.{u}).obj n) :
    (s, z) ∈ (fiberSupportFamily P F σ).obj n ↔
      ∃ x : ((L P F).presheaf.value d).obj n,
        (support P F d).app n x = s ∧ (component (beta P F) d).app n x = σ.app n z := by
  change (s, z) ∈ Set.range ((fiberSupportMap P F σ).app n) ↔ _
  constructor
  · rintro ⟨q, hq⟩
    change ((support P F d).app n ((pullback.fst (component (beta P F) d) σ).app n q),
      (pullback.snd (component (beta P F) d) σ).app n q) = (s, z) at hq
    refine ⟨_, congrArg Prod.fst hq, ?_⟩
    have hw := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := component (beta P F) d) (g := σ)) n) q
    change (component (beta P F) d).app n ((pullback.fst (component (beta P F) d) σ).app n q) =
      σ.app n ((pullback.snd (component (beta P F) d) σ).app n q) at hw
    exact hw.trans (congrArg (fun p ↦ σ.app n p.2) hq)
  · rintro ⟨x, hx, he⟩
    let a := SSet.yonedaEquiv.symm x
    let b := SSet.yonedaEquiv.symm z
    have e : a ≫ component (beta P F) d = b ≫ σ := by
      apply SSet.yonedaEquiv.injective
      simp only [SSet.yonedaEquiv_comp, a, b, Equiv.apply_symm_apply]
      exact he
    let q := pullback.lift a b e
    refine ⟨SSet.yonedaEquiv q, Prod.ext ?_ ?_⟩
    · change (support P F d).app n
        ((pullback.fst (component (beta P F) d) σ).app n (SSet.yonedaEquiv q)) = s
      rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
      exact hx
    · change (pullback.snd (component (beta P F) d) σ).app n (SSet.yonedaEquiv q) = z
      rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

theorem fiberSupportFamily_upperClosed :
    FiniteSimplexSubsets.IsUpperClosed (fiberSupportFamily P F σ) := by
  intro n s t z hst hz
  obtain ⟨x, hx, he⟩ := (mem_fiberSupportFamily P F σ s z).1 hz
  obtain ⟨y, hy, hβ⟩ := exists_enlarged_support P F x t (hx ▸ hst)
  exact (mem_fiberSupportFamily P F σ t z).2 ⟨y, hy, hβ.trans he⟩

private theorem nonempty_terminalValue [(terminalValue P F).KanComplex]
    (hK : IsWeaklyContractible (terminalValue P F)) (n : SimplexCategoryᵒᵖ) :
    Nonempty ((terminalValue P F).obj n) := by
  have ht := (trivialKanFibrations_terminal_iff_isWeaklyContractible_of_kanComplex _).2 hK
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at ht
  let A : SSet.{u} := Δ[n.unop.len]
  let B : SSet.{u} := ((⊥ : A.Subcomplex) : SSet.{u})
  let i : B ⟶ A := SSet.Subcomplex.ι _
  have : HasLiftingProperty i (SSet.stdSimplex.isTerminalObj₀.from (terminalValue P F)) :=
    ht i inferInstance
  let top : B ⟶ terminalValue P F := SSet.Subcomplex.isInitialBot.to _
  have sq : CommSq top i (SSet.stdSimplex.isTerminalObj₀.from (terminalValue P F))
      (SSet.stdSimplex.isTerminalObj₀.from A) :=
    ⟨SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact ⟨SSet.yonedaEquiv sq.lift⟩

theorem fiberSupportFamily_projection_surjective
    [(terminalValue P F).KanComplex] (hK : IsWeaklyContractible (terminalValue P F))
    (n : SimplexCategoryᵒᵖ) :
    Function.Surjective ((FiniteSimplexSubsets.projection (fiberSupportFamily P F σ)).app n) := by
  intro z
  obtain ⟨w⟩ := nonempty_terminalValue P F hK n
  obtain ⟨x, hx⟩ := beta_surjective P F w (σ.app n z)
  let s := (support P F d).app n x
  exact ⟨⟨(s, z), (mem_fiberSupportFamily P F σ s z).2 ⟨x, rfl, hx⟩⟩, rfl⟩

/-- The actual support image satisfies the original upward-closed family lemma. -/
theorem isWeaklyContractible_fiberSupportFamily
    [(terminalValue P F).KanComplex] (hK : IsWeaklyContractible (terminalValue P F)) :
    IsWeaklyContractible (fiberSupportFamily P F σ).toSSet :=
  FiniteSimplexSubsets.isWeaklyContractible hK _ (fiberSupportFamily_upperClosed P F σ)
    (fiberSupportFamily_projection_surjective P F σ hK)

private theorem mono_fiberSupportMap [Mono (supportBeta P F d)] :
    Mono (fiberSupportMap P F σ) := by
  constructor
  intro W a b e
  have hs : a ≫ pullback.snd (component (beta P F) d) σ =
      b ≫ pullback.snd (component (beta P F) d) σ := by
    simpa only [Category.assoc, fiberSupportMap, lift_snd] using congrArg (· ≫ snd _ _) e
  apply pullback.hom_ext _ hs
  apply (cancel_mono (supportBeta P F d)).1
  apply CartesianMonoidalCategory.hom_ext
  · simpa only [Category.assoc, fiberSupportMap, supportBeta, lift_fst] using
      congrArg (· ≫ fst _ _) e
  · simp only [Category.assoc, supportBeta, lift_snd, pullback.condition]
    simpa only [Category.assoc] using congrArg (· ≫ σ) hs

/-- Under the mixed monomorphism assumption in the printed argument, the
strict pullback along a simplex is weakly contractible. -/
theorem isWeaklyContractible_pullback_of_mono
    [(terminalValue P F).KanComplex] (hK : IsWeaklyContractible (terminalValue P F))
    [Mono (supportBeta P F d)] :
    IsWeaklyContractible (pullback (component (beta P F) d) σ) := by
  let : Mono (fiberSupportMap P F σ) := mono_fiberSupportMap P F σ
  exact (isWeaklyContractible_iff_of_iso (asIso (Subcomplex.toRange (fiberSupportMap P F σ)))).2
    (isWeaklyContractible_fiberSupportFamily P F σ hK)

/-! ### Weak contractibility of the strict pullback -/

private theorem pullback_app_ext {A B D : SSet.{u}} {p : A ⟶ D} {q : B ⟶ D}
    {n : SimplexCategoryᵒᵖ} {x y : (pullback p q).obj n}
    (h₁ : (pullback.fst p q).app n x = (pullback.fst p q).app n y)
    (h₂ : (pullback.snd p q).app n x = (pullback.snd p q).app n y) : x = y := by
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply SSet.yonedaEquiv.injective
    simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using h₁
  · apply SSet.yonedaEquiv.injective
    simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using h₂

private theorem pullback_app_exists {A B D : SSet.{u}} {p : A ⟶ D} {q : B ⟶ D}
    {n : SimplexCategoryᵒᵖ} {a : A.obj n} {b : B.obj n} (h : p.app n a = q.app n b) :
    ∃ x : (pullback p q).obj n, (pullback.fst p q).app n x = a ∧ (pullback.snd p q).app n x = b := by
  have he : SSet.yonedaEquiv.symm a ≫ p = SSet.yonedaEquiv.symm b ≫ q := by
    apply SSet.yonedaEquiv.injective
    simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using h
  refine ⟨SSet.yonedaEquiv (pullback.lift _ _ he), ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

private theorem pullback_condition_app {A B D : SSet.{u}} (p : A ⟶ D) (q : B ⟶ D)
    (n : SimplexCategoryᵒᵖ) (x : (pullback p q).obj n) :
    p.app n ((pullback.fst p q).app n x) = q.app n ((pullback.snd p q).app n x) :=
  congrArg (fun f : pullback p q ⟶ D ↦ f.app n x) pullback.condition

open FiniteSimplexSubsets

private theorem weakEquivalence_upperClosedProjection {K B : SSet.{u}} [K.KanComplex]
    (hK : IsWeaklyContractible K) (U : (finiteSimplexSubsets K ⊗ B).Subcomplex)
    (hU : ∀ (n : SimplexCategoryᵒᵖ) (s t : (finiteSimplexSubsets K).obj n) (z : B.obj n),
      s.val ⊆ t.val → (s, z) ∈ U.obj n → (t, z) ∈ U.obj n)
    (hs : ∀ (n : SimplexCategoryᵒᵖ) (z : B.obj n), ∃ s, (s, z) ∈ U.obj n) :
    simplicialGeometricWeakEquivalences (U.ι ≫ snd _ _) := by
  let π : U.toSSet ⟶ B := U.ι ≫ snd _ _
  apply simplicialGeometricWeakEquivalences_of_simplexPullbacks π
  intro m σ
  let j : finiteSimplexSubsets K ⊗ Δ[m] ⟶ finiteSimplexSubsets K ⊗ B :=
    lift (fst _ _) (snd _ _ ≫ σ)
  let W := U.preimage j
  let w : W.toSSet ⟶ U.toSSet := Subcomplex.lift (W.ι ≫ j) (by
    intro n _ h
    obtain ⟨x, rfl⟩ := h
    exact x.property)
  let c : W.toSSet ⟶ pullback π σ := pullback.lift w (projection W) (by
    simp [w, π, j, projection])
  have hc : IsIso c := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    rw [isIso_iff_bijective]
    have hf (x : W.toSSet.obj n) :
        (pullback.fst π σ).app n (c.app n x) = w.app n x :=
      congrArg (fun f : W.toSSet ⟶ U.toSSet ↦ f.app n x) (pullback.lift_fst _ _ _)
    have hg (x : W.toSSet.obj n) :
        (pullback.snd π σ).app n (c.app n x) = x.val.2 :=
      congrArg (fun f : W.toSSet ⟶ Δ[m] ↦ f.app n x) (pullback.lift_snd _ _ _)
    constructor
    · intro x y h
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg (fun a : U.toSSet.obj n ↦ a.val.1) ((hf x).symm.trans
          ((congrArg ((pullback.fst π σ).app n) h).trans (hf y)))
      · exact (hg x).symm.trans ((congrArg ((pullback.snd π σ).app n) h).trans (hg y))
    · intro q
      let a := (pullback.fst π σ).app n q
      let b := (pullback.snd π σ).app n q
      have h : a.val.2 = σ.app n b := pullback_condition_app π σ n q
      have hz : (a.val.1, b) ∈ W.obj n := by
        change (a.val.1, σ.app n b) ∈ U.obj n
        rw [← h]
        exact a.property
      let x : W.toSSet.obj n := ⟨(a.val.1, b), hz⟩
      refine ⟨x, pullback_app_ext ((hf x).trans ?_) (hg x)⟩
      exact Subtype.ext (Prod.ext rfl h.symm)
  exact (isWeaklyContractible_iff_of_iso (asIso c)).1
    (FiniteSimplexSubsets.isWeaklyContractible hK W (fun n s t z ↦ hU n s t (σ.app n z))
      (fun n z ↦ by obtain ⟨s, h⟩ := hs n (σ.app n z); exact ⟨⟨(s, z), h⟩, rfl⟩))

private abbrev restrictedValue (d : C) := (L P F).presheaf.value d

private def equalizingFamily {B : SSet.{u}} {d : C} (f g : B ⟶ restrictedValue P F d) :
    (finiteSimplexSubsets (terminalValue P F) ⊗ B).Subcomplex where
  obj n := {p | append P F p.1.val (f.app n p.2) = append P F p.1.val (g.app n p.2)}
  map a := by
    rintro ⟨s, x⟩ e
    change append P F (s.val.image ((terminalValue P F).map a)) (f.app _ (B.map a x)) =
      append P F (s.val.image ((terminalValue P F).map a)) (g.app _ (B.map a x))
    rw [f.naturality_apply, g.naturality_apply, ← append_map, ← append_map]
    exact congrArg ((restrictedValue P F d).map a) e

private theorem weakEquivalence_equalizingProjection {B : SSet.{u}} {d : C}
    [(terminalValue P F).KanComplex] (hK : IsWeaklyContractible (terminalValue P F))
    (f g : B ⟶ restrictedValue P F d)
    (hfg : f ≫ component (beta P F) d = g ≫ component (beta P F) d) :
    simplicialGeometricWeakEquivalences ((equalizingFamily P F f g).ι ≫ snd _ _) := by
  apply weakEquivalence_upperClosedProjection hK
  · intro n s t z hst h
    exact append_eq_of_subset P F hst h
  · intro n z
    obtain ⟨w⟩ := nonempty_terminalValue P F hK n
    obtain ⟨s, hs⟩ := (beta_eq_iff_common_enlargement P F w _ _).1
      (congrArg (fun q : B ⟶ (LPlus P F).presheaf.value d ↦ q.app n z) hfg)
    exact ⟨⟨insert w s, ⟨w, Finset.mem_insert_self _ _⟩⟩,
      append_eq_of_subset P F (Finset.subset_insert _ _) hs⟩

private def appendAlong {A : SSet.{u}} {d : C} (f : A ⟶ restrictedValue P F d)
    (t : A ⟶ finiteSimplexSubsets (terminalValue P F)) : A ⟶ restrictedValue P F d where
  app n := ↾fun x ↦ append P F (t.app n x).val (f.app n x)
  naturality m n a := by
    apply ConcreteCategory.hom_ext
    intro x
    change append P F (t.app n (A.map a x)).val (f.app n (A.map a x)) =
      (restrictedValue P F d).map a (append P F (t.app m x).val (f.app m x))
    rw [f.naturality_apply, t.naturality_apply]
    exact (append_map P F a _ _).symm

private theorem appendAlong_beta {A : SSet.{u}} {d : C} (f : A ⟶ restrictedValue P F d)
    (t : A ⟶ finiteSimplexSubsets (terminalValue P F)) :
    appendAlong P F f t ≫ component (beta P F) d = f ≫ component (beta P F) d := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  exact beta_append P F _ _

private abbrev strictFiber := pullback (component (beta P F) d) σ

private def appendInPullback {A : SSet.{u}} (f : A ⟶ strictFiber P F σ)
    (t : A ⟶ finiteSimplexSubsets (terminalValue P F)) : A ⟶ strictFiber P F σ :=
  pullback.lift (appendAlong P F (f ≫ pullback.fst _ _) t) (f ≫ pullback.snd _ _) (by
    rw [appendAlong_beta, Category.assoc, Category.assoc, pullback.condition])

private def interpolateSupport {A : SSet.{u}} {d : C} (f : A ⟶ restrictedValue P F d)
    (t : A ⟶ finiteSimplexSubsets (terminalValue P F))
    (h : (terminalValue P F ⊗ terminalValue P F) ⊗ I ⟶ terminalValue P F) :
    A ⊗ I ⟶ finiteSimplexSubsets (terminalValue P F) where
  app n := ↾fun p ↦ interpolate h ((support P F d).app n (f.app n p.1)) (t.app n p.1) p.2
  naturality _ _ a := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x, i⟩
    change interpolate h ((support P F d).app _ (f.app _ (A.map a x)))
      (t.app _ (A.map a x)) (I.map a i) = _
    rw [f.naturality_apply, (support P F d).naturality_apply, t.naturality_apply]
    exact (interpolate_map h a _ _ i).symm

open LeanFormalizations.Quasicategories

private theorem map_appendInPullback {A : SSet.{u}} [(terminalValue P F).KanComplex]
    (hK : IsWeaklyContractible (terminalValue P F)) (f : A ⟶ strictFiber P F σ)
    (t : A ⟶ finiteSimplexSubsets (terminalValue P F)) :
    toKanHomotopyCategory.map (appendInPullback P F σ f t) = toKanHomotopyCategory.map f := by
  obtain ⟨h, h₀, h₁⟩ := exists_interpolation (terminalValue P F) hK
  let f' := f ≫ pullback.fst (component (beta P F) d) σ
  let H := appendInPullback P F σ (fst A I ≫ f) (interpolateSupport P F f' t h)
  have hs : start A ≫ H = f := by
    apply pullback.hom_ext
    · rw [Category.assoc, show H ≫ pullback.fst _ _ =
        appendAlong P F ((fst A I ≫ f) ≫ pullback.fst _ _) (interpolateSupport P F f' t h)
        from pullback.lift_fst _ _ _]
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro x
      change append P F (interpolate h ((support P F d).app n (f'.app n x))
          (t.app n x) (endpointSimplex n coherentIso.x₀)).val (f'.app n x) = f'.app n x
      rw [interpolate_start h₀]
      exact append_of_subset_support P F _ _ (Finset.Subset.refl _)
    · simp only [Category.assoc, H, appendInPullback, pullback.lift_snd]
      rw [← Category.assoc, show start A ≫ fst A I = 𝟙 _ from (coherentIsoCylinder A).i₀_comp_r,
        Category.id_comp]
  have ht : finish A ≫ H = appendInPullback P F σ f t := by
    apply pullback.hom_ext
    · rw [Category.assoc, show H ≫ pullback.fst _ _ =
        appendAlong P F ((fst A I ≫ f) ≫ pullback.fst _ _) (interpolateSupport P F f' t h)
        from pullback.lift_fst _ _ _, appendInPullback, pullback.lift_fst]
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro x
      change append P F (interpolate h ((support P F d).app n (f'.app n x))
          (t.app n x) (endpointSimplex n coherentIso.x₁)).val (f'.app n x) =
        append P F (t.app n x).val (f'.app n x)
      rw [interpolate_finish h₁, ← append_union,
        append_of_subset_support P F _ _ (Finset.Subset.refl _)]
    · simp only [Category.assoc, H, appendInPullback, pullback.lift_snd]
      rw [← Category.assoc, show finish A ≫ fst A I = 𝟙 _ from (coherentIsoCylinder A).i₁_comp_r,
        Category.id_comp]
  simpa only [hs, ht] using (map_eq_of_intervalHomotopy H).symm

/-- The original strict pullback over any target simplex is weakly
contractible. The auxiliary cover records finite sets of labels that
equalize a point with the section obtained by lifting the target simplex. -/
theorem isWeaklyContractible_beta_pullback [(terminalValue P F).KanComplex]
    (hK : IsWeaklyContractible (terminalValue P F)) :
    IsWeaklyContractible (pullback (component (beta P F) d) σ) := by
  let Q := strictFiber P F σ
  let p : Q ⟶ Δ[m] := pullback.snd _ _
  obtain ⟨w⟩ := nonempty_terminalValue P F hK (op ⦋m⦌)
  obtain ⟨x, hx⟩ := beta_surjective P F w (SSet.yonedaEquiv σ)
  let l := SSet.yonedaEquiv.symm x
  have hl : l ≫ component (beta P F) d = σ := by
    apply SSet.yonedaEquiv.injective
    simpa only [SSet.yonedaEquiv_comp, l, Equiv.apply_symm_apply] using hx
  let s : (Δ[m] : SSet.{u}) ⟶ Q := pullback.lift l (𝟙 _) (hl.trans (Category.id_comp _).symm)
  have hs : s ≫ p = 𝟙 _ := pullback.lift_snd _ _ _
  let r : Q ⟶ restrictedValue P F d := pullback.fst _ _
  let g : Q ⟶ Q := p ≫ s
  have hg : g ≫ p = p := by simp [g, hs]
  have he : r ≫ component (beta P F) d = (g ≫ r) ≫ component (beta P F) d := by
    rw [Category.assoc, show r ≫ component (beta P F) d = p ≫ σ from pullback.condition,
      ← Category.assoc, hg]
  let E := equalizingFamily P F r (g ≫ r)
  let π : E.toSSet ⟶ Q := E.ι ≫ snd _ _
  let t : E.toSSet ⟶ finiteSimplexSubsets (terminalValue P F) := E.ι ≫ fst _ _
  have hπ : IsIso (toKanHomotopyCategory.map π) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (weakEquivalence_equalizingProjection P F hK r (g ≫ r) he)
  have happ : appendInPullback P F σ π t = appendInPullback P F σ (π ≫ g) t := by
    apply pullback.hom_ext
    · unfold appendInPullback
      rw [pullback.lift_fst, pullback.lift_fst]
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro x
      exact x.property
    · simp only [appendInPullback, pullback.lift_snd]
      exact ((Category.assoc π g p).trans (congrArg (π ≫ ·) hg)).symm
  have hmap : toKanHomotopyCategory.map (𝟙 Q) = toKanHomotopyCategory.map g := by
    apply (cancel_epi (toKanHomotopyCategory.map π)).1
    rw [← Functor.map_comp, ← Functor.map_comp, Category.comp_id,
      ← map_appendInPullback P F σ hK π t, ← map_appendInPullback P F σ hK (π ≫ g) t, happ]
  have hp : IsIso (toKanHomotopyCategory.map p) :=
    ⟨⟨toKanHomotopyCategory.map s, by rw [← Functor.map_comp]; exact hmap.symm.trans (CategoryTheory.Functor.map_id _ _),
      by rw [← Functor.map_comp, hs, CategoryTheory.Functor.map_id]⟩⟩
  exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 hp)).2
    (simplicialGeometricWeakEquivalences_stdSimplex _)

/-- HTT Lemma 5.5.9.7. The original comparison from the restricted
finite-product extension to the full extension is an objectwise weak
homotopy equivalence when the actual terminal value is a contractible Kan
complex. This also holds for the enriched products used by the Book. -/
theorem beta_weakEquivalence (d : C) [(terminalValue P F).KanComplex]
    (hK : IsWeaklyContractible (terminalValue P F)) :
    simplicialGeometricWeakEquivalences (component (beta P F) d) :=
  simplicialGeometricWeakEquivalences_of_simplexPullbacks _
    (fun _ σ ↦ isWeaklyContractible_beta_pullback P F σ hK)

end Diagram

namespace Ordinary

open CategoryTheory.Limits

variable (D : Type u) [SmallCategory D]

/-- The constant mapping simplicial sets of the ordinary opposite category. -/
@[instance_reducible, no_expose] def oppositeEnrichment : EnrichedCategory SSet.{u} D where
  Hom x y := (Functor.const _).obj (y ⟶ x)
  id x := { app _ := ↾fun _ ↦ 𝟙 x, naturality _ _ _ := rfl }
  comp _ _ _ := { app _ := ↾fun p ↦ p.2 ≫ p.1, naturality _ _ _ := rfl }
  id_comp _ _ := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro f
    exact Category.comp_id f
  comp_id _ _ := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro f
    exact Category.id_comp f
  assoc _ _ _ _ := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro f
    exact (Category.assoc _ _ _).symm

/-- The opposite of an ordinary category viewed as a simplicial category. -/
abbrev indexingCategory : SmallSimplicialCategory.{u} :=
  letI := oppositeEnrichment D
  EnrichedCat.of SSet.{u} D

/-- Ordinary finite products supply the enriched products used by the coends. -/
@[no_expose] def products [HasFiniteProducts D] : Products (indexingCategory D) where
  obj X := show D from ∏ᶜ (show Fin X.size → D from X.obj)
  ι X i := { app _ := ↾fun _ ↦ Pi.π (show Fin X.size → D from X.obj) i, naturality _ _ _ := rfl }
  bijective X d n := by
    let f : Fin X.size → D := X.obj
    let d' : D := d
    change Function.Bijective (fun h : d' ⟶ ∏ᶜ f ↦ fun i ↦ h ≫ Pi.π f i)
    exact ⟨fun _ _ e ↦ Pi.hom_ext _ _ fun i ↦ congrFun e i,
      fun f ↦ ⟨Pi.lift f, funext (Pi.lift_comp_π f)⟩⟩

/-- The original covariant functor as a simplicial presheaf on the opposite. -/
@[no_expose] def diagram (G : D ⥤ SSet.{u}) : SimplicialPresheafDiagram (indexingCategory D) :=
  ⟨SimplicialPresheaf.ofAction (fun x ↦ G.obj x)
    (fun x y ↦ {
      app n := ↾fun p ↦ (G.map p.1).app n p.2
      naturality _ _ a := by
        apply ConcreteCategory.hom_ext
        rintro ⟨f, v⟩
        exact (G.map f).naturality_apply a v })
    (fun x ↦ by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro v
      exact congrArg (fun f : G.obj x ⟶ G.obj x ↦ f.app n v) (G.map_id x))
    (fun x y z ↦ by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, g, v⟩
      exact congrArg (fun a : G.obj z ⟶ G.obj x ↦ a.app n v) (G.map_comp g f))⟩

/-- The empty product used by the ordinary comparison is terminal in the
original variance. -/
@[no_expose] def terminalObjIsTerminal [HasFiniteProducts D] :
    IsTerminal (show D from (products D).terminalObj) := by
  let f : Fin 0 → D := Fin.elim0
  change IsTerminal (∏ᶜ f)
  exact IsTerminal.ofUniqueHom (fun _ ↦ Pi.lift fun i ↦ i.elim0)
    (fun _ _ ↦ Pi.hom_ext _ _ fun i ↦ i.elim0)

/-- HTT Lemma 5.5.9.7 for an ordinary small category and a covariant
simplicial-set-valued functor. The empty product is the chosen terminal object. -/
theorem beta_weakEquivalence [HasFiniteProducts D] (G : D ⥤ SSet.{u})
    [(G.obj (products D).terminalObj).KanComplex]
    (hK : IsWeaklyContractible (G.obj (products D).terminalObj)) (d : D) :
    simplicialGeometricWeakEquivalences
      (SimplicialPresheafDiagram.component (Diagram.beta (products D) (diagram D G)) d) := by
  have : (Diagram.terminalValue (products D) (diagram D G)).KanComplex := by
    change (G.obj (products D).terminalObj).KanComplex
    infer_instance
  exact Diagram.beta_weakEquivalence (products D) (diagram D G) d hK

end Ordinary

end HigherToposTheory.EnrichedProductReflection

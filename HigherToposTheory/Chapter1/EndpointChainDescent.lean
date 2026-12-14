module

public import HigherToposTheory.Chapter1.EndpointChainRepresentatives

/-!
# Descent from the ordinal thickenings

A simplicial family of enriched functors on simplices of the ordinary
nerve descends to the finite-chain category. The proof uses a common
source for two representatives of the same flag and a common ordinal
for composition. It works in every hom degree, including for simplex
operators which remove the top support of the chosen representative.
-/

@[expose] public section

open CategoryTheory Opposite SimplicialThickening
open scoped Classical Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.EndpointChain

noncomputable section

namespace Cell

variable {C : SmallSimplicialCategory.{u}} {k : SimplexCategoryᵒᵖ}

theorem composite_congr {X Y Z X' Y' Z' : C}
    {p : (X ⟶[SSet.{u}] Y).obj k} {q : (Y ⟶[SSet.{u}] Z).obj k}
    {p' : (X' ⟶[SSet.{u}] Y').obj k} {q' : (Y' ⟶[SSet.{u}] Z').obj k}
    (h : Cell.mk X Y p = Cell.mk X' Y' p') (h' : Cell.mk Y Z q = Cell.mk Y' Z' q') :
    composite (C := C) p q = composite (C := C) p' q' := by
  obtain rfl : X = X' := congrArg src h
  obtain rfl : Y = Y' := congrArg tgt h
  obtain rfl : Z = Z' := congrArg tgt h'
  rw [mk_injective X Y h, mk_injective Y Z h']

end Cell

variable {A : Type u} [PartialOrder A] {m n : ℕ}
  {k l : SimplexCategoryᵒᵖ} {D : SmallSimplicialCategory.{u}}

/-- Regard an ordered labelling as a simplex of the ordinary nerve. -/
def simplex (f : Index.{u} n →o A) : (nerve A).obj (op ⦋n⦌) :=
  (show Fin (n + 1) →o A from ⟨fun i ↦ f ⟨i⟩, fun _ _ h ↦ f.monotone h⟩).toFunctor

theorem simplex_labels {k : SimplexCategoryᵒᵖ} (s : (nerve A).obj k) :
    simplex (labels s) = s := nerve.ext_of_isThin rfl

/-- A family of enriched functors, evaluated at one labelling. -/
def chart (η : nerve A ⟶ simplicialNerveFunctor.obj D)
    (f : Index.{u} n →o A) : Thick.{u} n ⟶ D :=
  η.app (op ⦋n⦌) (simplex f)

theorem chart_comp (η : nerve A ⟶ simplicialNerveFunctor.obj D)
    (f : Index.{u} m →o Index.{u} n) (g : Index.{u} n →o A) :
    chart η (g.comp f) = thickMap f ≫ chart η g := by
  let α : ⦋m⦌ ⟶ ⦋n⦌ :=
    SimplexCategory.mkHom ⟨fun i ↦ (f ⟨i⟩).down, fun _ _ h ↦ f.monotone h⟩
  have hα : simplex (g.comp f) = (nerve A).map α.op (simplex g) :=
    nerve.ext_of_isThin rfl
  unfold chart
  rw [hα]
  exact η.naturality_apply α.op (simplex g)

/-- Evaluate at the vertex corresponding to a single label. -/
def vertex (η : nerve A ⟶ simplicialNerveFunctor.obj D) (a : A) : D :=
  (chart η (OrderHom.const (Index.{u} 0) a)).obj ⟨⟨0⟩⟩

theorem chart_obj (η : nerve A ⟶ simplicialNerveFunctor.obj D)
    (f : Index.{u} n →o A) (i : Thick.{u} n) :
    (chart η f).obj i = vertex η (f i.as) := by
  let c := OrderHom.const (Index.{u} 0) i.as
  exact congrArg (fun F : Thick.{u} 0 ⟶ D ↦ F.obj ⟨⟨0⟩⟩) (chart_comp η c f).symm

variable (η : nerve A ⟶ simplicialNerveFunctor.obj D)

/-- Independence of a representative. We compare arbitrary and injective
labellings by a common ordinal, not by picking inverses to degenerate maps. -/
theorem push_eq_of_represent (f : Index.{u} n →o A) (p : Cell (Thick.{u} n) k)
    (g : Index.{u} m ↪o A) (q : Cell (Thick.{u} m) k)
    (h : Cell.push (simplexMap f) p = Cell.push (simplexMap g.toOrderHom) q) :
    Cell.push (chart η f) p = Cell.push (chart η g.toOrderHom) q := by
  obtain ⟨l, r, t, w, hr, ht, hf⟩ := commonSource f p g q h
  rw [← hr, ← ht, Cell.push_push, Cell.push_push, ← chart_comp, ← chart_comp, hf]

theorem exists_evaluation (x : Cell (flagCategory A) k) :
    ∃ y : Cell D k, ∀ (n : ℕ) (f : Index.{u} n →o A) (p : Cell (Thick.{u} n) k),
      Cell.push (simplexMap f) p = x → y = Cell.push (chart η f) p := by
  obtain ⟨m, g, q, hq, _⟩ := represent x
  exact ⟨Cell.push (chart η g.toOrderHom) q,
    fun _ f p h ↦ (push_eq_of_represent η f p g q (h.trans hq.symm)).symm⟩

/-- Evaluate a flag using any simplex representative. -/
def evaluate (x : Cell (flagCategory A) k) : Cell D k :=
  Classical.choose (exists_evaluation η x)

theorem evaluate_push (f : Index.{u} n →o A) (p : Cell (Thick.{u} n) k) :
    evaluate η (Cell.push (simplexMap f) p) = Cell.push (chart η f) p :=
  Classical.choose_spec (exists_evaluation η _) n f p rfl

theorem evaluate_src (p : Cell (flagCategory A) k) :
    (evaluate η p).src = vertex η p.src.val := by
  obtain ⟨n, f, x, rfl, _⟩ := represent p
  rw [evaluate_push]
  exact chart_obj η f.toOrderHom x.src

theorem evaluate_tgt (p : Cell (flagCategory A) k) :
    (evaluate η p).tgt = vertex η p.tgt.val := by
  obtain ⟨n, f, x, rfl, _⟩ := represent p
  rw [evaluate_push]
  exact chart_obj η f.toOrderHom x.tgt

theorem evaluate_restrict (α : k ⟶ l) (p : Cell (flagCategory A) k) :
    evaluate η (Cell.restrict α p) = Cell.restrict α (evaluate η p) := by
  obtain ⟨n, f, x, rfl, _⟩ := represent p
  rw [Cell.restrict_push, evaluate_push, evaluate_push, Cell.restrict_push]

theorem evaluate_identity (k : SimplexCategoryᵒᵖ) (a : A) :
    evaluate η (Cell.identity (C := flagCategory A) k ⟨a⟩) = Cell.identity k (vertex η a) := by
  let f := OrderHom.const (Index.{u} 0) a
  let i : Thick.{u} 0 := ⟨⟨0⟩⟩
  have h := evaluate_push η f (Cell.identity k i)
  rw [Cell.push_identity, Cell.push_identity] at h
  exact h

/-- The typed operation on a fixed hom simplex. -/
def onFlag {X Y : flagCategory A} (p : (X ⟶[SSet.{u}] Y).obj k) :
    (vertex η X.val ⟶[SSet.{u}] vertex η Y.val).obj k :=
  (evaluate η ⟨X, Y, p⟩).atEndpoints (evaluate_src η _) (evaluate_tgt η _)

theorem mk_onFlag {X Y : flagCategory A} (p : (X ⟶[SSet.{u}] Y).obj k) :
    Cell.mk _ _ (onFlag η (X := X) (Y := Y) p) = evaluate η ⟨X, Y, p⟩ :=
  Cell.mk_atEndpoints _ _ _

theorem evaluate_composite {X Y Z : flagCategory A} (p : (X ⟶[SSet.{u}] Y).obj k)
    (q : (Y ⟶[SSet.{u}] Z).obj k) :
    evaluate η (Cell.composite (C := flagCategory A) p q) =
      Cell.composite (C := D) (onFlag η (X := X) (Y := Y) p)
        (onFlag η (X := Y) (Y := Z) q) := by
  obtain ⟨n, f, i, j, l, p', q', hp, hq⟩ :=
    jointRepresent (a := X.val) (b := Y.val) (c := Z.val) (k := k) p q
  let u := simplexMap f.toOrderHom
  let x : Thick.{u} n := ⟨i⟩
  let y : Thick.{u} n := ⟨j⟩
  let z : Thick.{u} n := ⟨l⟩
  change (x ⟶[SSet.{u}] y).obj k at p'
  change (y ⟶[SSet.{u}] z).obj k at q'
  have he : Cell.push u (Cell.composite (C := Thick n) (X := x) (Y := y) (Z := z) p' q') =
      Cell.composite (C := flagCategory A) p q := by
    rw [Cell.push_composite]
    exact Cell.composite_congr hp hq
  rw [← he]
  change evaluate η (Cell.push (simplexMap f.toOrderHom) _) = _
  rw [evaluate_push, Cell.push_composite]
  refine Cell.composite_congr ?_ ?_
  · exact (evaluate_push η f.toOrderHom ⟨x, y, p'⟩).symm.trans
      ((congrArg (evaluate η) hp).trans (mk_onFlag η (X := X) (Y := Y) p).symm)
  · exact (evaluate_push η f.toOrderHom ⟨y, z, q'⟩).symm.trans
      ((congrArg (evaluate η) hq).trans (mk_onFlag η (X := Y) (Y := Z) q).symm)

/-- The enriched functor determined by the compatible family on the ordinals. -/
def descend : flagCategory A ⟶ D where
  obj X := vertex η X.val
  map X Y :=
    { app _ := ↾fun p ↦ onFlag η (X := X) (Y := Y) p
      naturality k l α := by
        apply ConcreteCategory.hom_ext
        intro p
        apply Cell.mk_injective _ _
        exact (mk_onFlag η (X := X) (Y := Y) ((X ⟶[SSet.{u}] Y).map α p)).trans
          ((evaluate_restrict η α ⟨X, Y, p⟩).trans
            (congrArg (Cell.restrict α) (mk_onFlag η (X := X) (Y := Y) p).symm)) }
  map_id X := by
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro _
    apply Cell.mk_injective _ _
    exact (mk_onFlag η (X := X) (Y := X) ((eId SSet.{u} X).app k PUnit.unit)).trans
      (evaluate_identity η k X.val)
  map_comp X Y Z := by
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro p
    apply Cell.mk_injective _ _
    exact (mk_onFlag η (X := X) (Y := Z) ((eComp SSet.{u} X Y Z).app k p)).trans
      (evaluate_composite η (X := X) (Y := Y) (Z := Z) p.1 p.2)

theorem push_descend (p : Cell (flagCategory A) k) :
    Cell.push (descend η) p = evaluate η p :=
  mk_onFlag η (X := p.src) (Y := p.tgt) p.val

theorem simplexMap_descend (f : Index.{u} n →o A) :
    simplexMap f ≫ descend η = chart η f := by
  apply Cell.functor_ext
  intro k p
  rw [← Cell.push_push, push_descend, evaluate_push]

/-- The given family is recovered on all simplices, not just on vertices. -/
theorem factor : flagNerve A ≫ simplicialNerveFunctor.map (descend η) = η := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro s
  change simplexMap (labels s) ≫ descend η = η.app k s
  rw [simplexMap_descend]
  exact congrArg (η.app k) (simplex_labels s)

/-- Functors on the finite-chain category are determined on the ordinal thickenings. -/
theorem flag_hom_ext {F G : flagCategory A ⟶ D}
    (h : flagNerve A ≫ simplicialNerveFunctor.map F =
      flagNerve A ≫ simplicialNerveFunctor.map G) : F = G := by
  apply Cell.functor_ext
  intro k p
  obtain ⟨n, f, x, rfl, _⟩ := represent p
  have he : simplexMap f.toOrderHom ≫ F = simplexMap f.toOrderHom ≫ G :=
    congrArg (fun θ ↦ chart θ f.toOrderHom) h
  rw [Cell.push_push, Cell.push_push, he]

end

end HigherToposTheory.EndpointChain

module

public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Category.Grp.Basic

/-!
# Hom complexes out of a mapping cone (HTT 4.4.5.1 input)

Step 3 of Hub #4097. Adapted from Yonoha's (uncompiled) §3 receiver code in the
[fourth comment](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4097#issuecomment-8029730315)
on Hub #4097: the cone decomposition, the sign involution, the fiber differential step and the
regrading (`coneCochainRaw`, `negOnePow_mul_self`, `cochainSignEquiv`, `coneCochainSigned`,
`fibHomStep`, `cochainRegrade`) follow that code closely. For a cochain
map `f : U ⟶ V` in a preadditive category with binary biproducts and a test complex `W`, the stock
cone decomposition `γ ↦ (inr^* γ, inl^* γ)` of `Hom^q(Cone f, W)` (inverse `descCochain`), with the
sign `(-1)^q` on the second coordinate, is an isomorphism of cochain complexes of abelian groups

  `homConeIso f : Hom(Cone f, W) ≅ Fib(f^*)`,

where `Fib(f^*)^q = Hom^q(V, W) × Hom^{q-1}(U, W)` with `d(β, h) = (δβ, f^*β - δh)` (`fibHom`).
The differential equation is `coneCochainSigned_δ`, from the stock `mappingCone.δ_descCochain`;
the first projection is `inr^*` (`homConeIso_hom_f_fst`) and the second coordinate of
`descCochain a b` is `(-1)^q a` (`homConeIso_hom_f_descCochain`).

Not covered: naturality in `W`, the covariant `Hom(W, Fib g)` version, and the application of
`Γ T` to this isomorphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

noncomputable section
universe u v
namespace HigherToposTheory.HomComplexConeFiber
variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasBinaryBiproducts C]
  {U V W : CochainComplex C ℤ} (f : U ⟶ V)

/-- The stock cone decomposition `γ ↦ (inr^* γ, inl^* γ)` with inverse `descCochain`. -/
def coneCochainRaw (m q : ℤ) (hm : m + 1 = q) :
    Cochain (mappingCone f) W q ≃+
      (Cochain V W q × Cochain U W m) where
  toFun z := ((Cochain.ofHom (mappingCone.inr f)).comp z (zero_add q),
    (mappingCone.inl f).comp z (by omega))
  invFun z := mappingCone.descCochain f z.2 z.1 hm
  left_inv z :=
    (mappingCone.ext_cochain_from_iff f m q hm).2 ⟨by simp, by simp⟩
  right_inv z := by
    rcases z with ⟨b,a⟩
    simp
  map_add' x y := by
    apply Prod.ext <;> simp [Cochain.comp_add]

theorem negOnePow_mul_self (q : ℤ) :
    q.negOnePow * q.negOnePow = 1 := by
  rw [← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul]

/-- Multiplication by the sign `(-1)^q`, an involution. -/
def cochainSignEquiv (q : ℤ) (X Y : CochainComplex C ℤ) (p : ℤ) :
    Cochain X Y p ≃+ Cochain X Y p where
  toFun x := q.negOnePow • x
  invFun x := q.negOnePow • x
  left_inv x := by
    change q.negOnePow • q.negOnePow • x = x
    rw [smul_smul, negOnePow_mul_self, one_smul]
  right_inv x := by
    change q.negOnePow • q.negOnePow • x = x
    rw [smul_smul, negOnePow_mul_self, one_smul]
  map_add' x y := smul_add _ _ _

/-- The signed cone decomposition `γ ↦ (inr^* γ, (-1)^q inl^* γ)`. -/
def coneCochainSigned (m q : ℤ) (hm : m + 1 = q) :
    Cochain (mappingCone f) W q ≃+
      (Cochain V W q × Cochain U W m) :=
  (coneCochainRaw (W := W) f m q hm).trans
    (AddEquiv.prodCongr (AddEquiv.refl _) (cochainSignEquiv q U W m))

/-- The mapping-fiber differential `(β, h) ↦ (δβ, f^*β - δh)` with separate degrees. -/
def fibHomStep (m q q' : ℤ) :
    (Cochain V W q × Cochain U W m) →+
      (Cochain V W q' × Cochain U W q) where
  toFun z := (δ q q' z.1,
    (Cochain.ofHom f).comp z.1 (zero_add q) - δ m q z.2)
  map_zero' := by simp
  map_add' x y := by
    apply Prod.ext
    · simp
    · simp only [Prod.fst_add, Prod.snd_add, Cochain.comp_add, δ_add]; abel

theorem coneCochainSigned_apply (m q : ℤ) (hm : m + 1 = q) (γ : Cochain (mappingCone f) W q) :
    coneCochainSigned f m q hm γ = ((Cochain.ofHom (mappingCone.inr f)).comp γ (zero_add q),
      q.negOnePow • (mappingCone.inl f).comp γ (by omega)) :=
  rfl

theorem coneCochainSigned_descCochain (m q : ℤ) (hm : m + 1 = q) (a : Cochain U W m)
    (b : Cochain V W q) :
    coneCochainSigned f m q hm (mappingCone.descCochain f a b hm) = (b, q.negOnePow • a) := by
  rw [coneCochainSigned_apply]
  ext1
  · simp
  · simp

omit [HasBinaryBiproducts C] in
theorem fibHomStep_apply (m q q' : ℤ) (z : Cochain V W q × Cochain U W m) :
    fibHomStep f m q q' z = (δ q q' z.1, (Cochain.ofHom f).comp z.1 (zero_add q) - δ m q z.2) :=
  rfl

/-- The signed cone decomposition intertwines the Hom-complex differential of `Cone f` with the
mapping-fiber differential of `f^*` (adapted from the §3 receiver code on Hub #4097). -/
theorem coneCochainSigned_δ (m q q' : ℤ) (hm : m + 1 = q) (hq' : q + 1 = q')
    (γ : Cochain (mappingCone f) W q) :
    coneCochainSigned f q q' hq' (δ q q' γ) =
      fibHomStep f m q q' (coneCochainSigned f m q hm γ) := by
  obtain ⟨⟨b, a⟩, rfl⟩ := (coneCochainRaw (W := W) f m q hm).symm.surjective γ
  change coneCochainSigned f q q' hq' (δ q q' (mappingCone.descCochain f a b hm)) =
    fibHomStep f m q q' (coneCochainSigned f m q hm (mappingCone.descCochain f a b hm))
  rw [mappingCone.δ_descCochain f a b hm q' hq']
  change coneCochainSigned f q q' hq' (mappingCone.descCochain f
      (δ m q a + q'.negOnePow • (Cochain.ofHom f).comp b (zero_add q)) (δ q q' b) hq') = _
  rw [coneCochainSigned_descCochain, coneCochainSigned_descCochain, fibHomStep_apply]
  have hs : q'.negOnePow = -q.negOnePow := by rw [← hq', Int.negOnePow_succ]
  ext1
  · rfl
  · dsimp only
    rw [smul_add, smul_smul, negOnePow_mul_self, one_smul, δ_units_smul, hs, Units.neg_smul]
    abel


/-- Regrading of cochains along an equality of degrees. -/
def cochainRegrade (X Y : CochainComplex C ℤ) {p p' : ℤ} (h : p = p') :
    Cochain X Y p ≃+ Cochain X Y p' := by
  subst h
  exact AddEquiv.refl _

omit [HasBinaryBiproducts C] in
theorem cochainRegrade_δ (X Y : CochainComplex C ℤ) {p p' : ℤ} (h : p = p') (n : ℤ)
    (z : Cochain X Y n) : cochainRegrade X Y h (δ n p z) = δ n p' z := by
  subst h; rfl

omit [HasBinaryBiproducts C] in
theorem δ_cochainRegrade (X Y : CochainComplex C ℤ) {p p' : ℤ} (h : p = p') (m : ℤ)
    (z : Cochain X Y p) : δ p' m (cochainRegrade X Y h z) = δ p m z := by
  subst h; rfl

omit [HasBinaryBiproducts C] in
theorem cochainRegrade_comp {X Y Z : CochainComplex C ℤ} {a b p p' : ℤ} (h : p = p')
    (x : Cochain X Y a) (y : Cochain Y Z b) (hp : a + b = p) :
    cochainRegrade X Z h (x.comp y hp) = x.comp y (hp.trans h) := by
  subst h; rfl

omit [HasBinaryBiproducts C] in
theorem cochainRegrade_smul (X Y : CochainComplex C ℤ) {p p' : ℤ} (h : p = p') (u : ℤˣ)
    (z : Cochain X Y p) : cochainRegrade X Y h (u • z) = u • cochainRegrade X Y h z := by
  subst h; rfl

omit [HasBinaryBiproducts C] in
theorem cochainRegrade_sub (X Y : CochainComplex C ℤ) {p p' : ℤ} (h : p = p')
    (z z' : Cochain X Y p) :
    cochainRegrade X Y h (z - z') = cochainRegrade X Y h z - cochainRegrade X Y h z' :=
  map_sub _ _ _

variable (W) in
/-- The differential of the mapping fiber of `f^* : Hom(V, W) ⟶ Hom(U, W)`:
`(β, h) ↦ (δβ, f^*β - δh)`. -/
def fibHomD (i j : ℤ) (hij : i + 1 = j) :
    (Cochain V W i × Cochain U W (i - 1)) →+ (Cochain V W j × Cochain U W (j - 1)) :=
  ((AddEquiv.refl _).prodCongr (cochainRegrade U W (show i = j - 1 by omega))).toAddMonoidHom.comp
    (fibHomStep f (i - 1) i j)

variable (W) in
/-- The mapping fiber `Fib(f^*)` of `f^* : Hom(V, W) ⟶ Hom(U, W)`, with
`Fib(f^*)^q = Hom^q(V, W) × Hom^{q-1}(U, W)` and `d(β, h) = (δβ, f^*β - δh)`. -/
def fibHom : CochainComplex AddCommGrpCat.{v} ℤ where
  X q := AddCommGrpCat.of (Cochain V W q × Cochain U W (q - 1))
  d i j := if hij : i + 1 = j then AddCommGrpCat.ofHom (fibHomD W f i j hij) else 0
  shape i j hij := dite_eq_right (by simpa using hij)
  d_comp_d' i j k hij hjk := by
    simp only [ComplexShape.up_Rel] at hij hjk
    rw [dite_eq_left hij, dite_eq_left hjk]
    ext ⟨b, a⟩ : 2
    refine Prod.ext ?_ ?_
    · exact δ_δ _ _ _ _
    · change cochainRegrade U W _ ((Cochain.ofHom f).comp (δ i j b) (zero_add j) -
        δ (j - 1) j
          (cochainRegrade U W _ ((Cochain.ofHom f).comp b (zero_add i) - δ (i - 1) i a))) = 0
      rw [δ_cochainRegrade, δ_sub, δ_δ, sub_zero, δ_ofHom_comp, sub_self, map_zero]


theorem coneCochainSigned_regrade (i j : ℤ) (hij : i + 1 = j) (hj : j - 1 + 1 = j)
    (z : Cochain (mappingCone f) W j) :
    coneCochainSigned f (j - 1) j hj z =
      ((AddEquiv.refl _).prodCongr (cochainRegrade U W (show i = j - 1 by omega)))
        (coneCochainSigned f i j hij z) := by
  rw [coneCochainSigned_apply, coneCochainSigned_apply]
  ext1
  · rfl
  · change _ = cochainRegrade U W _ (j.negOnePow • (mappingCone.inl f).comp z _)
    rw [cochainRegrade_smul, cochainRegrade_comp]

/-- **Contravariant Hom-complex cone/fiber isomorphism.** For a cochain map `f : U ⟶ V` and a test
complex `W`, `γ ↦ (inr^* γ, (-1)^q inl^* γ)` is an isomorphism of cochain complexes of abelian
groups `Hom(Cone f, W) ≅ Fib(f^*)` (adapted from the §3 receiver code on Hub #4097). -/
def homConeIso : HomComplex (mappingCone f) W ≅ fibHom W f :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q ↦ (coneCochainSigned f (q - 1) q (by omega)).toAddCommGrpIso) (by
      intro i j hij
      simp only [ComplexShape.up_Rel] at hij
      ext γ : 2
      change (fibHom W f).d i j (coneCochainSigned f (i - 1) i (by omega) γ) =
        coneCochainSigned f (j - 1) j (by omega) (δ i j γ)
      rw [show (fibHom W f).d i j = AddCommGrpCat.ofHom (fibHomD W f i j hij) from
        dite_eq_left hij]
      change ((AddEquiv.refl _).prodCongr (cochainRegrade U W _))
        (fibHomStep f (i - 1) i j (coneCochainSigned f (i - 1) i _ γ)) = _
      rw [← coneCochainSigned_δ f (i - 1) i j (by omega) hij,
        coneCochainSigned_regrade f i j hij (by omega)])

/-- The cone/fiber isomorphism is compatible with the projections to `Hom(V, W)`. -/
theorem homConeIso_hom_f_fst (q : ℤ) (γ : Cochain (mappingCone f) W q) :
    ((homConeIso f).hom.f q γ).1 = (Cochain.ofHom (mappingCone.inr f)).comp γ (zero_add q) :=
  rfl

/-- The second coordinate of the cone/fiber isomorphism on `descCochain a b` is `(-1)^q a`. -/
theorem homConeIso_hom_f_descCochain (q : ℤ) (a : Cochain U W (q - 1)) (b : Cochain V W q) :
    (homConeIso f).hom.f q (mappingCone.descCochain f a b (by omega)) = (b, q.negOnePow • a) :=
  coneCochainSigned_descCochain f (q - 1) q (by omega) a b

end HigherToposTheory.HomComplexConeFiber

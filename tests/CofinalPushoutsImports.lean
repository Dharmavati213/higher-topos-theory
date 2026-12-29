import HigherToposTheory.Chapter4.CofinalPushouts

open CategoryTheory Limits
open scoped Simplicial

universe u

section NarrowImportChecks

#check @HigherToposTheory.isRightAnodyne_of_isPushout
#check @HigherToposTheory.isCofinal_of_isPushout_of_mono_left
#check @HigherToposTheory.isCofinal_of_isPushout_of_mono_top
#check @HigherToposTheory.isCofinal_of_isPushout
#check @HigherToposTheory.isLeftCofinal_iff_isCofinal_opFunctor
#check @HigherToposTheory.isLeftAnodyne_of_isPushout
#check @HigherToposTheory.isLeftCofinal_of_isPushout_of_mono_left
#check @HigherToposTheory.isLeftCofinal_of_isPushout_of_mono_top
#check @HigherToposTheory.isLeftCofinal_of_isPushout
#check @HigherToposTheory.isCofinal_of_isPushout_of_isCofinal
#check @HigherToposTheory.isCofinal_of_isPushout_of_isRightAnodyne
#check @HigherToposTheory.isRightAnodyne_of_isPushout_of_isRightAnodyne_of_mono
#check @HigherToposTheory.isLeftAnodyne_of_isPushout_of_isLeftAnodyne_of_mono
#check @HigherToposTheory.exists_isPushout_isRightAnodyne_not_isRightAnodyne

example {A B A' B' : SSet.{u}}
    {g : A ⟶ A'} {f : A ⟶ B} {f' : A' ⟶ B'} {g' : B ⟶ B'}
    (h : IsPushout g f f' g') (hf : HigherToposTheory.IsCofinal f)
    (hmono : Mono f ∨ Mono g) :
    HigherToposTheory.IsCofinal f' :=
  HigherToposTheory.isCofinal_of_isPushout h hf hmono

example {A B A' B' : SSet.{u}}
    {g : A ⟶ A'} {f : A ⟶ B} {f' : A' ⟶ B'} {g' : B ⟶ B'}
    (h : IsPushout g f f' g') (hf : LeanFormalizations.Quasicategories.IsLeftCofinal f)
    (hmono : Mono f ∨ Mono g) :
    LeanFormalizations.Quasicategories.IsLeftCofinal f' :=
  HigherToposTheory.isLeftCofinal_of_isPushout h hf hmono

example {A A' A'' PA B B' B'' PB : SSet.{u}}
    {u : A ⟶ A'} {a : A ⟶ A''} {lA : A' ⟶ PA} {rA : A'' ⟶ PA} (hA : IsPushout u a lA rA) [Mono u]
    {v : B ⟶ B'} {b : B ⟶ B''} {lB : B' ⟶ PB} {rB : B'' ⟶ PB} (hB : IsPushout v b lB rB) [Mono v]
    {f : A ⟶ B} {f' : A' ⟶ B'} {f'' : A'' ⟶ B''} (φ : PA ⟶ PB) [Mono φ]
    (hu : u ≫ f' = f ≫ v) (ha : a ≫ f'' = f ≫ b)
    (hl : lA ≫ φ = f' ≫ lB) (hr : rA ≫ φ = f'' ≫ rB)
    (hf : HigherToposTheory.IsRightAnodyne f)
    (hf' : HigherToposTheory.IsRightAnodyne f')
    (hf'' : HigherToposTheory.IsRightAnodyne f'') :
    HigherToposTheory.IsRightAnodyne φ :=
  HigherToposTheory.isRightAnodyne_of_isPushout_of_isRightAnodyne_of_mono
    hA hB φ hu ha hl hr hf hf' hf''

end NarrowImportChecks

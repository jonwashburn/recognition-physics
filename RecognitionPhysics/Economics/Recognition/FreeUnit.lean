import Mathlib

namespace RecognitionPhysics
namespace Economics
namespace Recognition
namespace FreeUnit

noncomputable section

abbrev PosReal := { x : ℝ // 0 < x }

def oneP : PosReal := ⟨1, one_pos⟩
def twoP : PosReal := ⟨2, two_pos⟩

private lemma coe_oneP : (oneP : ℝ) = 1 := rfl
private lemma coe_twoP : (twoP : ℝ) = 2 := rfl

private lemma coe_mul (a b : PosReal) :
    ((a * b : PosReal) : ℝ) = (a : ℝ) * (b : ℝ) := rfl

private lemma coe_div (a b : PosReal) :
    ((a / b : PosReal) : ℝ) = (a : ℝ) / (b : ℝ) := rfl

private lemma pos_ne (a : PosReal) : (a : ℝ) ≠ 0 := ne_of_gt a.property

private lemma pos_mul_one (x : PosReal) : x * oneP = x := by
  apply Subtype.ext
  rw [coe_mul, coe_oneP, mul_one]

private lemma pos_one_mul (x : PosReal) : oneP * x = x := by
  apply Subtype.ext
  rw [coe_mul, coe_oneP, one_mul]

private lemma pos_div_one (x : PosReal) : x / oneP = x := by
  apply Subtype.ext
  rw [coe_div, coe_oneP, div_one]

private lemma pos_div_self (x : PosReal) : x / x = oneP := by
  apply Subtype.ext
  rw [coe_div, coe_oneP, div_self (pos_ne x)]

private lemma pos_mul_div_cancel (y x : PosReal) : y * (x / y) = x := by
  apply Subtype.ext
  rw [coe_mul, coe_div]
  exact mul_div_cancel₀ _ (pos_ne y)

private lemma pos_mul_div_mul (k a b : PosReal) :
    (k * a) / (k * b) = a / b := by
  apply Subtype.ext
  rw [coe_div, coe_mul, coe_mul, coe_div]
  exact mul_div_mul_left (a : ℝ) (b : ℝ) (pos_ne k)

private lemma pos_div_scale (a c b : PosReal) :
    a / (c * b) = (a / b) / c := by
  apply Subtype.ext
  rw [coe_div, coe_mul, coe_div, coe_div]
  have hc := pos_ne c
  have hb := pos_ne b
  field_simp [hc, hb]

private lemma pos_three_cancel (a b c d : PosReal) :
    (a / b) * (b / c) * (c / d) = a / d := by
  apply Subtype.ext
  rw [coe_mul, coe_mul, coe_div, coe_div, coe_div, coe_div]
  have hb := pos_ne b
  have hc := pos_ne c
  field_simp [hb, hc]

private lemma pos_one_mul_one (u : PosReal) : oneP * u * oneP = u := by
  rw [pos_one_mul, pos_mul_one]

private lemma one_div_two_lt_one : oneP / twoP < oneP := by
  have h : ((oneP / twoP : PosReal) : ℝ) < (oneP : ℝ) := by
    rw [coe_div, coe_oneP, coe_twoP]
    norm_num
  exact h

private lemma one_ne_two : oneP ≠ twoP := by
  intro h
  have : (1 : ℝ) = 2 := by
    simpa [coe_oneP, coe_twoP] using congrArg Subtype.val h
  norm_num at this

def ScaleFree {α : Type*} (f : PosReal → α) : Prop :=
  ∀ c x : PosReal, f (c * x) = f x

def ScaleFreePair {α : Type*} (g : PosReal → PosReal → α) : Prop :=
  ∀ c x y : PosReal, g (c * x) (c * y) = g x y

theorem scaleFree_oneSlot_constant {α : Type*} (f : PosReal → α)
    (hf : ScaleFree f) (x y : PosReal) : f x = f y := by
  have hx : f x = f oneP := by
    have h := hf x oneP
    rwa [pos_mul_one] at h
  have hy : f y = f oneP := by
    have h := hf y oneP
    rwa [pos_mul_one] at h
  rw [hx, hy]

theorem scaleFree_oneSlot_exists_constant {α : Type*} (f : PosReal → α)
    (hf : ScaleFree f) : ∃ k : α, ∀ x : PosReal, f x = k :=
  ⟨f oneP, fun x => scaleFree_oneSlot_constant f hf x oneP⟩

theorem ratio_scaleFree (c x y : PosReal) : (c * x) / (c * y) = x / y :=
  pos_mul_div_mul c x y

theorem ratio_not_constant :
    ¬ ∃ k : PosReal, ∀ x y : PosReal, x / y = k := by
  rintro ⟨k, hk⟩
  have h1 : oneP / oneP = k := hk oneP oneP
  have h2 : twoP / oneP = k := hk twoP oneP
  have hEq : oneP / oneP = twoP / oneP := h1.trans h2.symm
  rw [pos_div_self, pos_div_one] at hEq
  exact one_ne_two hEq

theorem scaleFree_pair_factors_through_ratio {α : Type*}
    (g : PosReal → PosReal → α) (hg : ScaleFreePair g) :
    ∃ h : PosReal → α, ∀ x y : PosReal, g x y = h (x / y) := by
  refine ⟨fun r => g r oneP, ?_⟩
  intro x y
  have hxy : y * (x / y) = x := pos_mul_div_cancel y x
  have hy1 : y * oneP = y := pos_mul_one y
  calc
    g x y = g (y * (x / y)) (y * oneP) := by rw [hxy, hy1]
    _ = g (x / y) oneP := hg y (x / y) oneP

theorem scaleFree_pair_factor_unique {α : Type*}
    (g : PosReal → PosReal → α) (h h' : PosReal → α)
    (hh : ∀ x y : PosReal, g x y = h (x / y))
    (hh' : ∀ x y : PosReal, g x y = h' (x / y)) : h = h' := by
  funext r
  have : h (r / oneP) = h' (r / oneP) := (hh r oneP).symm.trans (hh' r oneP)
  rwa [pos_div_one] at this

theorem one_slot_lemma {α : Type*} (f : PosReal → α) (hf : ScaleFree f)
    (g : PosReal → PosReal → α) (hg : ScaleFreePair g) :
    (∀ x y : PosReal, f x = f y) ∧
    (∃ h : PosReal → α, ∀ x y : PosReal, g x y = h (x / y)) ∧
    (¬ ∃ k : PosReal, ∀ x y : PosReal, x / y = k) :=
  ⟨fun x y => scaleFree_oneSlot_constant f hf x y,
   scaleFree_pair_factors_through_ratio g hg,
   ratio_not_constant⟩

def Family (ι : Type*) := ι → PosReal

def rescale {ι : Type*} (c : PosReal) (m : Family ι) : Family ι :=
  fun i => c * m i

def internalRatio {ι : Type*} (m : Family ι) (i j : ι) : PosReal :=
  m i / m j

def InternalData (ι : Type*) := ι → ι → PosReal

def internalData {ι : Type*} (m : Family ι) : InternalData ι :=
  fun i j => m i / m j

theorem internalRatio_rescale {ι : Type*} (c : PosReal) (m : Family ι)
    (i j : ι) : internalRatio (rescale c m) i j = internalRatio m i j := by
  unfold internalRatio rescale
  exact pos_mul_div_mul c (m i) (m j)

theorem internalData_rescale {ι : Type*} (c : PosReal) (m : Family ι) :
    internalData (rescale c m) = internalData m := by
  funext i j
  exact internalRatio_rescale c m i j

theorem no_unit_from_internal {ι : Type*} (i : ι) :
    let m : Family ι := fun _ => oneP
    internalData m = internalData (rescale twoP m) ∧ m i ≠ rescale twoP m i := by
  refine ⟨(internalData_rescale twoP (fun _ => oneP)).symm, ?_⟩
  intro h
  have : oneP = twoP * oneP := h
  rw [pos_mul_one] at this
  exact one_ne_two this

theorem internalData_diag {ι : Type*} (m : Family ι) (i : ι) :
    internalData m i i = oneP :=
  pos_div_self (m i)

structure TwoFrame (ιA ιB : Type*) where
  mA : Family ιA
  mB : Family ιB

def crossRatio {ιA ιB : Type*} (cfg : TwoFrame ιA ιB) (i : ιA) (j : ιB) :
    PosReal :=
  cfg.mA i / cfg.mB j

def rescaleB {ιA ιB : Type*} (c : PosReal) (cfg : TwoFrame ιA ιB) :
    TwoFrame ιA ιB where
  mA := cfg.mA
  mB := rescale c cfg.mB

theorem rescaleB_internalA {ιA ιB : Type*} (c : PosReal)
    (cfg : TwoFrame ιA ιB) :
    internalData (rescaleB c cfg).mA = internalData cfg.mA := rfl

theorem rescaleB_internalB {ιA ιB : Type*} (c : PosReal)
    (cfg : TwoFrame ιA ιB) :
    internalData (rescaleB c cfg).mB = internalData cfg.mB :=
  internalData_rescale c cfg.mB

theorem rescaleB_cross {ιA ιB : Type*} (c : PosReal)
    (cfg : TwoFrame ιA ιB) (i : ιA) (j : ιB) :
    crossRatio (rescaleB c cfg) i j = crossRatio cfg i j / c := by
  unfold crossRatio rescaleB rescale
  exact pos_div_scale (cfg.mA i) c (cfg.mB j)

def constFamily {ι : Type*} (x : PosReal) : Family ι := fun _ => x

def twoOnes {ιA ιB : Type*} : TwoFrame ιA ιB :=
  { mA := constFamily oneP, mB := constFamily oneP }

theorem crossRatio_twoOnes {ιA ιB : Type*} (i : ιA) (j : ιB) :
    crossRatio (twoOnes : TwoFrame ιA ιB) i j = oneP := by
  unfold crossRatio twoOnes constFamily
  exact pos_div_self oneP

theorem crossRatio_rescaleB_twoOnes {ιA ιB : Type*} (i : ιA) (j : ιB) :
    crossRatio (rescaleB twoP (twoOnes : TwoFrame ιA ιB)) i j = oneP / twoP := by
  rw [rescaleB_cross, crossRatio_twoOnes]

theorem exists_internal_tie_with_cross_gap {ιA ιB : Type*}
    (i0 : ιA) (j0 : ιB) :
    ∃ cfg cfg' : TwoFrame ιA ιB,
      internalData cfg.mA = internalData cfg'.mA ∧
      internalData cfg.mB = internalData cfg'.mB ∧
      crossRatio cfg i0 j0 < crossRatio cfg' i0 j0 := by
  refine ⟨rescaleB twoP (twoOnes : TwoFrame ιA ιB), twoOnes, ?_, ?_, ?_⟩
  · rfl
  · exact rescaleB_internalB twoP (twoOnes : TwoFrame ιA ιB)
  · rw [crossRatio_rescaleB_twoOnes, crossRatio_twoOnes]
    exact one_div_two_lt_one

def InternallyDetermined {α : Type*} {ιA ιB : Type*}
    (F : TwoFrame ιA ιB → α) : Prop :=
  ∀ cfg cfg' : TwoFrame ιA ιB,
    internalData cfg.mA = internalData cfg'.mA →
    internalData cfg.mB = internalData cfg'.mB →
    F cfg = F cfg'

theorem internallyDetermined_of_factors {α : Type*} {ιA ιB : Type*}
    (W : InternalData ιA → InternalData ιB → α) :
    InternallyDetermined (fun cfg => W (internalData cfg.mA) (internalData cfg.mB)) := by
  intro cfg cfg' hA hB
  dsimp
  rw [hA, hB]

theorem crossRatio_not_internallyDetermined {ιA ιB : Type*}
    (i0 : ιA) (j0 : ιB) :
    ¬ InternallyDetermined (fun cfg : TwoFrame ιA ιB => crossRatio cfg i0 j0) := by
  intro h
  obtain ⟨cfg, cfg', hA, hB, hlt⟩ := exists_internal_tie_with_cross_gap i0 j0
  exact absurd (h cfg cfg' hA hB) (ne_of_lt hlt)

theorem no_internal_functional_represents_cross {ιA ιB : Type*}
    (i0 : ιA) (j0 : ιB) :
    ¬ ∃ W : InternalData ιA → InternalData ιB → PosReal,
      ∀ cfg : TwoFrame ιA ιB,
        W (internalData cfg.mA) (internalData cfg.mB) = crossRatio cfg i0 j0 := by
  rintro ⟨W, hW⟩
  obtain ⟨cfg, cfg', hA, hB, hlt⟩ := exists_internal_tie_with_cross_gap i0 j0
  have : crossRatio cfg i0 j0 = crossRatio cfg' i0 j0 := by
    rw [← hW cfg, ← hW cfg', hA, hB]
  exact absurd this (ne_of_lt hlt)

theorem no_internal_preorder_tracks_cross {ιA ιB : Type*}
    (i0 : ιA) (j0 : ιB) :
    ¬ ∃ R : (InternalData ιA × InternalData ιB) →
            (InternalData ιA × InternalData ιB) → Prop,
      ∀ cfg cfg' : TwoFrame ιA ιB,
        R (internalData cfg.mA, internalData cfg.mB)
          (internalData cfg'.mA, internalData cfg'.mB) ↔
        crossRatio cfg i0 j0 ≤ crossRatio cfg' i0 j0 := by
  rintro ⟨R, hR⟩
  obtain ⟨cfg, cfg', hA, hB, hlt⟩ := exists_internal_tie_with_cross_gap i0 j0
  have hfwd : crossRatio cfg i0 j0 ≤ crossRatio cfg' i0 j0 := le_of_lt hlt
  have hRcc' :
      R (internalData cfg.mA, internalData cfg.mB)
        (internalData cfg'.mA, internalData cfg'.mB) :=
    (hR cfg cfg').mpr hfwd
  have hRc'c :
      R (internalData cfg'.mA, internalData cfg'.mB)
        (internalData cfg.mA, internalData cfg.mB) := by
    rw [hA, hB] at hRcc' ⊢
    exact hRcc'
  have hback : crossRatio cfg' i0 j0 ≤ crossRatio cfg i0 j0 :=
    (hR cfg' cfg).mp hRc'c
  exact absurd hlt (not_lt.mpr hback)

theorem insufficiency_theorem {ιA ιB : Type*} (i0 : ιA) (j0 : ιB) :
    (∃ cfg cfg' : TwoFrame ιA ιB,
      internalData cfg.mA = internalData cfg'.mA ∧
      internalData cfg.mB = internalData cfg'.mB ∧
      crossRatio cfg i0 j0 < crossRatio cfg' i0 j0) ∧
    (¬ ∃ W : InternalData ιA → InternalData ιB → PosReal,
        ∀ cfg : TwoFrame ιA ιB,
          W (internalData cfg.mA) (internalData cfg.mB) =
            crossRatio cfg i0 j0) ∧
    (¬ ∃ R : (InternalData ιA × InternalData ιB) →
            (InternalData ιA × InternalData ιB) → Prop,
        ∀ cfg cfg' : TwoFrame ιA ιB,
          R (internalData cfg.mA, internalData cfg.mB)
            (internalData cfg'.mA, internalData cfg'.mB) ↔
          crossRatio cfg i0 j0 ≤ crossRatio cfg' i0 j0) :=
  ⟨exists_internal_tie_with_cross_gap i0 j0,
   no_internal_functional_represents_cross i0 j0,
   no_internal_preorder_tracks_cross i0 j0⟩

abbrev UnitDeclaration := PosReal

def reconstructedCross {ιA ιB : Type*}
    (intA : InternalData ιA) (intB : InternalData ιB)
    (i0 : ιA) (j0 : ιB) (u : PosReal) (i : ιA) (j : ιB) : PosReal :=
  intA i i0 * u * intB j0 j

theorem reconstructedCross_at_reference {ιA ιB : Type*}
    (mA : Family ιA) (mB : Family ιB) (i0 : ιA) (j0 : ιB) (u : PosReal) :
    reconstructedCross (internalData mA) (internalData mB) i0 j0 u i0 j0 =
      u := by
  unfold reconstructedCross
  rw [internalData_diag, internalData_diag, pos_one_mul_one]

theorem declared_unit_determines_cross {ιA ιB : Type*}
    (cfg : TwoFrame ιA ιB) (i0 : ιA) (j0 : ιB) (i : ιA) (j : ιB) :
    reconstructedCross (internalData cfg.mA) (internalData cfg.mB)
      i0 j0 (crossRatio cfg i0 j0) i j = crossRatio cfg i j := by
  unfold reconstructedCross crossRatio internalData
  exact pos_three_cancel (cfg.mA i) (cfg.mA i0) (cfg.mB j0) (cfg.mB j)

theorem declared_unit_unique {ιA ιB : Type*}
    (mA : Family ιA) (mB : Family ιB) (i0 : ιA) (j0 : ιB)
    (u u' : PosReal)
    (h : ∀ i j, reconstructedCross (internalData mA) (internalData mB) i0 j0 u i j =
                reconstructedCross (internalData mA) (internalData mB) i0 j0 u' i j) :
    u = u' := by
  have hRef := h i0 j0
  rw [reconstructedCross_at_reference, reconstructedCross_at_reference] at hRef
  exact hRef

theorem declared_unit_injective {ιA ιB : Type*}
    (mA : Family ιA) (mB : Family ιB) (i0 : ιA) (j0 : ιB)
    (u u' : PosReal)
    (h : (fun i j => reconstructedCross (internalData mA) (internalData mB) i0 j0 u i j) =
         (fun i j => reconstructedCross (internalData mA) (internalData mB) i0 j0 u' i j)) :
    u = u' :=
  declared_unit_unique mA mB i0 j0 u u' (fun i j => congr_fun (congr_fun h i) j)

theorem declared_unit_theorem {ιA ιB : Type*}
    (cfg : TwoFrame ιA ιB) (i0 : ιA) (j0 : ιB) (i : ιA) (j : ιB)
    (u u' : PosReal)
    (hAgree : ∀ i' j',
      reconstructedCross (internalData cfg.mA) (internalData cfg.mB) i0 j0 u i' j' =
      reconstructedCross (internalData cfg.mA) (internalData cfg.mB) i0 j0 u' i' j') :
    reconstructedCross (internalData cfg.mA) (internalData cfg.mB)
      i0 j0 (crossRatio cfg i0 j0) i j = crossRatio cfg i j ∧
    u = u' :=
  ⟨declared_unit_determines_cross cfg i0 j0 i j,
   declared_unit_unique cfg.mA cfg.mB i0 j0 u u' hAgree⟩

theorem reconstructedCross_rescale_unit {ιA ιB : Type*}
    (intA : InternalData ιA) (intB : InternalData ιB)
    (i0 : ιA) (j0 : ιB) (u k : PosReal) (i : ιA) (j : ιB) :
    reconstructedCross intA intB i0 j0 (k * u) i j =
      k * reconstructedCross intA intB i0 j0 u i j := by
  unfold reconstructedCross
  apply Subtype.ext
  rw [coe_mul, coe_mul, coe_mul, coe_mul, coe_mul, coe_mul]
  ring

theorem internal_independent_of_unit {ιA ιB : Type*}
    (cfg : TwoFrame ιA ιB) (_u _u' : PosReal) :
    internalData cfg.mA = internalData cfg.mA ∧
    internalData cfg.mB = internalData cfg.mB :=
  ⟨rfl, rfl⟩

def relativePrice {ιA ιB : Type*} (cross : ιA → ιB → PosReal)
    (i i' : ιA) (j j' : ιB) : PosReal :=
  cross i j / cross i' j'

def RelativePrices (ιA ιB : Type*) := ιA → ιB → ιA → ιB → PosReal

def relativePrices {ιA ιB : Type*} (cross : ιA → ιB → PosReal) :
    RelativePrices ιA ιB :=
  fun i j i' j' => relativePrice cross i i' j j'

theorem relativePrices_scale {ιA ιB : Type*}
    (cross : ιA → ιB → PosReal) (k : PosReal) :
    relativePrices (fun i j => k * cross i j) = relativePrices cross := by
  funext i j i' j'
  unfold relativePrices relativePrice
  exact pos_mul_div_mul k (cross i j) (cross i' j')

theorem neutrality {α : Type*} {ιA ιB : Type*}
    (W : InternalData ιA → InternalData ιB → RelativePrices ιA ιB → α)
    (intA : InternalData ιA) (intB : InternalData ιB)
    (cross : ιA → ιB → PosReal) (k : PosReal) :
    W intA intB (relativePrices (fun i j => k * cross i j)) =
    W intA intB (relativePrices cross) := by
  rw [relativePrices_scale]

theorem neutrality_declared {α : Type*} {ιA ιB : Type*}
    (W : InternalData ιA → InternalData ιB → RelativePrices ιA ιB → α)
    (intA : InternalData ιA) (intB : InternalData ιB)
    (i0 : ιA) (j0 : ιB) (u k : PosReal) :
    W intA intB (relativePrices
      (fun i j => reconstructedCross intA intB i0 j0 (k * u) i j)) =
    W intA intB (relativePrices
      (fun i j => reconstructedCross intA intB i0 j0 u i j)) := by
  have hfun :
      (fun i j => reconstructedCross intA intB i0 j0 (k * u) i j) =
      (fun i j => k * reconstructedCross intA intB i0 j0 u i j) := by
    funext i j
    exact reconstructedCross_rescale_unit intA intB i0 j0 u k i j
  rw [hfun]
  exact neutrality W intA intB (fun i j => reconstructedCross intA intB i0 j0 u i j) k

theorem neutrality_theorem {α : Type*} {ιA ιB : Type*}
    (W : InternalData ιA → InternalData ιB → RelativePrices ιA ιB → α)
    (intA : InternalData ιA) (intB : InternalData ιB)
    (i0 : ιA) (j0 : ιB) (u k : PosReal) (i : ιA) (j : ιB) :
    reconstructedCross intA intB i0 j0 (k * u) i j =
      k * reconstructedCross intA intB i0 j0 u i j ∧
    relativePrices (fun a b => reconstructedCross intA intB i0 j0 (k * u) a b) =
      relativePrices (fun a b => reconstructedCross intA intB i0 j0 u a b) ∧
    W intA intB (relativePrices
      (fun a b => reconstructedCross intA intB i0 j0 (k * u) a b)) =
    W intA intB (relativePrices
      (fun a b => reconstructedCross intA intB i0 j0 u a b)) :=
  ⟨reconstructedCross_rescale_unit intA intB i0 j0 u k i j,
   by
     have hfun :
         (fun a b => reconstructedCross intA intB i0 j0 (k * u) a b) =
         (fun a b => k * reconstructedCross intA intB i0 j0 u a b) := by
       funext a b
       exact reconstructedCross_rescale_unit intA intB i0 j0 u k a b
     rw [hfun]
     exact relativePrices_scale
       (fun a b => reconstructedCross intA intB i0 j0 u a b) k,
   neutrality_declared W intA intB i0 j0 u k⟩

end

end FreeUnit
end Recognition
end Economics
end RecognitionPhysics

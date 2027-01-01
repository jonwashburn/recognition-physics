import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import RecognitionPhysics.Derivation.Cost.CalibrationBoundary.NonnegativeDAlembert
import RecognitionPhysics.Derivation.Cost.CalibrationBoundary.PositiveRationals

namespace RecognitionPhysics.Derivation
namespace Cost
namespace CalibrationBoundary

noncomputable section

namespace PrimeExponents

abbrev RealPrimeWeights := ℕ → ℝ

def WeightsAgreeOnPrimes (α β : RealPrimeWeights) : Prop :=
  ∀ p : ℕ, Nat.Prime p → α p = β p

def singlePrime (p : ℕ) (hp : Nat.Prime p) : PrimeExponents :=
  ⟨Finsupp.single p 1, by
    intro q hq
    have hqp : q = p := (Finsupp.mem_support_single q p (1 : ℤ)).mp hq |>.1
    exact hqp.symm ▸ hp⟩

@[simp] theorem singlePrime_apply_self (p : ℕ) (hp : Nat.Prime p) :
    ((singlePrime p hp : PrimeExponents) : ℕ →₀ ℤ) p = 1 := by
  simp [singlePrime]

theorem singlePrime_apply_ne {p q : ℕ} (hp : Nat.Prime p) (hqp : q ≠ p) :
    ((singlePrime p hp : PrimeExponents) : ℕ →₀ ℤ) q = 0 := by
  simp [singlePrime, hqp]

def singlePrimeZ (p : ℕ) (hp : Nat.Prime p) (n : ℤ) : PrimeExponents :=
  ⟨Finsupp.single p n, by
    intro q hq
    have hqp : q = p := (Finsupp.mem_support_single q p n).mp hq |>.1
    exact hqp.symm ▸ hp⟩

@[simp] theorem singlePrimeZ_one (p : ℕ) (hp : Nat.Prime p) :
    singlePrimeZ p hp 1 = singlePrime p hp := by
  rfl

theorem singlePrimeZ_eq_zsmul_singlePrime (p : ℕ) (hp : Nat.Prime p) (n : ℤ) :
    singlePrimeZ p hp n = n • singlePrime p hp := by
  ext q
  simp [singlePrimeZ, singlePrime]

def additiveOfWeights (α : RealPrimeWeights) : PrimeExponents →+ ℝ where
  toFun f := (f : ℕ →₀ ℤ).sum fun p n => (n : ℝ) * α p
  map_zero' := by simp
  map_add' f g := by
    classical
    rw [AddSubgroup.coe_add]
    rw [Finsupp.sum_add_index']
    · intro p
      simp
    · intro p m n
      norm_num [add_mul]

def a_alpha (α : RealPrimeWeights) : AdditiveCoordinate (Multiplicative PrimeExponents) :=
  additiveOfWeights α

@[simp] theorem a_alpha_apply (α : RealPrimeWeights) (f : PrimeExponents) :
    a_alpha α (Additive.ofMul (Multiplicative.ofAdd f)) =
      (f : ℕ →₀ ℤ).sum fun p n => (n : ℝ) * α p := rfl

@[simp] theorem a_alpha_singlePrime (α : RealPrimeWeights) (p : ℕ) (hp : Nat.Prime p) :
    a_alpha α (Additive.ofMul (Multiplicative.ofAdd (singlePrime p hp))) = α p := by
  simp [singlePrime]

theorem additiveHom_eq_additiveOfWeights
    (b : PrimeExponents →+ ℝ) :
    ∃ α : RealPrimeWeights,
      (∀ (p : ℕ) (hp : Nat.Prime p), α p = b (singlePrime p hp)) ∧
        ∀ f : PrimeExponents, b f = additiveOfWeights α f := by
  classical
  let α : RealPrimeWeights := fun p => if hp : Nat.Prime p then b (singlePrime p hp) else 0
  refine ⟨α, ?_, ?_⟩
  · intro p hp
    simp [α, hp]
  · intro f
    let s := (f : ℕ →₀ ℤ).support
    have hrepr :
        f = ∑ p : s, singlePrimeZ p (f.2 p p.2) ((f : ℕ →₀ ℤ) p) := by
      ext q
      simp only [AddSubmonoidClass.coe_finset_sum]
      by_cases hq : q ∈ s
      · rw [Finset.sum_apply']
        rw [Finset.sum_eq_single (⟨q, hq⟩ : s)]
        · simp [singlePrimeZ]
        · intro p _ hpq
          have hpq' : (p : ℕ) ≠ q := fun h => hpq (Subtype.ext h)
          change (Finsupp.single (p : ℕ) ((f : ℕ →₀ ℤ) (p : ℕ))) q = 0
          rw [Finsupp.single_eq_of_ne (Ne.symm hpq')]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ _))
      · have hfq : ((f : ℕ →₀ ℤ) q) = 0 := Finsupp.notMem_support_iff.mp hq
        rw [Finset.sum_apply']
        rw [Finset.sum_eq_zero]
        · simp [hfq]
        · intro p _
          have hpq' : (p : ℕ) ≠ q := fun h => hq (h ▸ p.2)
          change (Finsupp.single (p : ℕ) ((f : ℕ →₀ ℤ) (p : ℕ))) q = 0
          rw [Finsupp.single_eq_of_ne (Ne.symm hpq')]
    calc
      b f = ∑ p : s, b (singlePrimeZ p (f.2 p p.2) ((f : ℕ →₀ ℤ) p)) := by
        calc
          b f = b (∑ p : s, singlePrimeZ p (f.2 p p.2) ((f : ℕ →₀ ℤ) p)) := by
            exact congrArg b hrepr
          _ = ∑ p : s, b (singlePrimeZ p (f.2 p p.2) ((f : ℕ →₀ ℤ) p)) := by
            simp
      _ = ∑ p : s, ((f : ℕ →₀ ℤ) p : ℝ) * α p := by
        apply Finset.sum_congr rfl
        intro p hp
        have hpprime : Nat.Prime (p : ℕ) := f.2 p p.2
        rw [singlePrimeZ_eq_zsmul_singlePrime]
        simp [α, hpprime, b.map_zsmul (singlePrime p hpprime) ((f : ℕ →₀ ℤ) p)]
      _ = ∑ p ∈ s, ((f : ℕ →₀ ℤ) p : ℝ) * α p := by
        simpa using (Finset.sum_attach s (fun p : ℕ =>
          ((f : ℕ →₀ ℤ) p : ℝ) * α p))
      _ = additiveOfWeights α f := by
        simp [additiveOfWeights, Finsupp.sum, s]

theorem additiveCoordinate_eq_a_alpha
    (a : AdditiveCoordinate (Multiplicative PrimeExponents)) :
    ∃ α : RealPrimeWeights,
      (∀ (p : ℕ) (hp : Nat.Prime p),
        α p = a (Additive.ofMul (Multiplicative.ofAdd (singlePrime p hp)))) ∧
        ∀ f : PrimeExponents,
          a (Additive.ofMul (Multiplicative.ofAdd f)) =
            a_alpha α (Additive.ofMul (Multiplicative.ofAdd f)) := by
  let b : PrimeExponents →+ ℝ := {
    toFun f := a (Additive.ofMul (Multiplicative.ofAdd f))
    map_zero' := by
      change a 0 = 0
      exact map_zero a
    map_add' f g := by
      change a (Additive.ofMul (Multiplicative.ofAdd (f + g))) =
        a (Additive.ofMul (Multiplicative.ofAdd f)) +
          a (Additive.ofMul (Multiplicative.ofAdd g))
      simp
  }
  rcases additiveHom_eq_additiveOfWeights b with ⟨α, hα, hb⟩
  refine ⟨α, hα, ?_⟩
  intro f
  exact hb f

def F_alpha (α : RealPrimeWeights) : Multiplicative PrimeExponents → ℝ :=
  fun x => Real.cosh (a_alpha α (Additive.ofMul x)) - 1

@[simp] theorem F_alpha_apply (α : RealPrimeWeights) (f : PrimeExponents) :
    F_alpha α (Multiplicative.ofAdd f) =
      Real.cosh ((f : ℕ →₀ ℤ).sum fun p n => (n : ℝ) * α p) - 1 := rfl

theorem F_alpha_rcl (α : RealPrimeWeights) : RCL (F_alpha α) := by
  rw [rcl_iff_dAlembert_affineH]
  convert dAlembert_coshOfAdditive (a_alpha α)
  ext x
  simp [F_alpha, affineH, coshOfAdditive]

theorem F_alpha_nonnegative (α : RealPrimeWeights) : NonnegativeNormalization (F_alpha α) := by
  intro x
  dsimp [F_alpha]
  linarith [Real.one_le_cosh (a_alpha α (Additive.ofMul x))]

theorem nonnegative_rcl_exists_additive
    (C : Multiplicative PrimeExponents → ℝ)
    (hRCL : RCL C) (hNonneg : NonnegativeNormalization C) :
    ∃ a : AdditiveCoordinate (Multiplicative PrimeExponents),
      ∀ x, C x = Real.cosh (a (Additive.ofMul x)) - 1 := by
  have hDA : DAlembert (affineH C) := (rcl_iff_dAlembert_affineH C).mp hRCL
  have hOneC : C 1 = 0 := hRCL.identity_of_nonnegative hNonneg
  have hLower : ∀ x : Multiplicative PrimeExponents, 1 ≤ affineH C x := by
    intro x
    dsimp [affineH]
    linarith [hNonneg x]
  have hOneH : affineH C 1 = 1 := by simp [affineH, hOneC]
  rcases nonnegativeDAlembertClassifierTarget (affineH C) hLower hOneH hDA with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  intro x
  have := ha x
  simp [affineH, coshOfAdditive] at this
  linarith

theorem nonnegative_rcl_exists_F_alpha
    (C : Multiplicative PrimeExponents → ℝ)
    (hRCL : RCL C) (hNonneg : NonnegativeNormalization C) :
    ∃ α : RealPrimeWeights, C = F_alpha α := by
  rcases nonnegative_rcl_exists_additive C hRCL hNonneg with ⟨a, ha⟩
  rcases additiveCoordinate_eq_a_alpha a with ⟨α, _hα, hαeq⟩
  refine ⟨α, ?_⟩
  funext x
  let f : PrimeExponents := Multiplicative.toAdd x
  have hx : x = Multiplicative.ofAdd f := by
    simp [f]
  rw [hx]
  simp [F_alpha, ha, hαeq f]

theorem F_alpha_eq_F_beta_global_sign {α β : RealPrimeWeights}
    (h : ∀ x, F_alpha α x = F_alpha β x) :
    (∀ f : PrimeExponents,
        a_alpha β (Additive.ofMul (Multiplicative.ofAdd f)) =
          a_alpha α (Additive.ofMul (Multiplicative.ofAdd f))) ∨
      (∀ f : PrimeExponents,
        a_alpha β (Additive.ofMul (Multiplicative.ofAdd f)) =
          -a_alpha α (Additive.ofMul (Multiplicative.ofAdd f))) := by
  have hcosh : ∀ x : Multiplicative PrimeExponents,
      coshOfAdditive (a_alpha α) x = coshOfAdditive (a_alpha β) x := by
    intro x
    have hx := h x
    simp [F_alpha, coshOfAdditive] at hx ⊢
    linarith
  rcases cosh_additive_global_sign hcosh with hsame | hopp
  · left
    intro f
    exact hsame (Multiplicative.ofAdd f)
  · right
    intro f
    exact hopp (Multiplicative.ofAdd f)

def Definite (α : RealPrimeWeights) : Prop :=
  ∀ f : PrimeExponents, F_alpha α (Multiplicative.ofAdd f) = 0 → f = 0

def CoordinateInjective (α : RealPrimeWeights) : Prop :=
  Function.Injective fun f : PrimeExponents =>
    a_alpha α (Additive.ofMul (Multiplicative.ofAdd f))

def NoIntegerRelation (α : RealPrimeWeights) : Prop :=
  ∀ f : PrimeExponents,
    ((f : ℕ →₀ ℤ).sum fun p n => (n : ℝ) * α p) = 0 → f = 0

theorem coordinateInjective_iff_noIntegerRelation (α : RealPrimeWeights) :
    CoordinateInjective α ↔ NoIntegerRelation α := by
  constructor
  · intro hinj f hf
    apply hinj
    simpa [a_alpha] using hf
  · intro hrel f g hfg
    apply sub_eq_zero.mp
    apply hrel (f - g)
    have hsub :
        a_alpha α (Additive.ofMul (Multiplicative.ofAdd (f - g))) =
          a_alpha α (Additive.ofMul (Multiplicative.ofAdd f)) -
            a_alpha α (Additive.ofMul (Multiplicative.ofAdd g)) := by
      change additiveOfWeights α (f - g) =
        additiveOfWeights α f - additiveOfWeights α g
      simp
    change a_alpha α (Additive.ofMul (Multiplicative.ofAdd (f - g))) = 0
    have hfg' :
        a_alpha α (Additive.ofMul (Multiplicative.ofAdd f)) =
          a_alpha α (Additive.ofMul (Multiplicative.ofAdd g)) := hfg
    rw [hsub, hfg', sub_self]

theorem definite_iff_coordinateInjective (α : RealPrimeWeights) :
    Definite α ↔ CoordinateInjective α := by
  constructor
  · intro hdef f g hfg
    apply sub_eq_zero.mp
    apply hdef (f - g)
    have hsub :
        a_alpha α (Additive.ofMul (Multiplicative.ofAdd (f - g))) =
          a_alpha α (Additive.ofMul (Multiplicative.ofAdd f)) -
            a_alpha α (Additive.ofMul (Multiplicative.ofAdd g)) := by
      change additiveOfWeights α (f - g) =
        additiveOfWeights α f - additiveOfWeights α g
      simp
    simp [F_alpha, hfg]
  · intro hinj f hf
    apply hinj
    have hcosh : Real.cosh (a_alpha α (Additive.ofMul (Multiplicative.ofAdd f))) = 1 := by
      dsimp [F_alpha] at hf
      exact sub_eq_zero.mp hf
    have hcosh0 :
        Real.cosh (a_alpha α (Additive.ofMul (Multiplicative.ofAdd f))) = Real.cosh 0 := by
      simpa using hcosh
    have habs := cosh_eq_cosh_iff_abs_eq_abs.mp hcosh0
    have hz : a_alpha α (Additive.ofMul (Multiplicative.ofAdd f)) = 0 := by
      simpa using abs_eq_zero.mp (by simpa using habs)
    simpa using hz

theorem definite_iff_noIntegerRelation (α : RealPrimeWeights) :
    Definite α ↔ NoIntegerRelation α :=
  (definite_iff_coordinateInjective α).trans (coordinateInjective_iff_noIntegerRelation α)

def onePrimeAxisTwist (r : ℕ) (α : RealPrimeWeights) : RealPrimeWeights :=
  fun p => if p = r then -α p else α p

theorem onePrimeAxisTwist_agrees_on_axis (r p : ℕ) (hp : Nat.Prime p)
    (α : RealPrimeWeights) :
    F_alpha (onePrimeAxisTwist r α) (Multiplicative.ofAdd
      (⟨Finsupp.single p 1, by
        intro q hq
        have hqp : q = p := (Finsupp.mem_support_single q p (1 : ℤ)).mp hq |>.1
        exact hqp.symm ▸ hp⟩ : PrimeExponents)) =
      F_alpha α (Multiplicative.ofAdd
        (⟨Finsupp.single p 1, by
          intro q hq
          have hqp : q = p := (Finsupp.mem_support_single q p (1 : ℤ)).mp hq |>.1
          exact hqp.symm ▸ hp⟩ : PrimeExponents)) := by
  by_cases hpr : p = r
  · simp [F_alpha, onePrimeAxisTwist, hpr, Real.cosh_neg]
  · simp [F_alpha, onePrimeAxisTwist, hpr]

end PrimeExponents

namespace PositiveRationals

abbrev RealPrimeWeights := PrimeExponents.RealPrimeWeights
abbrev WeightsAgreeOnPrimes := PrimeExponents.WeightsAgreeOnPrimes

def rationalCost (α : RealPrimeWeights) : PositiveRationals → ℝ :=
  fun q => PrimeExponents.F_alpha α (primeExponentMulEquiv q)

@[simp] theorem rationalCost_apply (α : RealPrimeWeights) (q : PositiveRationals) :
    rationalCost α q = PrimeExponents.F_alpha α (primeExponentMulEquiv q) := rfl

theorem rationalCost_rcl (α : RealPrimeWeights) : RCL (rationalCost α) := by
  intro x y
  simpa [rationalCost] using PrimeExponents.F_alpha_rcl α (primeExponentMulEquiv x)
    (primeExponentMulEquiv y)

theorem rationalCost_nonnegative (α : RealPrimeWeights) :
    NonnegativeNormalization (rationalCost α) := by
  intro x
  exact PrimeExponents.F_alpha_nonnegative α (primeExponentMulEquiv x)

theorem nonnegative_rcl_exists_rationalCost
    (C : PositiveRationals → ℝ)
    (hRCL : RCL C) (hNonneg : NonnegativeNormalization C) :
    ∃ α : RealPrimeWeights, C = rationalCost α := by
  let C' : Multiplicative PrimeExponents → ℝ := fun x => C (primeExponentMulEquiv.symm x)
  have hRCL' : RCL C' := by
    intro x y
    simpa [C'] using hRCL (primeExponentMulEquiv.symm x) (primeExponentMulEquiv.symm y)
  have hNonneg' : NonnegativeNormalization C' := by
    intro x
    exact hNonneg (primeExponentMulEquiv.symm x)
  rcases PrimeExponents.nonnegative_rcl_exists_F_alpha C' hRCL' hNonneg' with ⟨α, hα⟩
  refine ⟨α, ?_⟩
  funext q
  have hq := congrFun hα (primeExponentMulEquiv q)
  simpa [C', rationalCost] using hq

def Definite (α : RealPrimeWeights) : Prop :=
  ∀ q : PositiveRationals, rationalCost α q = 0 → q = 1

theorem definite_iff_primeExponent_definite (α : RealPrimeWeights) :
    Definite α ↔ PrimeExponents.Definite α := by
  constructor
  · intro hdef f hf
    have heq : primeExponentMulEquiv (PrimeExponents.toPositiveRational f) =
        Multiplicative.ofAdd f := by
      apply Multiplicative.ofAdd.injective
      simp [primeExponentMulEquiv, PositiveRationals.primeExponents_toPositiveRational]
    have hq := hdef (PrimeExponents.toPositiveRational f) (by
      simpa [rationalCost, heq] using hf)
    have himg := congrArg primeExponentMulEquiv hq
    have hone : primeExponentMulEquiv (1 : PositiveRationals) =
        Multiplicative.ofAdd (0 : PrimeExponents) := by
      change (1 : PositiveRationals).primeExponents = 0
      ext p
      by_cases hp : Nat.Prime p
      · rw [PositiveRationals.primeExponents_apply_prime _ hp,
          PositiveRationals.coe_one, padicValRat.one]
        rfl
      · rw [PositiveRationals.primeExponents_apply_eq_zero_of_not_prime _ hp]
        rfl
    rw [heq, hone] at himg
    exact Multiplicative.ofAdd.injective himg
  · intro hdef q hq
    let f : PrimeExponents := Multiplicative.toAdd (primeExponentMulEquiv q)
    have hf : PrimeExponents.F_alpha α (Multiplicative.ofAdd f) = 0 := by
      simpa [f, rationalCost] using hq
    have hzero : f = 0 := hdef f hf
    apply primeExponentMulEquiv.injective
    change primeExponentMulEquiv q = primeExponentMulEquiv (1 : PositiveRationals)
    apply Multiplicative.ofAdd.injective
    change f = (1 : PositiveRationals).primeExponents
    rw [hzero]
    ext p
    by_cases hp : Nat.Prime p
    · rw [PositiveRationals.primeExponents_apply_prime _ hp,
        PositiveRationals.coe_one, padicValRat.one]
      rfl
    · rw [PositiveRationals.primeExponents_apply_eq_zero_of_not_prime _ hp]
      rfl

theorem definite_iff_coordinateInjective (α : RealPrimeWeights) :
    Definite α ↔ PrimeExponents.CoordinateInjective α :=
  (definite_iff_primeExponent_definite α).trans
    (PrimeExponents.definite_iff_coordinateInjective α)

theorem definite_iff_noIntegerRelation (α : RealPrimeWeights) :
    Definite α ↔ PrimeExponents.NoIntegerRelation α :=
  (definite_iff_primeExponent_definite α).trans
    (PrimeExponents.definite_iff_noIntegerRelation α)

theorem rationalCost_eq_of_weightsAgree {α β : RealPrimeWeights}
    (h : WeightsAgreeOnPrimes α β) :
    rationalCost α = rationalCost β := by
  funext q
  unfold rationalCost PrimeExponents.F_alpha
  change Real.cosh
        (((Multiplicative.toAdd (primeExponentMulEquiv q) : PrimeExponents) : ℕ →₀ ℤ).sum
          fun p n => (n : ℝ) * α p) - 1 =
      Real.cosh
        (((Multiplicative.toAdd (primeExponentMulEquiv q) : PrimeExponents) : ℕ →₀ ℤ).sum
          fun p n => (n : ℝ) * β p) - 1
  congr 2
  exact Finsupp.sum_congr fun p hp => by
    rw [h p ((Multiplicative.toAdd (primeExponentMulEquiv q) : PrimeExponents).2 p hp)]

theorem rationalCost_eq_of_weightsAgree_neg {α β : RealPrimeWeights}
    (h : WeightsAgreeOnPrimes β fun p => -α p) :
    rationalCost α = rationalCost β := by
  funext q
  unfold rationalCost PrimeExponents.F_alpha
  have hsum :
      ((Multiplicative.toAdd (primeExponentMulEquiv q) : PrimeExponents) : ℕ →₀ ℤ).sum
          (fun p n => (n : ℝ) * β p) =
        -((Multiplicative.toAdd (primeExponentMulEquiv q) : PrimeExponents) : ℕ →₀ ℤ).sum
          (fun p n => (n : ℝ) * α p) := by
    let f : ℕ →₀ ℤ := (Multiplicative.toAdd (primeExponentMulEquiv q) : PrimeExponents)
    calc
      f.sum (fun p n => (n : ℝ) * β p) =
          f.sum (fun p n => -((n : ℝ) * α p)) := by
        apply Finsupp.sum_congr
        intro p hp
        rw [h p ((Multiplicative.toAdd (primeExponentMulEquiv q) : PrimeExponents).2 p hp)]
        ring
      _ = - f.sum (fun p n => (n : ℝ) * α p) := by
        simp [Finsupp.sum, Finset.sum_neg_distrib]
  change Real.cosh
        (((Multiplicative.toAdd (primeExponentMulEquiv q) : PrimeExponents) : ℕ →₀ ℤ).sum
          fun p n => (n : ℝ) * α p) - 1 =
      Real.cosh
        (((Multiplicative.toAdd (primeExponentMulEquiv q) : PrimeExponents) : ℕ →₀ ℤ).sum
          fun p n => (n : ℝ) * β p) - 1
  rw [hsum, Real.cosh_neg]

theorem rationalCost_eq_iff_prime_weights {α β : RealPrimeWeights} :
    rationalCost α = rationalCost β ↔
      WeightsAgreeOnPrimes α β ∨ WeightsAgreeOnPrimes β (fun p => -α p) := by
  constructor
  · intro h
    have hF : ∀ x, PrimeExponents.F_alpha α x = PrimeExponents.F_alpha β x := by
      intro x
      have hx := congrFun h (primeExponentMulEquiv.symm x)
      simpa [rationalCost] using hx
    rcases PrimeExponents.F_alpha_eq_F_beta_global_sign hF with hsame | hopp
    · left
      intro p hp
      have := hsame (PrimeExponents.singlePrime p hp)
      simpa [PrimeExponents.singlePrime] using this.symm
    · right
      intro p hp
      have := hopp (PrimeExponents.singlePrime p hp)
      simpa [PrimeExponents.singlePrime] using this
  · rintro (h | h)
    · exact rationalCost_eq_of_weightsAgree h
    · exact rationalCost_eq_of_weightsAgree_neg h

theorem nonnegative_rcl_moduli_fiber
    (C : PositiveRationals → ℝ)
    (hRCL : RCL C) (hNonneg : NonnegativeNormalization C) :
    ∃ α : RealPrimeWeights,
      C = rationalCost α ∧
        ∀ β : RealPrimeWeights,
          rationalCost β = C ↔
            WeightsAgreeOnPrimes β α ∨ WeightsAgreeOnPrimes α (fun p => -β p) := by
  rcases nonnegative_rcl_exists_rationalCost C hRCL hNonneg with ⟨α, hα⟩
  refine ⟨α, hα, ?_⟩
  intro β
  rw [hα]
  exact rationalCost_eq_iff_prime_weights

theorem onePrimeAxisTwist_agrees_on_prime (r p : ℕ) (hp : Nat.Prime p)
    (α : RealPrimeWeights) :
    rationalCost (PrimeExponents.onePrimeAxisTwist r α)
        (PrimeExponents.toPositiveRational (PrimeExponents.singlePrime p hp)) =
      rationalCost α
        (PrimeExponents.toPositiveRational (PrimeExponents.singlePrime p hp)) := by
  have heq : primeExponentMulEquiv
      (PrimeExponents.toPositiveRational (PrimeExponents.singlePrime p hp)) =
        Multiplicative.ofAdd (PrimeExponents.singlePrime p hp) := by
    apply Multiplicative.ofAdd.injective
    simp [primeExponentMulEquiv, PositiveRationals.primeExponents_toPositiveRational]
  unfold rationalCost
  rw [heq]
  simpa [PrimeExponents.F_alpha, PrimeExponents.singlePrime] using
    PrimeExponents.onePrimeAxisTwist_agrees_on_axis r p hp α

theorem onePrimeAxisTwist_differs_on_mixed_of_cosh_ne {r s : ℕ}
    (hr : Nat.Prime r) (hs : Nat.Prime s) (hrs : s ≠ r)
    (α : RealPrimeWeights)
    (hcosh : Real.cosh (α s - α r) ≠ Real.cosh (α s + α r)) :
    rationalCost (PrimeExponents.onePrimeAxisTwist r α)
        (PrimeExponents.toPositiveRational
          (PrimeExponents.singlePrime r hr + PrimeExponents.singlePrime s hs)) ≠
      rationalCost α
        (PrimeExponents.toPositiveRational
          (PrimeExponents.singlePrime r hr + PrimeExponents.singlePrime s hs)) := by
  intro h
  have heq : primeExponentMulEquiv
      (PrimeExponents.toPositiveRational
        (PrimeExponents.singlePrime r hr + PrimeExponents.singlePrime s hs)) =
        Multiplicative.ofAdd
          (PrimeExponents.singlePrime r hr + PrimeExponents.singlePrime s hs) := by
    apply Multiplicative.ofAdd.injective
    simp [primeExponentMulEquiv, PositiveRationals.primeExponents_toPositiveRational]
  unfold rationalCost at h
  rw [heq] at h
  have h' :
      Real.cosh (α s + -α r) = Real.cosh (α r + α s) := by
    have hoff := congrArg (fun x => x + 1) h
    simpa [PrimeExponents.F_alpha, PrimeExponents.onePrimeAxisTwist,
      PrimeExponents.singlePrime, hrs, add_comm, add_left_comm, add_assoc,
      sub_eq_add_neg] using hoff
  apply hcosh
  simpa [sub_eq_add_neg, add_comm] using h'

def logPrimeWeights : RealPrimeWeights :=
  fun p => Real.log p

theorem logPrimeWeights_mixed_cosh_ne {r s : ℕ}
    (hr : Nat.Prime r) (hs : Nat.Prime s) :
    Real.cosh (logPrimeWeights s - logPrimeWeights r) ≠
      Real.cosh (logPrimeWeights s + logPrimeWeights r) := by
  intro h
  have hr_gt : (1 : ℝ) < r := by exact_mod_cast hr.one_lt
  have hs_gt : (1 : ℝ) < s := by exact_mod_cast hs.one_lt
  have hlogr : 0 < Real.log (r : ℝ) := Real.log_pos hr_gt
  have hlogs : 0 < Real.log (s : ℝ) := Real.log_pos hs_gt
  have hsum_pos : 0 < Real.log (s : ℝ) + Real.log (r : ℝ) := add_pos hlogs hlogr
  have hlt_abs :
      |Real.log (s : ℝ) - Real.log (r : ℝ)| <
        Real.log (s : ℝ) + Real.log (r : ℝ) := by
    rw [abs_lt]
    constructor <;> linarith
  have hcosh_abs :
      Real.cosh |Real.log (s : ℝ) - Real.log (r : ℝ)| =
        Real.cosh (Real.log (s : ℝ) + Real.log (r : ℝ)) := by
    simpa [logPrimeWeights, Real.cosh_abs, abs_of_pos hsum_pos] using h
  have hstrict :
      Real.cosh |Real.log (s : ℝ) - Real.log (r : ℝ)| <
        Real.cosh (Real.log (s : ℝ) + Real.log (r : ℝ)) :=
    Real.cosh_strictMonoOn
      (by
        rw [Set.mem_Ici]
        exact abs_nonneg _)
      (by
        rw [Set.mem_Ici]
        exact le_of_lt hsum_pos)
      hlt_abs
  exact (ne_of_lt hstrict) hcosh_abs

theorem logPrimeWeights_onePrimeAxisTwist_differs_on_mixed {r s : ℕ}
    (hr : Nat.Prime r) (hs : Nat.Prime s) (hrs : s ≠ r) :
    rationalCost (PrimeExponents.onePrimeAxisTwist r logPrimeWeights)
        (PrimeExponents.toPositiveRational
          (PrimeExponents.singlePrime r hr + PrimeExponents.singlePrime s hs)) ≠
      rationalCost logPrimeWeights
        (PrimeExponents.toPositiveRational
          (PrimeExponents.singlePrime r hr + PrimeExponents.singlePrime s hs)) :=
  onePrimeAxisTwist_differs_on_mixed_of_cosh_ne hr hs hrs logPrimeWeights
    (logPrimeWeights_mixed_cosh_ne hr hs)

end PositiveRationals

end

end CalibrationBoundary
end Cost
end RecognitionPhysics.Derivation

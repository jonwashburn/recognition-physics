import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic

namespace RecognitionPhysics.Derivation
namespace Cost
namespace CalibrationBoundary

noncomputable section

def PositiveRationals := { q : ℚ // 0 < q }

namespace PositiveRationals

instance : Coe PositiveRationals ℚ := ⟨Subtype.val⟩

@[ext] theorem ext {x y : PositiveRationals} (h : (x : ℚ) = y) : x = y :=
  Subtype.ext h

instance : One PositiveRationals := ⟨⟨1, by norm_num⟩⟩

instance : Mul PositiveRationals :=
  ⟨fun x y => ⟨(x : ℚ) * (y : ℚ), mul_pos x.2 y.2⟩⟩

instance : Inv PositiveRationals :=
  ⟨fun x => ⟨(x : ℚ)⁻¹, inv_pos.mpr x.2⟩⟩

instance : Div PositiveRationals :=
  ⟨fun x y => ⟨(x : ℚ) / (y : ℚ), div_pos x.2 y.2⟩⟩

@[simp, norm_cast] theorem coe_one : ((1 : PositiveRationals) : ℚ) = 1 := rfl
@[simp, norm_cast] theorem coe_mul (x y : PositiveRationals) :
    ((x * y : PositiveRationals) : ℚ) = (x : ℚ) * (y : ℚ) := rfl
@[simp, norm_cast] theorem coe_inv (x : PositiveRationals) :
    ((x⁻¹ : PositiveRationals) : ℚ) = ((x : ℚ)⁻¹) := rfl
@[simp, norm_cast] theorem coe_div (x y : PositiveRationals) :
    ((x / y : PositiveRationals) : ℚ) = (x : ℚ) / (y : ℚ) := rfl

instance : CommGroup PositiveRationals where
  one := 1
  mul := (· * ·)
  inv := Inv.inv
  div := (· / ·)
  npow n x := ⟨(x : ℚ) ^ n, pow_pos x.2 n⟩
  zpow n x := ⟨(x : ℚ) ^ n, zpow_pos x.2 n⟩
  mul_assoc x y z := ext (mul_assoc _ _ _)
  one_mul x := ext (one_mul _)
  mul_one x := ext (mul_one _)
  inv_mul_cancel x := ext (inv_mul_cancel₀ (ne_of_gt x.2))
  div_eq_mul_inv x y := ext (div_eq_mul_inv _ _)
  npow_zero x := ext (pow_zero _)
  npow_succ n x := ext (pow_succ _ _)
  zpow_zero' x := ext (zpow_zero _)
  zpow_succ' n x := ext (DivInvMonoid.zpow_succ' n (x : ℚ))
  zpow_neg' n x := ext (DivInvMonoid.zpow_neg' n (x : ℚ))
  mul_comm x y := ext (mul_comm _ _)

@[simp, norm_cast] theorem coe_npow (x : PositiveRationals) (n : ℕ) :
    ((x ^ n : PositiveRationals) : ℚ) = (x : ℚ) ^ n := rfl

@[simp, norm_cast] theorem coe_zpow (x : PositiveRationals) (n : ℤ) :
    ((x ^ n : PositiveRationals) : ℚ) = (x : ℚ) ^ n := rfl

end PositiveRationals

def NatPrimeSupport (f : ℕ →₀ ℤ) : Prop :=
  ∀ p ∈ f.support, Nat.Prime p

def primeExponentAddSubgroup : AddSubgroup (ℕ →₀ ℤ) where
  carrier := { f | NatPrimeSupport f }
  zero_mem' := by
    intro p hp
    simp at hp
  add_mem' := by
    intro f g hf hg
    intro p hp
    have hp' : p ∈ (f.support ∪ g.support) :=
      Finsupp.support_add hp
    rcases Finset.mem_union.mp hp' with hp_f | hp_g
    · exact hf p hp_f
    · exact hg p hp_g
  neg_mem' := by
    intro f hf
    intro p hp
    exact hf p (by simpa [Finsupp.support_neg] using hp)

abbrev PrimeExponents := primeExponentAddSubgroup

namespace PrimeExponents

@[ext] theorem ext {f g : PrimeExponents} (h : (f : ℕ →₀ ℤ) = g) : f = g :=
  Subtype.ext h

def posPart (f : PrimeExponents) : ℕ →₀ ℕ :=
  (f : ℕ →₀ ℤ).mapRange Int.toNat (by simp)

def negPart (f : PrimeExponents) : ℕ →₀ ℕ :=
  (f : ℕ →₀ ℤ).mapRange (fun z : ℤ => Int.toNat (-z)) (by simp)

theorem posPart_primeSupport (f : PrimeExponents) :
    ∀ p ∈ (posPart f).support, Nat.Prime p := by
  intro p hp
  exact f.2 p (Finsupp.support_mapRange hp)

theorem negPart_primeSupport (f : PrimeExponents) :
    ∀ p ∈ (negPart f).support, Nat.Prime p := by
  intro p hp
  exact f.2 p (Finsupp.support_mapRange hp)

def numerator (f : PrimeExponents) : ℕ :=
  (posPart f).prod (fun p n => p ^ n)

def denominator (f : PrimeExponents) : ℕ :=
  (negPart f).prod (fun p n => p ^ n)

theorem numerator_pos (f : PrimeExponents) : 0 < numerator f :=
  Nat.prod_pow_pos_of_zero_notMem_support fun hp =>
    Nat.not_prime_zero (posPart_primeSupport f 0 hp)

theorem denominator_pos (f : PrimeExponents) : 0 < denominator f :=
  Nat.prod_pow_pos_of_zero_notMem_support fun hp =>
    Nat.not_prime_zero (negPart_primeSupport f 0 hp)

def toPositiveRational (f : PrimeExponents) : PositiveRationals :=
  ⟨(numerator f : ℚ) / (denominator f : ℚ),
    div_pos (Nat.cast_pos.mpr (numerator_pos f))
      (Nat.cast_pos.mpr (denominator_pos f))⟩

theorem apply_eq_zero_of_not_prime (f : PrimeExponents) {p : ℕ} (hp : ¬ Nat.Prime p) :
    (f : ℕ →₀ ℤ) p = 0 := by
  by_contra h
  exact hp (f.2 p (Finsupp.mem_support_iff.mpr h))

theorem factorization_numerator (f : PrimeExponents) :
    (numerator f).factorization = posPart f :=
  Nat.prod_pow_factorization_eq_self (posPart_primeSupport f)

theorem factorization_denominator (f : PrimeExponents) :
    (denominator f).factorization = negPart f :=
  Nat.prod_pow_factorization_eq_self (negPart_primeSupport f)

theorem padicValRat_toPositiveRational_apply (f : PrimeExponents) {p : ℕ}
    (hp : Nat.Prime p) :
    padicValRat p (toPositiveRational f : ℚ) = (f : ℕ →₀ ℤ) p := by
  classical
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  rw [toPositiveRational, padicValRat.div]
  · rw [padicValRat.of_nat, padicValRat.of_nat]
    rw [← Nat.factorization_def (numerator f) hp,
      ← Nat.factorization_def (denominator f) hp]
    rw [factorization_numerator, factorization_denominator]
    simp only [posPart, negPart, Finsupp.mapRange_apply]
    omega
  · exact Nat.cast_ne_zero.mpr (ne_of_gt (numerator_pos f))
  · exact Nat.cast_ne_zero.mpr (ne_of_gt (denominator_pos f))

end PrimeExponents

namespace PositiveRationals

noncomputable def primeExponents (q : PositiveRationals) : PrimeExponents :=
  ⟨q.1.num.natAbs.factorization.mapRange (fun n : ℕ => (n : ℤ)) (by simp) -
      q.1.den.factorization.mapRange (fun n : ℕ => (n : ℤ)) (by simp), by
    intro p hp
    have hp' : p ∈
        (q.1.num.natAbs.factorization.mapRange (fun n : ℕ => (n : ℤ)) (by simp)).support ∪
          (q.1.den.factorization.mapRange (fun n : ℕ => (n : ℤ)) (by simp)).support := by
      simpa using Finsupp.support_sub (f :=
        q.1.num.natAbs.factorization.mapRange (fun n : ℕ => (n : ℤ)) (by simp)) (g :=
        q.1.den.factorization.mapRange (fun n : ℕ => (n : ℤ)) (by simp)) (hp)
    rcases Finset.mem_union.mp hp' with hp_num | hp_den
    · have hmem : p ∈ q.1.num.natAbs.primeFactors := by
        simpa [Nat.support_factorization] using Finsupp.support_mapRange hp_num
      exact Nat.prime_of_mem_primeFactors hmem
    · have hmem : p ∈ q.1.den.primeFactors := by
        simpa [Nat.support_factorization] using Finsupp.support_mapRange hp_den
      exact Nat.prime_of_mem_primeFactors hmem⟩

theorem primeExponents_apply_prime (q : PositiveRationals) {p : ℕ} (hp : Nat.Prime p) :
    (q.primeExponents : ℕ →₀ ℤ) p = padicValRat p (q : ℚ) := by
  dsimp [primeExponents, padicValRat, padicValInt]
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]

theorem primeExponents_apply_eq_zero_of_not_prime (q : PositiveRationals) {p : ℕ}
    (hp : ¬ Nat.Prime p) :
    (q.primeExponents : ℕ →₀ ℤ) p = 0 :=
  PrimeExponents.apply_eq_zero_of_not_prime q.primeExponents hp

theorem primeExponents_mul (q r : PositiveRationals) :
    (q * r).primeExponents = q.primeExponents + r.primeExponents := by
  ext p
  by_cases hp : Nat.Prime p
  · letI : Fact (Nat.Prime p) := ⟨hp⟩
    calc
      ((q * r).primeExponents : ℕ →₀ ℤ) p =
          padicValRat p ((q * r : PositiveRationals) : ℚ) :=
        primeExponents_apply_prime (q * r) hp
      _ = padicValRat p (q : ℚ) + padicValRat p (r : ℚ) := by
        rw [PositiveRationals.coe_mul, padicValRat.mul (ne_of_gt q.2) (ne_of_gt r.2)]
      _ = ((q.primeExponents + r.primeExponents : PrimeExponents) : ℕ →₀ ℤ) p := by
        rw [← primeExponents_apply_prime q hp, ← primeExponents_apply_prime r hp]
        simp [AddSubgroup.coe_add]
  · simp [primeExponents_apply_eq_zero_of_not_prime _ hp]

private theorem eq_of_primeExponents_eq {q r : PositiveRationals}
    (h : q.primeExponents = r.primeExponents) : q = r := by
  apply ext
  rw [Rat.eq_iff_mul_eq_mul]
  have hqnum_pos : 0 < (q : ℚ).num := Rat.num_pos.mpr q.2
  have hrnum_pos : 0 < (r : ℚ).num := Rat.num_pos.mpr r.2
  have hnat :
      (q : ℚ).num.natAbs * (r : ℚ).den =
        (r : ℚ).num.natAbs * (q : ℚ).den := by
    apply (Nat.eq_iff_prime_padicValNat_eq _ _
      (mul_ne_zero (Int.natAbs_ne_zero.mpr hqnum_pos.ne')
        (ne_of_gt (r : ℚ).den_pos))
      (mul_ne_zero (Int.natAbs_ne_zero.mpr hrnum_pos.ne')
        (ne_of_gt (q : ℚ).den_pos))).mpr
    intro p hp
    letI : Fact (Nat.Prime p) := ⟨hp⟩
    have hval : padicValRat p (q : ℚ) = padicValRat p (r : ℚ) := by
      rw [← primeExponents_apply_prime q hp, ← primeExponents_apply_prime r hp, h]
    simp only [padicValRat, padicValInt] at hval
    have hleft :
        padicValNat p ((q : ℚ).num.natAbs * (r : ℚ).den) =
          padicValNat p (q : ℚ).num.natAbs + padicValNat p (r : ℚ).den :=
      padicValNat.mul (p := p)
        (Int.natAbs_ne_zero.mpr hqnum_pos.ne') (ne_of_gt (r : ℚ).den_pos)
    have hright :
        padicValNat p ((r : ℚ).num.natAbs * (q : ℚ).den) =
          padicValNat p (r : ℚ).num.natAbs + padicValNat p (q : ℚ).den :=
      padicValNat.mul (p := p)
        (Int.natAbs_ne_zero.mpr hrnum_pos.ne') (ne_of_gt (q : ℚ).den_pos)
    rw [hleft, hright]
    · omega
  have hnatInt :
      ((q : ℚ).num.natAbs * (r : ℚ).den : ℤ) =
        ((r : ℚ).num.natAbs * (q : ℚ).den : ℤ) := by
    exact_mod_cast hnat
  simpa [Int.natAbs_of_nonneg hqnum_pos.le,
    Int.natAbs_of_nonneg hrnum_pos.le] using hnatInt

theorem primeExponents_toPositiveRational (f : PrimeExponents) :
    (PrimeExponents.toPositiveRational f).primeExponents = f := by
  ext p
  by_cases hp : Nat.Prime p
  · rw [primeExponents_apply_prime _ hp,
      PrimeExponents.padicValRat_toPositiveRational_apply f hp]
  · simp [primeExponents_apply_eq_zero_of_not_prime _ hp,
      PrimeExponents.apply_eq_zero_of_not_prime _ hp]

theorem toPositiveRational_primeExponents (q : PositiveRationals) :
    PrimeExponents.toPositiveRational q.primeExponents = q :=
  eq_of_primeExponents_eq (primeExponents_toPositiveRational q.primeExponents)

def primeExponentMulEquiv : PositiveRationals ≃* Multiplicative PrimeExponents where
  toFun q := Multiplicative.ofAdd q.primeExponents
  invFun f := PrimeExponents.toPositiveRational (Multiplicative.toAdd f)
  left_inv q := toPositiveRational_primeExponents q
  right_inv f := by
    apply Multiplicative.ofAdd.injective
    simpa using primeExponents_toPositiveRational (Multiplicative.toAdd f)
  map_mul' q r := by
    apply Multiplicative.ofAdd.injective
    simpa using primeExponents_mul q r

end PositiveRationals

end

end CalibrationBoundary
end Cost
end RecognitionPhysics.Derivation

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import RecognitionPhysics.Derivation.Cost.CalibrationBoundary.RationalModuli

namespace RecognitionPhysics.Derivation
namespace Cost
namespace CalibrationBoundary

noncomputable section

open Set

namespace PositiveRationals

def logEmbedding (q : PositiveRationals) : ℝ :=
  Real.log (q : ℚ)

@[simp] theorem logEmbedding_one : logEmbedding 1 = 0 := by
  simp [logEmbedding]

theorem logEmbedding_mul (q r : PositiveRationals) :
    logEmbedding (q * r) = logEmbedding q + logEmbedding r := by
  have hq : ((q : ℚ) : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt q.2)
  have hr : ((r : ℚ) : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt r.2)
  simp [logEmbedding, Real.log_mul hq hr]

theorem logEmbedding_inv (q : PositiveRationals) :
    logEmbedding q⁻¹ = -logEmbedding q := by
  simp [logEmbedding, Real.log_inv]

theorem logEmbedding_injective : Function.Injective logEmbedding := by
  intro q r h
  apply PositiveRationals.ext
  have hq : 0 < ((q : ℚ) : ℝ) := by exact_mod_cast q.2
  have hr : 0 < ((r : ℚ) : ℝ) := by exact_mod_cast r.2
  have hexp : Real.exp (Real.log ((q : ℚ) : ℝ)) =
      Real.exp (Real.log ((r : ℚ) : ℝ)) := by
    simpa [logEmbedding] using congrArg Real.exp h
  have hreal : ((q : ℚ) : ℝ) = ((r : ℚ) : ℝ) := by
    simpa [Real.exp_log hq, Real.exp_log hr] using hexp
  exact_mod_cast hreal

def logLattice : AddSubgroup ℝ where
  carrier := Set.range logEmbedding
  zero_mem' := ⟨1, logEmbedding_one⟩
  add_mem' := by
    rintro _ _ ⟨q, rfl⟩ ⟨r, rfl⟩
    exact ⟨q * r, logEmbedding_mul q r⟩
  neg_mem' := by
    rintro _ ⟨q, rfl⟩
    exact ⟨q⁻¹, logEmbedding_inv q⟩

@[simp] theorem mem_logLattice_iff {x : ℝ} :
    x ∈ logLattice ↔ ∃ q : PositiveRationals, logEmbedding q = x :=
  Iff.rfl

def additiveLogEquiv : Additive PositiveRationals ≃+ logLattice where
  toFun q := ⟨logEmbedding (Additive.toMul q), ⟨Additive.toMul q, rfl⟩⟩
  invFun x := Additive.ofMul x.2.choose
  left_inv q := by
    apply Additive.toMul.injective
    apply logEmbedding_injective
    exact (show logEmbedding ((⟨logEmbedding (Additive.toMul q),
      ⟨Additive.toMul q, rfl⟩⟩ : logLattice).2.choose) =
        logEmbedding (Additive.toMul q) from
      (⟨logEmbedding (Additive.toMul q), ⟨Additive.toMul q, rfl⟩⟩ : logLattice).2.choose_spec)
  right_inv x := by
    ext
    exact x.2.choose_spec
  map_add' q r := by
    ext
    exact logEmbedding_mul (Additive.toMul q) (Additive.toMul r)

theorem dense_logLattice : Dense (logLattice : Set ℝ) := by
  refine dense_of_exists_between ?_
  intro a b hab
  have hexp : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hab
  rcases exists_rat_btwn hexp with ⟨q, haq, hqb⟩
  have hqposReal : 0 < (q : ℝ) := lt_trans (Real.exp_pos a) haq
  have hqpos : 0 < q := by exact_mod_cast hqposReal
  refine ⟨Real.log q, ?_, ?_, ?_⟩
  · refine ⟨⟨q, ?_⟩, rfl⟩
    exact_mod_cast hqpos
  · exact (Real.lt_log_iff_exp_lt hqposReal).mpr haq
  · exact (Real.log_lt_iff_lt_exp hqposReal).mpr hqb

namespace PrimeCoordinates

def valuationAddHom (p : ℕ) (hp : Nat.Prime p) : Additive PositiveRationals →+ ℤ where
  toFun q := padicValRat p ((Additive.toMul q : PositiveRationals) : ℚ)
  map_zero' := by simp [padicValRat.one]
  map_add' q r := by
    letI : Fact (Nat.Prime p) := ⟨hp⟩
    have hq : ((Additive.toMul q : PositiveRationals) : ℚ) ≠ 0 :=
      ne_of_gt (Additive.toMul q).2
    have hr : ((Additive.toMul r : PositiveRationals) : ℚ) ≠ 0 :=
      ne_of_gt (Additive.toMul r).2
    simpa using padicValRat.mul (p := p) hq hr

def valuationRealAddHom (p : ℕ) (hp : Nat.Prime p) : Additive PositiveRationals →+ ℝ :=
  (Int.castAddHom ℝ).comp (valuationAddHom p hp)

def logLatticeCoordinate (p : ℕ) (hp : Nat.Prime p) : logLattice →+ ℝ :=
  (valuationRealAddHom p hp).comp additiveLogEquiv.symm.toAddMonoidHom

@[simp] theorem logLatticeCoordinate_apply_log (p : ℕ) (hp : Nat.Prime p)
    (q : PositiveRationals) :
    logLatticeCoordinate p hp (additiveLogEquiv (Additive.ofMul q)) =
      (padicValRat p (q : ℚ) : ℝ) := by
  simp [logLatticeCoordinate, valuationRealAddHom, valuationAddHom]

end PrimeCoordinates

@[simp] theorem primeExponents_one :
    (1 : PositiveRationals).primeExponents = 0 := by
  ext p
  by_cases hp : Nat.Prime p
  · rw [primeExponents_apply_prime _ hp, PositiveRationals.coe_one, padicValRat.one]
    simp
  · rw [primeExponents_apply_eq_zero_of_not_prime _ hp]
    simp

end PositiveRationals

namespace PrimeExponents

@[simp] theorem toPositiveRational_zero :
    toPositiveRational (0 : PrimeExponents) = 1 := by
  apply PositiveRationals.ext
  simp [toPositiveRational, numerator, denominator, posPart, negPart]

theorem toPositiveRational_add (f g : PrimeExponents) :
    toPositiveRational (f + g) = toPositiveRational f * toPositiveRational g := by
  apply PositiveRationals.primeExponentMulEquiv.injective
  change Multiplicative.ofAdd ((toPositiveRational (f + g)).primeExponents) =
    Multiplicative.ofAdd ((toPositiveRational f * toPositiveRational g).primeExponents)
  rw [PositiveRationals.primeExponents_toPositiveRational]
  rw [PositiveRationals.primeExponents_mul]
  rw [PositiveRationals.primeExponents_toPositiveRational,
    PositiveRationals.primeExponents_toPositiveRational]

@[simp] theorem toPositiveRational_singlePrime_coe (p : ℕ) (hp : Nat.Prime p) :
    (toPositiveRational (singlePrime p hp) : ℚ) = p := by
  simp [toPositiveRational, numerator, denominator, posPart, negPart, singlePrime]

theorem logEmbedding_toPositiveRational_eq_additiveOfLog (f : PrimeExponents) :
    PositiveRationals.logEmbedding (toPositiveRational f) =
      (f : ℕ →₀ ℤ).sum fun p n => (n : ℝ) * Real.log p := by
  let b : PrimeExponents →+ ℝ :=
    { toFun := fun f => PositiveRationals.logEmbedding (toPositiveRational f)
      map_zero' := by simp
      map_add' := by
        intro f g
        rw [toPositiveRational_add, PositiveRationals.logEmbedding_mul] }
  rcases additiveHom_eq_additiveOfWeights b with ⟨α, hα, hb⟩
  calc
    PositiveRationals.logEmbedding (toPositiveRational f) = additiveOfWeights α f := hb f
    _ = (f : ℕ →₀ ℤ).sum fun p n => (n : ℝ) * Real.log p := by
      unfold additiveOfWeights
      change (f : ℕ →₀ ℤ).sum (fun p n => (n : ℝ) * α p) =
        (f : ℕ →₀ ℤ).sum fun p n => (n : ℝ) * Real.log p
      apply Finsupp.sum_congr
      intro p hp
      have hpprime : Nat.Prime p := f.2 p hp
      have hsingle :
          PositiveRationals.logEmbedding (toPositiveRational (singlePrime p hpprime)) =
            Real.log (p : ℝ) := by
        simp [PositiveRationals.logEmbedding, toPositiveRational_singlePrime_coe p hpprime]
      rw [hα p hpprime]
      exact congrArg (fun x => ((f : ℕ →₀ ℤ) p : ℝ) * x) hsingle

theorem logPrimeWeights_noIntegerRelation :
    NoIntegerRelation PositiveRationals.logPrimeWeights := by
  intro f hf
  have hlog : PositiveRationals.logEmbedding (toPositiveRational f) = 0 := by
    rw [logEmbedding_toPositiveRational_eq_additiveOfLog]
    simpa [PositiveRationals.logPrimeWeights] using hf
  have hq : toPositiveRational f = 1 := by
    apply PositiveRationals.logEmbedding_injective
    simpa [PositiveRationals.logEmbedding_one] using hlog
  have hcoords := congrArg PositiveRationals.primeExponents hq
  simpa [PositiveRationals.primeExponents_toPositiveRational] using hcoords

end PrimeExponents

namespace PrimeLogLinearIndependence

private def primesToNat : Nat.Primes ↪ ℕ :=
  ⟨fun p => (p : ℕ), Nat.Primes.coe_nat_injective⟩

private theorem commonDenominator_pos (l : Nat.Primes →₀ ℚ) :
    0 < l.support.prod fun p => (l p).den := by
  exact Finset.prod_pos fun p _ => (l p).den_pos

private noncomputable def clearedDenominator (l : Nat.Primes →₀ ℚ) : ℕ :=
  l.support.prod fun p => (l p).den

private noncomputable def clearedIntegerCoefficients (l : Nat.Primes →₀ ℚ) :
    Nat.Primes →₀ ℤ :=
  Finsupp.onFinset l.support
    (fun p => (((clearedDenominator l / (l p).den : ℕ) : ℤ) * (l p).num))
    (by
      intro p hp
      by_contra hmem
      have hlp : l p = 0 := Finsupp.notMem_support_iff.mp hmem
      simp [clearedDenominator, hlp] at hp)

private theorem clearedIntegerCoefficients_apply (l : Nat.Primes →₀ ℚ) (p : Nat.Primes) :
    clearedIntegerCoefficients l p =
      (((clearedDenominator l / (l p).den : ℕ) : ℤ) * (l p).num) := by
  simp [clearedIntegerCoefficients]

private theorem clearedIntegerCoefficients_support_subset (l : Nat.Primes →₀ ℚ) :
    (clearedIntegerCoefficients l).support ⊆ l.support := by
  intro p hp
  by_contra hmem
  have hlp : l p = 0 := Finsupp.notMem_support_iff.mp hmem
  have hzero : clearedIntegerCoefficients l p = 0 := by
    simp [clearedIntegerCoefficients_apply, clearedDenominator, hlp]
  exact (Finsupp.mem_support_iff.mp hp) hzero

private theorem clearedIntegerCoefficients_cast (l : Nat.Primes →₀ ℚ) (p : Nat.Primes) :
    (clearedIntegerCoefficients l p : ℚ) = (clearedDenominator l : ℚ) * l p := by
  by_cases hp : p ∈ l.support
  · have hdvd : (l p).den ∣ clearedDenominator l := by
      simpa [clearedDenominator] using
        (Finset.dvd_prod_of_mem (fun q : Nat.Primes => (l q).den) hp)
    have hden_ne : ((l p).den : ℚ) ≠ 0 := by
      exact_mod_cast (l p).den_pos.ne'
    have hcancel : clearedDenominator l / (l p).den * (l p).den = clearedDenominator l :=
      Nat.div_mul_cancel hdvd
    rw [clearedIntegerCoefficients_apply]
    calc
      ((((clearedDenominator l / (l p).den : ℕ) : ℤ) * (l p).num : ℤ) : ℚ) =
          ((clearedDenominator l / (l p).den : ℕ) : ℚ) * ((l p).num : ℚ) := by
        rw [Int.cast_mul, Int.cast_natCast]
      _ = (clearedDenominator l : ℚ) * (((l p).num : ℚ) / ((l p).den : ℚ)) := by
        have hcancelQ :
            ((clearedDenominator l / (l p).den : ℕ) : ℚ) * ((l p).den : ℚ) =
              (clearedDenominator l : ℚ) := by
          exact_mod_cast hcancel
        field_simp [hden_ne]
        rw [← hcancelQ]
        ring
      _ = (clearedDenominator l : ℚ) * l p := by
        rw [Rat.num_div_den]
  · have hlp : l p = 0 := Finsupp.notMem_support_iff.mp hp
    simp [clearedIntegerCoefficients_apply, clearedDenominator, hlp]

private noncomputable def primeExponentRelation (l : Nat.Primes →₀ ℚ) : PrimeExponents :=
  ⟨Finsupp.embDomain primesToNat (clearedIntegerCoefficients l), by
    intro n hn
    rw [Finsupp.support_embDomain] at hn
    rcases Finset.mem_map.mp hn with ⟨p, _hp, hpn⟩
    exact hpn ▸ p.2⟩

private theorem primeExponentRelation_sum_eq_scaled (l : Nat.Primes →₀ ℚ) :
    ((primeExponentRelation l : PrimeExponents) : ℕ →₀ ℤ).sum
        (fun p n => (n : ℝ) * Real.log p) =
      (clearedDenominator l : ℝ) *
        l.sum (fun p a => (a : ℝ) * Real.log (p : ℝ)) := by
  classical
  rw [primeExponentRelation]
  change (Finsupp.embDomain primesToNat (clearedIntegerCoefficients l)).sum
      (fun p n => (n : ℝ) * Real.log p) =
    (clearedDenominator l : ℝ) *
      l.sum (fun p a => (a : ℝ) * Real.log (p : ℝ))
  rw [Finsupp.sum_embDomain]
  change (clearedIntegerCoefficients l).sum
      (fun p n => (n : ℝ) * Real.log ((p : ℕ) : ℝ)) =
    (clearedDenominator l : ℝ) *
      l.sum (fun p a => (a : ℝ) * Real.log (p : ℝ))
  rw [Finsupp.sum_of_support_subset (clearedIntegerCoefficients l)
    (clearedIntegerCoefficients_support_subset l)
    (fun p n => (n : ℝ) * Real.log ((p : ℕ) : ℝ))]
  · rw [Finsupp.sum_of_support_subset l (Finset.Subset.refl _)
      (fun p a => (a : ℝ) * Real.log ((p : ℕ) : ℝ))]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      have hcastQ := clearedIntegerCoefficients_cast l p
      have hcastR :
          (clearedIntegerCoefficients l p : ℝ) =
            (clearedDenominator l : ℝ) * (l p : ℝ) := by
        exact_mod_cast hcastQ
      rw [hcastR]
      ring
    · intro p _hp
      simp
  · intro p _hp
    simp

theorem finsupp_prime_log_relation_eq_zero {l : Nat.Primes →₀ ℚ}
    (h : (Finsupp.linearCombination ℚ (fun p : Nat.Primes => Real.log (p : ℝ)) l) = 0) :
    l = 0 := by
  classical
  have hlin : l.sum (fun p a => (a : ℝ) * Real.log (p : ℝ)) = 0 := by
    simpa [Finsupp.linearCombination_apply] using h
  have hint :
      ((primeExponentRelation l : PrimeExponents) : ℕ →₀ ℤ).sum
          (fun p n => (n : ℝ) * Real.log p) = 0 := by
    rw [primeExponentRelation_sum_eq_scaled, hlin, mul_zero]
  have hrel : primeExponentRelation l = 0 :=
    PrimeExponents.logPrimeWeights_noIntegerRelation (primeExponentRelation l) (by
      simpa [PositiveRationals.logPrimeWeights] using hint)
  ext p
  have hcoord :
      clearedIntegerCoefficients l p = 0 := by
    have := congrArg (fun f : PrimeExponents => ((f : ℕ →₀ ℤ) (primesToNat p))) hrel
    change (Finsupp.embDomain primesToNat (clearedIntegerCoefficients l)) (primesToNat p) = 0 at this
    simpa [Finsupp.embDomain_apply_self] using this
  have hcastQ := clearedIntegerCoefficients_cast l p
  have hD_ne : (clearedDenominator l : ℚ) ≠ 0 := by
    exact_mod_cast (commonDenominator_pos l).ne'
  have hmul : (clearedDenominator l : ℚ) * l p = 0 := by
    simpa [hcoord] using hcastQ.symm
  exact (mul_eq_zero.mp hmul).resolve_left hD_ne

theorem linearIndependent_prime_logs :
    LinearIndependent ℚ (fun p : Nat.Primes => Real.log (p : ℝ)) := by
  rw [linearIndependent_iff]
  exact fun l h => finsupp_prime_log_relation_eq_zero h

end PrimeLogLinearIndependence

export PrimeLogLinearIndependence (linearIndependent_prime_logs
  finsupp_prime_log_relation_eq_zero)

end

end CalibrationBoundary
end Cost
end RecognitionPhysics.Derivation

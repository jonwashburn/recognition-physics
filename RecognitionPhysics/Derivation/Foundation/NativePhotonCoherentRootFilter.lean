import RecognitionPhysics.Derivation.Foundation.NativePhotonExponentialGraphSeries
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Field.GeomSum

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonCoherentRootFilter

open NativePhotonPhysicalField NativePhotonExponentialVector
open NativePhotonExponentialGraphSeries
open scoped BigOperators

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

theorem primitive_cross_sum {M n m : ℕ} {ζ : ℂ}
    (hM : 0 < M) (hζ : IsPrimitiveRoot ζ M) :
    (∑ k ∈ Finset.range M, ((ζ ^ k)⁻¹) ^ n * (ζ ^ k) ^ m) =
      if ζ ^ m = ζ ^ n then (M : ℂ) else 0 := by
  classical
  have hz : ζ ≠ 0 := hζ.ne_zero (Nat.ne_of_gt hM)
  have hrearrange (k : ℕ) :
      ((ζ ^ k)⁻¹) ^ n * (ζ ^ k) ^ m = (ζ ^ m / ζ ^ n) ^ k := by
    simp only [div_eq_mul_inv, inv_pow, ← pow_mul, Nat.mul_comm]
    ring
  simp_rw [hrearrange]
  by_cases heq : ζ ^ m = ζ ^ n
  · rw [if_pos heq, heq, div_self (pow_ne_zero n hz)]
    simp
  · rw [if_neg heq]
    have hratio : ζ ^ m / ζ ^ n ≠ 1 := by
      intro h
      exact heq ((div_eq_one_iff_eq (pow_ne_zero n hz)).mp h)
    have hm : (ζ ^ m) ^ M = 1 := by
      rw [← pow_mul, Nat.mul_comm m M, pow_mul, hζ.pow_eq_one, one_pow]
    have hn : (ζ ^ n) ^ M = 1 := by
      rw [← pow_mul, Nat.mul_comm n M, pow_mul, hζ.pow_eq_one, one_pow]
    rw [geom_sum_eq hratio, div_pow, hm, hn]
    simp

theorem primitive_pow_mod {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M)
    (m : ℕ) : ζ ^ m = ζ ^ (m % M) := by
  calc
    ζ ^ m = ζ ^ (m % M + M * (m / M)) :=
      congrArg (fun j : ℕ => ζ ^ j) (Nat.mod_add_div m M).symm
    _ = ζ ^ (m % M) := by
      rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

theorem primitive_pow_eq_iff_mod {M n m : ℕ} {ζ : ℂ}
    (hn : n < M) (hζ : IsPrimitiveRoot ζ M) :
    ζ ^ m = ζ ^ n ↔ m % M = n := by
  constructor
  · intro h
    apply hζ.pow_inj (Nat.mod_lt m (lt_of_le_of_lt (Nat.zero_le n) hn)) hn
    exact (primitive_pow_mod hζ m).symm.trans h
  · intro h
    exact (primitive_pow_mod hζ m).trans (congrArg (fun j : ℕ => ζ ^ j) h)

theorem coherentFilter_apply_root {M n m : ℕ} {ζ h : ℂ}
    (g : Sector 1) (hM : 0 < M) (hζ : IsPrimitiveRoot ζ M) (hh : h ≠ 0) :
    coherentFilter g n M h ζ m =
      if ζ ^ m = ζ ^ n then (h ^ m / h ^ n) • exponentialSector g m else 0 := by
  classical
  have hfactor :
      (∑ k ∈ Finset.range M, ((ζ ^ k)⁻¹) ^ n * (h * ζ ^ k) ^ m) =
        h ^ m * ∑ k ∈ Finset.range M, ((ζ ^ k)⁻¹) ^ n * (ζ ^ k) ^ m := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [mul_pow]
    ring
  rw [coherentFilter_apply, hfactor, primitive_cross_sum hM hζ]
  by_cases heq : ζ ^ m = ζ ^ n
  · simp only [if_pos heq]
    have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
    congr 1
    field_simp [hMc, pow_ne_zero n hh]
  · simp only [if_neg heq, mul_zero, zero_smul]

theorem coherentFilter_apply_mod {M n m : ℕ} {ζ h : ℂ}
    (g : Sector 1) (hn : n < M) (hζ : IsPrimitiveRoot ζ M) (hh : h ≠ 0) :
    coherentFilter g n M h ζ m =
      if m % M = n then (h ^ m / h ^ n) • exponentialSector g m else 0 := by
  rw [coherentFilter_apply_root g (lt_of_le_of_lt (Nat.zero_le n) hn) hζ hh]
  simp only [primitive_pow_eq_iff_mod hn hζ]

theorem coherentFilter_target {M n : ℕ} {ζ h : ℂ}
    (g : Sector 1) (hn : n < M) (hζ : IsPrimitiveRoot ζ M) (hh : h ≠ 0) :
    coherentFilter g n M h ζ n = exponentialSector g n := by
  rw [coherentFilter_apply_root g (lt_of_le_of_lt (Nat.zero_le n) hn) hζ hh]
  simp [pow_ne_zero n hh]

theorem coherentFilter_lower {M n m : ℕ} {ζ h : ℂ}
    (g : Sector 1) (hn : n < M) (hm : m < n)
    (hζ : IsPrimitiveRoot ζ M) (hh : h ≠ 0) :
    coherentFilter g n M h ζ m = 0 := by
  rw [coherentFilter_apply_mod g hn hζ hh]
  simp [Nat.mod_eq_of_lt (lt_trans hm hn), Nat.ne_of_lt hm]

theorem surviving_sector_iff {M n m : ℕ} (hn : n < M) :
    m % M = n ↔ ∃ r : ℕ, m = n + r * M := by
  constructor
  · intro h
    refine ⟨m / M, ?_⟩
    calc
      m = m % M + M * (m / M) := (Nat.mod_add_div m M).symm
      _ = n + (m / M) * M := by rw [h, Nat.mul_comm M (m / M)]
  · rintro ⟨r, rfl⟩
    simp [Nat.add_mod, Nat.mod_eq_of_lt hn]

theorem coherentFilter_progression {M n : ℕ} {ζ h : ℂ}
    (g : Sector 1) (hn : n < M) (hζ : IsPrimitiveRoot ζ M)
    (hh : h ≠ 0) (r : ℕ) :
    coherentFilter g n M h ζ (n + r * M) =
      h ^ (r * M) • exponentialSector g (n + r * M) := by
  rw [coherentFilter_apply_mod g hn hζ hh]
  rw [if_pos ((surviving_sector_iff hn).mpr ⟨r, rfl⟩)]
  congr 1
  rw [pow_add]
  field_simp [pow_ne_zero n hh]

def filterRoot (M : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))

theorem filterRoot_primitive {M : ℕ} (hM : 0 < M) :
    IsPrimitiveRoot (filterRoot M) M :=
  Complex.isPrimitiveRoot_exp M (Nat.ne_of_gt hM)

theorem coherentFilter_real_positive {M n m : ℕ} (g : Sector 1)
    (hn : n < M) {h : ℝ} (hh : 0 < h) :
    coherentFilter g n M (h : ℂ) (filterRoot M) m =
      if m % M = n then ((h : ℂ) ^ m / (h : ℂ) ^ n) • exponentialSector g m
      else 0 := by
  exact coherentFilter_apply_mod g hn
    (filterRoot_primitive (lt_of_le_of_lt (Nat.zero_le n) hn))
    (Complex.ofReal_ne_zero.mpr (ne_of_gt hh))

end RecognitionPhysics.Derivation.Foundation.NativePhotonCoherentRootFilter

end

import Mathlib
import RecognitionPhysics.Derivation.Constants

namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.ResponseWeights

noncomputable section

def rho : ℝ := 1 / phi

def latticeWeight (n : ℕ) : ℝ := rho ^ n

def contWeight (t : ℝ) : ℝ := Real.exp (-(Real.log phi * t))

theorem contWeight_gibbs (t : ℝ) :
    contWeight t = Real.exp (-Real.log phi * t) := by
  rw [neg_mul]
  rfl

def Factorizes (g : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → g (x + y) = g x * g y

theorem contWeight_satisfies_premises :
    Factorizes contWeight ∧ AntitoneOn contWeight (Set.Ici 0) ∧ contWeight 1 = rho := by
  have hL := Real.log_pos one_lt_phi
  refine ⟨?_, ?_, ?_⟩
  · intro x y _ _
    unfold contWeight
    rw [mul_add, neg_add, Real.exp_add]
  · intro x _ y _ hxy
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hxy hL.le))
  · unfold contWeight rho
    rw [mul_one, Real.exp_neg, Real.exp_log phi_pos, one_div]

theorem continuum_weight_forced {g : ℝ → ℝ} (hm : Factorizes g)
    (ha : AntitoneOn g (Set.Ici 0)) (hs : g 1 = rho)
    (t : ℝ) (ht : 0 ≤ t) : g t = contWeight t := by
  have hρ : 0 < rho := div_pos one_pos phi_pos
  have h0 : g 0 = 1 := by
    have h := hm 0 1 le_rfl zero_le_one
    rw [zero_add, hs] at h
    exact mul_right_cancel₀ hρ.ne' (h.symm.trans (one_mul rho).symm)
  have hnat (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : g (n * x) = g x ^ n := by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hm (n * x) x (by positivity) hx, ih, pow_succ]
  have hint (n : ℕ) : g n = rho ^ n := by
    simpa [hs] using hnat 1 zero_le_one n
  have hpos (x : ℝ) (hx : 0 ≤ x) : 0 < g x := by
    obtain ⟨n, hn⟩ := exists_nat_gt x
    have hxn := ha (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr (show 0 ≤ (n : ℝ) by positivity)) hn.le
    rw [hint] at hxn
    exact lt_of_lt_of_le (pow_pos hρ _) hxn
  have hlog : Real.log rho = -Real.log phi := by rw [rho, one_div, Real.log_inv]
  have hL := Real.log_pos one_lt_phi
  have bound (n : ℕ) :
      (n : ℝ) * |Real.log (g t) + Real.log phi * t| ≤ Real.log phi := by
    let k := ⌊(n : ℝ) * t⌋₊
    have hk : (k : ℝ) ≤ (n : ℝ) * t := Nat.floor_le (by positivity)
    have hk' : (n : ℝ) * t ≤ ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_succ]
      exact (Nat.lt_floor_add_one _).le
    have hnt : 0 ≤ (n : ℝ) * t := by positivity
    have hlow := Real.log_le_log (hpos ((k+1:ℕ) : ℝ) (by positivity))
      (ha (Set.mem_Ici.mpr hnt) (Set.mem_Ici.mpr (by positivity)) hk')
    have hhigh := Real.log_le_log (hpos _ hnt)
      (ha (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr hnt) hk)
    rw [hint, hnat t ht, Real.log_pow, Real.log_pow, hlog, Nat.cast_succ] at hlow
    rw [hint, hnat t ht, Real.log_pow, Real.log_pow, hlog] at hhigh
    rw [Nat.cast_succ] at hk'
    rw [← abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), ← abs_mul, abs_le]
    constructor
    · linarith [mul_le_mul_of_nonneg_left hk hL.le]
    · linarith [mul_le_mul_of_nonneg_left hk' hL.le]
  have he : Real.log (g t) + Real.log phi * t = 0 := by
    by_contra h
    have hp := abs_pos.mpr h
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.log phi / |Real.log (g t) + Real.log phi * t|)
    exact (not_lt.mpr (bound n)) ((div_lt_iff₀ hp).mp hn)
  rw [← Real.exp_log (hpos t ht), eq_neg_of_add_eq_zero_left he]
  rfl

end
end RecognitionPhysics.Derivation.Constants.AlphaGenesis.ResponseWeights

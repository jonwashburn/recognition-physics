import RecognitionPhysics.Derivation.Foundation.NativePhotonTransverseSector
import RecognitionPhysics.Derivation.Foundation.NativePhotonCausalLimit

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonCenteredTransversality

open NativePhotonDispersion NativePhotonMomentumMeasure NativePhotonFreeField
open NativePhotonTransverseSector NativePhotonCausalLimit
open scoped BigOperators

noncomputable section

def sineMomentum (k : Momentum) : Momentum := fun j => 2 * Real.sin (k j / 2)

def centerPhase (x : ℝ) : ℂ := Complex.exp (-Complex.I * ((x / 2 : ℝ) : ℂ))

theorem centerPhase_norm (x : ℝ) : ‖centerPhase x‖ = 1 := by
  convert Complex.norm_exp_I_mul_ofReal (-(x / 2)) using 1 <;>
    simp [centerPhase, mul_neg, neg_mul]

theorem cubicRow_centered (x : ℝ) :
    (1 - Complex.exp (Complex.I * (x : ℂ))) * centerPhase x =
      -Complex.I * ((2 * Real.sin (x / 2) : ℝ) : ℂ) := by
  have he : Complex.exp (Complex.I * (x : ℂ)) * centerPhase x =
      Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ)) := by
    rw [centerPhase, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [sub_mul, one_mul, he]
  calc
    _ = Complex.exp ((-((x / 2 : ℝ) : ℂ)) * Complex.I) -
        Complex.exp (((x / 2 : ℝ) : ℂ) * Complex.I) := by
      unfold centerPhase
      congr 2 <;> ring
    _ = _ := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
        Complex.sin_neg, ← Complex.ofReal_sin, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      ring

def centeredField (k : Fin 1 → Momentum) (v : Polarization 1) : Polarization 1 :=
  WithLp.toLp 2 (fun p => centerPhase (k 0 (p 0)) * v p)

theorem centeredField_norm (k : Fin 1 → Momentum) (v : Polarization 1) :
    ‖centeredField k v‖ = ‖v‖ := by
  have he : ‖centeredField k v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, centeredField, PiLp.toLp_apply,
      norm_mul, centerPhase_norm, one_mul]
  nlinarith [norm_nonneg (centeredField k v), norm_nonneg v]

def centeredDivergence (k : Fin 1 → Momentum) (v : Polarization 1) : ℂ :=
  ∑ a : Fin 3, (sineMomentum (k 0) a : ℂ) * v (fun _ => a)

theorem divergence_centered (k : Fin 1 → Momentum) (v : Polarization 1)
    (p : Fin 1 → Fin 3) :
    divergenceValue 1 0 p k (centeredField k v) =
      -Complex.I * centeredDivergence k v := by
  unfold divergenceValue centeredDivergence
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hp : Function.update p 0 a = fun _ => a := by
    funext j
    have hj : j = 0 := Fin.eq_zero j
    subst j
    simp
  rw [hp]
  change (1 - Complex.exp (Complex.I * (k 0 a : ℂ))) *
      (centerPhase (k 0 a) * v (fun _ => a)) = _
  rw [← mul_assoc, cubicRow_centered]
  simp only [sineMomentum, mul_assoc]

theorem divergence_centered_eq_zero_iff (k : Fin 1 → Momentum)
    (v : Polarization 1) (p : Fin 1 → Fin 3) :
    divergenceValue 1 0 p k (centeredField k v) = 0 ↔
      centeredDivergence k v = 0 := by
  rw [divergence_centered, mul_eq_zero]
  simp

theorem sineMomentum_radius_sq (k : Momentum) :
    radius (sineMomentum k) ^ 2 = latticeSymbol k := by
  rw [radius_sq, latticeSymbol, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h := Real.cos_two_mul (k j / 2)
  have hs := Real.sin_sq_add_cos_sq (k j / 2)
  dsimp [sineMomentum]
  rw [show 2 * (k j / 2) = k j by ring] at h
  nlinarith

theorem sineMomentum_radius (k : Momentum) :
    radius (sineMomentum k) = Real.sqrt (latticeSymbol k) := by
  rw [← sineMomentum_radius_sq, Real.sqrt_sq (radius_nonneg _)]

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonCenteredTransversality

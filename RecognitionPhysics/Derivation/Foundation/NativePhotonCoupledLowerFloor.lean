import RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledOperator
import Mathlib.Tactic

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledLowerFloor

open NativePhotonPhysicalField NativePhotonSourceHamiltonian
open NativePhotonCoupledOperator NativePhotonCoupledEnergy
open scoped BigOperators InnerProductSpace

noncomputable section

private theorem scalar_native_floor (a n t k : ℝ)
    (hi : -a ≤ n * t) (hk : n * t ≤ n * (k * n)) :
    -k * n ^ 2 ≤ a := by
  nlinarith

private theorem bounded_form_floor {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : E →L[ℂ] E) (x : E) :
    -‖T‖ * ‖x‖ ^ 2 ≤ (inner ℂ x (T x)).re := by
  have hi : -(inner ℂ x (T x)).re ≤ ‖x‖ * ‖T x‖ := by
    simpa only [inner_neg_right, RCLike.re_eq_complex_re, Complex.neg_re, norm_neg]
      using (re_inner_le_norm (𝕜 := ℂ) x (-(T x)))
  exact scalar_native_floor _ _ _ _ hi
    (mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg x))

private theorem combine_floor (k L s native scalar diagonal : ℝ)
    (hnative : -k * s ≤ native) (hscalar : 0 ≤ scalar)
    (hdiagonal : -L * s ≤ diagonal) :
    -(k + L) * s ≤ native + scalar + diagonal := by
  nlinarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : NormedSpace ℂ Carrier := inferInstance
local instance : NormedSpace ℂ (CoupledCarrier ι) := inferInstance

theorem native_energy_eq_inner (K : Matrix ι ι ℂ) (x : CoupledCarrier ι) :
    NativeReactivatedHilbertEnergy.energy K (fun i => x i) =
      (inner ℂ x (matrixLift K x)).re := by
  simp only [NativeReactivatedHilbertEnergy.energy, PiLp.inner_apply, matrixLift_apply]

theorem native_energy_lower_bound (K : Matrix ι ι ℂ) (x : CoupledCarrier ι) :
    -‖matrixLift K‖ * ‖x‖ ^ 2 ≤
      NativeReactivatedHilbertEnergy.energy K (fun i => x i) := by
  rw [native_energy_eq_inner]
  exact bounded_form_floor (matrixLift K) x

theorem diagonal_form_lower_bound (ell : ι → ℝ) (L : ℝ)
    (hell : ∀ i, -L ≤ ell i) (x : CoupledCarrier ι) :
    -L * ‖x‖ ^ 2 ≤ ∑ i, ell i * ‖x i‖ ^ 2 := by
  calc
    -L * ‖x‖ ^ 2 = ∑ i, -L * ‖x i‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    _ ≤ ∑ i, ell i * ‖x i‖ ^ 2 :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hell i) (sq_nonneg ‖x i‖)

theorem coupledOperator_form_lower_bound {CE : ℝ}
    (hCE : 0 ≤ CE) (z : Sector 1) (K : Matrix ι ι ℂ)
    (q ell : ι → ℝ) (L : ℝ) (_hL : 0 ≤ L)
    (hell : ∀ i, -L ≤ ell i)
    (u : (coupledOperator hCE z K q ell).domain) :
    -(‖matrixLift K‖ + L) * ‖(u : CoupledCarrier ι)‖ ^ 2 ≤
      (inner ℂ (u : CoupledCarrier ι) (coupledOperator hCE z K q ell u)).re := by
  let psi : Domain (ι := ι) hCE :=
    fun i => ⟨(u : CoupledCarrier ι) i, u.property i⟩
  have hscalar : 0 ≤ ∑ i,
      (inner ℂ (psi i : Carrier) (hamiltonian hCE z (q i) (psi i))).re :=
    Finset.sum_nonneg fun i _ => hamiltonian_nonneg hCE z (q i) (psi i)
  have hn := native_energy_lower_bound K (u : CoupledCarrier ι)
  have hd := diagonal_form_lower_bound ell L hell (u : CoupledCarrier ι)
  have h := combine_floor ‖matrixLift K‖ L (‖(u : CoupledCarrier ι)‖ ^ 2)
    (NativeReactivatedHilbertEnergy.energy K (fun i => (u : CoupledCarrier ι) i))
    (∑ i, (inner ℂ (psi i : Carrier) (hamiltonian hCE z (q i) (psi i))).re)
    (∑ i, ell i * ‖(u : CoupledCarrier ι) i‖ ^ 2) hn hscalar hd
  rw [coupledOperator_expectation, expectation_eq]
  exact h

theorem coupledOperator_normalized_lower_bound {CE : ℝ}
    (hCE : 0 ≤ CE) (z : Sector 1) (K : Matrix ι ι ℂ)
    (q ell : ι → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hell : ∀ i, -L ≤ ell i)
    (u : (coupledOperator hCE z K q ell).domain)
    (hu : ‖(u : CoupledCarrier ι)‖ = 1) :
    -(‖matrixLift K‖ + L) ≤
      (inner ℂ (u : CoupledCarrier ι) (coupledOperator hCE z K q ell u)).re := by
  simpa only [hu, one_pow, mul_one] using
    coupledOperator_form_lower_bound hCE z K q ell L hL hell u

theorem coupledOperator_binary_form_lower_bound {CE : ℝ}
    (hCE : 0 ≤ CE) (z : Sector 1) (K : Matrix ι ι ℂ)
    (q : ι → Bool) (cL : ℝ)
    (u : (coupledOperator hCE z K
      (fun i => if q i then 1 else 0)
      (fun i => if q i then cL else 0)).domain) :
    -(‖matrixLift K‖ + |cL|) * ‖(u : CoupledCarrier ι)‖ ^ 2 ≤
      (inner ℂ (u : CoupledCarrier ι)
        (coupledOperator hCE z K (fun i => if q i then 1 else 0)
          (fun i => if q i then cL else 0) u)).re := by
  refine coupledOperator_form_lower_bound hCE z K
    (fun i => if q i then 1 else 0) (fun i => if q i then cL else 0)
    |cL| (abs_nonneg cL) ?_ u
  intro i
  change -|cL| ≤ (if q i then cL else 0)
  split_ifs
  · exact neg_abs_le cL
  · exact neg_nonpos.mpr (abs_nonneg cL)

theorem coupledOperator_binary_normalized_lower_bound {CE : ℝ}
    (hCE : 0 ≤ CE) (z : Sector 1) (K : Matrix ι ι ℂ)
    (q : ι → Bool) (cL : ℝ)
    (u : (coupledOperator hCE z K
      (fun i => if q i then 1 else 0)
      (fun i => if q i then cL else 0)).domain)
    (hu : ‖(u : CoupledCarrier ι)‖ = 1) :
    -(‖matrixLift K‖ + |cL|) ≤
      (inner ℂ (u : CoupledCarrier ι)
        (coupledOperator hCE z K (fun i => if q i then 1 else 0)
          (fun i => if q i then cL else 0) u)).re := by
  simpa only [hu, one_pow, mul_one] using
    coupledOperator_binary_form_lower_bound hCE z K q cL u

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledLowerFloor

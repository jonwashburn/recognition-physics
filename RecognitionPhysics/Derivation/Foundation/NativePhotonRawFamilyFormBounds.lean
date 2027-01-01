import RecognitionPhysics.Derivation.Foundation.NativePhotonRawFamilyHamiltonian

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonRawFamilyFormBounds

open NativePhotonPhysicalField NativePhotonRawFamily
open scoped InnerProductSpace BigOperators

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] {CE : ℝ} (hCE : 0 ≤ CE)
  (c : ι → ℝ) (h : ι → Sector 1) (ell : ι → ℝ)

theorem hamiltonian_form (ψ : (freeEnergy hCE).domain) :
    (inner ℂ (ψ : Carrier)
      (NativePhotonRawFamilyHamiltonian.hamiltonian hCE c h ell ψ)).re =
    (inner ℂ (ψ : Carrier) (freeEnergy hCE ψ)).re +
      (inner ℂ (ψ : Carrier) (interaction hCE c h ell ψ)).re := by
  rw [NativePhotonRawFamilyHamiltonian.hamiltonian_apply,
    inner_add_right, Complex.add_re]

theorem hamiltonian_nonnegative (hc : ∀ i, 0 ≤ c i)
    (ψ : (freeEnergy hCE).domain) :
    0 ≤ (inner ℂ (ψ : Carrier)
      (NativePhotonRawFamilyHamiltonian.hamiltonian hCE c h ell ψ)).re := by
  rw [hamiltonian_form]
  exact add_nonneg (freeEnergy_nonneg hCE ψ)
    (interaction_nonneg hCE c h ell hc ψ)

theorem hamiltonian_graph_lower_bound (ψ : (freeEnergy hCE).domain)
    (eta : ℝ) (heta : 0 < eta) :
    (inner ℂ (ψ : Carrier) (freeEnergy hCE ψ)).re -
      ‖(ψ : Carrier)‖ *
        (totalWeight c * eta * ‖freeEnergy hCE ψ‖ +
          (fieldLoad hCE c h ell + energyLoad c h / eta) * ‖(ψ : Carrier)‖) ≤
    (inner ℂ (ψ : Carrier)
      (NativePhotonRawFamilyHamiltonian.hamiltonian hCE c h ell ψ)).re := by
  have habs : |(inner ℂ (ψ : Carrier) (interaction hCE c h ell ψ)).re| ≤
      ‖(ψ : Carrier)‖ * ‖interaction hCE c h ell ψ‖ :=
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have hinner := (abs_le.mp habs).1
  have hbound := mul_le_mul_of_nonneg_left
    (interaction_relative_bound hCE c h ell ψ eta heta)
    (norm_nonneg (ψ : Carrier))
  rw [hamiltonian_form]
  linarith

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem interaction_common_coupling (g : ℝ) (ψ : (freeEnergy hCE).domain) :
    interaction hCE (fun _ : ι => g) h ell ψ =
      (g : ℂ) • interaction hCE (fun _ : ι => 1) h ell ψ := by
  rewrite [interaction_apply, interaction_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Complex.ofReal_one, one_smul]

def RawUpperFormBudget (eta K : ℝ) : Prop :=
  ∀ ψ : (freeEnergy hCE).domain,
    (inner ℂ (ψ : Carrier) (interaction hCE (fun _ : ι => 1) h ell ψ)).re ≤
      eta * (inner ℂ (ψ : Carrier) (freeEnergy hCE ψ)).re +
        K * ‖(ψ : Carrier)‖ ^ 2

theorem hamiltonian_common_coupling_form (g : ℝ)
    (ψ : (freeEnergy hCE).domain) :
    (inner ℂ (ψ : Carrier)
      (NativePhotonRawFamilyHamiltonian.hamiltonian hCE (fun _ : ι => g) h ell ψ)).re =
    (inner ℂ (ψ : Carrier) (freeEnergy hCE ψ)).re +
      g * (inner ℂ (ψ : Carrier) (interaction hCE (fun _ : ι => 1) h ell ψ)).re := by
  rw [hamiltonian_form, interaction_common_coupling, inner_smul_right]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem hamiltonian_lower_bound_of_raw_upper_form (g eta K : ℝ) (hg : g ≤ 0)
    (hfree : 0 ≤ 1 + g * eta) (hbudget : RawUpperFormBudget hCE h ell eta K)
    (ψ : (freeEnergy hCE).domain) :
    (g * K) * ‖(ψ : Carrier)‖ ^ 2 ≤
      (inner ℂ (ψ : Carrier)
        (NativePhotonRawFamilyHamiltonian.hamiltonian hCE (fun _ : ι => g) h ell ψ)).re := by
  have hmul := mul_le_mul_of_nonpos_left (hbudget ψ) hg
  have hpos := mul_nonneg hfree (freeEnergy_nonneg hCE ψ)
  rw [hamiltonian_common_coupling_form]
  nlinarith

end RecognitionPhysics.Derivation.Foundation.NativePhotonRawFamilyFormBounds

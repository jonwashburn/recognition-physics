import RecognitionPhysics.Derivation.Foundation.NativePhotonRawSpatialAssembly

noncomputable section
set_option maxHeartbeats 1600000

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonAdjacentEnergyContrast

open LinearPMap NativePhotonRawSpatialAssembly NativePhotonPhysicalField
open NativePhotonUnboundedDirectSum NativePhotonCoupledOperator
open scoped InnerProductSpace BigOperators

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ NativePhotonPhysicalField.Carrier := inferInstance
set_option synthInstance.maxHeartbeats 200000 in
local instance : NormedSpace ℂ Internal := inferInstance
set_option synthInstance.maxHeartbeats 200000 in
local instance : NormedSpace ℂ Spatial := inferInstance

def located (r : Site) (v : Internal) : Spatial := lp.single 2 r v

def zeroCode : Native := fun _ => 0

def codeVacuum (n : Native) : Internal :=
  WithLp.toLp 2 (fun j : Native => if j = n then NativePhotonPhysicalVacuum.vacuum else 0)

theorem codeVacuum_norm (n : Native) : ‖codeVacuum n‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ j : Native, ‖if j = n then NativePhotonPhysicalVacuum.vacuum else 0‖ ^ 2) = _
  simp [apply_ite, NativePhotonPhysicalVacuum.vacuum_norm]

theorem located_inner (r s : Site) (v w : Internal) (hrs : s ≠ r) :
    inner ℂ (located r v) (located s w) = 0 := by
  rw [located, lp.inner_single_left]
  simp [located, lp.single_apply, Ne.symm hrs]

theorem step_ne_zero (d : Fin 3) : positiveStep d ≠ 0 := by
  intro he
  have hk := congrFun he d
  simp [positiveStep] at hk

theorem step_sub_eq_zero (d j : Fin 3) :
    positiveStep d - positiveStep j = 0 ↔ j = d := by
  constructor
  · intro he
    by_contra h
    have hk := congrFun he d
    simp [positiveStep, Ne.symm h] at hk
  · rintro rfl
    exact sub_self _

theorem step_add_ne_zero (d j : Fin 3) :
    positiveStep d + positiveStep j ≠ 0 := by
  intro he
  have hk := congrFun he d
  by_cases h : j = d
  · subst j
    norm_num [positiveStep] at hk
  · simp [positiveStep, Ne.symm h] at hk

variable (g : ℝ) (U : Fin 3 → Site → Internal ≃ₗᵢ[ℂ] Internal)

theorem transport_at_adjacent (d : Fin 3) (v : Internal) :
    transport g U (located 0 v) (positiveStep d) =
      (-g : ℂ) • U d (positiveStep d) v := by
  rw [transport_apply]
  have hf (j : Fin 3) :
      located 0 v ((shift j).symm (positiveStep d)) = if j = d then v else 0 := by
    change (Pi.single 0 v : Site → Internal) (positiveStep d - positiveStep j) = _
    simp [Pi.single_apply, step_sub_eq_zero]
  have hr (j : Fin 3) : located 0 v (shift j (positiveStep d)) = 0 := by
    change (Pi.single 0 v : Site → Internal) (positiveStep d + positiveStep j) = 0
    simp [step_add_ne_zero]
  simp_rw [hf, hr, _root_.map_zero, add_zero]
  simp [apply_ite]

variable {CE : ℝ} (hCE : 0 ≤ CE)
  (h : Site → Fin 6 → Sector 1) (ell : Site → Fin 6 → ℝ)
  (V : Site → Internal →L[ℂ] Internal)

theorem codeVacuum_mem_domain (r : Site) (n : Native) :
    codeVacuum n ∈ (siteOperator hCE g h ell V r).domain := by
  rw [siteOperator_mem_domain]
  intro j
  change (if j = n then NativePhotonPhysicalVacuum.vacuum else 0) ∈ _
  split_ifs
  · exact NativePhotonPhysicalVacuum.vacuum_mem_domain hCE
  · exact (freeEnergy hCE).domain.zero_mem

def zeroCodeVacuum : (siteOperator hCE g h ell V 0).domain :=
  ⟨codeVacuum zeroCode, codeVacuum_mem_domain g hCE h ell V 0 zeroCode⟩

def leftOperand (v : (siteOperator hCE g h ell V 0).domain) :
    (source hCE g h ell V U).domain :=
  NativePhotonUnboundedDirectSum.single (siteOperator hCE g h ell V) 0 v

def rightOperand (d : Fin 3) (v : Internal)
    (hv : U d (positiveStep d) v ∈ (siteOperator hCE g h ell V (positiveStep d)).domain) :
    (source hCE g h ell V U).domain :=
  NativePhotonUnboundedDirectSum.single (siteOperator hCE g h ell V)
    (positiveStep d) ⟨U d (positiveStep d) v, hv⟩

theorem adjacent_matrix_element (d : Fin 3)
    (v : (siteOperator hCE g h ell V 0).domain)
    (hv : U d (positiveStep d) (v : Internal) ∈
      (siteOperator hCE g h ell V (positiveStep d)).domain) :
    inner ℂ (rightOperand g U hCE h ell V d v hv : Spatial)
      (source hCE g h ell V U (leftOperand g U hCE h ell V v)) =
      (-g : ℂ) * (‖(v : Internal)‖ ^ 2 : ℝ) := by
  rw [source_apply, inner_add_right]
  have hd : inner ℂ (rightOperand g U hCE h ell V d v hv : Spatial)
      (diagonal hCE g h ell V (leftOperand g U hCE h ell V v)) = 0 := by
    change inner ℂ (located (positiveStep d) (U d (positiveStep d) v))
      (operator (siteOperator hCE g h ell V)
        (NativePhotonUnboundedDirectSum.single (siteOperator hCE g h ell V) 0 v)) = 0
    rw [operator_single]
    exact located_inner _ _ _ _ (Ne.symm (step_ne_zero d))
  rw [hd, zero_add]
  change inner ℂ (located (positiveStep d) (U d (positiveStep d) v))
    (transport g U (located 0 v)) = _
  rw [located, lp.inner_single_left, transport_at_adjacent, inner_smul_right]
  rw [(U d (positiveStep d)).inner_map_map, inner_self_eq_norm_sq_to_K]
  simp only [Complex.ofReal_pow]
  rfl

section Quadratic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def energyForm (A : E →ₗ.[ℂ] E) (x : A.domain) : ℝ :=
  (inner ℂ (x : E) (A x)).re

def coherentPlus (A : E →ₗ.[ℂ] E) (a b : A.domain) : A.domain :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (a + b)

def coherentMinus (A : E →ₗ.[ℂ] E) (a b : A.domain) : A.domain :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (a - b)

theorem energy_scaled_contrast (A : E →ₗ.[ℂ] E) (a b : A.domain)
    (c : ℝ) :
    energyForm A ((c : ℂ) • (a - b)) - energyForm A ((c : ℂ) • (a + b)) =
      -2 * c ^ 2 * ((inner ℂ (a : E) (A b)).re +
        (inner ℂ (b : E) (A a)).re) := by
  simp only [energyForm, LinearPMap.map_smul, LinearPMap.map_sub,
    LinearPMap.map_add, Submodule.coe_smul, Submodule.coe_sub, Submodule.coe_add,
    inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right]
  simp [Complex.mul_re, Complex.sub_re, Complex.add_re]
  <;> ring

theorem coherent_energy_contrast (A : E →ₗ.[ℂ] E) (hA : A.IsFormalAdjoint A)
    (a b : A.domain) :
    energyForm A (coherentMinus A a b) - energyForm A (coherentPlus A a b) =
      -2 * (inner ℂ (b : E) (A a)).re := by
  have hab : (inner ℂ (a : E) (A b)).re = (inner ℂ (b : E) (A a)).re := by
    rw [← hA a b]
    exact inner_re_symm (𝕜 := ℂ) _ _
  have hc : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  unfold coherentMinus coherentPlus
  rw [energy_scaled_contrast, hc, hab]
  ring

theorem coherentPlus_norm (A : E →ₗ.[ℂ] E) (a b : A.domain)
    (ha : ‖(a : E)‖ = 1) (hb : ‖(b : E)‖ = 1)
    (hab : inner ℂ (a : E) (b : E) = 0) :
    ‖(coherentPlus A a b : E)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
  change ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ((a : E) + (b : E))‖ ^ 2 = _
  rw [norm_smul, mul_pow, norm_add_sq (𝕜 := ℂ)]
  simp [ha, hb, hab, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt]
  norm_num

theorem coherentMinus_norm (A : E →ₗ.[ℂ] E) (a b : A.domain)
    (ha : ‖(a : E)‖ = 1) (hb : ‖(b : E)‖ = 1)
    (hab : inner ℂ (a : E) (b : E) = 0) :
    ‖(coherentMinus A a b : E)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
  change ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ((a : E) - (b : E))‖ ^ 2 = _
  rw [norm_smul, mul_pow, norm_sub_sq (𝕜 := ℂ)]
  simp [ha, hb, hab, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt]
  norm_num

end Quadratic

theorem adjacent_coherent_energy_contrast
    (hV : ∀ r x y, inner ℂ (V r x) y = inner ℂ x (V r y))
    (d : Fin 3) (v : (siteOperator hCE g h ell V 0).domain)
    (hv : U d (positiveStep d) (v : Internal) ∈
      (siteOperator hCE g h ell V (positiveStep d)).domain) :
    energyForm (source hCE g h ell V U)
      (coherentMinus _ (leftOperand g U hCE h ell V v)
        (rightOperand g U hCE h ell V d v hv)) -
    energyForm (source hCE g h ell V U)
      (coherentPlus _ (leftOperand g U hCE h ell V v)
        (rightOperand g U hCE h ell V d v hv)) =
      2 * g * ‖(v : Internal)‖ ^ 2 := by
  rw [coherent_energy_contrast _
    (selfAdjoint_formal _ (source_isSelfAdjoint hCE g h ell V U hV)),
    adjacent_matrix_element]
  simp [Complex.mul_re, ← Complex.ofReal_pow]
  <;> ring

theorem adjacent_coherent_energy_contrast_unit
    (hV : ∀ r x y, inner ℂ (V r x) y = inner ℂ x (V r y))
    (d : Fin 3) (v : (siteOperator hCE g h ell V 0).domain)
    (hv : U d (positiveStep d) (v : Internal) ∈
      (siteOperator hCE g h ell V (positiveStep d)).domain)
    (hn : ‖(v : Internal)‖ = 1) :
    energyForm (source hCE g h ell V U)
      (coherentMinus _ (leftOperand g U hCE h ell V v)
        (rightOperand g U hCE h ell V d v hv)) -
    energyForm (source hCE g h ell V U)
      (coherentPlus _ (leftOperand g U hCE h ell V v)
        (rightOperand g U hCE h ell V d v hv)) = 2 * g := by
  rw [adjacent_coherent_energy_contrast g U hCE h ell V hV, hn]
  ring

theorem adjacent_coherent_normalized (d : Fin 3)
    (v : (siteOperator hCE g h ell V 0).domain)
    (hv : U d (positiveStep d) (v : Internal) ∈
      (siteOperator hCE g h ell V (positiveStep d)).domain)
    (hn : ‖(v : Internal)‖ = 1) :
    ‖(coherentPlus _ (leftOperand g U hCE h ell V v)
      (rightOperand g U hCE h ell V d v hv) : Spatial)‖ = 1 ∧
    ‖(coherentMinus _ (leftOperand g U hCE h ell V v)
      (rightOperand g U hCE h ell V d v hv) : Spatial)‖ = 1 := by
  have ha : ‖(leftOperand g U hCE h ell V v : Spatial)‖ = 1 := by
    change ‖(lp.single 2 (0 : Site) (v : Internal) : Spatial)‖ = 1
    rw [lp.norm_single (by norm_num), hn]
  have hb : ‖(rightOperand g U hCE h ell V d v hv : Spatial)‖ = 1 := by
    change ‖(lp.single 2 (positiveStep d) (U d (positiveStep d) v) : Spatial)‖ = 1
    rw [lp.norm_single (by norm_num), LinearIsometryEquiv.norm_map, hn]
  have hab : inner ℂ (leftOperand g U hCE h ell V v : Spatial)
      (rightOperand g U hCE h ell V d v hv : Spatial) = 0 :=
    located_inner _ _ _ _ (step_ne_zero d)
  exact ⟨coherentPlus_norm _ _ _ ha hb hab, coherentMinus_norm _ _ _ ha hb hab⟩

theorem zeroCodeVacuum_energy_contrast
    (hV : ∀ r x y, inner ℂ (V r x) y = inner ℂ x (V r y))
    (d : Fin 3)
    (hv : U d (positiveStep d) (codeVacuum zeroCode) ∈
      (siteOperator hCE g h ell V (positiveStep d)).domain) :
    energyForm (source hCE g h ell V U)
      (coherentMinus _ (leftOperand g U hCE h ell V (zeroCodeVacuum g hCE h ell V))
        (rightOperand g U hCE h ell V d (codeVacuum zeroCode) hv)) -
    energyForm (source hCE g h ell V U)
      (coherentPlus _ (leftOperand g U hCE h ell V (zeroCodeVacuum g hCE h ell V))
        (rightOperand g U hCE h ell V d (codeVacuum zeroCode) hv)) = 2 * g :=
  adjacent_coherent_energy_contrast_unit g U hCE h ell V hV d
    (zeroCodeVacuum g hCE h ell V) hv (codeVacuum_norm zeroCode)

theorem adjacent_strength_separates (g₁ g₂ : ℝ) (hg : g₁ ≠ g₂)
    (d : Fin 3) (v₁ : (siteOperator hCE g₁ h ell V 0).domain)
    (v₂ : (siteOperator hCE g₂ h ell V 0).domain)
    (hsame : (v₁ : Internal) = (v₂ : Internal)) (hne : (v₁ : Internal) ≠ 0)
    (hv₁ : U d (positiveStep d) (v₁ : Internal) ∈
      (siteOperator hCE g₁ h ell V (positiveStep d)).domain)
    (hv₂ : U d (positiveStep d) (v₂ : Internal) ∈
      (siteOperator hCE g₂ h ell V (positiveStep d)).domain) :
    inner ℂ (rightOperand g₁ U hCE h ell V d v₁ hv₁ : Spatial)
      (source hCE g₁ h ell V U (leftOperand g₁ U hCE h ell V v₁)) ≠
    inner ℂ (rightOperand g₂ U hCE h ell V d v₂ hv₂ : Spatial)
      (source hCE g₂ h ell V U (leftOperand g₂ U hCE h ell V v₂)) := by
  rw [adjacent_matrix_element, adjacent_matrix_element, ← hsame]
  intro he
  have hn : ((‖(v₁ : Internal)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have hngeq := mul_right_cancel₀ hn he
  exact hg (Complex.ofReal_injective (neg_injective hngeq))

end RecognitionPhysics.Derivation.Foundation.NativePhotonAdjacentEnergyContrast

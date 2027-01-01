import RecognitionPhysics.Derivation.Foundation.VariationalGround

namespace RecognitionPhysics.Derivation.Foundation.AtomicForms

open MeasureTheory VariationalGround

noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def kineticDensity {n : ℕ} (Φ : Space n → ℝ) (z : Space n) : ℝ :=
  ∑ i, (fderiv ℝ Φ z (EuclideanSpace.single i 1)) ^ 2

theorem kineticDensity_dilate {n : ℕ} (Φ : Space n → ℝ) (l : ℝ) (z : Space n) :
    kineticDensity (fun w => Φ (l • w)) z = l ^ 2 * kineticDensity Φ (l • z) := by
  unfold kineticDensity
  rw [fderiv_comp_smul (f := Φ) (x := z) l]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

def integ {n : ℕ} (f : Space n → ℝ) : ℝ := ∫ z, f z

def normSq {n : ℕ} (Φ : Space n → ℝ) : ℝ := integ fun z => Φ z ^ 2

def Admissible {n : ℕ} (Φ : Space n → ℝ) : Prop :=
  (∃ C, LipschitzWith C Φ) ∧ HasCompactSupport Φ ∧ ∃ z, Φ z ≠ 0

theorem normSq_pos {n : ℕ} {Φ : Space n → ℝ} (h : Admissible Φ) : 0 < normSq Φ := by
  obtain ⟨⟨C, hC⟩, hs, z, hz⟩ := h
  have hcont : Continuous fun w => Φ w ^ 2 := hC.continuous.pow 2
  have hsupp : HasCompactSupport fun w => Φ w ^ 2 := by
    have : (fun w => Φ w ^ 2) = fun w => Φ w * Φ w := by funext w; ring
    rw [this]
    exact hs.mul_left
  unfold normSq integ
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hcont hsupp
    (fun w => sq_nonneg _) (pow_ne_zero 2 hz)

def r1 (z : Space 6) : ℝ := Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2)

def r2 (z : Space 6) : ℝ := Real.sqrt (z 3 ^ 2 + z 4 ^ 2 + z 5 ^ 2)

def r12 (z : Space 6) : ℝ :=
  Real.sqrt ((z 0 - z 3) ^ 2 + (z 1 - z 4) ^ 2 + (z 2 - z 5) ^ 2)

theorem sqrt_scale {l : ℝ} (hl : 0 < l) (s : ℝ) (hs : 0 ≤ s) :
    Real.sqrt (l ^ 2 * s) = l * Real.sqrt s := by
  rw [Real.sqrt_mul' _ hs, Real.sqrt_sq hl.le]

theorem r1_smul {l : ℝ} (hl : 0 < l) (z : Space 6) : r1 (l • z) = l * r1 z := by
  unfold r1
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [← sqrt_scale hl _ (by positivity)]
  congr 1
  ring

theorem r2_smul {l : ℝ} (hl : 0 < l) (z : Space 6) : r2 (l • z) = l * r2 z := by
  unfold r2
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [← sqrt_scale hl _ (by positivity)]
  congr 1
  ring

theorem r12_smul {l : ℝ} (hl : 0 < l) (z : Space 6) : r12 (l • z) = l * r12 z := by
  unfold r12
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [← sqrt_scale hl _ (by positivity)]
  congr 1
  ring

theorem norm_smul_pos {n : ℕ} {l : ℝ} (hl : 0 < l) (z : Space n) : ‖l • z‖ = l * ‖z‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl]

theorem scale_div {l : ℝ} (hl : l ≠ 0) (a r : ℝ) : a / r = l * (a / (l * r)) := by
  by_cases hr : r = 0
  · simp [hr]
  · field_simp

def oneElectronEnergy (c g Z : ℝ) (φ : Space 3 → ℝ) : ℝ :=
  c * integ (kineticDensity φ) - Z * g * integ fun z => φ z ^ 2 / ‖z‖

def heliumEnergy (c g Z : ℝ) (Φ : Space 6 → ℝ) : ℝ :=
  c * integ (kineticDensity Φ) - Z * g * (integ fun z => Φ z ^ 2 / r1 z) -
    Z * g * (integ fun z => Φ z ^ 2 / r2 z) + g * integ fun z => Φ z ^ 2 / r12 z

def oneElectronProblem (c g Z : ℝ) : EnergyProblem (Space 3 → ℝ) where
  admissible := {φ | Admissible φ}
  energy := oneElectronEnergy c g Z
  norm := normSq
  norm_pos := fun _ h => normSq_pos h

def heliumProblem (c g Z : ℝ) : EnergyProblem (Space 6 → ℝ) where
  admissible := {Φ | Admissible Φ}
  energy := heliumEnergy c g Z
  norm := normSq
  norm_pos := fun _ h => normSq_pos h

def dilate {n : ℕ} (l : ℝ) (Φ : Space n → ℝ) : Space n → ℝ := fun z => Φ (l • z)

theorem integral_dilate {n : ℕ} (f : Space n → ℝ) (l : ℝ) :
    integ (fun z => f (l • z)) = |(l ^ n)⁻¹| * integ f := by
  unfold integ
  rw [Measure.integral_comp_smul volume f l, finrank_euclideanSpace_fin, smul_eq_mul]

theorem integ_const_mul {n : ℕ} (a : ℝ) (f : Space n → ℝ) :
    integ (fun z => a * f z) = a * integ f := by
  unfold integ
  exact integral_const_mul a f

theorem normSq_dilate {n : ℕ} (Φ : Space n → ℝ) (l : ℝ) :
    normSq (dilate l Φ) = |(l ^ n)⁻¹| * normSq Φ :=
  integral_dilate (fun z => Φ z ^ 2) l

theorem kinetic_dilate {n : ℕ} (Φ : Space n → ℝ) (l : ℝ) :
    integ (kineticDensity (dilate l Φ)) = l ^ 2 * (|(l ^ n)⁻¹| * integ (kineticDensity Φ)) := by
  have h : kineticDensity (dilate l Φ) = fun z => l ^ 2 * kineticDensity Φ (l • z) :=
    funext fun z => kineticDensity_dilate Φ l z
  rw [h, integ_const_mul, integral_dilate (kineticDensity Φ) l]

theorem potential_dilate {n : ℕ} (Φ : Space n → ℝ) (ρ : Space n → ℝ) {l : ℝ} (hl : 0 < l)
    (hρ : ∀ z, ρ (l • z) = l * ρ z) :
    (integ fun z => (dilate l Φ z) ^ 2 / ρ z) = l * (|(l ^ n)⁻¹| * integ fun z => Φ z ^ 2 / ρ z) := by
  have h : (fun z => (dilate l Φ z) ^ 2 / ρ z) = fun z => l * (Φ (l • z) ^ 2 / ρ (l • z)) := by
    funext z
    rw [hρ z, dilate]
    exact scale_div hl.ne' _ _
  rw [h, integ_const_mul, integral_dilate (fun w => Φ w ^ 2 / ρ w) l]

theorem admissible_dilate {n : ℕ} {l : ℝ} (hl : l ≠ 0) {Φ : Space n → ℝ} (h : Admissible Φ) :
    Admissible (dilate l Φ) := by
  obtain ⟨⟨C, hC⟩, hs, z, hz⟩ := h
  refine ⟨⟨C * ‖l‖₊, ?_⟩, ?_, ⟨l⁻¹ • z, ?_⟩⟩
  · exact hC.comp (lipschitzWith_smul l)
  · exact hs.comp_homeomorph (Homeomorph.smulOfNeZero l hl)
  · simp only [dilate, smul_smul, mul_inv_cancel₀ hl, one_smul]
    exact hz

theorem dilate_inv {n : ℕ} {l : ℝ} (hl : l ≠ 0) (Φ : Space n → ℝ) :
    dilate l (dilate l⁻¹ Φ) = Φ := by
  funext z
  simp only [dilate, smul_smul, inv_mul_cancel₀ hl, one_smul]

theorem dilate_inv_left {n : ℕ} {l : ℝ} (hl : l ≠ 0) (Φ : Space n → ℝ) :
    dilate l⁻¹ (dilate l Φ) = Φ := by
  funext z
  simp only [dilate, smul_smul, mul_inv_cancel₀ hl, one_smul]

theorem dilate_bijOn {n : ℕ} {l : ℝ} (hl : l ≠ 0) :
    Set.BijOn (dilate (n := n) l) {Φ | Admissible Φ} {Φ | Admissible Φ} := by
  refine ⟨fun Φ h => admissible_dilate hl h, ?_, ?_⟩
  · intro Φ _ Ψ _ hΦΨ
    have := congrArg (dilate l⁻¹) hΦΨ
    rwa [dilate_inv_left hl, dilate_inv_left hl] at this
  · intro Ψ hΨ
    exact ⟨dilate l⁻¹ Ψ, admissible_dilate (inv_ne_zero hl) hΨ, dilate_inv hl Ψ⟩

theorem oneElectron_energy_dilate (c g Z : ℝ) (hc : 0 < c) (hg : 0 < g) (φ : Space 3 → ℝ) :
    oneElectronEnergy c g Z (dilate (g / (2 * c)) φ) =
      (|((g / (2 * c)) ^ 3)⁻¹| * (g ^ 2 / (2 * c))) * oneElectronEnergy (1 / 2) 1 Z φ := by
  have hl : 0 < g / (2 * c) := div_pos hg (by linarith)
  unfold oneElectronEnergy
  rw [kinetic_dilate (n := 3) φ (g / (2 * c)),
    potential_dilate (n := 3) φ (fun z => ‖z‖) hl (fun z => norm_smul_pos hl z)]
  field_simp

theorem helium_energy_dilate (c g Z : ℝ) (hc : 0 < c) (hg : 0 < g) (Φ : Space 6 → ℝ) :
    heliumEnergy c g Z (dilate (g / (2 * c)) Φ) =
      (|((g / (2 * c)) ^ 6)⁻¹| * (g ^ 2 / (2 * c))) * heliumEnergy (1 / 2) 1 Z Φ := by
  have hl : 0 < g / (2 * c) := div_pos hg (by linarith)
  unfold heliumEnergy
  rw [kinetic_dilate (n := 6) Φ (g / (2 * c)), potential_dilate (n := 6) Φ r1 hl (r1_smul hl),
    potential_dilate (n := 6) Φ r2 hl (r2_smul hl), potential_dilate (n := 6) Φ r12 hl (r12_smul hl)]
  field_simp

theorem oneElectron_ground_scaling (c g Z : ℝ) (hc : 0 < c) (hg : 0 < g) :
    groundEnergy (oneElectronProblem c g Z) =
      (g ^ 2 / (2 * c)) * groundEnergy (oneElectronProblem (1 / 2) 1 Z) := by
  have hl : 0 < g / (2 * c) := div_pos hg (by linarith)
  have hm : 0 < |((g / (2 * c)) ^ 3)⁻¹| := abs_pos.mpr (inv_ne_zero (pow_ne_zero _ hl.ne'))
  have hk : 0 ≤ |((g / (2 * c)) ^ 3)⁻¹| * (g ^ 2 / (2 * c)) := by positivity
  rw [ground_scaling (oneElectronProblem (1 / 2) 1 Z) (oneElectronProblem c g Z)
    (dilate (g / (2 * c))) (dilate_bijOn hl.ne') hk hm
    (fun φ _ => oneElectron_energy_dilate c g Z hc hg φ)
    (fun φ _ => normSq_dilate φ _)]
  congr 1
  field_simp

theorem helium_ground_scaling (c g Z : ℝ) (hc : 0 < c) (hg : 0 < g) :
    groundEnergy (heliumProblem c g Z) =
      (g ^ 2 / (2 * c)) * groundEnergy (heliumProblem (1 / 2) 1 Z) := by
  have hl : 0 < g / (2 * c) := div_pos hg (by linarith)
  have hm : 0 < |((g / (2 * c)) ^ 6)⁻¹| := abs_pos.mpr (inv_ne_zero (pow_ne_zero _ hl.ne'))
  have hk : 0 ≤ |((g / (2 * c)) ^ 6)⁻¹| * (g ^ 2 / (2 * c)) := by positivity
  rw [ground_scaling (heliumProblem (1 / 2) 1 Z) (heliumProblem c g Z)
    (dilate (g / (2 * c))) (dilate_bijOn hl.ne') hk hm
    (fun Φ _ => helium_energy_dilate c g Z hc hg Φ)
    (fun Φ _ => normSq_dilate Φ _)]
  congr 1
  field_simp

def variationalRatio (c g Z : ℝ) : ℝ :=
  (groundEnergy (oneElectronProblem c g Z) - groundEnergy (heliumProblem c g Z)) /
    (-groundEnergy (oneElectronProblem c g 1))

theorem variational_ratio_scale_free (c g Z : ℝ) (hc : 0 < c) (hg : 0 < g) :
    variationalRatio c g Z = variationalRatio (1 / 2) 1 Z := by
  unfold variationalRatio
  rw [oneElectron_ground_scaling c g Z hc hg, helium_ground_scaling c g Z hc hg,
    oneElectron_ground_scaling c g 1 hc hg]
  have hK : g ^ 2 / (2 * c) ≠ 0 := by positivity
  rw [← mul_sub, ← mul_neg, mul_div_mul_left _ _ hK]

end

end RecognitionPhysics.Derivation.Foundation.AtomicForms

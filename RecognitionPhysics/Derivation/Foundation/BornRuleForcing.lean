import RecognitionPhysics.Derivation.Foundation.ComplexStructureForcing
import RecognitionPhysics.Derivation.Verification.TwoOutcomeBornCert

/-!
# Measures on the eight modes

The calibration and mode-locality requirements in these statements
matter. The final example compares a contextual measure with the
quadratic one. The separate scalar result assumes agreement at the
cosines of all interior angles.
-/

namespace RecognitionPhysics.Derivation.Foundation.BornRuleForcing

open scoped BigOperators
open ComplexStructureForcing
open RecognitionPhysics.Derivation.Measurement
open RecognitionPhysics.Derivation.Verification.TwoOutcomeBorn

noncomputable section

private theorem normSq_eq_norm_sq (z : ℂ) : Complex.normSq z = ‖z‖ ^ 2 := by
  rw [Complex.norm_def, sq, Real.mul_self_sqrt (Complex.normSq_nonneg z)]

private theorem star_mul_self_eq_ofReal_normSq (z : ℂ) :
    starRingEnd ℂ z * z = ↑(Complex.normSq z) :=
  Complex.normSq_eq_conj_mul_self.symm

private theorem inner8_self_eq (f : Signal8) :
    inner8 f f = ∑ k : Fin 8, (↑(Complex.normSq (f k)) : ℂ) := by
  simp only [inner8]; congr 1; ext k
  exact star_mul_self_eq_ofReal_normSq (f k)

def IsNormalized (ψ : Signal8) : Prop :=
  ∑ k : Fin 8, ‖ψ k‖ ^ 2 = 1

def sectorMeasure (ψ : Signal8) (S : Finset (Fin 8)) : ℝ :=
  ∑ k ∈ S, ‖ψ k‖ ^ 2

theorem sectorMeasure_nonneg (ψ : Signal8) (S : Finset (Fin 8)) :
    0 ≤ sectorMeasure ψ S :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sectorMeasure_le_one (ψ : Signal8) (S : Finset (Fin 8))
    (h : IsNormalized ψ) : sectorMeasure ψ S ≤ 1 := by
  calc sectorMeasure ψ S
      ≤ sectorMeasure ψ Finset.univ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          fun _ _ _ => sq_nonneg _
    _ = 1 := h

theorem sectorMeasure_singleton (ψ : Signal8) (k : Fin 8) :
    sectorMeasure ψ {k} = ‖ψ k‖ ^ 2 := by
  simp [sectorMeasure]

theorem sectorMeasure_total (ψ : Signal8) (h : IsNormalized ψ) :
    sectorMeasure ψ Finset.univ = 1 := h

def phaseRotate (ψ : Signal8) (θ : Fin 8 → ℝ) : Signal8 :=
  fun k => ψ k * Complex.exp (↑(θ k) * Complex.I)

theorem norm_phaseRotate (ψ : Signal8) (θ : Fin 8 → ℝ) (k : Fin 8) :
    ‖phaseRotate ψ θ k‖ = ‖ψ k‖ := by
  simp [phaseRotate, Complex.norm_exp_ofReal_mul_I]

theorem sectorMeasure_phase_invariant (ψ : Signal8) (θ : Fin 8 → ℝ)
    (S : Finset (Fin 8)) :
    sectorMeasure (phaseRotate ψ θ) S = sectorMeasure ψ S := by
  simp only [sectorMeasure]; congr 1; ext k; rw [norm_phaseRotate]

theorem isNormalized_phaseRotate (ψ : Signal8) (θ : Fin 8 → ℝ)
    (h : IsNormalized ψ) : IsNormalized (phaseRotate ψ θ) := by
  show ∑ k : Fin 8, ‖phaseRotate ψ θ k‖ ^ 2 = 1
  simp only [norm_phaseRotate]; exact h

theorem sectorMeasure_disjoint_union (ψ : Signal8) (S T : Finset (Fin 8))
    (h : Disjoint S T) :
    sectorMeasure ψ (S ∪ T) = sectorMeasure ψ S + sectorMeasure ψ T :=
  Finset.sum_union h

theorem sectorMeasure_compl (ψ : Signal8) (S : Finset (Fin 8)) :
    sectorMeasure ψ S + sectorMeasure ψ Sᶜ = sectorMeasure ψ Finset.univ := by
  rw [← sectorMeasure_disjoint_union ψ S Sᶜ disjoint_compl_right, Finset.union_compl]

theorem dft_sector_total_eq (ψ : Signal8) :
    sectorMeasure (dft8 ψ) Finset.univ = sectorMeasure ψ Finset.univ := by
  simp only [sectorMeasure, ← normSq_eq_norm_sq]
  have hp := dft8_preserves_norm ψ
  rw [inner8_self_eq, inner8_self_eq] at hp
  exact_mod_cast hp

theorem isNormalized_dft8 (ψ : Signal8) (h : IsNormalized ψ) :
    IsNormalized (dft8 ψ) := by
  show sectorMeasure (dft8 ψ) Finset.univ = 1
  rw [dft_sector_total_eq]; exact h

def twoBranchSignal (rot : TwoBranchRotation) : Signal8 :=
  fun k =>
    if k = (0 : Fin 8) then Complex.ofReal (Real.cos rot.θ_s)
    else if k = (1 : Fin 8) then Complex.ofReal (Real.sin rot.θ_s)
    else 0

private theorem norm_ofReal_sq (r : ℝ) : ‖(Complex.ofReal r : ℂ)‖ ^ 2 = r ^ 2 := by
  rw [← normSq_eq_norm_sq, Complex.normSq_ofReal]; ring

theorem twoBranchSignal_normalized (rot : TwoBranchRotation) :
    IsNormalized (twoBranchSignal rot) := by
  unfold IsNormalized twoBranchSignal
  simp only [Fin.sum_univ_eight, Fin.isValue]
  have h1 : (1 : Fin 8) ≠ 0 := by decide
  have h2 : (2 : Fin 8) ≠ 0 := by decide
  have h21 : (2 : Fin 8) ≠ 1 := by decide
  have h3 : (3 : Fin 8) ≠ 0 := by decide
  have h31 : (3 : Fin 8) ≠ 1 := by decide
  have h4 : (4 : Fin 8) ≠ 0 := by decide
  have h41 : (4 : Fin 8) ≠ 1 := by decide
  have h5 : (5 : Fin 8) ≠ 0 := by decide
  have h51 : (5 : Fin 8) ≠ 1 := by decide
  have h6 : (6 : Fin 8) ≠ 0 := by decide
  have h61 : (6 : Fin 8) ≠ 1 := by decide
  have h7 : (7 : Fin 8) ≠ 0 := by decide
  have h71 : (7 : Fin 8) ≠ 1 := by decide
  simp only [ite_true, h1, ite_false, h2, h21, h3, h31, h4, h41,
             h5, h51, h6, h61, h7, h71, norm_zero, zero_pow, ne_eq,
             OfNat.ofNat_ne_zero, not_false_eq_true, add_zero, norm_ofReal_sq]
  linarith [Real.sin_sq_add_cos_sq rot.θ_s]

theorem sector_matches_cos_branch (rot : TwoBranchRotation) :
    sectorMeasure (twoBranchSignal rot) {0} = complementAmplitudeSquared rot := by
  simp only [sectorMeasure_singleton, twoBranchSignal, ite_true,
             complementAmplitudeSquared, norm_ofReal_sq]

theorem sector_matches_sin_branch (rot : TwoBranchRotation) :
    sectorMeasure (twoBranchSignal rot) {1} = initialAmplitudeSquared rot := by
  have h10 : (1 : Fin 8) ≠ (0 : Fin 8) := by decide
  simp only [sectorMeasure_singleton, twoBranchSignal, h10, ite_false, ite_true,
             initialAmplitudeSquared, norm_ofReal_sq]

theorem sector_matches_gibbs_born (rot : TwoBranchRotation) :
    sectorMeasure (twoBranchSignal rot) {0} = P_cos rot ∧
    sectorMeasure (twoBranchSignal rot) {1} = P_sin rot :=
  ⟨by rw [sector_matches_cos_branch, ← P_cos_eq],
   by rw [sector_matches_sin_branch, ← P_sin_eq]⟩

theorem born_weight_forced (w : ℝ → ℝ)
    (hw : ∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 →
          w (Real.cos θ) = (Real.cos θ) ^ 2) :
    ∀ r : ℝ, 0 < r → r < 1 → w r = r ^ 2 := by
  intro r hr0 hr1
  have hr_le : r ≤ 1 := le_of_lt hr1
  have hcos : Real.cos (Real.arccos r) = r :=
    Real.cos_arccos (by linarith) hr_le
  have hθ_pos : 0 < Real.arccos r := by
    unfold Real.arccos
    have := Real.arcsin_lt_pi_div_two.mpr hr1
    linarith
  have hθ_lt : Real.arccos r < Real.pi / 2 := by
    unfold Real.arccos
    have := Real.arcsin_pos.mpr hr0
    linarith
  calc w r = w (Real.cos (Real.arccos r)) := by rw [hcos]
    _ = (Real.cos (Real.arccos r)) ^ 2 := hw _ hθ_pos hθ_lt
    _ = r ^ 2 := by rw [hcos]

theorem dft8_sector_forcing (ψ : Signal8) (h : IsNormalized ψ)
    (S : Finset (Fin 8)) :
    (sectorMeasure ψ Finset.univ = 1) ∧
    (∀ θ : Fin 8 → ℝ,
      sectorMeasure (phaseRotate ψ θ) S = sectorMeasure ψ S) ∧
    (∀ T : Finset (Fin 8), Disjoint S T →
      sectorMeasure ψ (S ∪ T) = sectorMeasure ψ S + sectorMeasure ψ T) ∧
    (∀ rot : TwoBranchRotation,
      sectorMeasure (twoBranchSignal rot) {0} = P_cos rot ∧
      sectorMeasure (twoBranchSignal rot) {1} = P_sin rot) :=
  ⟨sectorMeasure_total ψ h,
   fun θ => sectorMeasure_phase_invariant ψ θ S,
   fun T hd => sectorMeasure_disjoint_union ψ S T hd,
   fun rot => sector_matches_gibbs_born rot⟩

theorem dft8_sector_forcing_freq (ψ : Signal8) (h : IsNormalized ψ)
    (S : Finset (Fin 8)) :
    (sectorMeasure (dft8 ψ) Finset.univ = 1) ∧
    (∀ θ : Fin 8 → ℝ,
      sectorMeasure (phaseRotate (dft8 ψ) θ) S =
      sectorMeasure (dft8 ψ) S) ∧
    (∀ T : Finset (Fin 8), Disjoint S T →
      sectorMeasure (dft8 ψ) (S ∪ T) =
      sectorMeasure (dft8 ψ) S + sectorMeasure (dft8 ψ) T) :=
  ⟨isNormalized_dft8 ψ h,
   fun θ => sectorMeasure_phase_invariant (dft8 ψ) θ S,
   fun T hd => sectorMeasure_disjoint_union (dft8 ψ) S T hd⟩

structure ModeLocalWitness (μ : Signal8 → Finset (Fin 8) → ℝ) where
  g : ℝ → ℝ
  eq : ∀ ψ S, μ ψ S = ∑ k ∈ S, g ‖ψ k‖

private theorem norm_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    ‖(Complex.ofReal r : ℂ)‖ = r := by
  have hsq := norm_ofReal_sq r
  have hnorm : 0 ≤ ‖(Complex.ofReal r : ℂ)‖ := norm_nonneg _
  nlinarith

private theorem norm_complex_cos_of_real_of_nonneg {θ : ℝ}
    (h : 0 ≤ Real.cos θ) : ‖Complex.cos (θ : ℂ)‖ = Real.cos θ := by
  rw [← Complex.ofReal_cos]
  exact Complex.norm_of_nonneg h

private theorem norm_complex_sin_of_real_of_nonneg {θ : ℝ}
    (h : 0 ≤ Real.sin θ) : ‖Complex.sin (θ : ℂ)‖ = Real.sin θ := by
  rw [← Complex.ofReal_sin]
  exact Complex.norm_of_nonneg h

private theorem cos_pos_on_Ioo_zero_half_pi {θ : ℝ}
    (h0 : 0 < θ) (hhalf : θ < Real.pi / 2) :
    0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhalf⟩

private theorem sin_pos_on_Ioo_zero_half_pi {θ : ℝ}
    (h0 : 0 < θ) (hhalf : θ < Real.pi / 2) :
    0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [hhalf, Real.pi_pos])

private theorem cos_lt_one_on_Ioo_zero_half_pi {θ : ℝ}
    (h0 : 0 < θ) (hhalf : θ < Real.pi / 2) :
    Real.cos θ < 1 := by
  have hsin_pos := sin_pos_on_Ioo_zero_half_pi h0 hhalf
  have hcos_pos := cos_pos_on_Ioo_zero_half_pi h0 hhalf
  have hcos_sq_lt : (Real.cos θ) ^ 2 < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hsin_pos]
  nlinarith

private theorem sin_lt_one_on_Ioo_zero_half_pi {θ : ℝ}
    (h0 : 0 < θ) (hhalf : θ < Real.pi / 2) :
    Real.sin θ < 1 := by
  have hsin_pos := sin_pos_on_Ioo_zero_half_pi h0 hhalf
  have hcos_pos := cos_pos_on_Ioo_zero_half_pi h0 hhalf
  have hsin_sq_lt : (Real.sin θ) ^ 2 < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hcos_pos]
  nlinarith

private theorem signal_norm_le_one (ψ : Signal8) (hψ : IsNormalized ψ)
    (k : Fin 8) : ‖ψ k‖ ≤ 1 := by
  have hsingle :
      ‖ψ k‖ ^ 2 ≤ ∑ j : Fin 8, ‖ψ j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (‖ψ j‖)) (Finset.mem_univ k)
  have hnon : 0 ≤ ‖ψ k‖ := norm_nonneg _
  rw [hψ] at hsingle
  nlinarith

theorem modeLocal_born_unique (μ : Signal8 → Finset (Fin 8) → ℝ)
    (W : ModeLocalWitness μ)
    (hnorm : ∀ ψ, IsNormalized ψ → μ ψ Finset.univ = 1)
    (hcal : ∀ rot : TwoBranchRotation, μ (twoBranchSignal rot) {0} = P_cos rot) :
    ∀ ψ, IsNormalized ψ → ∀ S, μ ψ S = sectorMeasure ψ S := by
  have hg : ∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 →
      W.g (Real.cos θ) = (Real.cos θ) ^ 2 := by
    intro θ hθ0 hθhalf
    let rot : TwoBranchRotation :=
      { θ_s := θ
        θ_s_bounds := ⟨hθ0, hθhalf⟩
        T := 1
        T_pos := one_pos }
    have hcos_pos : 0 < Real.cos θ := cos_pos_on_Ioo_zero_half_pi hθ0 hθhalf
    have hμ : μ (twoBranchSignal rot) ({0} : Finset (Fin 8)) =
        W.g (Real.cos θ) := by
      rw [W.eq]
      simp [twoBranchSignal]
      change W.g ‖Complex.cos (θ : ℂ)‖ = W.g (Real.cos θ)
      rw [norm_complex_cos_of_real_of_nonneg hcos_pos.le]
    calc
      W.g (Real.cos θ)
          = μ (twoBranchSignal rot) ({0} : Finset (Fin 8)) := hμ.symm
      _ = P_cos rot := hcal rot
      _ = (Real.cos θ) ^ 2 := by
        rw [P_cos_eq]
        rfl
  have hval : ∀ r : ℝ, 0 < r → r < 1 → W.g r = r ^ 2 :=
    born_weight_forced W.g hg
  have hg0 : W.g 0 = 0 := by
    have hθ0 : 0 < Real.pi / 4 := by linarith [Real.pi_pos]
    have hθhalf : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
    let rot45 : TwoBranchRotation :=
      { θ_s := Real.pi / 4
        θ_s_bounds := ⟨hθ0, hθhalf⟩
        T := 1
        T_pos := one_pos }
    have hnorm45 := hnorm (twoBranchSignal rot45) (twoBranchSignal_normalized rot45)
    rw [W.eq] at hnorm45
    have hcos_pos : 0 < Real.cos rot45.θ_s :=
      cos_pos_on_Ioo_zero_half_pi rot45.θ_s_bounds.1 rot45.θ_s_bounds.2
    have hsin_pos : 0 < Real.sin rot45.θ_s :=
      sin_pos_on_Ioo_zero_half_pi rot45.θ_s_bounds.1 rot45.θ_s_bounds.2
    have hsum :
        W.g (Real.cos rot45.θ_s) + W.g (Real.sin rot45.θ_s) +
              W.g 0 + W.g 0 + W.g 0 + W.g 0 + W.g 0 + W.g 0 = 1 := by
      have h1 : (1 : Fin 8) ≠ 0 := by decide
      have h2 : (2 : Fin 8) ≠ 0 := by decide
      have h21 : (2 : Fin 8) ≠ 1 := by decide
      have h3 : (3 : Fin 8) ≠ 0 := by decide
      have h31 : (3 : Fin 8) ≠ 1 := by decide
      have h4 : (4 : Fin 8) ≠ 0 := by decide
      have h41 : (4 : Fin 8) ≠ 1 := by decide
      have h5 : (5 : Fin 8) ≠ 0 := by decide
      have h51 : (5 : Fin 8) ≠ 1 := by decide
      have h6 : (6 : Fin 8) ≠ 0 := by decide
      have h61 : (6 : Fin 8) ≠ 1 := by decide
      have h7 : (7 : Fin 8) ≠ 0 := by decide
      have h71 : (7 : Fin 8) ≠ 1 := by decide
      simpa [twoBranchSignal, Fin.sum_univ_eight,
             norm_complex_cos_of_real_of_nonneg hcos_pos.le,
             norm_complex_sin_of_real_of_nonneg hsin_pos.le,
             h1, h2, h21, h3, h31, h4, h41,
             h5, h51, h6, h61, h7, h71] using hnorm45
    have hcos_lt : Real.cos rot45.θ_s < 1 :=
      cos_lt_one_on_Ioo_zero_half_pi rot45.θ_s_bounds.1 rot45.θ_s_bounds.2
    have hsin_lt : Real.sin rot45.θ_s < 1 :=
      sin_lt_one_on_Ioo_zero_half_pi rot45.θ_s_bounds.1 rot45.θ_s_bounds.2
    have hcos_val := hval (Real.cos rot45.θ_s) hcos_pos hcos_lt
    have hsin_val := hval (Real.sin rot45.θ_s) hsin_pos hsin_lt
    rw [hcos_val, hsin_val] at hsum
    nlinarith [Real.sin_sq_add_cos_sq rot45.θ_s]
  have hg1 : W.g 1 = 1 := by
    let basis0 : Signal8 := fun k => if k = (0 : Fin 8) then (1 : ℂ) else 0
    have hbasis : IsNormalized basis0 := by
      unfold IsNormalized basis0
      have h1 : (1 : Fin 8) ≠ 0 := by decide
      have h2 : (2 : Fin 8) ≠ 0 := by decide
      have h3 : (3 : Fin 8) ≠ 0 := by decide
      have h4 : (4 : Fin 8) ≠ 0 := by decide
      have h5 : (5 : Fin 8) ≠ 0 := by decide
      have h6 : (6 : Fin 8) ≠ 0 := by decide
      have h7 : (7 : Fin 8) ≠ 0 := by decide
      simp [Fin.sum_univ_eight, h1, h2, h3, h4, h5, h6, h7]
    have hnorm_basis := hnorm basis0 hbasis
    rw [W.eq] at hnorm_basis
    have hsum :
        W.g 1 + W.g 0 + W.g 0 + W.g 0 +
              W.g 0 + W.g 0 + W.g 0 + W.g 0 = 1 := by
      have h1 : (1 : Fin 8) ≠ 0 := by decide
      have h2 : (2 : Fin 8) ≠ 0 := by decide
      have h3 : (3 : Fin 8) ≠ 0 := by decide
      have h4 : (4 : Fin 8) ≠ 0 := by decide
      have h5 : (5 : Fin 8) ≠ 0 := by decide
      have h6 : (6 : Fin 8) ≠ 0 := by decide
      have h7 : (7 : Fin 8) ≠ 0 := by decide
      simpa [basis0, Fin.sum_univ_eight, h1, h2, h3, h4, h5, h6, h7]
        using hnorm_basis
    rw [hg0] at hsum
    linarith
  intro ψ hψ S
  rw [W.eq]
  unfold sectorMeasure
  refine Finset.sum_congr rfl ?_
  intro k _hk
  have hnon : 0 ≤ ‖ψ k‖ := norm_nonneg _
  have hle : ‖ψ k‖ ≤ 1 := signal_norm_le_one ψ hψ k
  by_cases hzero : ‖ψ k‖ = 0
  · simp [hzero, hg0]
  by_cases hone : ‖ψ k‖ = 1
  · simp [hone, hg1]
  have hpos : 0 < ‖ψ k‖ := lt_of_le_of_ne hnon (Ne.symm hzero)
  have hlt : ‖ψ k‖ < 1 := lt_of_le_of_ne hle hone
  exact hval ‖ψ k‖ hpos hlt

def occupiedModes (ψ : Signal8) : Finset (Fin 8) := by
  classical
  exact Finset.univ.filter (fun k => ψ k ≠ 0)

noncomputable def contextualMeasure (ψ : Signal8) (S : Finset (Fin 8)) : ℝ :=
  if (occupiedModes ψ).card ≤ 2 then sectorMeasure ψ S
  else ∑ k ∈ S, ‖ψ k‖ ^ 4 / (∑ j : Fin 8, ‖ψ j‖ ^ 4)

private theorem occupiedModes_phaseRotate (ψ : Signal8) (θ : Fin 8 → ℝ) :
    occupiedModes (phaseRotate ψ θ) = occupiedModes ψ := by
  classical
  ext k
  simp [occupiedModes, phaseRotate, Complex.exp_ne_zero]

private theorem fourth_power_sum_pos_of_normalized (ψ : Signal8)
    (hψ : IsNormalized ψ) : 0 < ∑ j : Fin 8, ‖ψ j‖ ^ 4 := by
  have hexists : ∃ k : Fin 8, ψ k ≠ 0 := by
    by_contra hnone
    have hall : ∀ k : Fin 8, ψ k = 0 := by
      intro k
      by_contra hk
      exact hnone ⟨k, hk⟩
    have hsum : ∑ k : Fin 8, ‖ψ k‖ ^ 2 = 0 := by
      simp [hall]
    rw [hψ] at hsum
    norm_num at hsum
  rcases hexists with ⟨k, hk⟩
  exact Finset.sum_pos'
    (fun j _ => pow_nonneg (norm_nonneg (ψ j)) 4)
    ⟨k, Finset.mem_univ k, pow_pos (norm_pos_iff.mpr hk) 4⟩

theorem contextualMeasure_total (ψ : Signal8) (h : IsNormalized ψ) :
    contextualMeasure ψ Finset.univ = 1 := by
  unfold contextualMeasure
  by_cases hcard : (occupiedModes ψ).card ≤ 2
  · simp [hcard, sectorMeasure_total ψ h]
  · have hDpos : 0 < ∑ j : Fin 8, ‖ψ j‖ ^ 4 :=
      fourth_power_sum_pos_of_normalized ψ h
    simp [hcard, ← Finset.sum_div, div_self hDpos.ne']

theorem contextualMeasure_phase_invariant (ψ : Signal8) (θ : Fin 8 → ℝ)
    (S : Finset (Fin 8)) :
    contextualMeasure (phaseRotate ψ θ) S = contextualMeasure ψ S := by
  unfold contextualMeasure
  rw [occupiedModes_phaseRotate ψ θ]
  by_cases hcard : (occupiedModes ψ).card ≤ 2
  · simp [hcard, sectorMeasure_phase_invariant]
  · simp [hcard, norm_phaseRotate]

theorem contextualMeasure_additive (ψ : Signal8) (S T : Finset (Fin 8))
    (h : Disjoint S T) :
    contextualMeasure ψ (S ∪ T) =
      contextualMeasure ψ S + contextualMeasure ψ T := by
  unfold contextualMeasure
  by_cases hcard : (occupiedModes ψ).card ≤ 2
  · simp [hcard, sectorMeasure_disjoint_union ψ S T h]
  · simp [hcard, Finset.sum_union h]

private theorem occupiedModes_twoBranch_card_le_two (rot : TwoBranchRotation) :
    (occupiedModes (twoBranchSignal rot)).card ≤ 2 := by
  classical
  have hsubset :
      occupiedModes (twoBranchSignal rot) ⊆ ({0, 1} : Finset (Fin 8)) := by
    intro k hk
    simp [occupiedModes, twoBranchSignal] at hk ⊢
    by_cases h0 : k = (0 : Fin 8)
    · simp [h0]
    · by_cases h1 : k = (1 : Fin 8)
      · simp [h1]
      · exfalso
        apply hk
        simp [h0, h1]
  have hle := Finset.card_le_card hsubset
  have hcard : ({0, 1} : Finset (Fin 8)).card = 2 := by decide
  omega

theorem contextualMeasure_calibrated (rot : TwoBranchRotation) :
    contextualMeasure (twoBranchSignal rot) {0} = P_cos rot ∧
    contextualMeasure (twoBranchSignal rot) {1} = P_sin rot := by
  have hcard := occupiedModes_twoBranch_card_le_two rot
  simp [contextualMeasure, hcard, sector_matches_gibbs_born rot]

noncomputable def hybridWitness : Signal8 :=
  fun k =>
    if k = (0 : Fin 8) then Complex.ofReal (Real.sqrt (1 / 2))
    else if k = (1 : Fin 8) then Complex.ofReal (1 / 2)
    else if k = (2 : Fin 8) then Complex.ofReal (1 / 2)
    else 0

private theorem norm_ofReal_pow_four (r : ℝ) :
    ‖(Complex.ofReal r : ℂ)‖ ^ 4 = r ^ 4 := by
  have h2 := norm_ofReal_sq r
  calc
    ‖(Complex.ofReal r : ℂ)‖ ^ 4 =
        (‖(Complex.ofReal r : ℂ)‖ ^ 2) ^ 2 := by ring
    _ = (r ^ 2) ^ 2 := by rw [h2]
    _ = r ^ 4 := by ring

theorem hybridWitness_normalized : IsNormalized hybridWitness := by
  unfold IsNormalized hybridWitness
  have h1 : (1 : Fin 8) ≠ 0 := by decide
  have h2 : (2 : Fin 8) ≠ 0 := by decide
  have h21 : (2 : Fin 8) ≠ 1 := by decide
  have h3 : (3 : Fin 8) ≠ 0 := by decide
  have h31 : (3 : Fin 8) ≠ 1 := by decide
  have h32 : (3 : Fin 8) ≠ 2 := by decide
  have h4 : (4 : Fin 8) ≠ 0 := by decide
  have h41 : (4 : Fin 8) ≠ 1 := by decide
  have h42 : (4 : Fin 8) ≠ 2 := by decide
  have h5 : (5 : Fin 8) ≠ 0 := by decide
  have h51 : (5 : Fin 8) ≠ 1 := by decide
  have h52 : (5 : Fin 8) ≠ 2 := by decide
  have h6 : (6 : Fin 8) ≠ 0 := by decide
  have h61 : (6 : Fin 8) ≠ 1 := by decide
  have h62 : (6 : Fin 8) ≠ 2 := by decide
  have h7 : (7 : Fin 8) ≠ 0 := by decide
  have h71 : (7 : Fin 8) ≠ 1 := by decide
  have h72 : (7 : Fin 8) ≠ 2 := by decide
  norm_num [Fin.sum_univ_eight, norm_ofReal_sq, Real.sq_sqrt,
    h1, h2, h21, h3, h31, h32, h4, h41, h42, h5, h51, h52,
    h6, h61, h62, h7, h71, h72]

private theorem hybridWitness_norm_sq_zero :
    ‖hybridWitness (0 : Fin 8)‖ ^ 2 = 1 / 2 := by
  simp [hybridWitness, Real.sq_sqrt]

private theorem hybridWitness_norm_sq_one :
    ‖hybridWitness (1 : Fin 8)‖ ^ 2 = 1 / 4 := by
  have h10 : (1 : Fin 8) ≠ 0 := by decide
  norm_num [hybridWitness, h10]

private theorem hybridWitness_norm_sq_two :
    ‖hybridWitness (2 : Fin 8)‖ ^ 2 = 1 / 4 := by
  have h20 : (2 : Fin 8) ≠ 0 := by decide
  have h21 : (2 : Fin 8) ≠ 1 := by decide
  norm_num [hybridWitness, h20, h21]

private theorem hybridWitness_norm_four_zero :
    ‖hybridWitness (0 : Fin 8)‖ ^ 4 = 1 / 4 := by
  calc
    ‖hybridWitness (0 : Fin 8)‖ ^ 4 =
        (‖hybridWitness (0 : Fin 8)‖ ^ 2) ^ 2 := by ring
    _ = (1 / 2 : ℝ) ^ 2 := by rw [hybridWitness_norm_sq_zero]
    _ = 1 / 4 := by norm_num

private theorem hybridWitness_norm_four_one :
    ‖hybridWitness (1 : Fin 8)‖ ^ 4 = 1 / 16 := by
  calc
    ‖hybridWitness (1 : Fin 8)‖ ^ 4 =
        (‖hybridWitness (1 : Fin 8)‖ ^ 2) ^ 2 := by ring
    _ = (1 / 4 : ℝ) ^ 2 := by rw [hybridWitness_norm_sq_one]
    _ = 1 / 16 := by norm_num

private theorem hybridWitness_norm_four_two :
    ‖hybridWitness (2 : Fin 8)‖ ^ 4 = 1 / 16 := by
  calc
    ‖hybridWitness (2 : Fin 8)‖ ^ 4 =
        (‖hybridWitness (2 : Fin 8)‖ ^ 2) ^ 2 := by ring
    _ = (1 / 4 : ℝ) ^ 2 := by rw [hybridWitness_norm_sq_two]
    _ = 1 / 16 := by norm_num

private theorem hybridWitness_norm_four_three :
    ‖hybridWitness (3 : Fin 8)‖ ^ 4 = 0 := by
  simp [hybridWitness]

private theorem hybridWitness_norm_four_four :
    ‖hybridWitness (4 : Fin 8)‖ ^ 4 = 0 := by
  simp [hybridWitness]

private theorem hybridWitness_norm_four_five :
    ‖hybridWitness (5 : Fin 8)‖ ^ 4 = 0 := by
  simp [hybridWitness]

private theorem hybridWitness_norm_four_six :
    ‖hybridWitness (6 : Fin 8)‖ ^ 4 = 0 := by
  simp [hybridWitness]

private theorem hybridWitness_norm_four_seven :
    ‖hybridWitness (7 : Fin 8)‖ ^ 4 = 0 := by
  simp [hybridWitness]

private theorem occupiedModes_hybridWitness_not_le_two :
    ¬ (occupiedModes hybridWitness).card ≤ 2 := by
  classical
  have hsub :
      ({0, 1, 2} : Finset (Fin 8)) ⊆ occupiedModes hybridWitness := by
    intro k hk
    fin_cases k <;>
      simp [occupiedModes, hybridWitness] at hk ⊢
  have hle := Finset.card_le_card hsub
  have hcard : ({0, 1, 2} : Finset (Fin 8)).card = 3 := by decide
  omega

private theorem contextualMeasure_hybridWitness_zero :
    contextualMeasure hybridWitness {0} = 2 / 3 := by
  have hcard := occupiedModes_hybridWitness_not_le_two
  rw [contextualMeasure]
  simp only [hcard, if_false, Finset.sum_singleton, Fin.sum_univ_eight]
  rw [hybridWitness_norm_four_zero, hybridWitness_norm_four_one,
    hybridWitness_norm_four_two, hybridWitness_norm_four_three,
    hybridWitness_norm_four_four, hybridWitness_norm_four_five,
    hybridWitness_norm_four_six, hybridWitness_norm_four_seven]
  norm_num

private theorem sectorMeasure_hybridWitness_zero :
    sectorMeasure hybridWitness {0} = 1 / 2 := by
  simp [sectorMeasure, hybridWitness, Real.sq_sqrt]

theorem contextualMeasure_ne_born :
    contextualMeasure hybridWitness {0} ≠ sectorMeasure hybridWitness {0} := by
  rw [contextualMeasure_hybridWitness_zero, sectorMeasure_hybridWitness_zero]
  norm_num

theorem contextualMeasure_not_modeLocal :
    ModeLocalWitness contextualMeasure → False := by
  intro W
  have hunique := modeLocal_born_unique contextualMeasure W
    contextualMeasure_total
    (fun rot => (contextualMeasure_calibrated rot).1)
  exact contextualMeasure_ne_born
    (hunique hybridWitness hybridWitness_normalized ({0} : Finset (Fin 8)))

theorem mode_locality_load_bearing :
    (∀ ψ, IsNormalized ψ → contextualMeasure ψ Finset.univ = 1) ∧
    (∀ ψ θ S, contextualMeasure (phaseRotate ψ θ) S =
      contextualMeasure ψ S) ∧
    (∀ ψ S T, Disjoint S T →
      contextualMeasure ψ (S ∪ T) =
        contextualMeasure ψ S + contextualMeasure ψ T) ∧
    (∀ rot : TwoBranchRotation,
      contextualMeasure (twoBranchSignal rot) {0} = P_cos rot ∧
      contextualMeasure (twoBranchSignal rot) {1} = P_sin rot) ∧
    contextualMeasure hybridWitness {0} ≠ sectorMeasure hybridWitness {0} ∧
    (ModeLocalWitness contextualMeasure → False) :=
  ⟨contextualMeasure_total,
   contextualMeasure_phase_invariant,
   contextualMeasure_additive,
   contextualMeasure_calibrated,
   contextualMeasure_ne_born,
   contextualMeasure_not_modeLocal⟩

end

end RecognitionPhysics.Derivation.Foundation.BornRuleForcing

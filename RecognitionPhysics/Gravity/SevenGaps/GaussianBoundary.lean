import RecognitionPhysics.Gravity.SevenGaps.GaussianModes

/-!
# Boundary values of the normalized second moments

The real pole is the orthogonal projection onto the nullspace of aA.
Subtracting it leaves a finite, purely imaginary limit in every entry.
-/

noncomputable section

namespace RecognitionPhysics.Gravity.SevenGaps.GaussianBoundary

open Matrix Complex Filter Topology Title1QuantumGaussian GaussianModes GaussianCalibration

theorem mode_limit (t : ℝ) :
    Tendsto (fun ε : ℝ => (2 * modeB 1 ε t)⁻¹ - (zeroMode t : ℂ) / ε)
      (𝓝[>] 0) (𝓝 (I * ((t⁻¹ : ℝ) : ℂ))) := by
  by_cases h : t = 0
  · subst t
    simp [two_modeB, zeroMode, one_div]
  have ht : (t : ℂ) ≠ 0 := by exact_mod_cast h
  have he : (2 * modeB 1 0 t)⁻¹ = I * ((t⁻¹ : ℝ) : ℂ) := by
    rw [two_modeB, one_mul]
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring
  simp only [zeroMode, if_neg h, ofReal_zero, zero_div, sub_zero]
  rw [← he]
  have hc : Continuous (fun ε => 2 * modeB 1 ε t) :=
    continuous_const.mul (continuous_modeB 1 t)
  exact (hc.continuousAt.inv₀ (mul_ne_zero two_ne_zero (modeB_zero_ne one_ne_zero h))).tendsto.mono_left
    nhdsWithin_le_nhds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A U : Matrix ι ι ℝ} {l : ι → ℝ} {a : ℝ}

theorem scaled (hA : Aᵀ = A) (a : ℝ) {ε : ℝ} (hε : 0 < ε) (i j : ι) :
    gaussTwoPoint A a ε i j = gaussTwoPoint (a • A) 1 ε i j := by
  have hs : (a • A)ᵀ = a • A := by rw [Matrix.transpose_smul, hA]
  have eq : moments A a ε = moments (a • A) 1 ε :=
    same_moments hA hs hε (by intro i j; simp)
  exact congrArg (fun B => B i j) eq

theorem expansion (hA : Aᵀ = A) (h : OrthoDiag (a • A) U l) (i j : ι) :
    Tendsto (fun ε : ℝ => gaussTwoPoint A a ε i j - (pole U l i j : ℂ) / ε)
      (𝓝[>] 0) (𝓝 (I * (dual U l i j : ℂ))) := by
  let b (k : ι) : ℂ := ((U i k * U j k : ℝ) : ℂ)
  let f (k : ι) (ε : ℝ) : ℂ :=
    b k * ((2 * modeB 1 ε (l k))⁻¹ - (zeroMode (l k) : ℂ) / ε)
  have ht : Tendsto (fun ε : ℝ => ∑ k, f k ε) (𝓝[>] 0)
      (𝓝 (∑ k, b k * (I * (((l k)⁻¹ : ℝ) : ℂ)))) := by
    exact tendsto_finset_sum _ fun k _ => (mode_limit (l k)).const_mul (b k)
  have he : (∑ k, b k * (I * (((l k)⁻¹ : ℝ) : ℂ))) = I * (dual U l i j : ℂ) := by
    rw [dual, form_apply, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_mul]
    change b k * _ = I * (b k * _)
    ring
  rw [← he]
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [scaled hA a hε, gaussTwoPoint_orth h 1 hε, pole, form_apply, Complex.ofReal_sum,
    Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [f, b, Complex.ofReal_mul]
  ring

theorem finite_imaginary (hA : Aᵀ = A) (h : OrthoDiag (a • A) U l) (i j : ι) :
    Tendsto (fun ε => (gaussTwoPoint A a ε i j).im) (𝓝[>] 0) (𝓝 (dual U l i j)) := by
  have ht := Complex.continuous_im.continuousAt.tendsto.comp (expansion hA h i j)
  simpa [Function.comp_def, ← Complex.ofReal_div] using ht

theorem residue (hA : Aᵀ = A) (h : OrthoDiag (a • A) U l) (i j : ι) :
    Tendsto (fun ε : ℝ => (ε : ℂ) * gaussTwoPoint A a ε i j)
      (𝓝[>] 0) (𝓝 (pole U l i j : ℂ)) := by
  have he : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have ht := (he.mul (expansion hA h i j)).add_const (pole U l i j : ℂ)
  rw [zero_mul, zero_add] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hn : (ε : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (show 0 < ε from hε))
  field_simp
  ring

theorem entry_iff (hA : Aᵀ = A) (h : OrthoDiag (a • A) U l) (i j : ι) :
    (∃ z, Tendsto (fun ε => gaussTwoPoint A a ε i j) (𝓝[>] 0) (𝓝 z)) ↔
      pole U l i j = 0 := by
  constructor
  · rintro ⟨z,hz⟩
    have he : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have e := tendsto_nhds_unique (residue hA h i j) (he.mul hz)
    simpa using e
  · intro hp
    exact ⟨I * (dual U l i j : ℂ), by simpa [hp] using expansion hA h i j⟩

theorem finite_iff (hA : Aᵀ = A) (a : ℝ) :
    (∀ i j, ∃ z, Tendsto (fun ε => gaussTwoPoint A a ε i j) (𝓝[>] 0) (𝓝 z)) ↔
      (a • A).det ≠ 0 := by
  obtain ⟨U,l,h⟩ := exists_orthoDiag (show (a • A)ᵀ = a • A by rw [Matrix.transpose_smul,hA])
  rw [← pole_zero_iff h]
  constructor
  · intro ht
    ext i j
    exact (entry_iff hA h i j).mp (ht i j)
  · intro hp i j
    exact (entry_iff hA h i j).mpr (by rw [hp, Matrix.zero_apply])

end RecognitionPhysics.Gravity.SevenGaps.GaussianBoundary

end

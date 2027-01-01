import RecognitionPhysics.Derivation.Foundation.HylleraasSix
import RecognitionPhysics.Derivation.Foundation.HylleraasKinetic

namespace RecognitionPhysics.Derivation.Foundation.HylleraasEnergy

open MeasureTheory Set HylleraasPlanar HylleraasSix HylleraasOuter HylleraasKinetic AtomicForms

noncomputable section

def reduced (F : ℝ → ℝ → ℝ → ENNReal) : ENNReal :=
  C₃ * ENNReal.ofReal (2 * Real.pi) *
    ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal a *
      ∫⁻ q in tri a, ENNReal.ofReal (q 0 * q 1) * F a (q 0) (q 1)

theorem null_of_functional (f : Space 6 →L[ℝ] ℝ) (hf : f ≠ 0) :
    volume {z : Space 6 | f z = 0} = 0 := by
  have hne : LinearMap.ker (f : Space 6 →ₗ[ℝ] ℝ) ≠ ⊤ := by
    intro htop
    apply hf
    ext z
    have : z ∈ LinearMap.ker (f : Space 6 →ₗ[ℝ] ℝ) := htop ▸ Submodule.mem_top
    simpa using this
  have := Measure.addHaar_submodule volume (LinearMap.ker (f : Space 6 →ₗ[ℝ] ℝ)) hne
  simpa using this

theorem proj_ne_zero (i : Fin 6) : (EuclideanSpace.proj i : Space 6 →L[ℝ] ℝ) ≠ 0 := by
  intro h
  have := congrArg (fun g : Space 6 →L[ℝ] ℝ => g (EuclideanSpace.single i 1)) h
  simp at this

theorem projDiff_ne_zero (i j : Fin 6) (hij : i ≠ j) :
    (EuclideanSpace.proj i - EuclideanSpace.proj j : Space 6 →L[ℝ] ℝ) ≠ 0 := by
  intro h
  have := congrArg (fun g : Space 6 →L[ℝ] ℝ => g (EuclideanSpace.single i 1)) h
  simp [EuclideanSpace.single_apply, Ne.symm hij] at this

theorem ae_pos : ∀ᵐ z : Space 6, 0 < r1 z ∧ 0 < r2 z ∧ 0 < r12 z := by
  have n1 := null_of_functional _ (proj_ne_zero 0)
  have n2 := null_of_functional _ (proj_ne_zero 3)
  have n3 := null_of_functional _ (projDiff_ne_zero 0 3 (by decide))
  have hunion : volume ({z : Space 6 | (EuclideanSpace.proj (0 : Fin 6) : Space 6 →L[ℝ] ℝ) z = 0} ∪
      {z : Space 6 | (EuclideanSpace.proj (3 : Fin 6) : Space 6 →L[ℝ] ℝ) z = 0} ∪
      {z : Space 6 | ((EuclideanSpace.proj (0 : Fin 6) - EuclideanSpace.proj (3 : Fin 6) :
        Space 6 →L[ℝ] ℝ)) z = 0}) = 0 :=
    measure_union_null (measure_union_null n1 n2) n3
  rw [ae_iff]
  refine measure_mono_null ?_ hunion
  intro z hz
  simp only [mem_setOf_eq, not_and_or, not_lt] at hz
  simp only [mem_union, mem_setOf_eq, ContinuousLinearMap.sub_apply]
  rcases hz with h | h | h
  · left; left
    show z 0 = 0
    have h0 : r1 z = 0 := le_antisymm h (Real.sqrt_nonneg _)
    have : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 0 := by
      have hn : 0 ≤ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by positivity
      rw [r1, Real.sqrt_eq_zero hn] at h0; exact h0
    nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]
  · left; right
    show z 3 = 0
    have h0 : r2 z = 0 := le_antisymm h (Real.sqrt_nonneg _)
    have : z 3 ^ 2 + z 4 ^ 2 + z 5 ^ 2 = 0 := by
      have hn : 0 ≤ z 3 ^ 2 + z 4 ^ 2 + z 5 ^ 2 := by positivity
      rw [r2, Real.sqrt_eq_zero hn] at h0; exact h0
    nlinarith [sq_nonneg (z 3), sq_nonneg (z 4), sq_nonneg (z 5)]
  · right
    show z 0 - z 3 = 0
    have h0 : r12 z = 0 := le_antisymm h (Real.sqrt_nonneg _)
    have : (z 0 - z 3) ^ 2 + (z 1 - z 4) ^ 2 + (z 2 - z 5) ^ 2 = 0 := by
      have hn : 0 ≤ (z 0 - z 3) ^ 2 + (z 1 - z 4) ^ 2 + (z 2 - z 5) ^ 2 := by positivity
      rw [r12, Real.sqrt_eq_zero hn] at h0; exact h0
    nlinarith [sq_nonneg (z 0 - z 3), sq_nonneg (z 1 - z 4), sq_nonneg (z 2 - z 5)]

theorem integ_reduced (f : ℝ → ℝ → ℝ → ℝ) (hf : Measurable fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
    (hnn : ∀ z : Space 6, 0 ≤ f (r1 z) (r2 z) (r12 z)) :
    integ (fun z => f (r1 z) (r2 z) (r12 z)) =
      (reduced fun a b c => ENNReal.ofReal (f a b c)).toReal := by
  have hmeas : Measurable fun z : Space 6 => f (r1 z) (r2 z) (r12 z) :=
    hf.comp (f := fun z : Space 6 => (r1 z, r2 z, r12 z))
      (by unfold r1 r2 r12; fun_prop)
  rw [integ, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn)
    hmeas.aestronglyMeasurable]
  congr 1
  exact hylleraas_integral (fun a b c => ENNReal.ofReal (f a b c))
    (ENNReal.measurable_ofReal.comp hf)

def kinH (ψ : ℝ × ℝ × ℝ → ℝ) (a b c : ℝ) : ℝ :=
  let L := fderiv ℝ ψ (a, b, c)
  L (1, 0, 0) ^ 2 + L (0, 1, 0) ^ 2 + 2 * L (0, 0, 1) ^ 2 +
    L (1, 0, 0) * L (0, 0, 1) * (a ^ 2 - b ^ 2 + c ^ 2) / (a * c) +
    L (0, 1, 0) * L (0, 0, 1) * (b ^ 2 - a ^ 2 + c ^ 2) / (b * c)

theorem kinetic_reduced (ψ : ℝ × ℝ × ℝ → ℝ) (hψ : Differentiable ℝ ψ)
    (hK : Measurable fun p : ℝ × ℝ × ℝ => kinH ψ p.1 p.2.1 p.2.2) :
    integ (kineticDensity fun w => ψ (r1 w, r2 w, r12 w)) =
      (reduced fun a b c => ENNReal.ofReal (kinH ψ a b c)).toReal := by
  have hae : (fun z => kineticDensity (fun w => ψ (r1 w, r2 w, r12 w)) z) =ᵐ[volume]
      fun z => kinH ψ (r1 z) (r2 z) (r12 z) := by
    filter_upwards [ae_pos] with z hz
    rw [kineticDensity_hylleraas ψ (fderiv ℝ ψ (r1 z, r2 z, r12 z)) z hz.1 hz.2.1 hz.2.2
      (hψ _).hasFDerivAt]
    rfl
  have hnn : ∀ z, 0 ≤ kineticDensity (fun w => ψ (r1 w, r2 w, r12 w)) z := fun z =>
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hmeas : Measurable fun z : Space 6 => kinH ψ (r1 z) (r2 z) (r12 z) :=
    hK.comp (f := fun z : Space 6 => (r1 z, r2 z, r12 z)) (by unfold r1 r2 r12; fun_prop)
  have hnn' : 0 ≤ᵐ[volume] fun z => kinH ψ (r1 z) (r2 z) (r12 z) := by
    filter_upwards [hae] with z hz
    rw [← hz]; exact hnn z
  rw [integ, integral_congr_ae hae, integral_eq_lintegral_of_nonneg_ae hnn'
    hmeas.aestronglyMeasurable]
  congr 1
  exact hylleraas_integral (fun a b c => ENNReal.ofReal (kinH ψ a b c))
    (ENNReal.measurable_ofReal.comp hK)

end

end RecognitionPhysics.Derivation.Foundation.HylleraasEnergy

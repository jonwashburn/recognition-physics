import RecognitionPhysics.Derivation.Foundation.HylleraasMoments

namespace RecognitionPhysics.Derivation.Foundation.HylleraasPolyIntegral

open MeasureTheory Set Real HylleraasMoments

noncomputable section

variable {ι : Type*} (S : Finset ι) (c : ι → ℝ) (A B C : ι → ℕ) (κ : ℝ)

def poly (s t u : ℝ) : ℝ :=
  ∑ i ∈ S, c i * (s ^ A i * t ^ B i * u ^ C i * exp (-(κ * s)))

theorem mono_t_integrable (i : ι) (s u : ℝ) :
    IntegrableOn (fun t : ℝ => c i * (s ^ A i * t ^ B i * u ^ C i * exp (-(κ * s)))) (Ioo (-u) u) :=
  ((by fun_prop : Continuous fun t : ℝ => c i * (s ^ A i * t ^ B i * u ^ C i * exp (-(κ * s))))
    |>.integrableOn_Icc).mono_set Ioo_subset_Icc_self

theorem t_level (s u : ℝ) (hu : 0 ≤ u) :
    ∫ t in Ioo (-u) u, poly S c A B C κ s t u =
      ∑ i ∈ S, c i * (tau (B i) * s ^ A i * exp (-(κ * s)) * u ^ (B i + C i + 1)) := by
  unfold poly
  rw [integral_finset_sum _ fun i _ => mono_t_integrable c A B C κ i s u]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ∀ t, c i * (s ^ A i * t ^ B i * u ^ C i * exp (-(κ * s))) =
      (c i * s ^ A i * u ^ C i * exp (-(κ * s))) * t ^ B i := fun t => by ring
  simp_rw [this]
  rw [integral_const_mul, t_moment _ hu]
  ring

theorem u_level (s : ℝ) (hs : 0 ≤ s) :
    ∫ u in Ioo 0 s, ∫ t in Ioo (-u) u, poly S c A B C κ s t u =
      ∑ i ∈ S, c i * (tau (B i) / (B i + C i + 2) * (s ^ (A i + B i + C i + 2) * exp (-(κ * s)))) := by
  rw [setIntegral_congr_fun measurableSet_Ioo fun u hu => t_level S c A B C κ s u hu.1.le]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have : ∀ u, c i * (tau (B i) * s ^ A i * exp (-(κ * s)) * u ^ (B i + C i + 1)) =
        (c i * tau (B i) * s ^ A i * exp (-(κ * s))) * u ^ (B i + C i + 1) := fun u => by ring
    simp_rw [this]
    rw [integral_const_mul, u_moment _ hs]
    push_cast
    ring
  · intro i _
    exact ((by fun_prop : Continuous fun u : ℝ =>
      c i * (tau (B i) * s ^ A i * exp (-(κ * s)) * u ^ (B i + C i + 1))).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self

theorem s_integrable (hκ : 0 < κ) :
    IntegrableOn (fun s : ℝ => ∑ i ∈ S, c i * (tau (B i) / (B i + C i + 2) *
      (s ^ (A i + B i + C i + 2) * exp (-(κ * s))))) (Ioi 0) := by
  refine integrable_finset_sum _ fun i _ => ?_
  exact ((gamma_integrable _ hκ).const_mul (tau (B i) / (B i + C i + 2))).const_mul (c i)

theorem s_level (hκ : 0 < κ) :
    ∫ s in Ioi (0 : ℝ), ∫ u in Ioo 0 s, ∫ t in Ioo (-u) u, poly S c A B C κ s t u =
      ∑ i ∈ S, c i * mom (A i) (B i) (C i) κ := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun s hs => u_level S c A B C κ s (le_of_lt hs),
    integral_finset_sum _ fun i _ =>
      ((gamma_integrable _ hκ).const_mul (tau (B i) / (B i + C i + 2))).const_mul (c i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_const_mul, gamma_nat _ hκ, mom]

theorem lintegral_poly (hκ : 0 < κ)
    (hnn : ∀ s u t, 0 < u → u < s → -u < t → t < u → 0 ≤ poly S c A B C κ s t u) :
    ∫⁻ s in Ioi (0 : ℝ), ∫⁻ u in Ioo 0 s, ∫⁻ t in Ioo (-u) u, ENNReal.ofReal (poly S c A B C κ s t u) =
      ENNReal.ofReal (∑ i ∈ S, c i * mom (A i) (B i) (C i) κ) := by

  have ht : ∀ s ∈ Ioi (0 : ℝ), ∀ u ∈ Ioo (0 : ℝ) s,
      ∫⁻ t in Ioo (-u) u, ENNReal.ofReal (poly S c A B C κ s t u) =
        ENNReal.ofReal (∫ t in Ioo (-u) u, poly S c A B C κ s t u) := by
    intro s _ u hu
    rw [ofReal_integral_eq_lintegral_ofReal]
    · exact integrable_finset_sum _ fun i _ => mono_t_integrable c A B C κ i s u
    · exact ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
        hnn s u t hu.1 hu.2 ht.1 ht.2

  have hgnn : ∀ s u, 0 < u → u < s → 0 ≤ ∫ t in Ioo (-u) u, poly S c A B C κ s t u := fun s u hu hus =>
    setIntegral_nonneg measurableSet_Ioo fun t ht => hnn s u t hu hus ht.1 ht.2
  have hu : ∀ s ∈ Ioi (0 : ℝ),
      ∫⁻ u in Ioo 0 s, ∫⁻ t in Ioo (-u) u, ENNReal.ofReal (poly S c A B C κ s t u) =
        ENNReal.ofReal (∫ u in Ioo 0 s, ∫ t in Ioo (-u) u, poly S c A B C κ s t u) := by
    intro s hs
    rw [setLIntegral_congr_fun measurableSet_Ioo fun u hu => ht s hs u hu,
      ofReal_integral_eq_lintegral_ofReal]
    · refine (IntegrableOn.congr_fun ?_ (fun u hu => (t_level S c A B C κ s u hu.1.le).symm)
        measurableSet_Ioo)
      exact ((by fun_prop : Continuous fun u : ℝ => ∑ i ∈ S,
        c i * (tau (B i) * s ^ A i * exp (-(κ * s)) * u ^ (B i + C i + 1))).integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    · exact ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => hgnn s u hu.1 hu.2

  have hint : IntegrableOn (fun s : ℝ => ∫ u in Ioo 0 s, ∫ t in Ioo (-u) u, poly S c A B C κ s t u)
      (Ioi 0) :=
    (s_integrable S c A B C κ hκ).congr_fun
      (fun s hs => (u_level S c A B C κ s (le_of_lt hs)).symm) measurableSet_Ioi
  have hnn' : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun s : ℝ => ∫ u in Ioo 0 s, ∫ t in Ioo (-u) u, poly S c A B C κ s t u :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
      setIntegral_nonneg measurableSet_Ioo fun u hu => hgnn s u hu.1 hu.2
  rw [setLIntegral_congr_fun measurableSet_Ioi hu, ← ofReal_integral_eq_lintegral_ofReal hint hnn',
    s_level S c A B C κ hκ]

end

end RecognitionPhysics.Derivation.Foundation.HylleraasPolyIntegral

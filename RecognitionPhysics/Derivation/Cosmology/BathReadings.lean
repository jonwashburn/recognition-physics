import RecognitionPhysics.Derivation.Cosmology.FermionNumbers

/-!
# Which two number and energy readings can coexist?

Use the same temperatures and particle counts in both ratios.
Conserve the number of decoupled fermions in the volume and the
entropy in the coupled sector. No temperature reading is prescribed.
-/

noncomputable section

namespace RecognitionPhysics.Derivation.Cosmology.BathReadings

open Bath Degrees FermionNumbers

def realizes (e n : ℕ) (N E : ℝ) : Prop :=
  ∃ V₀ V T₀ T U : ℝ,
    0 < V₀ ∧ 0 < V ∧ 0 < T₀ ∧ 0 < T ∧ 0 < U ∧
    V₀ * population n T₀ = V * population n U ∧
    coupled e V₀ T₀ = finalPhotons V T ∧
    numberRatio n T U = N ∧ energyRatio n T U = E

/-- Recover the temperature ratio from two positive observations. -/
def temperature (N E : ℝ) := 6 * E / (7 * N)

theorem recover {n : ℕ} (hn : 0 < n) {T U : ℝ} (hT : 0 < T) (hU : 0 < U) :
    temperature (numberRatio n T U) (energyRatio n T U) = U / T := by
  have hp : 0 < numberRatio n T U := by rw [number_eq n hT hU]; positivity
  rw [temperature, relation n hT hU]
  field_simp

/-- Construct a positive bath using just one volume and temperature scale. -/
theorem witness (e n : ℕ) {z : ℝ} (hz : 0 < z) (hc : z ^ 3 = cooling e) :
    realizes e n (3 / 8 * n * z ^ 3) (7 / 16 * n * z ^ 4) := by
  have hi : (0 : ℝ) < 1 := one_pos
  have hr : z ^ 3 * 1 ^ 3 = 1 * z ^ 3 := by ring_nf
  refine ⟨z ^ 3, 1, 1, 1, z, by positivity, hi, hi, hi, hz,
    (conservation_iff n hi hz _ _).mpr (Or.inr hr),
    (balance_iff e hi hi hi hr).mpr ?_, ?_, ?_⟩
  · simpa using hc
  · rw [number_eq n hi hz, div_one]
  · rw [energy_eq_ratio n hi hz, div_one]

theorem empty (e : ℕ) : realizes e 0 0 0 := by
  have hp := cooling_pos e
  let z := cooling e ^ ((3 : ℝ)⁻¹)
  have hc : z ^ 3 = cooling e := Real.rpow_inv_natCast_pow hp.le (by decide : 3 ≠ 0)
  have hz : 0 < z := Real.rpow_pos_of_pos hp _
  simpa using witness e 0 hz hc

theorem realizes_iff (e n : ℕ) (N E : ℝ) :
    realizes e n N E ↔
    (n = 0 ∧ N = 0 ∧ E = 0) ∨
    (0 < N ∧ 0 < E ∧ temperature N E ^ 3 = cooling e ∧
      N = 3 / 8 * n * temperature N E ^ 3) := by
  constructor
  · rintro ⟨V₀,V,T₀,T,U,_,hV,hT₀,hT,hU,hc,hs,rfl,rfl⟩
    rcases Nat.eq_zero_or_pos n with hn|hn
    · left
      rw [hn, number_eq 0 hT hU, energy_eq_ratio 0 hT hU]
      simp
    · have hr := ((conservation_iff n hT₀ hU V₀ V).mp hc).resolve_left hn.ne.symm
      right
      rw [recover hn hT hU]
      exact ⟨by rw [number_eq n hT hU]; positivity,
        by rw [energy_eq_ratio n hT hU]; positivity,
        (balance_iff e hV hT₀ hT hr).mp hs, number_eq n hT hU⟩
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨hN,hE,hc,hq⟩)
    · exact empty e
    · have hz : 0 < temperature N E := by unfold temperature; positivity
      have he : 7 / 16 * n * temperature N E ^ 4 = E := by
        calc
          _ = 7 / 6 * (3 / 8 * n * temperature N E ^ 3) * temperature N E := by ring_nf
          _ = 7 / 6 * N * temperature N E := by rw [← hq]
          _ = E := by rw [temperature]; field_simp
      have hw := witness e n hz hc
      rwa [← hq, he] at hw

theorem cooling_injective : Function.Injective cooling := by
  intro e f he
  have hd : 0 < 16 + 7 * (e : ℝ) := by positivity
  have hf : 0 < 16 + 7 * (f : ℝ) := by positivity
  rw [cooling, cooling, div_eq_div_iff hd.ne.symm hf.ne.symm] at he
  exact_mod_cast (show (e : ℝ) = f by linarith)

theorem positive_identifies {e n f m : ℕ} {N E : ℝ}
    (hN : 0 < N) (h : realizes e n N E) (k : realizes f m N E) :
    e = f ∧ n = m := by
  obtain ⟨_,hE,he,hn⟩ := ((realizes_iff e n N E).mp h).resolve_left
    (fun h0 => hN.ne h0.2.1.symm)
  obtain ⟨_,_,hf,hm⟩ := ((realizes_iff f m N E).mp k).resolve_left
    (fun h0 => hN.ne h0.2.1.symm)
  have hp : 0 < temperature N E := by unfold temperature; positivity
  have hnm := mul_right_cancel₀ (pow_ne_zero 3 hp.ne.symm) (hn.symm.trans hm)
  exact ⟨cooling_injective (he.symm.trans hf), by exact_mod_cast (show (n : ℝ) = m by linarith)⟩

end RecognitionPhysics.Derivation.Cosmology.BathReadings

end

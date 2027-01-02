import RecognitionPhysics.Derivation.Cosmology.BathReadings

/-!
# Energy separates the count pairs compatible with the entropy target

Both readings compare decoupled fermions with photons. The ratio of
their energies is an independent datum, not a count postulate.
-/

noncomputable section

namespace RecognitionPhysics.Derivation.Cosmology.EnergySeparation

open Bath Degrees FermionNumbers BathReadings RecognitionPhysics.Cosmology.EntropyPerPhoton

/-- Entropy at the public target and a specified ratio of energy densities. -/
def compatible (e n : ℕ) (E : ℝ) : Prop :=
  ∃ V₀ V T₀ T U : ℝ,
    0 < V₀ ∧ 0 < V ∧ 0 < T₀ ∧ 0 < T ∧ 0 < U ∧
    V₀ * population n T₀ = V * population n U ∧
    coupled e V₀ T₀ = finalPhotons V T ∧
    perPhoton n T U = entropyPerPhoton ∧ energyRatio n T U = E

theorem target_iff (e n : ℕ) (E : ℝ) :
    compatible e n E ↔ realizes e n (9 / 11) E := by
  constructor
  · rintro ⟨a,b,c,d,f,ha,hb,hc,hd,hf,h₀,h₁,h₂,h₃⟩
    exact ⟨a,b,c,d,f,ha,hb,hc,hd,hf,h₀,h₁,(entropy_iff_number n hd hf).mp h₂,h₃⟩
  · rintro ⟨a,b,c,d,f,ha,hb,hc,hd,hf,h₀,h₁,h₂,h₃⟩
    exact ⟨a,b,c,d,f,ha,hb,hc,hd,hf,h₀,h₁,(entropy_iff_number n hd hf).mpr h₂,h₃⟩

def value (k : ℕ) : ℝ := 21 / 22 * cooling (4 + 22 * k) ^ (((3 : ℕ) : ℝ)⁻¹)

theorem value_pos (k : ℕ) : 0 < value k :=
  mul_pos (by norm_num) (Real.rpow_pos_of_pos (cooling_pos _) _)

theorem value_cube (k : ℕ) :
    value k ^ 3 = (21 / 22 : ℝ) ^ 3 * cooling (4 + 22 * k) := by
  rw [value, mul_pow, Real.rpow_inv_natCast_pow (cooling_pos _).le (by decide : 3 ≠ 0)]

theorem energy_at (k : ℕ) (n : ℕ) {T U : ℝ} (hT : 0 < T) (hU : 0 < U)
    (h : perPhoton n T U = entropyPerPhoton) (hc : (U / T) ^ 3 = cooling (4 + 22 * k)) :
    energyRatio n T U = value k := by
  rw [energy_of_entropy n hT hU h, value, ← hc,
    Real.pow_rpow_inv_natCast (div_pos hU hT).le (by decide : 3 ≠ 0)]

theorem attained (k : ℕ) : compatible (4 + 22 * k) (6 + 21 * k) (value k) := by
  obtain ⟨V₀,U,hV,hU,hr,hb,hs⟩ := Degrees.attained k
  exact ⟨V₀,1,1,1,U,hV,one_pos,one_pos,one_pos,hU,
    (conservation_iff _ one_pos hU _ _).mpr (Or.inr hr),hb,hs,
    energy_at k _ one_pos hU hs ((balance_iff _ one_pos one_pos one_pos hr).mp hb)⟩

theorem spectrum (e n : ℕ) (E : ℝ) :
    compatible e n E ↔
    ∃ k : ℕ, e = 4 + 22 * k ∧ n = 6 + 21 * k ∧ E = value k := by
  constructor
  · rintro ⟨V₀,V,T₀,T,U,_,hV,hT₀,hT,hU,hc,hb,hs,rfl⟩
    have hn : n ≠ 0 := by
      intro hz
      have h := (entropy_iff_number n hT hU).mp hs
      rw [number_eq n hT hU, hz] at h
      norm_num at h
    have hr := ((conservation_iff n hT₀ hU _ _).mp hc).resolve_left hn
    obtain ⟨k,rfl,rfl⟩ := (counts_iff e n hV hT₀ hT hU hr hb).mp hs
    exact ⟨k,rfl,rfl,energy_at k _ hT hU hs ((balance_iff _ hV hT₀ hT hr).mp hb)⟩
  · rintro ⟨k,rfl,rfl,rfl⟩
    exact attained k

theorem decreasing : StrictAnti value := by
  intro j k hjk
  apply mul_lt_mul_of_pos_left _ (by norm_num : (0 : ℝ) < 21 / 22)
  apply Real.rpow_lt_rpow (cooling_pos _).le _ (by positivity)
  unfold cooling
  apply div_lt_div_of_pos_left (by norm_num) (by positivity)
  have h : ((4 + 22 * j : ℕ) : ℝ) < ↑(4 + 22 * k : ℕ) := by
    exact_mod_cast (show 4 + 22 * j < 4 + 22 * k by omega)
  linarith

theorem next_fraction : value 1 ^ 3 = 2 / 9 * value 0 ^ 3 := by
  rw [value_cube, value_cube]
  norm_num [cooling]

theorem first_iff {e n : ℕ} {E : ℝ} (h : compatible e n E) :
    value 1 < E ↔ e = 4 ∧ n = 6 := by
  obtain ⟨k,rfl,rfl,rfl⟩ := (spectrum e n E).mp h
  rw [decreasing.lt_iff_gt]
  omega

def gap : ℝ := value 0 - value 1

theorem gap_pos : 0 < gap := sub_pos.mpr (decreasing (by decide : 0 < 1))

theorem boundary :
    compatible 26 27 (value 1) ∧ |value 1 - value 0| = gap := by
  exact ⟨attained 1, by rw [abs_sub_comm]; exact abs_of_pos gap_pos⟩

/-- For a closed error band centred at the first candidate, the next
candidate is admitted exactly at the gap. -/
theorem tolerance_iff {δ : ℝ} (hδ : 0 ≤ δ) :
    ((∃ E, compatible 4 6 E ∧ |E - value 0| ≤ δ) ∧
      ∀ (e n : ℕ) (E : ℝ), compatible e n E → |E - value 0| ≤ δ → e = 4 ∧ n = 6) ↔
    δ < gap := by
  constructor
  · rintro ⟨_,h⟩
    by_contra! hle
    have hbad := h 26 27 (value 1) boundary.1 (boundary.2.le.trans hle)
    omega
  · intro h
    refine ⟨⟨value 0,attained 0,by simpa using hδ⟩, ?_⟩
    intro e n E hc he
    rw [← first_iff hc]
    unfold gap at h
    linarith [(abs_le.mp he).1]

end RecognitionPhysics.Derivation.Cosmology.EnergySeparation

end

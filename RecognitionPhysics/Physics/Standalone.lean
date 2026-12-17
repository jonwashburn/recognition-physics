import Mathlib

/-!
# Thermal weights, cosmological amplitude and geometric depth entropy

The thermal integrals fix the relative energy weight of the two kernels.
The species counts and their assignments to those kernels are inputs.
The amplitude uses one factor of inverse golden ratio per dimension in four
dimensions. Entropy is computed for independent geometric depths.
-/

namespace RecognitionPhysics.Physics.Standalone

section Thermal

set_option maxHeartbeats 800000

open Real Set MeasureTheory

/-! ## Part 1: series values

`ζ(4) = π⁴/90` split into even/odd index parts, and the alternating
(Dirichlet eta) value `η(4) = (7/8)·ζ(4)`.  Lean's `1/0 = 0` convention
makes the `n = 0` terms vanish, so all sums run over all of `ℕ`. -/

/-- Even-index part of `ζ(4)`: `Σ_k 1/(2k)⁴ = (1/16)(π⁴/90)`. -/
lemma hasSum_even_inv_pow_four :
    HasSum (fun k : ℕ => (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 4)
      (1 / 16 * (π ^ 4 / 90)) := by
  have h := hasSum_zeta_four.mul_left (1 / 16 : ℝ)
  have hfe : (fun k : ℕ => (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 4)
      = fun k : ℕ => (1 / 16 : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 4) := by
    funext k
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; norm_num
    · have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      push_cast
      field_simp
      ring
  rw [hfe]
  exact h

/-- The odd-index part of `ζ(4)` is summable (comparison via injection). -/
lemma summable_odd_inv_pow_four :
    Summable (fun k : ℕ => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 4) := by
  have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := by
    intro a b hab
    simp only at hab
    omega
  simpa [Function.comp_def] using hasSum_zeta_four.summable.comp_injective hinj

/-- Odd-index part of `ζ(4)`: `Σ_k 1/(2k+1)⁴ = (15/16)(π⁴/90)`. -/
lemma hasSum_odd_inv_pow_four :
    HasSum (fun k : ℕ => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 4)
      (15 / 16 * (π ^ 4 / 90)) := by
  obtain ⟨x, hx⟩ := summable_odd_inv_pow_four
  have hsplit : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 4)
      (1 / 16 * (π ^ 4 / 90) + x) :=
    HasSum.even_add_odd (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 4)
      hasSum_even_inv_pow_four hx
  have hval : 1 / 16 * (π ^ 4 / 90) + x = π ^ 4 / 90 :=
    hsplit.unique hasSum_zeta_four
  have hx' : x = 15 / 16 * (π ^ 4 / 90) := by linarith
  rwa [hx'] at hx

/-- **Dirichlet eta at 4**: `Σ_n (−1)^(n+1)/n⁴ = (7/8)(π⁴/90) = (7/8)·ζ(4)`.
This is the analytic content of the fermionic 7/8 weight. -/
theorem hasSum_eta_four :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ (n + 1) / (n : ℝ) ^ 4)
      (7 / 8 * (π ^ 4 / 90)) := by
  have heven : HasSum
      (fun k : ℕ => (-1 : ℝ) ^ (2 * k + 1) / ((2 * k : ℕ) : ℝ) ^ 4)
      (-(1 / 16 * (π ^ 4 / 90))) := by
    have h := hasSum_even_inv_pow_four.neg
    have hfe : (fun k : ℕ => (-1 : ℝ) ^ (2 * k + 1) / ((2 * k : ℕ) : ℝ) ^ 4)
        = fun k : ℕ => -((1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 4) := by
      funext k
      have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
      rw [hodd.neg_one_pow]
      ring
    rw [hfe]
    exact h
  have hodd : HasSum
      (fun k : ℕ => (-1 : ℝ) ^ (2 * k + 1 + 1) / ((2 * k + 1 : ℕ) : ℝ) ^ 4)
      (15 / 16 * (π ^ 4 / 90)) := by
    have hfe : (fun k : ℕ => (-1 : ℝ) ^ (2 * k + 1 + 1) / ((2 * k + 1 : ℕ) : ℝ) ^ 4)
        = fun k : ℕ => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 4 := by
      funext k
      have heven' : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
      rw [heven'.neg_one_pow]
    rw [hfe]
    exact hasSum_odd_inv_pow_four
  have hsum := HasSum.even_add_odd
    (f := fun n : ℕ => (-1 : ℝ) ^ (n + 1) / (n : ℝ) ^ 4) heven hodd
  have hval : -(1 / 16 * (π ^ 4 / 90)) + 15 / 16 * (π ^ 4 / 90)
      = 7 / 8 * (π ^ 4 / 90) := by ring
  rwa [hval] at hsum

/-! ## Part 2: index-shifted series (for the Dirichlet-series form) -/

/-- `Σ_{n≥0} 1/(n+1)⁴ = π⁴/90` (the `n=0` term of `ζ(4)` vanishes). -/
lemma hasSum_shift_zeta_four :
    HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 4) (π ^ 4 / 90) := by
  rw [hasSum_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 4) 1]
  simpa using hasSum_zeta_four

/-- `Σ_{n≥0} (−1)^n/(n+1)⁴ = (7/8)(π⁴/90)` (shifted eta series). -/
lemma hasSum_shift_eta_four :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ) ^ 4)
      (7 / 8 * (π ^ 4 / 90)) := by
  have h : HasSum
      (fun n : ℕ => (-1 : ℝ) ^ (n + 1 + 1) / ((n + 1 : ℕ) : ℝ) ^ 4)
      (7 / 8 * (π ^ 4 / 90)) := by
    rw [hasSum_nat_add_iff (f := fun n : ℕ => (-1 : ℝ) ^ (n + 1) / (n : ℝ) ^ 4) 1]
    simpa using hasSum_eta_four
  have hfe : (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ) ^ 4)
      = fun n : ℕ => (-1 : ℝ) ^ (n + 1 + 1) / ((n + 1 : ℕ) : ℝ) ^ 4 := by
    funext n
    have hp : (-1 : ℝ) ^ (n + 1 + 1) = (-1 : ℝ) ^ n := by
      simp [pow_succ]
    rw [hp]
  rw [hfe]
  exact h

/-! ## Part 3: the thermal kernels and their geometric expansions -/

/-- Bose-Einstein thermal kernel `1/(eᵗ − 1)` (ℂ-valued, for `mellin`). -/
noncomputable def boseKernel (t : ℝ) : ℂ := 1 / (Real.exp t - 1)

/-- Fermi-Dirac thermal kernel `1/(eᵗ + 1)`. -/
noncomputable def fermiKernel (t : ℝ) : ℂ := 1 / (Real.exp t + 1)

/-- Shared term identity: `e^{−t}·(e^{−t})ⁿ = e^{−(n+1)t}`. -/
private lemma exp_term (t : ℝ) (n : ℕ) :
    Real.exp (-t) * Real.exp (-t) ^ n = Real.exp (-((n + 1 : ℕ) : ℝ) * t) := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

/-- Geometric expansion of the Bose kernel:
`Σ_n e^{−(n+1)t} = 1/(eᵗ − 1)` for `t > 0`. -/
lemma hasSum_boseKernel_expansion {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => (1 : ℂ) * Real.exp (-((n + 1 : ℕ) : ℝ) * t))
      (boseKernel t) := by
  have hE : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  have hξpos : (0 : ℝ) < Real.exp (-t) := Real.exp_pos _
  have hξlt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : HasSum (fun n : ℕ => Real.exp (-t) ^ n) (1 - Real.exp (-t))⁻¹ := by
    apply hasSum_geometric_of_norm_lt_one
    rw [Real.norm_eq_abs, abs_of_pos hξpos]
    exact hξlt
  have hmul := hgeom.mul_left (Real.exp (-t))
  have hval : Real.exp (-t) * (1 - Real.exp (-t))⁻¹ = (Real.exp t - 1)⁻¹ := by
    rw [Real.exp_neg, ← mul_inv]
    congr 1
    rw [mul_sub, mul_one, mul_inv_cancel₀ hE]
  rw [hval] at hmul
  have hreal : HasSum (fun n : ℕ => Real.exp (-((n + 1 : ℕ) : ℝ) * t))
      ((Real.exp t - 1)⁻¹) := by
    have hfe : (fun n : ℕ => Real.exp (-((n + 1 : ℕ) : ℝ) * t))
        = fun n : ℕ => Real.exp (-t) * Real.exp (-t) ^ n := by
      funext n
      rw [exp_term t n]
    rw [hfe]
    exact hmul
  have hlift := Complex.hasSum_ofReal.mpr hreal
  have hker : boseKernel t = (((Real.exp t - 1)⁻¹ : ℝ) : ℂ) := by
    rw [boseKernel, one_div]
    push_cast
    ring
  rw [hker]
  simpa using hlift

/-- Geometric expansion of the Fermi kernel:
`Σ_n (−1)ⁿ e^{−(n+1)t} = 1/(eᵗ + 1)` for `t > 0`. -/
lemma hasSum_fermiKernel_expansion {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n * Real.exp (-((n + 1 : ℕ) : ℝ) * t))
      (fermiKernel t) := by
  have hE : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  have hξpos : (0 : ℝ) < Real.exp (-t) := Real.exp_pos _
  have hξlt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : HasSum (fun n : ℕ => (-Real.exp (-t)) ^ n)
      (1 - -Real.exp (-t))⁻¹ := by
    apply hasSum_geometric_of_norm_lt_one
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos hξpos]
    exact hξlt
  have hmul := hgeom.mul_left (Real.exp (-t))
  have hval : Real.exp (-t) * (1 - -Real.exp (-t))⁻¹ = (Real.exp t + 1)⁻¹ := by
    rw [sub_neg_eq_add, Real.exp_neg, ← mul_inv]
    congr 1
    rw [mul_add, mul_one, mul_inv_cancel₀ hE]
  rw [hval] at hmul
  have hreal : HasSum
      (fun n : ℕ => (-1 : ℝ) ^ n * Real.exp (-((n + 1 : ℕ) : ℝ) * t))
      ((Real.exp t + 1)⁻¹) := by
    have hfe : (fun n : ℕ => (-1 : ℝ) ^ n * Real.exp (-((n + 1 : ℕ) : ℝ) * t))
        = fun n : ℕ => Real.exp (-t) * (-Real.exp (-t)) ^ n := by
      funext n
      rw [neg_pow, ← exp_term t n]
      ring
    rw [hfe]
    exact hmul
  have hlift := Complex.hasSum_ofReal.mpr hreal
  have hker : fermiKernel t = (((Real.exp t + 1)⁻¹ : ℝ) : ℂ) := by
    rw [fermiKernel, one_div]
    push_cast
    ring
  rw [hker]
  have hfe2 : (fun n : ℕ => (-1 : ℂ) ^ n * (Real.exp (-((n + 1 : ℕ) : ℝ) * t) : ℝ))
      = fun n : ℕ =>
        (((-1 : ℝ) ^ n * Real.exp (-((n + 1 : ℕ) : ℝ) * t) : ℝ) : ℂ) := by
    funext n
    push_cast
    ring
  rw [hfe2]
  exact hlift

/-! ## Part 4: Mellin transforms at `s = 4` and the 7/8 ratio -/

/-- `Γ(4) = 3! = 6` in ℂ. -/
lemma complex_Gamma_four : Complex.Gamma 4 = 6 := by
  have h : (4 : ℂ) = ((3 : ℕ) : ℂ) + 1 := by norm_num
  rw [h, Complex.Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

/-- The Bose-Einstein energy integral:
`∫₀^∞ t³/(eᵗ−1) dt = mellin boseKernel 4 = Γ(4)·ζ(4) = 6·π⁴/90`. -/
theorem mellin_boseKernel_eq :
    mellin boseKernel 4 = ((6 * (π ^ 4 / 90) : ℝ) : ℂ) := by
  have hp : ∀ n : ℕ, (fun _ : ℕ => (1 : ℂ)) n = 0 ∨ 0 < ((n + 1 : ℕ) : ℝ) :=
    fun n => Or.inr (by positivity)
  have hs : 0 < (4 : ℂ).re := by norm_num
  have hF : ∀ t ∈ Ioi (0 : ℝ),
      HasSum (fun n : ℕ => (1 : ℂ) * Real.exp (-((n + 1 : ℕ) : ℝ) * t))
        (boseKernel t) :=
    fun t ht => hasSum_boseKernel_expansion ht
  have h_sum : Summable
      (fun n : ℕ => ‖(1 : ℂ)‖ / ((n + 1 : ℕ) : ℝ) ^ (4 : ℂ).re) := by
    have h4 : ((4 : ℂ).re) = ((4 : ℕ) : ℝ) := by norm_num
    simp only [norm_one, h4, Real.rpow_natCast]
    exact hasSum_shift_zeta_four.summable
  have hmellin := hasSum_mellin (a := fun _ : ℕ => (1 : ℂ))
    (p := fun n : ℕ => ((n + 1 : ℕ) : ℝ)) (F := boseKernel) (s := 4)
    hp hs hF h_sum
  have hvalue : HasSum
      (fun n : ℕ =>
        Complex.Gamma 4 * (1 : ℂ) / (((n + 1 : ℕ) : ℝ) : ℂ) ^ (4 : ℂ))
      ((6 * (π ^ 4 / 90) : ℝ) : ℂ) := by
    have hreal := hasSum_shift_zeta_four.mul_left (6 : ℝ)
    have hlift := Complex.hasSum_ofReal.mpr hreal
    have hfe : (fun n : ℕ =>
          Complex.Gamma 4 * (1 : ℂ) / (((n + 1 : ℕ) : ℝ) : ℂ) ^ (4 : ℂ))
        = fun n : ℕ =>
          (((6 : ℝ) * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 4) : ℝ) : ℂ) := by
      funext n
      have h4 : (4 : ℂ) = ((4 : ℕ) : ℂ) := by norm_num
      rw [complex_Gamma_four, h4, Complex.cpow_natCast]
      push_cast
      ring
    rw [hfe]
    exact hlift
  exact hmellin.unique hvalue

/-- The Fermi-Dirac energy integral:
`∫₀^∞ t³/(eᵗ+1) dt = mellin fermiKernel 4 = Γ(4)·η(4) = (7/8)·6·π⁴/90`. -/
theorem mellin_fermiKernel_eq :
    mellin fermiKernel 4 = ((7 / 8 * (6 * (π ^ 4 / 90)) : ℝ) : ℂ) := by
  have hp : ∀ n : ℕ, (fun k : ℕ => (-1 : ℂ) ^ k) n = 0 ∨ 0 < ((n + 1 : ℕ) : ℝ) :=
    fun n => Or.inr (by positivity)
  have hs : 0 < (4 : ℂ).re := by norm_num
  have hF : ∀ t ∈ Ioi (0 : ℝ),
      HasSum (fun n : ℕ => (-1 : ℂ) ^ n * Real.exp (-((n + 1 : ℕ) : ℝ) * t))
        (fermiKernel t) :=
    fun t ht => hasSum_fermiKernel_expansion ht
  have h_sum : Summable
      (fun n : ℕ => ‖(-1 : ℂ) ^ n‖ / ((n + 1 : ℕ) : ℝ) ^ (4 : ℂ).re) := by
    have h4 : ((4 : ℂ).re) = ((4 : ℕ) : ℝ) := by norm_num
    simp only [norm_pow, norm_neg, norm_one, one_pow, h4, Real.rpow_natCast]
    exact hasSum_shift_zeta_four.summable
  have hmellin := hasSum_mellin (a := fun k : ℕ => (-1 : ℂ) ^ k)
    (p := fun n : ℕ => ((n + 1 : ℕ) : ℝ)) (F := fermiKernel) (s := 4)
    hp hs hF h_sum
  have hvalue : HasSum
      (fun n : ℕ =>
        Complex.Gamma 4 * (-1 : ℂ) ^ n / (((n + 1 : ℕ) : ℝ) : ℂ) ^ (4 : ℂ))
      ((7 / 8 * (6 * (π ^ 4 / 90)) : ℝ) : ℂ) := by
    have hreal := hasSum_shift_eta_four.mul_left (6 : ℝ)
    have hlift := Complex.hasSum_ofReal.mpr hreal
    have hfe : (fun n : ℕ =>
          Complex.Gamma 4 * (-1 : ℂ) ^ n / (((n + 1 : ℕ) : ℝ) : ℂ) ^ (4 : ℂ))
        = fun n : ℕ =>
          (((6 : ℝ) * ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ) ^ 4) : ℝ) : ℂ) := by
      funext n
      have h4 : (4 : ℂ) = ((4 : ℕ) : ℂ) := by norm_num
      rw [complex_Gamma_four, h4, Complex.cpow_natCast]
      push_cast
      ring
    have hv : (6 : ℝ) * (7 / 8 * (π ^ 4 / 90)) = 7 / 8 * (6 * (π ^ 4 / 90)) := by
      ring
    rw [hfe]
    rw [hv] at hlift
    exact hlift
  exact hmellin.unique hvalue

/-- The ratio of the two energy integrals with kernels `1/(exp t ± 1)` and
weight `t³` on the positive real axis. -/
theorem fermi_bose_ratio :
    mellin fermiKernel 4 / mellin boseKernel 4 = 7 / 8 := by
  have hne : ((6 * (π ^ 4 / 90) : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]
    positivity
  rw [mellin_fermiKernel_eq, mellin_boseKernel_eq, Complex.ofReal_mul,
    mul_div_assoc, div_self hne, mul_one]
  norm_num

/-! ## Bosonic helicity DOF above the electroweak phase transition

Assume all species are relativistic. Count two helicity states per gauge boson
for the 12 generators of `SU(3) × SU(2) × U(1)`.  -/

/-- Number of SM gauge generators (8 gluon + 3 W^a + 1 B). -/
def gauge_generators : ℕ := 8 + 3 + 1

/-- Each massless gauge boson has 2 transverse helicity states. -/
def gauge_polarisations : ℕ := 2

/-- Total gauge-boson DOF above the EW phase transition. -/
def gauge_dof : ℕ := gauge_generators * gauge_polarisations

/-- One Higgs doublet has two complex components, hence four real components. -/
def higgs_dof : ℕ := 4

/-- Total bosonic DOF above the EW phase transition. -/
def bosonic_dof : ℕ := gauge_dof + higgs_dof

/-- Bosonic count is the standard 28. -/
theorem bosonic_dof_eq : bosonic_dof = 28 := by
  unfold bosonic_dof gauge_dof gauge_generators gauge_polarisations higgs_dof
  decide

/-! ## Fermionic helicity DOF (all three generations) -/

/-- Three Standard Model generations. -/
def n_generations : ℕ := 3

/-- Three colours per coloured fermion. -/
def n_colours : ℕ := 3

/-- Count both helicities for each quark and charged lepton. -/
def n_spin_states : ℕ := 2

/-- Particle and antiparticle. -/
def n_particle_antiparticle : ℕ := 2

/-- Quark flavours: u, d, c, s, t, b → six. -/
def n_quark_flavours : ℕ := 6

/-- Charged lepton flavours: e, μ, τ → three. -/
def n_charged_leptons : ℕ := 3

/-- Neutrino flavours: ν_e, ν_μ, ν_τ → three. -/
def n_neutrino_flavours : ℕ := 3

/-- Quark DOF: flavours × colours × spins × (particle + antiparticle). -/
def quark_dof : ℕ :=
  n_quark_flavours * n_colours * n_spin_states * n_particle_antiparticle

/-- Charged lepton DOF: flavours × spins × (particle + antiparticle). -/
def charged_lepton_dof : ℕ :=
  n_charged_leptons * n_spin_states * n_particle_antiparticle

/-- Neutrino DOF: flavours × 1 helicity × (particle + antiparticle).
    SM neutrinos are left-handed only, so a single helicity per particle. -/
def neutrino_dof : ℕ :=
  n_neutrino_flavours * 1 * n_particle_antiparticle

/-- Total fermionic DOF (all three generations). -/
def fermionic_dof : ℕ :=
  quark_dof + charged_lepton_dof + neutrino_dof

/-- Quark count = 6 × 3 × 2 × 2 = 72. -/
theorem quark_dof_eq : quark_dof = 72 := by
  unfold quark_dof n_quark_flavours n_colours n_spin_states
         n_particle_antiparticle
  decide

/-- Charged-lepton count = 3 × 2 × 2 = 12. -/
theorem charged_lepton_dof_eq : charged_lepton_dof = 12 := by
  unfold charged_lepton_dof n_charged_leptons n_spin_states
         n_particle_antiparticle
  decide

/-- Neutrino count = 3 × 1 × 2 = 6. -/
theorem neutrino_dof_eq : neutrino_dof = 6 := by
  unfold neutrino_dof n_neutrino_flavours n_particle_antiparticle
  decide

/-- Fermion count = 72 + 12 + 6 = 90. -/
theorem fermionic_dof_eq : fermionic_dof = 90 := by
  unfold fermionic_dof
  rw [quark_dof_eq, charged_lepton_dof_eq, neutrino_dof_eq]

/-- Exact rational value of the ratio proved in `fermi_bose_ratio`. -/
def fermion_boltzmann : ℚ := 7 / 8

/-- The counting weight agrees with the ratio of the two Mellin integrals. -/
theorem fermion_boltzmann_forced :
    ((fermion_boltzmann : ℚ) : ℂ)
      = mellin fermiKernel 4 / mellin boseKernel 4 := by
  rw [fermi_bose_ratio]
  norm_num [fermion_boltzmann]

/-- The derived value of `g_⋆` as an exact rational. -/
def g_star_derived : ℚ :=
  (bosonic_dof : ℚ) + fermion_boltzmann * (fermionic_dof : ℚ)

/-- `g_⋆ = 28 + (7/8) × 90 = 28 + 78.75 = 106.75 = 427/4`. -/
theorem g_star_derived_eq : g_star_derived = (427 : ℚ) / 4 := by
  unfold g_star_derived fermion_boltzmann bosonic_dof gauge_dof
         gauge_generators gauge_polarisations higgs_dof
         fermionic_dof quark_dof charged_lepton_dof neutrino_dof
         n_quark_flavours n_colours n_spin_states n_particle_antiparticle
         n_charged_leptons n_neutrino_flavours
  norm_num

/-- `427 / 4 = 106.75` so the derived value matches the standard
    high-temperature SM value. -/
theorem g_star_derived_eq_decimal : g_star_derived = (10675 : ℚ) / 100 := by
  rw [g_star_derived_eq]
  norm_num

end Thermal

noncomputable section

set_option maxHeartbeats 800000

/-! ## Present amplitude under four-dimensional dilution -/

/-- Golden ratio φ as a concrete real. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

lemma phi_pos : 0 < phi := by
  have htwo : 0 < (2 : ℝ) := by norm_num
  -- Use that √5 > 0
  have hroot_pos : 0 < Real.sqrt 5 := by
    have : (0 : ℝ) < 5 := by norm_num
    exact Real.sqrt_pos.mpr this
  have hnum_pos : 0 < 1 + Real.sqrt 5 := by exact add_pos_of_pos_of_nonneg (by norm_num) (le_of_lt hroot_pos)
  simpa [phi] using (div_pos hnum_pos htwo)

lemma one_lt_phi : 1 < phi := by
  have htwo : 0 < (2 : ℝ) := by norm_num
  have hsqrt_gt : Real.sqrt 1 < Real.sqrt 5 := by
    simpa [Real.sqrt_one] using (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1 : ℝ) < 5))
  have h2lt : (2 : ℝ) < 1 + Real.sqrt 5 := by
    have h1lt : (1 : ℝ) < Real.sqrt 5 := by simpa [Real.sqrt_one] using hsqrt_gt
    linarith
  have hdiv : (2 : ℝ) / 2 < (1 + Real.sqrt 5) / 2 := (div_lt_div_of_pos_right h2lt htwo)
  have hone_lt : 1 < (1 + Real.sqrt 5) / 2 := by simpa using hdiv
  simpa [phi] using hone_lt

lemma phi_ne_zero : phi ≠ 0 := ne_of_gt phi_pos

lemma phi_sq_eq : phi^2 = phi + 1 := by
  simp only [phi]
  have h5_pos : (0 : ℝ) ≤ 5 := by norm_num
  have hsq : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt h5_pos
  ring_nf
  linear_combination (1/4) * hsq

/-- Tighter upper bound: φ < 1.62 (since √5 < 2.24). -/
lemma phi_lt_onePointSixTwo : phi < (1.62 : ℝ) := by
  simp only [phi]
  have h5 : Real.sqrt 5 < (2.24 : ℝ) := by
    have h : (5 : ℝ) < (2.24 : ℝ)^2 := by norm_num
    have h24_pos : (0 : ℝ) ≤ 2.24 := by norm_num
    rw [← Real.sqrt_sq h24_pos]
    exact Real.sqrt_lt_sqrt (by norm_num) h
  linarith

/-- Even tighter lower bound: φ > 1.61. -/
lemma phi_gt_onePointSixOne : (1.61 : ℝ) < phi := by
  simp only [phi]
  have h5 : (2.22 : ℝ) < Real.sqrt 5 := by
    have h : (2.22 : ℝ)^2 < 5 := by norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.22)]
    exact Real.sqrt_lt_sqrt (by norm_num) h
  linarith

noncomputable def Jcost (x : ℝ) : ℝ := (x + x⁻¹) / 2 - 1

/-- Closed form of the mismatch cost at `φ`: `J(φ) = φ − 3/2`. -/
theorem jcost_phi_closed : Jcost phi = phi - 3/2 := by
  unfold Jcost
  have hphi : phi ≠ 0 := phi_ne_zero
  have hphi_sq : phi ^ 2 = phi + 1 := phi_sq_eq
  field_simp
  nlinarith [sq_pos_of_pos phi_pos, hphi_sq]

/-- `φ⁴ = 3φ + 2`, from `φ² = φ + 1`. -/
theorem phi_pow_four_eq : phi ^ 4 = 3 * phi + 2 := by
  have h2 : phi ^ 2 = phi + 1 := phi_sq_eq
  calc phi ^ 4 = (phi ^ 2) ^ 2 := by ring
    _ = (phi + 1) ^ 2 := by rw [h2]
    _ = phi ^ 2 + 2 * phi + 1 := by ring
    _ = (phi + 1) + 2 * phi + 1 := by rw [h2]
    _ = 3 * phi + 2 := by ring

/-- In this model a factor `1/φ` for each of four dimensions attenuates
`J(φ)`. The bound below concerns this specified model value. -/
def predictedPresentAmplitude : ℝ := (1 / phi ^ 4) * Jcost phi

/-- Closed form: `δw(0) = (φ − 3/2)/(3φ + 2)`. -/
theorem predictedPresentAmplitude_closed :
    predictedPresentAmplitude = (phi - 3/2) / (3 * phi + 2) := by
  unfold predictedPresentAmplitude
  rw [jcost_phi_closed, phi_pow_four_eq]
  ring

/-- The denominator `3φ + 2` is positive. -/
private lemma three_phi_plus_two_pos : (0 : ℝ) < 3 * phi + 2 := by
  have := phi_pos; linarith

/-- Numeric band: `0.015 < δw(0) < 0.018`, robust to the `(1.61, 1.62)` φ enclosure. -/
theorem predictedPresentAmplitude_band :
    0.015 < predictedPresentAmplitude ∧ predictedPresentAmplitude < 0.018 := by
  rw [predictedPresentAmplitude_closed]
  have hlo : (1.61 : ℝ) < phi := phi_gt_onePointSixOne
  have hhi : phi < (1.62 : ℝ) := phi_lt_onePointSixTwo
  have hden : (0 : ℝ) < 3 * phi + 2 := three_phi_plus_two_pos
  constructor
  · rw [lt_div_iff₀ hden]; nlinarith [hlo]
  · rw [div_lt_iff₀ hden]; nlinarith [hhi]

/-! ## Entropy of independent boundary depths

Each of `n` sites has a natural number depth with mass `(1 - ρ)ρ^k` at depth
`k`, where `ρ = 1/φ`. The product law encodes independence. Its Shannon entropy
in nats scales with the number of sites. Relating that count to geometric
area would require a separate physical identification.
-/

open scoped BigOperators

/-- The per-step weight `ρ = φ⁻¹`. -/
def rho : ℝ := 1 / phi

theorem rho_pos : 0 < rho := by
  unfold rho
  exact div_pos one_pos phi_pos

theorem rho_nonneg : 0 ≤ rho := rho_pos.le

theorem rho_lt_one : rho < 1 := by
  unfold rho
  rw [div_lt_one phi_pos]
  exact one_lt_phi

theorem one_sub_rho : 1 - rho = 1 / phi ^ 2 := by
  unfold rho
  have hphi : phi ≠ 0 := phi_ne_zero
  have hsq : phi ^ 2 = phi + 1 := phi_sq_eq
  field_simp
  nlinarith [hsq]

/-- The normalized probability mass at `n` steps: `P(n) = (1−ρ)·ρⁿ`. -/
def probMass (n : ℕ) : ℝ := (1 - rho) * rho ^ n

theorem probMass_pos (n : ℕ) : 0 < probMass n := by
  unfold probMass
  have h1 : 0 < 1 - rho := by linarith [rho_lt_one]
  exact mul_pos h1 (pow_pos rho_pos n)

/-- The measure is normalized: `Σ P(n) = 1`. -/
theorem probMass_tsum_one : ∑' n : ℕ, probMass n = 1 := by
  unfold probMass
  rw [tsum_mul_left, tsum_geometric_of_lt_one rho_nonneg rho_lt_one]
  have h1 : 1 - rho ≠ 0 := by
    have := rho_lt_one; intro h; linarith [sub_eq_zero.mp h]
  field_simp

/-- The mean occupied rung `⟨n⟩ = Σ n·P(n)`. -/
def meanRung : ℝ := ∑' n : ℕ, (n : ℝ) * probMass n

/-- The geometric law gives a mean recognition depth of `φ`. -/
theorem meanRung_eq_phi : meanRung = phi := by
  unfold meanRung
  have hre : (fun n : ℕ => (n : ℝ) * probMass n)
      = fun n : ℕ => (1 - rho) * ((n : ℝ) * rho ^ n) := by
    funext n; unfold probMass; ring
  rw [hre, tsum_mul_left]
  have hnorm : ‖rho‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos rho_pos]; exact rho_lt_one
  rw [tsum_coe_mul_geometric_of_norm_lt_one hnorm]
  -- (1 − ρ) · ρ/(1−ρ)² = ρ/(1−ρ) = φ⁻¹·φ² = φ
  rw [one_sub_rho]
  unfold rho
  have hphi : phi ≠ 0 := phi_ne_zero
  field_simp

/-- The Shannon entropy (nats) of the geometric measure `P(n) = (1-ρ)ρⁿ`: information per
recognition event. -/
noncomputable def forcedEntropy : ℝ := ∑' n : ℕ, probMass n * (-(Real.log (probMass n)))

/-- Closed form: `P(n) = (φ^{n+2})⁻¹`. The geometric measure is a pure inverse power of φ. -/
theorem probMass_eq_inv_pow (n : ℕ) : probMass n = (phi ^ (n + 2))⁻¹ := by
  unfold probMass
  rw [one_sub_rho]
  unfold rho
  rw [div_pow, one_pow, pow_add]
  have hphi : phi ≠ 0 := ne_of_gt phi_pos
  field_simp

/-- Per-term log-weight law: `-log P(n) = (n+2)·log φ`, linear in recognition depth. -/
theorem neglog_probMass (n : ℕ) :
    -(Real.log (probMass n)) = ((n : ℝ) + 2) * Real.log phi := by
  rw [probMass_eq_inv_pow, Real.log_inv, Real.log_pow]
  push_cast
  ring

/-- Single-site entropy in nats, using normalization and the mean depth. -/
theorem forcedEntropy_eq :
    forcedEntropy = (phi + 2) * Real.log phi := by
  have hnorm : ‖rho‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos rho_pos]; exact rho_lt_one
  have hsP : Summable probMass := by
    have hg : Summable (fun n : ℕ => rho ^ n) :=
      summable_geometric_of_lt_one rho_nonneg rho_lt_one
    have := hg.mul_left (1 - rho)
    simpa [probMass] using this
  have hsNP : Summable (fun n : ℕ => (n : ℝ) * probMass n) := by
    have h0 : Summable (fun n : ℕ => (n : ℝ) ^ 1 * rho ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
    have h1 := h0.mul_left (1 - rho)
    have heq : (fun n : ℕ => (n : ℝ) * probMass n)
        = fun n : ℕ => (1 - rho) * ((n : ℝ) ^ 1 * rho ^ n) := by
      funext n; unfold probMass; ring
    rw [heq]; exact h1
  have hsum2P : Summable (fun n : ℕ => (2 : ℝ) * probMass n) := hsP.mul_left 2
  have hmean : (∑' n : ℕ, (n : ℝ) * probMass n) = phi := by
    have h := meanRung_eq_phi; unfold meanRung at h; exact h
  have h2sum : (∑' n : ℕ, (2 : ℝ) * probMass n) = 2 := by
    rw [tsum_mul_left, probMass_tsum_one]; ring
  unfold forcedEntropy
  have hstep : (∑' n : ℕ, probMass n * (-(Real.log (probMass n))))
      = Real.log phi
          * ((∑' n : ℕ, (n : ℝ) * probMass n) + (∑' n : ℕ, (2 : ℝ) * probMass n)) := by
    rw [← hsNP.tsum_add hsum2P, ← tsum_mul_left]
    exact tsum_congr (fun n => by rw [neglog_probMass]; ring)
  rw [hstep, hmean, h2sum]; ring

/-! ## Summability of the geometric distribution -/
theorem probMass_summable : Summable probMass := by
  have hg : Summable (fun n : ℕ => rho ^ n) :=
    summable_geometric_of_lt_one rho_nonneg rho_lt_one
  simpa [probMass] using hg.mul_left (1 - rho)

theorem probMass_le_one (n : ℕ) : probMass n ≤ 1 := by
  have h :=
    Summable.le_tsum (f := probMass) probMass_summable n
      fun j _ => (probMass_pos j).le
  simpa [probMass_tsum_one] using h

theorem forcedEntropy_summable :
    Summable (fun n : ℕ =>
      probMass n * (-(Real.log (probMass n)))) := by
  have hnorm : ‖rho‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos rho_pos]
    exact rho_lt_one
  have hsNP : Summable (fun n : ℕ => (n : ℝ) * probMass n) := by
    have h0 : Summable (fun n : ℕ => (n : ℝ) ^ 1 * rho ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
    have h1 := h0.mul_left (1 - rho)
    have heq : (fun n : ℕ => (n : ℝ) * probMass n)
        = fun n : ℕ => (1 - rho) * ((n : ℝ) ^ 1 * rho ^ n) := by
      funext n
      unfold probMass
      ring
    rw [heq]
    exact h1
  have hsP2 : Summable (fun n : ℕ => (2 : ℝ) * probMass n) :=
    probMass_summable.mul_left 2
  have heq :
      (fun n : ℕ => probMass n * (-(Real.log (probMass n))))
        = fun n : ℕ =>
            Real.log phi *
              ((n : ℝ) * probMass n + (2 : ℝ) * probMass n) := by
    funext n
    rw [neglog_probMass]
    ring
  rw [heq]
  exact (hsNP.add hsP2).mul_left _

/-! ## Reusable two-factor Shannon product theorem -/

variable {α β : Type*}

theorem shannon_product_mass_summable
    (p : α → ℝ) (q : β → ℝ)
    (hpS : Summable p) (hqS : Summable q)
    (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ b, 0 ≤ q b) :
    Summable (fun z : α × β => p z.1 * q z.2) :=
  hpS.mul_of_nonneg hqS hp0 hq0

theorem shannon_product_mass_tsum
    (p : α → ℝ) (q : β → ℝ)
    (hpS : Summable p) (hqS : Summable q)
    (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ b, 0 ≤ q b) :
    (∑' z : α × β, p z.1 * q z.2) =
      (∑' a, p a) * (∑' b, q b) :=
  (hpS.tsum_mul_tsum hqS
    (hpS.mul_of_nonneg hqS hp0 hq0)).symm

private theorem entropy_summand_split
    (p : α → ℝ) (q : β → ℝ)
    (hp0 : ∀ a, 0 < p a) (hq0 : ∀ b, 0 < q b)
    (z : α × β) :
    (p z.1 * q z.2) * (-Real.log (p z.1 * q z.2))
      = p z.1 * (-Real.log (p z.1)) * q z.2
          + p z.1 * (q z.2 * (-Real.log (q z.2))) := by
  rw [Real.log_mul (ne_of_gt (hp0 _)) (ne_of_gt (hq0 _))]
  ring

theorem shannon_product_entropy_summable
    (p : α → ℝ) (q : β → ℝ)
    (hp0 : ∀ a, 0 < p a) (hq0 : ∀ b, 0 < q b)
    (hp1 : ∀ a, p a ≤ 1) (hq1 : ∀ b, q b ≤ 1)
    (hpS : Summable p) (hqS : Summable q)
    (hpE : Summable (fun a => p a * (-Real.log (p a))))
    (hqE : Summable (fun b => q b * (-Real.log (q b)))) :
    Summable (fun z : α × β =>
      (p z.1 * q z.2) * (-Real.log (p z.1 * q z.2))) := by
  have hpN : ∀ a, 0 ≤ p a * (-Real.log (p a)) := fun a =>
    mul_nonneg (hp0 a).le
      (neg_nonneg.mpr (Real.log_nonpos (hp0 a).le (hp1 a)))
  have hqN : ∀ b, 0 ≤ q b * (-Real.log (q b)) := fun b =>
    mul_nonneg (hq0 b).le
      (neg_nonneg.mpr (Real.log_nonpos (hq0 b).le (hq1 b)))
  have h1 : Summable (fun z : α × β =>
      p z.1 * (-Real.log (p z.1)) * q z.2) :=
    hpE.mul_of_nonneg hqS hpN fun b => (hq0 b).le
  have h2 : Summable (fun z : α × β =>
      p z.1 * (q z.2 * (-Real.log (q z.2)))) :=
    hpS.mul_of_nonneg hqE (fun a => (hp0 a).le) hqN
  exact (h1.add h2).congr fun z =>
    (entropy_summand_split p q hp0 hq0 z).symm

/-- Shannon entropy of an independent product PMF is additive. -/
theorem shannon_product_entropy_add
    (p : α → ℝ) (q : β → ℝ)
    (hp0 : ∀ a, 0 < p a) (hq0 : ∀ b, 0 < q b)
    (hp1 : ∀ a, p a ≤ 1) (hq1 : ∀ b, q b ≤ 1)
    (hpS : Summable p) (hqS : Summable q)
    (hpN : (∑' a, p a) = 1) (hqN : (∑' b, q b) = 1)
    (hpE : Summable (fun a => p a * (-Real.log (p a))))
    (hqE : Summable (fun b => q b * (-Real.log (q b)))) :
    (∑' z : α × β,
      (p z.1 * q z.2) * (-Real.log (p z.1 * q z.2)))
      = (∑' a, p a * (-Real.log (p a)))
          + (∑' b, q b * (-Real.log (q b))) := by
  have hpNn : ∀ a, 0 ≤ p a * (-Real.log (p a)) := fun a =>
    mul_nonneg (hp0 a).le
      (neg_nonneg.mpr (Real.log_nonpos (hp0 a).le (hp1 a)))
  have hqNn : ∀ b, 0 ≤ q b * (-Real.log (q b)) := fun b =>
    mul_nonneg (hq0 b).le
      (neg_nonneg.mpr (Real.log_nonpos (hq0 b).le (hq1 b)))
  have h1 : Summable (fun z : α × β =>
      p z.1 * (-Real.log (p z.1)) * q z.2) :=
    hpE.mul_of_nonneg hqS hpNn fun b => (hq0 b).le
  have h2 : Summable (fun z : α × β =>
      p z.1 * (q z.2 * (-Real.log (q z.2)))) :=
    hpS.mul_of_nonneg hqE (fun a => (hp0 a).le) hqNn
  have hsum1 :
      (∑' z : α × β,
        p z.1 * (-Real.log (p z.1)) * q z.2)
        = ∑' a, p a * (-Real.log (p a)) := by
    have h := hpE.tsum_mul_tsum hqS h1
    rw [← h, hqN, mul_one]
  have hsum2 :
      (∑' z : α × β,
        p z.1 * (q z.2 * (-Real.log (q z.2))))
        = ∑' b, q b * (-Real.log (q b)) := by
    have h := hpS.tsum_mul_tsum hqE h2
    rw [← h, hpN, one_mul]
  calc
    (∑' z : α × β,
      (p z.1 * q z.2) * (-Real.log (p z.1 * q z.2)))
        = ∑' z : α × β,
            (p z.1 * (-Real.log (p z.1)) * q z.2
              + p z.1 * (q z.2 * (-Real.log (q z.2)))) :=
          tsum_congr fun z => entropy_summand_split p q hp0 hq0 z
    _ = (∑' z : α × β,
          p z.1 * (-Real.log (p z.1)) * q z.2)
          + (∑' z : α × β,
            p z.1 * (q z.2 * (-Real.log (q z.2)))) :=
          h1.tsum_add h2
    _ = (∑' a, p a * (-Real.log (p a)))
          + (∑' b, q b * (-Real.log (q b))) := by
          rw [hsum1, hsum2]

/-! ## Induction on the number of sites -/
def finProbMass (n : ℕ) (f : Fin n → ℕ) : ℝ :=
  ∏ i : Fin n, probMass (f i)

def finDepthEntropy (n : ℕ) : ℝ :=
  ∑' f : Fin n → ℕ,
    finProbMass n f * (-(Real.log (finProbMass n f)))

theorem finProbMass_pos (n : ℕ) (f : Fin n → ℕ) :
    0 < finProbMass n f :=
  Finset.prod_pos fun i _ => probMass_pos (f i)

def peelEquiv (n : ℕ) :
    (Fin (n + 1) → ℕ) ≃ ℕ × (Fin n → ℕ) :=
  (Fin.consEquiv fun _ : Fin (n + 1) => ℕ).symm

theorem peel_mass (n : ℕ) (z : ℕ × (Fin n → ℕ)) :
    finProbMass (n + 1) ((peelEquiv n).symm z)
      = probMass z.1 * finProbMass n z.2 := by
  cases' z with a g
  change finProbMass (n + 1) (Fin.cons a g) =
    probMass a * finProbMass n g
  unfold finProbMass
  rw [Fin.prod_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

theorem finProbMass_le_one_of_norm (n : ℕ)
    (hSum : Summable (fun f : Fin n → ℕ => finProbMass n f))
    (hNorm : (∑' f : Fin n → ℕ, finProbMass n f) = 1)
    (f : Fin n → ℕ) :
    finProbMass n f ≤ 1 := by
  have h :=
    Summable.le_tsum
      (f := fun g : Fin n → ℕ => finProbMass n g)
      hSum f fun g _ => (finProbMass_pos n g).le
  simpa [hNorm] using h

theorem fin_succ_package (n : ℕ)
    (hSum : Summable (fun f : Fin n → ℕ => finProbMass n f))
    (hNorm : (∑' f : Fin n → ℕ, finProbMass n f) = 1)
    (hEnt : Summable (fun f : Fin n → ℕ =>
      finProbMass n f * (-Real.log (finProbMass n f))))
    (hEntEq : finDepthEntropy n = (n : ℝ) * forcedEntropy) :
    Summable (fun f : Fin (n + 1) → ℕ =>
      finProbMass (n + 1) f) ∧
      (∑' f : Fin (n + 1) → ℕ,
        finProbMass (n + 1) f) = 1 ∧
      Summable (fun f : Fin (n + 1) → ℕ =>
        finProbMass (n + 1) f *
          (-Real.log (finProbMass (n + 1) f))) ∧
      finDepthEntropy (n + 1) =
        ((n + 1 : ℕ) : ℝ) * forcedEntropy := by
  let e := peelEquiv n
  let g : ℕ × (Fin n → ℕ) → ℝ :=
    fun z => probMass z.1 * finProbMass n z.2
  let h : ℕ × (Fin n → ℕ) → ℝ :=
    fun z => g z * (-Real.log (g z))
  have hMassLe : ∀ f : Fin n → ℕ, finProbMass n f ≤ 1 :=
    finProbMass_le_one_of_norm n hSum hNorm
  have hMassEq : ∀ f : Fin (n + 1) → ℕ,
      finProbMass (n + 1) f = g (e f) := by
    intro f
    calc
      finProbMass (n + 1) f
          = finProbMass (n + 1) (e.symm (e f)) := by
            rw [Equiv.symm_apply_apply]
      _ = g (e f) := peel_mass n (e f)
  have hEntEqPt : ∀ f : Fin (n + 1) → ℕ,
      finProbMass (n + 1) f *
        (-Real.log (finProbMass (n + 1) f)) = h (e f) := by
    intro f
    simp [hMassEq f, h, g]
  have hProdSum : Summable g :=
    shannon_product_mass_summable probMass (finProbMass n)
      probMass_summable hSum
      (fun a => (probMass_pos a).le)
      fun x => (finProbMass_pos n x).le
  have hSum' : Summable (fun f : Fin (n + 1) → ℕ =>
      finProbMass (n + 1) f) := by
    have heq : (fun f : Fin (n + 1) → ℕ =>
        finProbMass (n + 1) f) = fun f => g (e f) :=
      funext hMassEq
    rw [heq]
    exact (e.summable_iff (f := g)).2 hProdSum
  have hNorm' : (∑' f : Fin (n + 1) → ℕ,
      finProbMass (n + 1) f) = 1 := by
    have heq : (fun f : Fin (n + 1) → ℕ =>
        finProbMass (n + 1) f) = fun f => g (e f) :=
      funext hMassEq
    rw [heq]
    change ∑' f, g (e f) = 1
    rw [e.tsum_eq (f := g),
      shannon_product_mass_tsum probMass (finProbMass n)
        probMass_summable hSum
        (fun a => (probMass_pos a).le)
        (fun x => (finProbMass_pos n x).le),
      probMass_tsum_one, hNorm, one_mul]
  have hEntProd : Summable h := by
    change Summable fun z : ℕ × (Fin n → ℕ) =>
      (probMass z.1 * finProbMass n z.2) *
        (-Real.log (probMass z.1 * finProbMass n z.2))
    exact shannon_product_entropy_summable
      (p := probMass) (q := finProbMass n)
      probMass_pos (finProbMass_pos n)
      probMass_le_one hMassLe
      probMass_summable hSum
      forcedEntropy_summable hEnt
  have hEnt' : Summable (fun f : Fin (n + 1) → ℕ =>
      finProbMass (n + 1) f *
        (-Real.log (finProbMass (n + 1) f))) := by
    have heq : (fun f : Fin (n + 1) → ℕ =>
        finProbMass (n + 1) f *
          (-Real.log (finProbMass (n + 1) f)))
        = fun f => h (e f) :=
      funext hEntEqPt
    rw [heq]
    exact (e.summable_iff (f := h)).2 hEntProd
  have hEntEq' : finDepthEntropy (n + 1) =
      ((n + 1 : ℕ) : ℝ) * forcedEntropy := by
    unfold finDepthEntropy
    have heq : (fun f : Fin (n + 1) → ℕ =>
        finProbMass (n + 1) f *
          (-Real.log (finProbMass (n + 1) f)))
        = fun f => h (e f) :=
      funext hEntEqPt
    rw [heq]
    change ∑' f, h (e f) = _
    rw [e.tsum_eq (f := h)]
    have hadd :=
      shannon_product_entropy_add
        (p := probMass) (q := finProbMass n)
        probMass_pos (finProbMass_pos n)
        probMass_le_one hMassLe
        probMass_summable hSum
        probMass_tsum_one hNorm
        forcedEntropy_summable hEnt
    have hrewrite :
        (∑' z : ℕ × (Fin n → ℕ), h z) =
          forcedEntropy + finDepthEntropy n := by
      simpa [forcedEntropy, finDepthEntropy, h, g] using hadd
    rw [hrewrite, hEntEq]
    push_cast
    ring
  exact ⟨hSum', hNorm', hEnt', hEntEq'⟩

/-- Summability, normalization, entropy summability, and entropy additivity
for an arbitrary finite product of independent copies of the geometric law. -/
structure FinDepthEntropyPackage (n : ℕ) : Prop where
  mass_summable :
    Summable (fun f : Fin n → ℕ => finProbMass n f)
  mass_normalized :
    (∑' f : Fin n → ℕ, finProbMass n f) = 1
  entropy_summable :
    Summable (fun f : Fin n → ℕ =>
      finProbMass n f * (-Real.log (finProbMass n f)))
  entropy_additive :
    finDepthEntropy n = (n : ℝ) * forcedEntropy

theorem finProbMass_zero (f : Fin 0 → ℕ) :
    finProbMass 0 f = 1 := by
  simp [finProbMass]

/-- Empty-product base: one history of mass one and entropy zero. -/
theorem fin_zero_general_package :
    FinDepthEntropyPackage 0 := by
  have hMass : ∀ f : Fin 0 → ℕ, finProbMass 0 f = 1 :=
    finProbMass_zero
  have hEntPt : ∀ f : Fin 0 → ℕ,
      finProbMass 0 f * (-Real.log (finProbMass 0 f)) = 0 := by
    intro f
    rw [hMass, Real.log_one, neg_zero, mul_zero]
  have hMassEq :
      (fun f : Fin 0 → ℕ => finProbMass 0 f)
        = fun _ => (1 : ℝ) :=
    funext hMass
  have hEntEq :
      (fun f : Fin 0 → ℕ =>
        finProbMass 0 f * (-Real.log (finProbMass 0 f)))
        = fun _ => (0 : ℝ) :=
    funext hEntPt
  constructor
  · rw [hMassEq]
    exact Summable.of_finite
  · rw [hMassEq]
    simp [tsum_fintype]
  · rw [hEntEq]
    exact Summable.of_finite
  · unfold finDepthEntropy
    rw [hEntEq]
    simp [tsum_fintype]

theorem fin_general_package_succ (n : ℕ)
    (h : FinDepthEntropyPackage n) :
    FinDepthEntropyPackage (n + 1) := by
  have hs := fin_succ_package n
    h.mass_summable h.mass_normalized
    h.entropy_summable h.entropy_additive
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩

/-- The normalized iid product and its additive entropy theorem hold for
every finite event count, including the empty product at zero. -/
theorem fin_general_package_all :
    ∀ n : ℕ, FinDepthEntropyPackage n := by
  intro n
  induction n with
  | zero => exact fin_zero_general_package
  | succ n ih =>
      simpa [Nat.succ_eq_add_one] using
        fin_general_package_succ n ih

/-- Shannon entropy of the `n`-fold independent depth product, including
the empty product at `n = 0`. -/
theorem finDepthEntropy_eq_mul (n : ℕ) :
    finDepthEntropy n = (n : ℝ) * forcedEntropy :=
  (fin_general_package_all n).entropy_additive

end

end RecognitionPhysics.Physics.Standalone

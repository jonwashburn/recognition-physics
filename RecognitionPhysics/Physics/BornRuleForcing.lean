import Mathlib
import RecognitionPhysics.Cost.Jcost
import RecognitionPhysics.Spectral.DFT8
import RecognitionPhysics.Physics.BornRule

/-!
# Calibration-free Born forcing, premise independence, J-cost Gibbs bridge, and DFT-8 Parseval

This module extends `RecognitionPhysics.Physics.BornRule` in four directions:

1. **Calibration-free Born uniqueness from local ledger reads**
   (`born_rule_from_ledger_primitives`, `two_register_born_from_ledger_primitives`):
   On `Signal8 := Fin 8 → ℂ`, five elementary probability and register laws
   (1: register-local modulus response with a single shared `g` across registers;
   2: sector additivity over singletons; 3: total normalization on normalized
   states; 4: zero read on empty registers; and 5: singleton nonnegativity)
   force `μ ψ S = ∑ k ∈ S, ‖ψ k‖²` for every normalized `ψ`, with no two-branch
   `cos² θ` calibration input and no continuity assumption. The scalar core is
   `unitInterval_additive_nonneg_identity`, proving that every nonnegative
   locally additive function on `[0, 1]` fixing `0` and `1` is the identity.

2. **Complete independence of every premise** (five non-Born countermodels:
   four explicit closed-form constructions and one via a `ℚ`-linear extension):
   * `register_locality_load_bearing`: `contextualMeasure` obeys ledger sector
     additivity and the three probability laws, yet disagrees with Born at
     `hybridWitness` (`BornRule.lean` separately proves its two-branch
     calibration and the `2/3` vs `1/2` evaluation).
   * `ledger_read_load_bearing`: `nonLedgerMeasure` obeys register locality,
     normalization, nonnegativity, and null silence, yet disagrees on `{0, 1}`
     at `basisZero`.
   * `normalization_load_bearing`: `zeroMeasure` obeys all other laws, yet
     disagrees at `basisZero`.
   * `null_register_silence_load_bearing`: `affineMeasure` (`r²/2 + 1/16`)
     obeys additivity, register locality, normalization, and nonnegativity,
     yet assigns `1/16` to an empty register.
   * `nonnegativity_load_bearing`: a `ℚ`-linear functional `A : ℝ →ₗ[ℚ] ℝ`
     obtained by extension with `A 1 = 0` and `A (√2) = 1` yields
     `pathologicalMeasure A` (`r² - 2 A(r²)`), obeying additivity, register
     locality, normalization, and null silence, yet negative on a normalized
     state and distinct from Born.

3. **Symmetric `Jcost` `C = 2A` two-branch Gibbs bridge**
   (`kernel_match_pointwise`, `measurement_bridge_C_eq_2A`,
   `weight_equals_born_sin`, `weight_equals_born_cos`, `gibbsCosProb_eq`,
   `gibbsSinProb_eq`, `gibbs_normalization_forces_exponent_two`,
   `modeLocal_born_unique_from_jcost_gibbs`):
   For the explicit positive rate profile `recognitionProfile ϑ` defined to
   solve `Jcost (recognitionProfile ϑ) = 2 cot ϑ`, integrating `Jcost` along
   the angle interval `[θ, π/2]` evaluates to `C_sin = -2 log(sin θ)` and
   `exp(-C_sin) = sin² θ`, while integrating the exact same `Jcost` path-action
   functional on the complementary rotation `[π/2 - θ, π/2]` evaluates to
   `C_cos = -2 log(cos θ)` and `exp(-C_cos) = cos² θ`. Moreover,
   `gibbs_normalization_forces_exponent_two` proves that `c = 2` is the unique
   real exponent for which complementary weights `sin θ ^ c` and `cos θ ^ c`
   sum to `1` on `(0, π/2)`. Finally, `modeLocal_born_unique_from_jcost_gibbs`
   restates the two-branch calibration hypothesis of `BornRule.modeLocal_born_unique`
   as agreement of `μ` with `gibbsCosProb` on two-branch signals; that
   identification remains an explicit hypothesis (`hcal`) in Section 3
   (contrast Section 1, which requires no two-branch calibration).

4. **DFT-8 Parseval preservation**
   (`dft8_preserves_norm_sq`, `dft8_preserves_normalized`,
   `dft8_preserves_sector_total`):
   Unitarity of the 8-point discrete Fourier transform preserves squared-norm
   totals and therefore preserves normalization and total Born weight.
-/

set_option autoImplicit false

namespace RecognitionPhysics.Physics.BornRuleForcing

open scoped BigOperators
open Real Complex
open RecognitionPhysics.Cost
open RecognitionPhysics.Spectral
open RecognitionPhysics.Physics.BornRule

noncomputable section

/-! ## 1. Calibration-free Born forcing from local ledger reads -/

/-- A sector read is the sum of its individual singleton register reads. -/
structure LedgerReadWitness
    (μ : Signal8 → Finset (Fin 8) → ℝ) : Prop where
  eq_sum_singletons :
    ∀ ψ S, μ ψ S = ∑ k ∈ S, μ ψ {k}

/-- Every register shares one response function reading only its own modulus. -/
structure RegisterLocalWitness
    (μ : Signal8 → Finset (Fin 8) → ℝ) where
  g : ℝ → ℝ
  singleton_eq : ∀ ψ k, μ ψ {k} = g ‖ψ k‖

/-- Probability-level ledger laws stated directly on `μ`. -/
structure ProbabilityLedgerLaws
    (μ : Signal8 → Finset (Fin 8) → ℝ) : Prop where
  total : ∀ ψ, IsNormalized ψ → μ ψ Finset.univ = 1
  singleton_nonneg :
    ∀ ψ, IsNormalized ψ → ∀ k, 0 ≤ μ ψ {k}
  null_register_silent :
    ∀ ψ, IsNormalized ψ → ∀ k, ψ k = 0 → μ ψ {k} = 0

/-- Ledger additivity and a shared register response assemble `ModeLocalWitness`. -/
def modeLocal_of_ledger_register
    {μ : Signal8 → Finset (Fin 8) → ℝ}
    (L : LedgerReadWitness μ) (R : RegisterLocalWitness μ) :
    ModeLocalWitness μ where
  g := R.g
  eq := by
    intro ψ S
    rw [L.eq_sum_singletons]
    exact Finset.sum_congr rfl (fun k _ => R.singleton_eq ψ k)

/-- Finite disjoint additivity entails `LedgerReadWitness`. -/
theorem ledgerRead_of_additive
    {μ : Signal8 → Finset (Fin 8) → ℝ}
    (hadd : ∀ ψ S T, Disjoint S T →
      μ ψ (S ∪ T) = μ ψ S + μ ψ T) :
    LedgerReadWitness μ := by
  refine ⟨?_⟩
  intro ψ S
  have hzero : μ ψ ∅ = 0 := by
    have h := hadd ψ ∅ ∅ (by simp)
    simp only [Finset.union_empty] at h
    linarith
  induction S using Finset.induction_on with
  | empty => simp [hzero]
  | @insert a S ha ih =>
      have hdisj : Disjoint ({a} : Finset (Fin 8)) S := by
        simpa [Finset.disjoint_left] using ha
      rw [← Finset.singleton_union, hadd ψ {a} S hdisj, ih]
      simp [ha]

/-- Scalar rigidity on `[0, 1]`: a nonnegative locally additive function fixing
`0` and `1` is the identity on `[0, 1]`. -/
theorem unitInterval_additive_nonneg_identity
    (f : ℝ → ℝ)
    (hzero : f 0 = 0)
    (hone : f 1 = 1)
    (hadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 1 →
      f (x + y) = f x + f y)
    (hnonneg : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ f x) :
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 → f x = x := by
  have hmono : ∀ ⦃x y : ℝ⦄, 0 ≤ x → y ≤ 1 → x ≤ y → f x ≤ f y := by
    intro x y hx hy hxy
    have hdiff0 : 0 ≤ y - x := sub_nonneg.mpr hxy
    have hdecomp : x + (y - x) = y := by ring
    have hfdiff : 0 ≤ f (y - x) := hnonneg _ hdiff0 (by linarith)
    have ha := hadd x (y - x) hx hdiff0 (by linarith)
    rw [hdecomp] at ha
    linarith
  have h_nmul : ∀ (n : ℕ) (x : ℝ), 0 ≤ x → (n : ℝ) * x ≤ 1 →
      f ((n : ℝ) * x) = (n : ℝ) * f x := by
    intro n
    induction n with
    | zero =>
        intro x _ _
        simp [hzero]
    | succ n ih =>
        intro x hx hle
        have hncast : (n : ℝ) ≤ (n + 1 : ℕ) := by
          exact_mod_cast Nat.le_succ n
        have hnle : (n : ℝ) * x ≤ 1 :=
          (mul_le_mul_of_nonneg_right hncast hx).trans hle
        have hn0 : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg _) hx
        have hsumle : (n : ℝ) * x + x ≤ 1 := by
          simpa [Nat.cast_succ, add_mul] using hle
        have ha := hadd ((n : ℝ) * x) x hn0 hx hsumle
        rw [ih x hx hnle] at ha
        simpa [Nat.cast_succ, add_mul] using ha
  have h_ratio : ∀ (m n : ℕ), 0 < n → m ≤ n →
      f ((m : ℝ) / n) = (m : ℝ) / n := by
    intro m n hn hm
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hx0 : 0 ≤ (1 : ℝ) / n := by positivity
    have hninv : (n : ℝ) * ((1 : ℝ) / n) = 1 := by field_simp
    have hn_eval := h_nmul n ((1 : ℝ) / n) hx0 (by rw [hninv])
    rw [hninv, hone] at hn_eval
    have hfinv : f ((1 : ℝ) / n) = (1 : ℝ) / n := by
      apply mul_left_cancel₀ hnR
      exact hn_eval.symm.trans hninv.symm
    have hmle : (m : ℝ) * ((1 : ℝ) / n) ≤ 1 := by
      calc
        (m : ℝ) * ((1 : ℝ) / n) ≤ (n : ℝ) * ((1 : ℝ) / n) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hx0
        _ = 1 := hninv
    have hm_eval := h_nmul m ((1 : ℝ) / n) hx0 hmle
    rw [hfinv] at hm_eval
    convert hm_eval using 1 <;> field_simp
  have h_rat : ∀ q : ℚ, 0 ≤ q → q ≤ 1 → f (q : ℝ) = (q : ℝ) := by
    intro q hq0 hq1
    let m : ℕ := q.num.toNat
    let n : ℕ := q.den
    have hn : 0 < n := q.den_pos
    have hnum0 : 0 ≤ q.num := Rat.num_nonneg.mpr hq0
    have hnum : (m : ℤ) = q.num := by
      simpa [m] using Int.toNat_of_nonneg hnum0
    have hrepr : (q : ℝ) = (m : ℝ) / n := by
      rw [Rat.cast_def]
      norm_num [n, ← hnum]
    have hm : m ≤ n := by
      have hdiv : (m : ℝ) / n ≤ 1 := by
        rw [← hrepr]
        exact_mod_cast hq1
      have hmR : (m : ℝ) ≤ n := (div_le_one (by positivity)).mp hdiv
      exact_mod_cast hmR
    rw [hrepr]
    exact h_ratio m n hn hm
  intro x hx hx1
  rcases hx.eq_or_lt with hxeq | hxpos
  · simpa [← hxeq] using hzero
  rcases hx1.eq_or_lt with hxeq | hxlt1
  · simpa [hxeq] using hone
  apply le_antisymm
  · by_contra hnot
    have hlt : x < f x := lt_of_not_ge hnot
    have hxmin : x < min (f x) 1 := lt_min hlt hxlt1
    obtain ⟨q : ℚ, hxq, hqmin⟩ := exists_rat_btwn hxmin
    have hq0 : 0 ≤ q := by exact_mod_cast hx.trans hxq.le
    have hq1 : q ≤ 1 := by
      exact_mod_cast hqmin.le.trans (min_le_right _ _)
    have hfxq : f x ≤ f (q : ℝ) :=
      hmono hx (by exact_mod_cast hq1) hxq.le
    rw [h_rat q hq0 hq1] at hfxq
    linarith [hqmin.trans_le (min_le_left _ _)]
  · by_contra hnot
    have hlt : f x < x := lt_of_not_ge hnot
    have hmaxx : max (f x) 0 < x := max_lt hlt hxpos
    obtain ⟨q : ℚ, hmaxq, hqx⟩ := exists_rat_btwn hmaxx
    have hq0 : 0 ≤ q := by
      exact_mod_cast (le_max_right (f x) 0).trans hmaxq.le
    have hq1 : q ≤ 1 := by exact_mod_cast hqx.le.trans hx1
    have hqfx : f (q : ℝ) ≤ f x :=
      hmono (by exact_mod_cast hq0) hx1 hqx.le
    rw [h_rat q hq0 hq1] at hqfx
    linarith [lt_of_le_of_lt (le_max_left (f x) 0) hmaxq]

/-! ### Test signals for the frame equation -/

/-- Single-mode basis signal supported on register `0`. -/
def basisZero : Signal8 := fun k => if k = (0 : Fin 8) then 1 else 0

/-- Two-register load signal with squared moduli `x` and `1 - x`. -/
def pairLoadSignal (x : ℝ) : Signal8 := fun k =>
  if k = (0 : Fin 8) then Complex.ofReal (Real.sqrt x)
  else if k = (1 : Fin 8) then Complex.ofReal (Real.sqrt (1 - x))
  else 0

/-- Three-register load signal with squared moduli `x`, `y`, and `1 - x - y`. -/
def tripleLoadSignal (x y : ℝ) : Signal8 := fun k =>
  if k = (0 : Fin 8) then Complex.ofReal (Real.sqrt x)
  else if k = (1 : Fin 8) then Complex.ofReal (Real.sqrt y)
  else if k = (2 : Fin 8) then Complex.ofReal (Real.sqrt (1 - x - y))
  else 0

theorem basisZero_normalized : IsNormalized basisZero := by
  have h1 : (1 : Fin 8) ≠ 0 := by decide
  have h2 : (2 : Fin 8) ≠ 0 := by decide
  have h3 : (3 : Fin 8) ≠ 0 := by decide
  have h4 : (4 : Fin 8) ≠ 0 := by decide
  have h5 : (5 : Fin 8) ≠ 0 := by decide
  have h6 : (6 : Fin 8) ≠ 0 := by decide
  have h7 : (7 : Fin 8) ≠ 0 := by decide
  norm_num [IsNormalized, basisZero, Fin.sum_univ_eight,
    h1, h2, h3, h4, h5, h6, h7]

theorem pairLoadSignal_normalized (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    IsNormalized (pairLoadSignal x) := by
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
  simp only [IsNormalized, pairLoadSignal, Fin.sum_univ_eight,
    ite_true, h1, ite_false, h2, h21, h3, h31, h4, h41,
    h5, h51, h6, h61, h7, h71, norm_zero]
  rw [Complex.norm_of_nonneg (Real.sqrt_nonneg x),
    Complex.norm_of_nonneg (Real.sqrt_nonneg (1 - x)),
    Real.sq_sqrt hx0, Real.sq_sqrt (sub_nonneg.mpr hx1)]
  ring

theorem tripleLoadSignal_normalized (x y : ℝ)
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hxy : x + y ≤ 1) :
    IsNormalized (tripleLoadSignal x y) := by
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
  simp only [IsNormalized, tripleLoadSignal, Fin.sum_univ_eight,
    ite_true, h1, ite_false, h2, h21, h3, h31, h32,
    h4, h41, h42, h5, h51, h52, h6, h61, h62,
    h7, h71, h72, norm_zero]
  rw [Complex.norm_of_nonneg (Real.sqrt_nonneg x),
    Complex.norm_of_nonneg (Real.sqrt_nonneg y),
    Complex.norm_of_nonneg (Real.sqrt_nonneg (1 - x - y)),
    Real.sq_sqrt hx0, Real.sq_sqrt hy0,
    Real.sq_sqrt (by linarith)]
  ring

/-- Frame normalization, null silence, and nonnegativity force any shared local
register response to be `r ↦ r ^ 2` on `[0, 1]`. -/
theorem register_response_forced_square
    (g : ℝ → ℝ)
    (hframe : ∀ ψ : Signal8, IsNormalized ψ →
      ∑ k : Fin 8, g ‖ψ k‖ = 1)
    (hnull : g 0 = 0)
    (hnonneg : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → 0 ≤ g r) :
    ∀ r : ℝ, 0 ≤ r → r ≤ 1 → g r = r ^ 2 := by
  let f : ℝ → ℝ := fun x => g (Real.sqrt x)
  have hf0 : f 0 = 0 := by simp [f, hnull]
  have hf1 : f 1 = 1 := by
    have hb := hframe basisZero basisZero_normalized
    have h1 : (1 : Fin 8) ≠ 0 := by decide
    have h2 : (2 : Fin 8) ≠ 0 := by decide
    have h3 : (3 : Fin 8) ≠ 0 := by decide
    have h4 : (4 : Fin 8) ≠ 0 := by decide
    have h5 : (5 : Fin 8) ≠ 0 := by decide
    have h6 : (6 : Fin 8) ≠ 0 := by decide
    have h7 : (7 : Fin 8) ≠ 0 := by decide
    simp [basisZero, Fin.sum_univ_eight, h1, h2, h3, h4, h5, h6, h7,
      hnull] at hb
    simpa [f] using hb
  have hfadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 1 →
      f (x + y) = f x + f y := by
    intro x y hx hy hxy
    have hp := hframe (pairLoadSignal (x + y))
      (pairLoadSignal_normalized (x + y) (add_nonneg hx hy) hxy)
    have ht := hframe (tripleLoadSignal x y)
      (tripleLoadSignal_normalized x y hx hy hxy)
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
    simp [pairLoadSignal, tripleLoadSignal, Fin.sum_univ_eight,
      h1, h2, h21, h3, h31, h32, h4, h41, h42,
      h5, h51, h52, h6, h61, h62, h7, h71, h72, hnull,
      abs_of_nonneg (Real.sqrt_nonneg _)] at hp ht
    have htail : 1 - (x + y) = 1 - x - y := by ring
    rw [htail] at hp
    dsimp [f]
    linarith
  have hfnonneg : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ f x := by
    intro x _ hx1
    exact hnonneg (Real.sqrt x) (Real.sqrt_nonneg x) (Real.sqrt_le_one.mpr hx1)
  have hf := unitInterval_additive_nonneg_identity f hf0 hf1 hfadd hfnonneg
  intro r hr0 hr1
  have hr2_0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_1 : r ^ 2 ≤ 1 := by nlinarith
  have h := hf (r ^ 2) hr2_0 hr2_1
  dsimp [f] at h
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hr0] at h
  exact h

private theorem norm_le_one_of_normalized (ψ : Signal8) (hψ : IsNormalized ψ)
    (k : Fin 8) : ‖ψ k‖ ≤ 1 := by
  have hsingle :
      ‖ψ k‖ ^ 2 ≤ ∑ j : Fin 8, ‖ψ j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖ψ j‖) (Finset.mem_univ k)
  rw [hψ] at hsingle
  nlinarith [norm_nonneg (ψ k)]

/-- Calibration-free Born uniqueness: ledger additivity, shared register
locality, normalization, nonnegativity, and null-register silence force the
squared-amplitude Born rule on every sector of every normalized signal. -/
theorem born_rule_from_ledger_primitives
    (μ : Signal8 → Finset (Fin 8) → ℝ)
    (L : LedgerReadWitness μ)
    (R : RegisterLocalWitness μ)
    (P : ProbabilityLedgerLaws μ) :
    ∀ ψ, IsNormalized ψ → ∀ S, μ ψ S = sectorMeasure ψ S := by
  have hframe : ∀ ψ : Signal8, IsNormalized ψ →
      ∑ k : Fin 8, R.g ‖ψ k‖ = 1 := by
    intro ψ hψ
    calc
      ∑ k : Fin 8, R.g ‖ψ k‖ = ∑ k : Fin 8, μ ψ {k} := by
        apply Finset.sum_congr rfl
        intro k _
        exact (R.singleton_eq ψ k).symm
      _ = μ ψ Finset.univ := (L.eq_sum_singletons ψ Finset.univ).symm
      _ = 1 := P.total ψ hψ
  have hg0 : R.g 0 = 0 := by
    have hsilent := P.null_register_silent basisZero basisZero_normalized
      (1 : Fin 8) (by simp [basisZero])
    rw [R.singleton_eq] at hsilent
    simpa [basisZero] using hsilent
  have hgnonneg : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → 0 ≤ R.g r := by
    intro r hr0 hr1
    have hr2_0 : 0 ≤ r ^ 2 := sq_nonneg r
    have hr2_1 : r ^ 2 ≤ 1 := by nlinarith
    have h := P.singleton_nonneg (pairLoadSignal (r ^ 2))
      (pairLoadSignal_normalized (r ^ 2) hr2_0 hr2_1) (0 : Fin 8)
    rw [R.singleton_eq] at h
    simpa [pairLoadSignal, Real.sqrt_sq_eq_abs, abs_of_nonneg hr0] using h
  have hg := register_response_forced_square R.g hframe hg0 hgnonneg
  intro ψ hψ S
  rw [L.eq_sum_singletons]
  unfold sectorMeasure
  apply Finset.sum_congr rfl
  intro k _
  rw [R.singleton_eq, hg ‖ψ k‖ (norm_nonneg _) (norm_le_one_of_normalized ψ hψ k)]

/-- For any normalized signal supported on registers `0` and `1`, the branch
angle `θ = arcsin ‖ψ 1‖` is recovered from the state and gives `cos² θ` and
`sin² θ` directly from the ledger laws. -/
theorem two_register_born_from_ledger_primitives
    (μ : Signal8 → Finset (Fin 8) → ℝ)
    (L : LedgerReadWitness μ)
    (R : RegisterLocalWitness μ)
    (P : ProbabilityLedgerLaws μ)
    (ψ : Signal8)
    (hψ : IsNormalized ψ)
    (hsupport : ∀ k : Fin 8, k ≠ 0 → k ≠ 1 → ψ k = 0) :
    let θ := Real.arcsin ‖ψ 1‖
    μ ψ {0} = (Real.cos θ) ^ 2 ∧ μ ψ {1} = (Real.sin θ) ^ 2 := by
  let θ := Real.arcsin ‖ψ 1‖
  have hborn := born_rule_from_ledger_primitives μ L R P ψ hψ
  have hnorm1_nonneg : 0 ≤ ‖ψ 1‖ := norm_nonneg _
  have hnorm1_le : ‖ψ 1‖ ≤ 1 := norm_le_one_of_normalized ψ hψ 1
  have hsin : Real.sin θ = ‖ψ 1‖ := by
    dsimp [θ]
    exact Real.sin_arcsin (by linarith) hnorm1_le
  have hsum : ‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 = 1 := by
    unfold IsNormalized at hψ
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
    simpa [Fin.sum_univ_eight, hsupport 2 h2 h21, hsupport 3 h3 h31,
      hsupport 4 h4 h41, hsupport 5 h5 h51,
      hsupport 6 h6 h61, hsupport 7 h7 h71] using hψ
  have hcos : ‖ψ 0‖ ^ 2 = (Real.cos θ) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  constructor
  · rw [hborn {0}, sectorMeasure_singleton, hcos]
  · rw [hborn {1}, sectorMeasure_singleton, hsin]

/-! ## 2. Complete premise-independence counterexample suite -/

theorem contextual_has_ledger_read : LedgerReadWitness contextualMeasure :=
  ledgerRead_of_additive contextualMeasure_additive

theorem contextual_probability_laws : ProbabilityLedgerLaws contextualMeasure := by
  refine ⟨contextualMeasure_total, ?_, ?_⟩
  · intro ψ _ k
    unfold contextualMeasure
    split_ifs
    · exact sectorMeasure_nonneg ψ {k}
    · simp only [Finset.sum_singleton]
      exact div_nonneg (pow_nonneg (norm_nonneg _) 4)
        (Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) 4)
  · intro ψ _ k hk
    unfold contextualMeasure
    split_ifs <;> simp [sectorMeasure, hk]

/-- Premise 1 (register locality) is load-bearing. -/
theorem register_locality_load_bearing :
    LedgerReadWitness contextualMeasure ∧
    ProbabilityLedgerLaws contextualMeasure ∧
    contextualMeasure hybridWitness {0} ≠ sectorMeasure hybridWitness {0} ∧
    (RegisterLocalWitness contextualMeasure → False) := by
  refine ⟨contextual_has_ledger_read, contextual_probability_laws,
    contextualMeasure_ne_born, ?_⟩
  intro R
  exact contextualMeasure_not_modeLocal
    (modeLocal_of_ledger_register contextual_has_ledger_read R)

/-- Non-additive competitor agreeing with Born on singletons and (for normalized
signals) on `Finset.univ`, but returning `0` on proper multi-mode sectors. -/
def nonLedgerMeasure (ψ : Signal8) (S : Finset (Fin 8)) : ℝ :=
  if S = Finset.univ then 1
  else if S.card = 1 then sectorMeasure ψ S
  else 0

def nonLedger_registerLocal : RegisterLocalWitness nonLedgerMeasure where
  g := fun r => r ^ 2
  singleton_eq := by
    intro ψ k
    simp [nonLedgerMeasure, sectorMeasure]

theorem nonLedger_probability_laws : ProbabilityLedgerLaws nonLedgerMeasure := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _
    simp [nonLedgerMeasure]
  · intro ψ _ k
    simp [nonLedgerMeasure, sectorMeasure]
  · intro ψ _ k hk
    simp [nonLedgerMeasure, sectorMeasure, hk]

/-- Premise 2 (ledger sector additivity) is load-bearing. -/
theorem ledger_read_load_bearing :
    Nonempty (RegisterLocalWitness nonLedgerMeasure) ∧
    ProbabilityLedgerLaws nonLedgerMeasure ∧
    nonLedgerMeasure basisZero {0, 1} ≠ sectorMeasure basisZero {0, 1} ∧
    (LedgerReadWitness nonLedgerMeasure → False) := by
  refine ⟨⟨nonLedger_registerLocal⟩, nonLedger_probability_laws, ?_, ?_⟩
  · have hnot : ({0, 1} : Finset (Fin 8)) ≠ Finset.univ := by decide
    norm_num [nonLedgerMeasure, hnot, sectorMeasure, basisZero]
  · intro L
    have hnot : ({0, 1} : Finset (Fin 8)) ≠ Finset.univ := by decide
    have h := L.eq_sum_singletons basisZero ({0, 1} : Finset (Fin 8))
    norm_num [nonLedgerMeasure, hnot, sectorMeasure, basisZero] at h

/-- Identically zero local ledger measure. -/
def zeroMeasure (_ψ : Signal8) (_S : Finset (Fin 8)) : ℝ := 0

def zero_registerLocal : RegisterLocalWitness zeroMeasure where
  g := fun _ => 0
  singleton_eq := by simp [zeroMeasure]

/-- Premise 3 (total normalization) is load-bearing. -/
theorem normalization_load_bearing :
    LedgerReadWitness zeroMeasure ∧
    Nonempty (RegisterLocalWitness zeroMeasure) ∧
    (∀ ψ, IsNormalized ψ → ∀ k, 0 ≤ zeroMeasure ψ {k}) ∧
    (∀ ψ, IsNormalized ψ → ∀ k, ψ k = 0 → zeroMeasure ψ {k} = 0) ∧
    zeroMeasure basisZero {0} ≠ sectorMeasure basisZero {0} ∧
    ¬ (∀ ψ, IsNormalized ψ → zeroMeasure ψ Finset.univ = 1) := by
  refine ⟨⟨by simp [zeroMeasure]⟩, ⟨zero_registerLocal⟩,
    by simp [zeroMeasure], by simp [zeroMeasure], ?_, ?_⟩
  · norm_num [zeroMeasure, sectorMeasure, basisZero]
  · intro h
    have := h basisZero basisZero_normalized
    norm_num [zeroMeasure] at this

/-- Affine per-register weight `r² / 2 + 1 / 16` whose constant offset sums to
`1/2` over eight registers. -/
def affineWeight (r : ℝ) : ℝ := r ^ 2 / 2 + 1 / 16

def affineMeasure (ψ : Signal8) (S : Finset (Fin 8)) : ℝ :=
  ∑ k ∈ S, affineWeight ‖ψ k‖

def affine_registerLocal : RegisterLocalWitness affineMeasure where
  g := affineWeight
  singleton_eq := by simp [affineMeasure]

theorem affine_ledgerRead : LedgerReadWitness affineMeasure := by
  refine ⟨?_⟩
  intro ψ S
  simp [affineMeasure]

theorem affine_total (ψ : Signal8) (hψ : IsNormalized ψ) :
    affineMeasure ψ Finset.univ = 1 := by
  unfold affineMeasure affineWeight
  rw [Finset.sum_add_distrib, ← Finset.sum_div, hψ]
  norm_num

theorem affine_singleton_nonneg (ψ : Signal8) (k : Fin 8) :
    0 ≤ affineMeasure ψ {k} := by
  simp [affineMeasure, affineWeight]
  positivity

/-- Premise 4 (null-register silence) is load-bearing. -/
theorem null_register_silence_load_bearing :
    LedgerReadWitness affineMeasure ∧
    Nonempty (RegisterLocalWitness affineMeasure) ∧
    (∀ ψ, IsNormalized ψ → affineMeasure ψ Finset.univ = 1) ∧
    (∀ ψ, IsNormalized ψ → ∀ k, 0 ≤ affineMeasure ψ {k}) ∧
    affineMeasure basisZero {1} ≠ sectorMeasure basisZero {1} ∧
    ¬ (∀ ψ, IsNormalized ψ → ∀ k, ψ k = 0 → affineMeasure ψ {k} = 0) := by
  refine ⟨affine_ledgerRead, ⟨affine_registerLocal⟩, affine_total,
    fun ψ _ k => affine_singleton_nonneg ψ k, ?_, ?_⟩
  · norm_num [affineMeasure, affineWeight, sectorMeasure, basisZero]
  · intro h
    have hz : basisZero (1 : Fin 8) = 0 := by simp [basisZero]
    have := h basisZero basisZero_normalized 1 hz
    norm_num [affineMeasure, affineWeight, basisZero] at this

/-- The `ℚ`-span of `1` inside `ℝ`. -/
def rationalLine : Submodule ℚ ℝ := Submodule.span ℚ {1}

theorem sqrtTwo_not_mem_rationalLine : Real.sqrt 2 ∉ rationalLine := by
  rw [rationalLine, Submodule.mem_span_singleton]
  rintro ⟨q, hq⟩
  have heq : Real.sqrt 2 = (q : ℝ) := by simpa using hq.symm
  exact irrational_sqrt_two.ne_rat q heq

/-- Existence of a `ℚ`-linear functional on `ℝ` vanishing on `1` and sending
`√2` to `1`. -/
theorem exists_wildMap : ∃ A : ℝ →ₗ[ℚ] ℝ, A 1 = 0 ∧ A (Real.sqrt 2) = 1 := by
  let f : rationalLine →ₗ[ℚ] ℝ := 0
  rcases LinearMap.exists_extend_of_notMem f sqrtTwo_not_mem_rationalLine 1 with
    ⟨A, hAext, hAsqrt⟩
  refine ⟨A, ?_, hAsqrt⟩
  have h1mem : (1 : ℝ) ∈ rationalLine := Submodule.subset_span (by simp)
  have h := LinearMap.congr_fun hAext ⟨1, h1mem⟩
  simpa [f] using h

def pathologicalWeight (A : ℝ →ₗ[ℚ] ℝ) (r : ℝ) : ℝ :=
  r ^ 2 - 2 * A (r ^ 2)

def pathologicalMeasure (A : ℝ →ₗ[ℚ] ℝ)
    (ψ : Signal8) (S : Finset (Fin 8)) : ℝ :=
  ∑ k ∈ S, pathologicalWeight A ‖ψ k‖

def pathological_registerLocal (A : ℝ →ₗ[ℚ] ℝ) :
    RegisterLocalWitness (pathologicalMeasure A) where
  g := pathologicalWeight A
  singleton_eq := by simp [pathologicalMeasure]

theorem pathological_ledgerRead (A : ℝ →ₗ[ℚ] ℝ) :
    LedgerReadWitness (pathologicalMeasure A) := by
  refine ⟨?_⟩
  intro ψ S
  simp [pathologicalMeasure]

theorem pathological_total (A : ℝ →ₗ[ℚ] ℝ) (hA1 : A 1 = 0)
    (ψ : Signal8) (hψ : IsNormalized ψ) :
    pathologicalMeasure A ψ Finset.univ = 1 := by
  unfold pathologicalMeasure pathologicalWeight
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← map_sum, hψ, hA1]
  norm_num

theorem pathological_null (A : ℝ →ₗ[ℚ] ℝ)
    (ψ : Signal8) (k : Fin 8) (hk : ψ k = 0) :
    pathologicalMeasure A ψ {k} = 0 := by
  simp [pathologicalMeasure, pathologicalWeight, hk]

def wildX : ℝ := Real.sqrt 2 / 2

theorem wildX_pos : 0 < wildX := by
  unfold wildX
  positivity

theorem wildX_lt_one : wildX < 1 := by
  unfold wildX
  have hsqrt : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  linarith

theorem wildMap_wildX (A : ℝ →ₗ[ℚ] ℝ)
    (hAsqrt : A (Real.sqrt 2) = 1) : A wildX = 1 / 2 := by
  have hx : wildX = (1 / 2 : ℚ) • Real.sqrt 2 := by
    rw [Rat.smul_def]
    norm_num [wildX]
    ring
  calc
    A wildX = A ((1 / 2 : ℚ) • Real.sqrt 2) := by rw [hx]
    _ = (1 / 2 : ℚ) • A (Real.sqrt 2) := A.map_smul _ _
    _ = 1 / 2 := by rw [hAsqrt, Rat.smul_def]; norm_num

theorem pathological_negative (A : ℝ →ₗ[ℚ] ℝ)
    (hAsqrt : A (Real.sqrt 2) = 1) :
    pathologicalMeasure A (pairLoadSignal wildX) {0} < 0 := by
  have hx0 := wildX_pos.le
  have hAx := wildMap_wildX A hAsqrt
  have hsqrt_sq : (Real.sqrt wildX) ^ 2 = wildX := Real.sq_sqrt hx0
  simp only [pathologicalMeasure, Finset.sum_singleton, pathologicalWeight,
    pairLoadSignal, ite_true]
  rw [Complex.norm_of_nonneg (Real.sqrt_nonneg wildX), hsqrt_sq, hAx]
  linarith [wildX_lt_one]

/-- Premise 5 (singleton nonnegativity) is load-bearing. -/
theorem nonnegativity_load_bearing :
    ∃ A : ℝ →ₗ[ℚ] ℝ,
      A 1 = 0 ∧
      A (Real.sqrt 2) = 1 ∧
      LedgerReadWitness (pathologicalMeasure A) ∧
      Nonempty (RegisterLocalWitness (pathologicalMeasure A)) ∧
      (∀ ψ, IsNormalized ψ → pathologicalMeasure A ψ Finset.univ = 1) ∧
      (∀ ψ, IsNormalized ψ → ∀ k, ψ k = 0 → pathologicalMeasure A ψ {k} = 0) ∧
      IsNormalized (pairLoadSignal wildX) ∧
      pathologicalMeasure A (pairLoadSignal wildX) {0} < 0 ∧
      pathologicalMeasure A (pairLoadSignal wildX) {0} ≠
        sectorMeasure (pairLoadSignal wildX) {0} := by
  rcases exists_wildMap with ⟨A, hA1, hAsqrt⟩
  have hnorm : IsNormalized (pairLoadSignal wildX) :=
    pairLoadSignal_normalized wildX wildX_pos.le wildX_lt_one.le
  have hneg := pathological_negative A hAsqrt
  refine ⟨A, hA1, hAsqrt, pathological_ledgerRead A,
    ⟨pathological_registerLocal A⟩, pathological_total A hA1,
    fun ψ _ k hk => pathological_null A ψ k hk,
    hnorm, hneg, ?_⟩
  exact ne_of_lt (hneg.trans_le (sectorMeasure_nonneg _ _))

/-- Two-register support is load-bearing for the single-angle label
`cos² (arcsin ‖ψ 1‖)`. -/
theorem two_register_support_load_bearing :
    LedgerReadWitness sectorMeasure ∧
    Nonempty (RegisterLocalWitness sectorMeasure) ∧
    ProbabilityLedgerLaws sectorMeasure ∧
    IsNormalized hybridWitness ∧
    (let θ := Real.arcsin ‖hybridWitness 1‖
     sectorMeasure hybridWitness {0} ≠ (Real.cos θ) ^ 2) := by
  have L : LedgerReadWitness sectorMeasure :=
    ledgerRead_of_additive sectorMeasure_disjoint_union
  let R : RegisterLocalWitness sectorMeasure :=
    { g := fun r => r ^ 2
      singleton_eq := sectorMeasure_singleton }
  have P : ProbabilityLedgerLaws sectorMeasure := by
    refine ⟨sectorMeasure_total, fun ψ _ k => sectorMeasure_nonneg ψ {k}, ?_⟩
    intro ψ _ k hk
    simp [sectorMeasure, hk]
  refine ⟨L, ⟨R⟩, P, hybridWitness_normalized, ?_⟩
  let θ := Real.arcsin ‖hybridWitness 1‖
  change sectorMeasure hybridWitness {0} ≠ (Real.cos θ) ^ 2
  have h10 : (1 : Fin 8) ≠ 0 := by decide
  have hn1 : ‖hybridWitness 1‖ = 1 / 2 := by
    norm_num [hybridWitness, h10]
  have hs0 : sectorMeasure hybridWitness {0} = 1 / 2 := by
    simp [sectorMeasure, hybridWitness, Real.sq_sqrt]
  have hsin : Real.sin θ = 1 / 2 := by
    dsimp [θ]
    rw [Real.sin_arcsin (by rw [hn1]; norm_num) (by rw [hn1]; norm_num), hn1]
  have hcos : (Real.cos θ) ^ 2 = 3 / 4 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [hs0, hcos]
  norm_num

/-! ## 3. Symmetric `Jcost` `C = 2A` two-branch Gibbs bridge -/

/-- A time-parameterized positive rate path over `[0, T]`. -/
structure RecognitionPath where
  T : ℝ
  T_pos : 0 < T
  rate : ℝ → ℝ
  rate_pos : ∀ t, t ∈ Set.Icc 0 T → 0 < rate t

/-- Recognition path action `C[γ] = ∫₀ᵀ Jcost (r(t)) dt`. -/
def pathAction (γ : RecognitionPath) : ℝ :=
  ∫ t in (0)..γ.T, Jcost (γ.rate t)

/-- Gibbs path weight `w[γ] = exp(-C[γ])`. -/
def pathWeight (γ : RecognitionPath) : ℝ :=
  Real.exp (-pathAction γ)

/-- Complex path amplitude `exp(-C[γ]/2) · exp(i φ)`. -/
def pathAmplitude (γ : RecognitionPath) (φ : ℝ) : ℂ :=
  Complex.exp (-pathAction γ / 2) * Complex.exp (φ * I)

theorem pathWeight_pos (γ : RecognitionPath) : 0 < pathWeight γ :=
  Real.exp_pos _

theorem amplitude_mod_sq_eq_weight (γ : RecognitionPath) (φ : ℝ) :
    ‖pathAmplitude γ φ‖ ^ 2 = pathWeight γ := by
  unfold pathAmplitude pathWeight
  have h1 : ‖Complex.exp (-(pathAction γ) / 2)‖ = Real.exp (-(pathAction γ) / 2) := by
    simpa using Complex.norm_exp_ofReal (-(pathAction γ) / 2)
  have h2 := Complex.norm_exp_ofReal_mul_I φ
  rw [norm_mul]
  simp only [h1, h2, mul_one, sq]
  rw [← Real.exp_add]
  congr 1
  ring

/-- The positive rate profile solving `Jcost (recognitionProfile ϑ) = 2 cot ϑ`. -/
def recognitionProfile (ϑ : ℝ) : ℝ :=
  1 + 2 * Real.cot ϑ + Real.sqrt ((1 + 2 * Real.cot ϑ) ^ 2 - 1)

theorem arcosh_arg_ge_one (ϑ : ℝ) (hϑ : 0 ≤ ϑ ∧ ϑ ≤ Real.pi / 2) :
    1 ≤ 1 + 2 * Real.cot ϑ := by
  have hsin : 0 ≤ Real.sin ϑ := by
    apply Real.sin_nonneg_of_mem_Icc
    exact ⟨hϑ.1, le_trans hϑ.2 (by linarith [Real.pi_pos])⟩
  have hcos : 0 ≤ Real.cos ϑ := by
    apply Real.cos_nonneg_of_mem_Icc
    exact ⟨le_trans (by linarith [Real.pi_pos]) hϑ.1, hϑ.2⟩
  have hcot : 0 ≤ Real.cot ϑ := by
    simpa [Real.cot_eq_cos_div_sin] using div_nonneg hcos hsin
  linarith

theorem recognitionProfile_pos (ϑ : ℝ) (hϑ : 0 ≤ ϑ ∧ ϑ ≤ Real.pi / 2) :
    0 < recognitionProfile ϑ := by
  have hy : 1 ≤ 1 + 2 * Real.cot ϑ := arcosh_arg_ge_one ϑ hϑ
  exact add_pos_of_pos_of_nonneg (lt_of_lt_of_le zero_lt_one hy) (Real.sqrt_nonneg _)

/-- Pointwise kernel identity on `(0, π / 2]`: `Jcost (recognitionProfile ϑ) = 2 cot ϑ`. -/
theorem kernel_match_pointwise (ϑ : ℝ) (hϑ : 0 < ϑ ∧ ϑ ≤ Real.pi / 2) :
    Jcost (recognitionProfile ϑ) = 2 * Real.cot ϑ := by
  set y := 1 + 2 * Real.cot ϑ
  set s := Real.sqrt (y ^ 2 - 1)
  have hy : 1 ≤ y := arcosh_arg_ge_one ϑ ⟨le_of_lt hϑ.1, hϑ.2⟩
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hrad_nonneg : 0 ≤ y ^ 2 - 1 := by nlinarith
  have hs_sq : s ^ 2 = y ^ 2 - 1 := Real.sq_sqrt hrad_nonneg
  have hxmul : (y + s) * (y - s) = 1 := by
    calc
      (y + s) * (y - s) = y ^ 2 - s ^ 2 := by ring
      _ = y ^ 2 - (y ^ 2 - 1) := by rw [hs_sq]
      _ = 1 := by ring
  have hxpos : 0 < y + s := add_pos_of_pos_of_nonneg hy_pos (Real.sqrt_nonneg _)
  have hxinv : (y + s)⁻¹ = y - s := by
    have hne : y + s ≠ 0 := ne_of_gt hxpos
    exact (eq_inv_of_mul_eq_one_right hxmul).symm
  calc
    Jcost (recognitionProfile ϑ)
        = ((y + s) + (y + s)⁻¹) / 2 - 1 := by simp [Jcost, recognitionProfile, y, s]
    _ = ((y + s) + (y - s)) / 2 - 1 := by rw [hxinv]
    _ = y - 1 := by ring
    _ = 2 * Real.cot ϑ := by simp [y]

theorem kernel_integral_match (θ_s : ℝ) (hθ : 0 < θ_s ∧ θ_s < Real.pi / 2) :
    ∫ ϑ in (0)..(Real.pi / 2 - θ_s), Jcost (recognitionProfile (ϑ + θ_s)) =
    2 * ∫ ϑ in (0)..(Real.pi / 2 - θ_s), Real.cot (ϑ + θ_s) := by
  have hb_nonneg : 0 ≤ Real.pi / 2 - θ_s := sub_nonneg.mpr (le_of_lt hθ.2)
  have h_ae :
      ∀ᵐ ϑ ∂MeasureTheory.volume,
        ϑ ∈ Set.uIoc 0 (Real.pi / 2 - θ_s) →
          Jcost (recognitionProfile (ϑ + θ_s)) = 2 * Real.cot (ϑ + θ_s) := by
    refine Filter.Eventually.of_forall ?_
    intro ϑ hϑ
    have hIoc : ϑ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2 - θ_s) := by
      simpa [Set.uIoc, hb_nonneg] using hϑ
    apply kernel_match_pointwise (ϑ + θ_s)
    exact ⟨by linarith [hIoc.1, hθ.1], by linarith [hIoc.2]⟩
  have hcongr :=
    intervalIntegral.integral_congr_ae
      (μ := MeasureTheory.volume)
      (a := 0) (b := Real.pi / 2 - θ_s)
      (f := fun ϑ => Jcost (recognitionProfile (ϑ + θ_s)))
      (g := fun ϑ => 2 * Real.cot (ϑ + θ_s)) h_ae
  simpa using hcongr

/-- Fundamental theorem of calculus evaluation of `∫_{θ_s}^{π/2} cot θ dθ`. -/
theorem integral_cot_from_theta (θ_s : ℝ) (hθ : 0 < θ_s ∧ θ_s < Real.pi / 2) :
    ∫ θ in θ_s..(Real.pi / 2), Real.cot θ = -Real.log (Real.sin θ_s) := by
  let f : ℝ → ℝ := fun θ => Real.log (Real.sin θ)
  have hpi2ltpi : (Real.pi / 2 : ℝ) < Real.pi := by linarith [Real.pi_pos]
  have hsin_ne0_uIcc : ∀ x ∈ Set.uIcc θ_s (Real.pi / 2), Real.sin x ≠ 0 := by
    intro x hx
    have hx' : θ_s ≤ x ∧ x ≤ Real.pi / 2 := by
      rcases Set.mem_uIcc.mp hx with hx' | hx'
      · exact hx'
      · exfalso
        exact (not_le_of_gt hθ.2) (le_trans hx'.1 hx'.2)
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hθ.1 hx'.1)
      (lt_of_le_of_lt hx'.2 hpi2ltpi))
  have hderiv_eq_cot_uIoc :
      Set.EqOn (fun x => deriv f x) (fun x => Real.cot x) (Set.uIoc θ_s (Real.pi / 2)) := by
    intro x hx
    have hx' : θ_s < x ∧ x ≤ Real.pi / 2 := by
      rcases Set.mem_uIoc.mp hx with hx' | hx'
      · exact hx'
      · exfalso
        exact (not_le_of_gt hθ.2) (le_trans (le_of_lt hx'.1) hx'.2)
    have hsx : Real.sin x ≠ 0 :=
      ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hθ.1 (le_of_lt hx'.1))
        (lt_of_le_of_lt hx'.2 hpi2ltpi))
    have hcomp :
        HasDerivAt (fun t => Real.log (Real.sin t)) ((Real.sin x)⁻¹ * Real.cos x) x :=
      HasDerivAt.comp x (Real.hasDerivAt_log hsx) (Real.hasDerivAt_sin x)
    calc
      deriv f x = (Real.sin x)⁻¹ * Real.cos x := hcomp.deriv
      _ = Real.cos x / Real.sin x := by rw [div_eq_mul_inv, mul_comm]
      _ = Real.cot x := (Real.cot_eq_cos_div_sin x).symm
  have hdiff : ∀ x ∈ Set.uIcc θ_s (Real.pi / 2), DifferentiableAt ℝ f x := by
    intro x hx
    have hsx : Real.sin x ≠ 0 := hsin_ne0_uIcc x hx
    have hcomp :
        HasDerivAt (fun t => Real.log (Real.sin t)) ((Real.sin x)⁻¹ * Real.cos x) x :=
      HasDerivAt.comp x (Real.hasDerivAt_log hsx) (Real.hasDerivAt_sin x)
    exact hcomp.differentiableAt
  have hCotCont : ContinuousOn (fun x => Real.cot x) (Set.uIcc θ_s (Real.pi / 2)) := by
    have hdiv : ContinuousOn (fun x => Real.cos x / Real.sin x) (Set.uIcc θ_s (Real.pi / 2)) :=
      Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn hsin_ne0_uIcc
    simpa [Real.cot_eq_cos_div_sin] using hdiv
  have hCotInt : IntervalIntegrable (fun x => Real.cot x) MeasureTheory.volume θ_s (Real.pi / 2) :=
    hCotCont.intervalIntegrable
  have hDerivInt :
      IntervalIntegrable (fun x => deriv f x) MeasureTheory.volume θ_s (Real.pi / 2) :=
    hCotInt.congr (fun x hx => (hderiv_eq_cot_uIoc hx).symm)
  have hFTC : ∫ x in θ_s..(Real.pi / 2), deriv f x = f (Real.pi / 2) - f θ_s :=
    intervalIntegral.integral_deriv_eq_sub hdiff hDerivInt
  have hcongr :
      (∫ x in θ_s..(Real.pi / 2), Real.cot x) = ∫ x in θ_s..(Real.pi / 2), deriv f x :=
    intervalIntegral.integral_congr_ae
      (Filter.Eventually.of_forall fun x hx => (hderiv_eq_cot_uIoc hx).symm)
  calc
    ∫ x in θ_s..(Real.pi / 2), Real.cot x
        = ∫ x in θ_s..(Real.pi / 2), deriv f x := hcongr
    _ = Real.log (Real.sin (Real.pi / 2)) - Real.log (Real.sin θ_s) := hFTC
    _ = -Real.log (Real.sin θ_s) := by simp [Real.sin_pi_div_two]

/-- Recognition path associated to a two-branch rotation `θ_s ↦ π/2`. -/
def pathFromRotation (rot : TwoBranchRotation) : RecognitionPath where
  T := Real.pi / 2 - rot.θ_s
  T_pos := by linarith [rot.θ_s_bounds.2]
  rate := fun ϑ => recognitionProfile (ϑ + rot.θ_s)
  rate_pos := by
    intro t ht
    apply recognitionProfile_pos
    exact ⟨by linarith [ht.1, rot.θ_s_bounds.1], by linarith [ht.2]⟩

/-- Complementary two-branch rotation with starting angle `π/2 - θ_s`. -/
def complementRotation (rot : TwoBranchRotation) : TwoBranchRotation where
  θ_s := Real.pi / 2 - rot.θ_s
  θ_s_bounds := ⟨by linarith [rot.θ_s_bounds.2], by linarith [rot.θ_s_bounds.1]⟩

/-- Rate action `A = -log(sin θ_s)`. -/
def rateAction (rot : TwoBranchRotation) : ℝ :=
  -Real.log (Real.sin rot.θ_s)

/-- Exact integral evaluation `C = 2A`: for the explicit profile
`recognitionProfile`, the `Jcost` path integral equals `2 * (-log(sin θ_s))`. -/
theorem measurement_bridge_C_eq_2A (rot : TwoBranchRotation) :
    pathAction (pathFromRotation rot) = 2 * rateAction rot := by
  unfold pathAction pathFromRotation rateAction
  dsimp
  rw [kernel_integral_match rot.θ_s rot.θ_s_bounds]
  have h_subst :
      ∫ ϑ in (0)..(Real.pi / 2 - rot.θ_s), Real.cot (ϑ + rot.θ_s) =
      ∫ θ in rot.θ_s..(Real.pi / 2), Real.cot θ := by
    rw [intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := Real.pi / 2 - rot.θ_s)
      (f := fun θ => Real.cot θ) (d := rot.θ_s)]
    simp only [zero_add, sub_add_cancel]
  rw [h_subst, integral_cot_from_theta rot.θ_s rot.θ_s_bounds]

/-- The `Jcost` path weight of `rot` equals `sin² θ_s`. -/
theorem weight_equals_born_sin (rot : TwoBranchRotation) :
    pathWeight (pathFromRotation rot) = (Real.sin rot.θ_s) ^ 2 := by
  unfold pathWeight
  rw [measurement_bridge_C_eq_2A]
  unfold rateAction
  have hsin_pos : 0 < Real.sin rot.θ_s :=
    Real.sin_pos_of_pos_of_lt_pi rot.θ_s_bounds.1 (by linarith [rot.θ_s_bounds.2, Real.pi_pos])
  calc
    Real.exp (-(2 * -Real.log (Real.sin rot.θ_s)))
        = Real.exp (2 * Real.log (Real.sin rot.θ_s)) := by ring_nf
    _ = Real.exp (Real.log ((Real.sin rot.θ_s) ^ 2)) := by
          rw [Real.log_pow]; norm_num
    _ = (Real.sin rot.θ_s) ^ 2 := Real.exp_log (pow_pos hsin_pos 2)

/-- The `Jcost` path weight of `complementRotation rot` equals `cos² θ_s`, using
the exact same `Jcost` path-action functional with no ad-hoc logarithm. -/
theorem weight_equals_born_cos (rot : TwoBranchRotation) :
    pathWeight (pathFromRotation (complementRotation rot)) = (Real.cos rot.θ_s) ^ 2 := by
  rw [weight_equals_born_sin (complementRotation rot)]
  simp [complementRotation, Real.sin_pi_div_two_sub]

/-- Normalized two-branch Gibbs probability for the cosine branch, built from
the two `Jcost` path actions. -/
def gibbsCosProb (rot : TwoBranchRotation) : ℝ :=
  pathWeight (pathFromRotation (complementRotation rot)) /
    (pathWeight (pathFromRotation (complementRotation rot)) +
      pathWeight (pathFromRotation rot))

/-- Normalized two-branch Gibbs probability for the sine branch, built from
the two `Jcost` path actions. -/
def gibbsSinProb (rot : TwoBranchRotation) : ℝ :=
  pathWeight (pathFromRotation rot) /
    (pathWeight (pathFromRotation (complementRotation rot)) +
      pathWeight (pathFromRotation rot))

theorem gibbsCosProb_eq (rot : TwoBranchRotation) :
    gibbsCosProb rot = (Real.cos rot.θ_s) ^ 2 := by
  unfold gibbsCosProb
  rw [weight_equals_born_cos, weight_equals_born_sin, Real.cos_sq_add_sin_sq, div_one]

theorem gibbsSinProb_eq (rot : TwoBranchRotation) :
    gibbsSinProb rot = (Real.sin rot.θ_s) ^ 2 := by
  unfold gibbsSinProb
  rw [weight_equals_born_cos, weight_equals_born_sin, Real.cos_sq_add_sin_sq, div_one]

/-- Complementary path weights `sin θ ^ c` and `cos θ ^ c` sum to `1` on
`(0, π / 2)` if and only if the exponent is `c = 2` (here proved in the forcing
direction from evaluation at `θ = π / 4`). Thus `c = 2` is the unique coupling
compatible with two-branch weight normalization. -/
theorem gibbs_normalization_forces_exponent_two (c : ℝ)
    (hsum : ∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 →
      Real.sin θ ^ c + Real.cos θ ^ c = 1) :
    c = 2 := by
  have hpi4_pos : (0 : ℝ) < Real.pi / 4 := by linarith [Real.pi_pos]
  have hpi4_lt : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have h := hsum (Real.pi / 4) hpi4_pos hpi4_lt
  rw [Real.sin_pi_div_four, Real.cos_pi_div_four] at h
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  have htwo : 2 * (Real.sqrt 2 / 2) ^ c = 1 := by linarith
  have hlog : Real.log (2 * (Real.sqrt 2 / 2) ^ c) = Real.log 1 := congrArg Real.log htwo
  rw [Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos hsqrt_pos c)),
      Real.log_rpow hsqrt_pos, Real.log_one] at hlog
  have hlog_sqrt : Real.log (Real.sqrt 2 / 2) = -(Real.log 2 / 2) := by
    rw [Real.log_div (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))) (by norm_num),
        Real.log_sqrt (by norm_num)]
    ring
  rw [hlog_sqrt] at hlog
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

/-- Restates the two-branch calibration premise of `BornRule.modeLocal_born_unique`
as agreement of `μ` with the `Jcost` Gibbs probability `gibbsCosProb` on
two-branch signals. That identification (`hcal`) remains an explicit hypothesis
here; contrast `born_rule_from_ledger_primitives`, which needs no two-branch
calibration input. -/
theorem modeLocal_born_unique_from_jcost_gibbs
    (μ : Signal8 → Finset (Fin 8) → ℝ)
    (W : ModeLocalWitness μ)
    (hnorm : ∀ ψ, IsNormalized ψ → μ ψ Finset.univ = 1)
    (hcal : ∀ rot : TwoBranchRotation, μ (twoBranchSignal rot) {0} = gibbsCosProb rot) :
    ∀ ψ, IsNormalized ψ → ∀ S, μ ψ S = sectorMeasure ψ S :=
  modeLocal_born_unique μ W hnorm (fun rot => (hcal rot).trans (gibbsCosProb_eq rot))

/-! ## 4. DFT-8 Parseval preservation -/

private theorem star_mul_self_eq_norm_sq_cast (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : star z * z = (Complex.normSq z : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  have h2 : Complex.normSq z = ‖z‖ ^ 2 := by
    rw [Complex.norm_def, sq, Real.mul_self_sqrt (Complex.normSq_nonneg z)]
  rw [h1, h2]

/-- Parseval identity for `dft8_matrix`: applying the 8-point DFT preserves
the sum of squared mode amplitudes. -/
theorem dft8_preserves_norm_sq (ψ : Signal8) :
    ∑ t : Fin 8, ‖dft8_matrix.mulVec ψ t‖ ^ 2 = ∑ k : Fin 8, ‖ψ k‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sum]
  simp_rw [← star_mul_self_eq_norm_sq_cast]
  have h_expand :
      ∑ t : Fin 8, star (dft8_matrix.mulVec ψ t) * dft8_matrix.mulVec ψ t =
      ∑ k : Fin 8, ∑ j : Fin 8,
        (star (ψ k) * ψ j) * (∑ t : Fin 8, star (dft8_entry t k) * dft8_entry t j) := by
    calc
      ∑ t : Fin 8, star (dft8_matrix.mulVec ψ t) * dft8_matrix.mulVec ψ t
          = ∑ t : Fin 8,
              (∑ k : Fin 8, star (dft8_entry t k) * star (ψ k)) *
              (∑ j : Fin 8, dft8_entry t j * ψ j) := by
            apply Finset.sum_congr rfl
            intro t _
            simp only [Matrix.mulVec, dotProduct, dft8_matrix, star_sum, star_mul']
      _ = ∑ t : Fin 8, ∑ k : Fin 8, ∑ j : Fin 8,
            (star (ψ k) * ψ j) * (star (dft8_entry t k) * dft8_entry t j) := by
            apply Finset.sum_congr rfl
            intro t _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro k _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = ∑ k : Fin 8, ∑ t : Fin 8, ∑ j : Fin 8,
            (star (ψ k) * ψ j) * (star (dft8_entry t k) * dft8_entry t j) := by
            rw [Finset.sum_comm]
      _ = ∑ k : Fin 8, ∑ j : Fin 8, ∑ t : Fin 8,
            (star (ψ k) * ψ j) * (star (dft8_entry t k) * dft8_entry t j) := by
            apply Finset.sum_congr rfl
            intro k _
            rw [Finset.sum_comm]
      _ = ∑ k : Fin 8, ∑ j : Fin 8,
            (star (ψ k) * ψ j) * (∑ t : Fin 8, star (dft8_entry t k) * dft8_entry t j) := by
            apply Finset.sum_congr rfl
            intro k _
            apply Finset.sum_congr rfl
            intro j _
            rw [← Finset.mul_sum]
  rw [h_expand]
  apply Finset.sum_congr rfl
  intro k _
  have horth :
      ∑ j : Fin 8,
        (star (ψ k) * ψ j) * (∑ t : Fin 8, star (dft8_entry t k) * dft8_entry t j) =
      ∑ j : Fin 8, (star (ψ k) * ψ j) * (if k = j then (1 : ℂ) else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [dft8_column_orthonormal k j]
  rw [horth]
  simp

/-- The 8-point DFT preserves signal normalization. -/
theorem dft8_preserves_normalized (ψ : Signal8) (hψ : IsNormalized ψ) :
    IsNormalized (dft8_matrix.mulVec ψ) := by
  unfold IsNormalized at *
  rw [dft8_preserves_norm_sq ψ, hψ]

/-- The 8-point DFT preserves total Born sector measure. -/
theorem dft8_preserves_sector_total (ψ : Signal8) :
    sectorMeasure (dft8_matrix.mulVec ψ) Finset.univ = sectorMeasure ψ Finset.univ :=
  dft8_preserves_norm_sq ψ

end

end RecognitionPhysics.Physics.BornRuleForcing

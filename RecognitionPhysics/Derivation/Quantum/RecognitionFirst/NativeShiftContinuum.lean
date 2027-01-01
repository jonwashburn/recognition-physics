import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeFiniteWeyl
import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.WeylStepDensity
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

noncomputable section

namespace RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement

open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeFiniteWeyl
open MeasureTheory Filter
open scoped Topology

def ShiftStaysCentered (N : ℕ) (m : ℤ) (f : ZMod N → ℂ) : Prop :=
  ∀ k, f k ≠ 0 →
    -(N : ℤ) ≤ 2 * (centerRep k + m) ∧ 2 * (centerRep k + m) < (N : ℤ)

theorem centerLift_shift_of_staysCentered (N : ℕ) [NeZero N]
    (m : ℤ) (f : ZMod N → ℂ) (hf : ShiftStaysCentered N m f) :
    centerLift N (shiftBy (m : ZMod N) f) = intShift m (centerLift N f) := by
  funext q
  change (if -(N : ℤ) ≤ 2 * q ∧ 2 * q < (N : ℤ)
    then f ((q : ZMod N) - (m : ZMod N)) else 0) =
    if -(N : ℤ) ≤ 2 * (q - m) ∧ 2 * (q - m) < (N : ℤ)
    then f ((q - m : ℤ) : ZMod N) else 0
  rw [Int.cast_sub]
  by_cases hq : -(N : ℤ) ≤ 2 * q ∧ 2 * q < (N : ℤ)
  · rw [if_pos hq]
    split_ifs with hp
    · rfl
    · by_contra hn
      have hstay := hf ((q : ZMod N) - (m : ZMod N)) hn
      have heq : centerRep ((q : ZMod N) - (m : ZMod N)) + m = q := by
        calc
          centerRep ((q : ZMod N) - (m : ZMod N)) + m =
              centerRep (((centerRep ((q : ZMod N) - (m : ZMod N)) + m : ℤ) : ZMod N)) :=
            (centerRep_intCast _ hstay).symm
          _ = centerRep (q : ZMod N) := by simp only [Int.cast_add, cast_centerRep, sub_add_cancel]
          _ = q := centerRep_intCast q hq
      have hb := centerRep_bounds ((q : ZMod N) - (m : ZMod N))
      exact hp (by constructor <;> omega)
  · rw [if_neg hq]
    split_ifs with hp
    · symm
      by_contra hn
      have hstay := hf ((q : ZMod N) - (m : ZMod N)) hn
      have heq : centerRep ((q : ZMod N) - (m : ZMod N)) = q - m := by
        simpa only [Int.cast_sub] using centerRep_intCast (q - m) hp
      rw [heq, sub_add_cancel] at hstay
      exact hq hstay
    · rfl

theorem stepFunction_intShift (δ : ℝ) (hδ : 0 < δ) (m : ℤ)
    (f : ℤ → ℂ) (x : ℝ) :
    stepFunction δ (intShift m f) x = stepFunction δ f (x - (m : ℝ) * δ) := by
  have hx : (x - (m : ℝ) * δ) / δ = x / δ - m := by
    field_simp
  simp only [stepFunction, intShift, hx, Int.floor_sub_intCast]

theorem finiteStep_shift_of_staysCentered (N : ℕ) [NeZero N]
    (m : ℤ) (f : ZMod N → ℂ) (hf : ShiftStaysCentered N m f) (x : ℝ) :
    finiteStep N (shiftBy (m : ZMod N) f) x =
      finiteStep N f (x - (m : ℝ) * weylMesh N) := by
  unfold finiteStep
  rw [centerLift_shift_of_staysCentered N m f hf,
    stepFunction_intShift _ (weylMesh_pos N)]

theorem finiteRefine_occupied_bound (N r : ℕ) [NeZero N] [NeZero r]
    (f : ZMod N → ℂ) (k : ZMod (r * r * N))
    (hk : finiteRefine N r f k ≠ 0) :
    |centerRep k| ≤ ((N : ℤ) + 1) * (r : ℤ) := by
  let z := centerRep k
  have hq : -(N : ℤ) ≤ 2 * (z / (r : ℤ)) ∧ 2 * (z / (r : ℤ)) < (N : ℤ) := by
    by_contra h
    apply hk
    change blockScale r * centerLift N f (z / (r : ℤ)) = 0
    simp only [centerLift, if_neg h, mul_zero]
  have hn : (0 : ℤ) ≤ N := Int.natCast_nonneg N
  have hr : (0 : ℤ) < r := by exact_mod_cast (NeZero.pos r)
  have hlo : -((N : ℤ) + 1) ≤ z / (r : ℤ) := by omega
  have hhi : z / (r : ℤ) < (N : ℤ) + 1 := by omega
  have hlo' := (Int.le_ediv_iff_mul_le hr).mp hlo
  have hhi' := (Int.ediv_lt_iff_lt_mul hr).mp hhi
  exact abs_le.mpr ⟨by simpa only [neg_mul] using hlo', hhi'.le⟩

theorem finiteRefine_staysCentered_of_bound (N r : ℕ) [NeZero N] [NeZero r]
    (m : ℤ) (f : ZMod N → ℂ)
    (h : 2 * (((N : ℤ) + 1) * r + |m|) < (r : ℤ) * r * N) :
    ShiftStaysCentered (r * r * N) m (finiteRefine N r f) := by
  intro k hk
  have hb := finiteRefine_occupied_bound N r f k hk
  have ht := abs_add_le (centerRep k) m
  have hlo := neg_abs_le (centerRep k + m)
  have hhi := le_abs_self (centerRep k + m)
  push_cast
  constructor <;> omega

theorem abs_floor_cast_le (x : ℝ) : |(⌊x⌋ : ℝ)| ≤ |x| + 1 := by
  have hlo := Int.floor_le x
  have hhi := Int.lt_floor_add_one x
  apply abs_le.mpr
  constructor
  · have := neg_abs_le x; linarith
  · have := le_abs_self x; linarith

theorem finiteRefine_staysCentered_of_mesh_bound (N r : ℕ) [NeZero N] [NeZero r]
    (u : ℝ) (f : ZMod N → ℂ)
    (h : 2 * ((N : ℝ) + 2 + |u| / weylMesh N) < r) :
    ShiftStaysCentered (r * r * N) ⌊u / weylMesh (r * r * N)⌋
      (finiteRefine N r f) := by
  apply finiteRefine_staysCentered_of_bound
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast (NeZero.pos r)
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (NeZero.pos N)
  have hδ := weylMesh_pos N
  have hm := abs_floor_cast_le (u / weylMesh (r * r * N))
  have hu : |u / weylMesh (r * r * N)| = (|u| / weylMesh N) * r := by
    rw [abs_div, abs_of_pos (weylMesh_pos _), weylMesh_refine, div_div_eq_mul_div]
    ring
  rw [hu] at hm
  have hmul := mul_lt_mul_of_pos_right h (show (0 : ℝ) < r by positivity)
  have hsq : (r : ℝ) * r ≤ (r : ℝ) * r * N := by nlinarith
  have hbound : 2 * (((N : ℝ) + 1) * r +
      |(⌊u / weylMesh (r * r * N)⌋ : ℝ)|) < (r : ℝ) * r * N := by
    nlinarith
  exact_mod_cast hbound

theorem eventually_finiteRefine_staysCentered (N : ℕ) [NeZero N]
    (u : ℝ) (f : ZMod N → ℂ) :
    ∀ᶠ j : ℕ in Filter.atTop,
      ShiftStaysCentered ((2^j) * (2^j) * N)
        ⌊u / weylMesh ((2^j) * (2^j) * N)⌋ (finiteRefine N (2^j) f) := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually (Filter.eventually_gt_atTop
    (2 * ((N : ℝ) + 2 + |u| / weylMesh N)))] with j hj
  apply finiteRefine_staysCentered_of_mesh_bound
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hj

theorem eventually_finiteStep_native_translation (N : ℕ) [NeZero N]
    (u : ℝ) (f : ZMod N → ℂ) :
    ∀ᶠ j : ℕ in Filter.atTop, ∀ x : ℝ,
      finiteStep ((2^j) * (2^j) * N)
        (shiftBy (⌊u / weylMesh ((2^j) * (2^j) * N)⌋ : ZMod ((2^j) * (2^j) * N))
          (finiteRefine N (2^j) f)) x =
        finiteStep N f (x - (⌊u / weylMesh ((2^j) * (2^j) * N)⌋ : ℝ) *
          weylMesh ((2^j) * (2^j) * N)) := by
  filter_upwards [eventually_finiteRefine_staysCentered N u f] with j hj x
  rw [finiteStep_shift_of_staysCentered _ _ _ hj, finiteStep_refine]

abbrev ContinuumH := Lp ℂ 2 (volume : Measure ℝ)

def translation (u : ℝ) : ContinuumH →ₗᵢ[ℂ] ContinuumH :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ => x - u) (measurePreserving_sub_right volume u)

theorem translation_ae (u : ℝ) (f : ContinuumH) :
    (⇑(translation u f)) =ᵐ[volume] (fun x => f (x - u)) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume u)

theorem translation_continuous (f : ContinuumH) : Continuous (fun u : ℝ => translation u f) := by
  let g : ℝ → C(ℝ, ℝ) := fun u => ⟨fun x => x - u, by fun_prop⟩
  have hg : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ℝ × ℝ => p.2 - p.1)
    fun_prop
  exact continuous_const.compMeasurePreservingLp hg
    (fun u => measurePreserving_sub_right volume u) (by norm_num)

theorem finiteL2_shift_of_staysCentered (N : ℕ) [NeZero N]
    (m : ℤ) (f : ZMod N → ℂ) (hf : ShiftStaysCentered N m f) :
    finiteL2 N (shiftBy (m : ZMod N) f) =
      translation ((m : ℝ) * weylMesh N) (finiteL2 N f) := by
  apply Lp.ext
  have hp := (measurePreserving_sub_right volume ((m : ℝ) * weylMesh N)).quasiMeasurePreserving.ae_eq_comp
    (finiteL2_ae_finiteStep N f)
  filter_upwards [finiteL2_ae_finiteStep N (shiftBy (m : ZMod N) f),
    translation_ae ((m : ℝ) * weylMesh N) (finiteL2 N f), hp] with x hx ht hp
  rw [hx, finiteStep_shift_of_staysCentered N m f hf, ht]
  exact hp.symm

theorem refined_mesh_tendsto (N : ℕ) [NeZero N] :
    Tendsto (fun j : ℕ => weylMesh ((2^j) * (2^j) * N)) atTop (𝓝 0) := by
  have hm (j : ℕ) : weylMesh ((2^j) * (2^j) * N) = weylMesh N / ((2 : ℝ)^j) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using weylMesh_refine N (2^j)
  simp_rw [hm, div_eq_mul_inv, ← inv_pow]
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ by norm_num)
      (show (2 : ℝ)⁻¹ < 1 by norm_num)).const_mul (weylMesh N)

theorem rounded_mesh_tendsto {δ : ℕ → ℝ} (hpos : ∀ j, 0 < δ j)
    (hlim : Tendsto δ atTop (𝓝 0)) (u : ℝ) :
    Tendsto (fun j => (⌊u / δ j⌋ : ℝ) * δ j) atTop (𝓝 u) := by
  have hh : Tendsto (fun j => u - (⌊u / δ j⌋ : ℝ) * δ j) atTop (𝓝 0) :=
    squeeze_zero (fun j => Int.sub_floor_div_mul_nonneg u (hpos j))
      (fun j => (Int.sub_floor_div_mul_lt u (hpos j)).le) hlim
  simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := u)).sub hh

theorem native_shift_tendsto_on_finite (N : ℕ) [NeZero N]
    (u : ℝ) (f : ZMod N → ℂ) :
    Tendsto (fun j : ℕ => finiteL2 ((2^j) * (2^j) * N)
      (shiftBy (⌊u / weylMesh ((2^j) * (2^j) * N)⌋ : ZMod ((2^j) * (2^j) * N))
        (finiteRefine N (2^j) f))) atTop (𝓝 (translation u (finiteL2 N f))) := by
  have he : (fun j : ℕ => finiteL2 ((2^j) * (2^j) * N)
      (shiftBy (⌊u / weylMesh ((2^j) * (2^j) * N)⌋ : ZMod ((2^j) * (2^j) * N))
        (finiteRefine N (2^j) f))) =ᶠ[atTop]
      (fun j => translation ((⌊u / weylMesh ((2^j) * (2^j) * N)⌋ : ℝ) *
        weylMesh ((2^j) * (2^j) * N)) (finiteL2 N f)) := by
    filter_upwards [eventually_finiteRefine_staysCentered N u f] with j hj
    rw [finiteL2_shift_of_staysCentered _ _ _ hj, finiteL2_refine]
  have ht := ((translation_continuous (finiteL2 N f)).tendsto u).comp
    (rounded_mesh_tendsto (fun j => weylMesh_pos ((2^j) * (2^j) * N))
      (refined_mesh_tendsto N) u)
  exact ht.congr' he.symm

end RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement

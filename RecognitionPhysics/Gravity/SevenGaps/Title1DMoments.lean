import Mathlib

namespace RecognitionPhysics
namespace Gravity
namespace SevenGaps
namespace Title1DMoments

open MeasureTheory Set Filter

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

def sq3 (y : Fin 3 → ℝ) : ℝ := y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2

def dot3 (α y : Fin 3 → ℝ) : ℝ := α 0 * y 0 + α 1 * y 1 + α 2 * y 2

structure Wt (Ψ : ℝ → ℝ) : Prop where
  meas : Measurable Ψ
  bdd : ∃ C, ∀ s, |Ψ s| ≤ C
  supp : ∃ R, ∀ s, R < s → Ψ s = 0

theorem continuous_sq3 : Continuous sq3 := by unfold sq3; fun_prop

theorem integral_comp_mat (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : |M.det| = 1)
    (g : (Fin 3 → ℝ) → ℝ) : ∫ y, g (M.mulVec y) = ∫ y, g y := by
  have hd : LinearMap.det (Matrix.toLin' M) ≠ 0 := by
    rw [LinearMap.det_toLin']
    intro h
    rw [h, abs_zero] at hM
    exact zero_ne_one hM
  set e := LinearMap.equivOfDetNeZero (Matrix.toLin' M) hd
  set me : (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    (LinearEquiv.toContinuousLinearEquiv e).toHomeomorph.toMeasurableEquiv
  have hme : ∀ y, me y = M.mulVec y := by
    intro y
    simp [me, e]
  have hmap : Measure.map me volume = (volume : Measure (Fin 3 → ℝ)) := by
    have := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (Fin 3 → ℝ))) hd
    have hc : (me : (Fin 3 → ℝ) → (Fin 3 → ℝ)) = Matrix.toLin' M := by
      funext y
      rw [hme]
      simp
    rw [hc, this, LinearMap.det_toLin', abs_inv, hM]
    simp
  have h := integral_map_equiv (μ := (volume : Measure (Fin 3 → ℝ))) me g
  rw [hmap] at h
  rw [h]
  simp only [hme]

theorem inv_wt {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : |M.det| = 1) (hs : ∀ y, sq3 (M.mulVec y) = sq3 y)
    (Ψ : ℝ → ℝ) (f g : (Fin 3 → ℝ) → ℝ) (hfg : ∀ y, f (M.mulVec y) = g y) :
    ∫ y, f y * Ψ (sq3 y) = ∫ y, g y * Ψ (sq3 y) := by
  rw [← integral_comp_mat M hM (fun y => f y * Ψ (sq3 y))]
  simp only [hs, hfg]

theorem odd_zero {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : |M.det| = 1) (hs : ∀ y, sq3 (M.mulVec y) = sq3 y)
    (Ψ : ℝ → ℝ) (f : (Fin 3 → ℝ) → ℝ) (hf : ∀ y, f (M.mulVec y) = -f y) :
    ∫ y, f y * Ψ (sq3 y) = 0 := by
  have h := inv_wt hM hs Ψ f (fun y => -f y) hf
  have e : (fun y => -f y * Ψ (sq3 y)) = fun y => -(f y * Ψ (sq3 y)) := by
    funext y
    ring
  rw [e, integral_neg] at h
  linarith

def R0 : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 0; 0, 1, 0; 0, 0, 1]
def R1 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, 1]
def R2 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, -1]
def S01 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
def S02 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 1, 0; 1, 0, 0]
def S12 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 1; 0, 1, 0]
def Rot : Matrix (Fin 3) (Fin 3) ℝ := !![3 / 5, -4 / 5, 0; 4 / 5, 3 / 5, 0; 0, 0, 1]

theorem mv3 (M : Matrix (Fin 3) (Fin 3) ℝ) (y : Fin 3 → ℝ) (i : Fin 3) :
    M.mulVec y i = M i 0 * y 0 + M i 1 * y 1 + M i 2 * y 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem R0_0 (y : Fin 3 → ℝ) : R0.mulVec y 0 = -y 0 := by rw [mv3]; simp [R0]
theorem R0_1 (y : Fin 3 → ℝ) : R0.mulVec y 1 = y 1 := by rw [mv3]; simp [R0]
theorem R0_2 (y : Fin 3 → ℝ) : R0.mulVec y 2 = y 2 := by rw [mv3]; simp [R0]
theorem R1_0 (y : Fin 3 → ℝ) : R1.mulVec y 0 = y 0 := by rw [mv3]; simp [R1]
theorem R1_1 (y : Fin 3 → ℝ) : R1.mulVec y 1 = -y 1 := by rw [mv3]; simp [R1]
theorem R1_2 (y : Fin 3 → ℝ) : R1.mulVec y 2 = y 2 := by rw [mv3]; simp [R1]
theorem R2_0 (y : Fin 3 → ℝ) : R2.mulVec y 0 = y 0 := by rw [mv3]; simp [R2]
theorem R2_1 (y : Fin 3 → ℝ) : R2.mulVec y 1 = y 1 := by rw [mv3]; simp [R2]
theorem R2_2 (y : Fin 3 → ℝ) : R2.mulVec y 2 = -y 2 := by rw [mv3]; simp [R2]
theorem S01_0 (y : Fin 3 → ℝ) : S01.mulVec y 0 = y 1 := by rw [mv3]; simp [S01]
theorem S01_1 (y : Fin 3 → ℝ) : S01.mulVec y 1 = y 0 := by rw [mv3]; simp [S01]
theorem S01_2 (y : Fin 3 → ℝ) : S01.mulVec y 2 = y 2 := by rw [mv3]; simp [S01]
theorem S02_0 (y : Fin 3 → ℝ) : S02.mulVec y 0 = y 2 := by rw [mv3]; simp [S02]
theorem S02_1 (y : Fin 3 → ℝ) : S02.mulVec y 1 = y 1 := by rw [mv3]; simp [S02]
theorem S02_2 (y : Fin 3 → ℝ) : S02.mulVec y 2 = y 0 := by rw [mv3]; simp [S02]
theorem S12_0 (y : Fin 3 → ℝ) : S12.mulVec y 0 = y 0 := by rw [mv3]; simp [S12]
theorem S12_1 (y : Fin 3 → ℝ) : S12.mulVec y 1 = y 2 := by rw [mv3]; simp [S12]
theorem S12_2 (y : Fin 3 → ℝ) : S12.mulVec y 2 = y 1 := by rw [mv3]; simp [S12]
theorem Rot_0 (y : Fin 3 → ℝ) : Rot.mulVec y 0 = 3 / 5 * y 0 - 4 / 5 * y 1 := by
  rw [mv3]; simp [Rot]; ring
theorem Rot_1 (y : Fin 3 → ℝ) : Rot.mulVec y 1 = 4 / 5 * y 0 + 3 / 5 * y 1 := by
  rw [mv3]; simp [Rot]
theorem Rot_2 (y : Fin 3 → ℝ) : Rot.mulVec y 2 = y 2 := by rw [mv3]; simp [Rot]

theorem R0_det : |R0.det| = 1 := by rw [Matrix.det_fin_three]; simp [R0]
theorem R1_det : |R1.det| = 1 := by rw [Matrix.det_fin_three]; simp [R1]
theorem R2_det : |R2.det| = 1 := by rw [Matrix.det_fin_three]; simp [R2]
theorem S01_det : |S01.det| = 1 := by rw [Matrix.det_fin_three]; simp [S01]
theorem S02_det : |S02.det| = 1 := by rw [Matrix.det_fin_three]; simp [S02]
theorem S12_det : |S12.det| = 1 := by rw [Matrix.det_fin_three]; simp [S12]
theorem Rot_det : |Rot.det| = 1 := by rw [Matrix.det_fin_three]; simp [Rot]; norm_num

theorem R0_sq (y : Fin 3 → ℝ) : sq3 (R0.mulVec y) = sq3 y := by simp only [sq3, R0_0, R0_1, R0_2]; ring
theorem R1_sq (y : Fin 3 → ℝ) : sq3 (R1.mulVec y) = sq3 y := by simp only [sq3, R1_0, R1_1, R1_2]; ring
theorem R2_sq (y : Fin 3 → ℝ) : sq3 (R2.mulVec y) = sq3 y := by simp only [sq3, R2_0, R2_1, R2_2]; ring
theorem S01_sq (y : Fin 3 → ℝ) : sq3 (S01.mulVec y) = sq3 y := by
  simp only [sq3, S01_0, S01_1, S01_2]; ring
theorem S02_sq (y : Fin 3 → ℝ) : sq3 (S02.mulVec y) = sq3 y := by
  simp only [sq3, S02_0, S02_1, S02_2]; ring
theorem S12_sq (y : Fin 3 → ℝ) : sq3 (S12.mulVec y) = sq3 y := by
  simp only [sq3, S12_0, S12_1, S12_2]; ring
theorem Rot_sq (y : Fin 3 → ℝ) : sq3 (Rot.mulVec y) = sq3 y := by
  simp only [sq3, Rot_0, Rot_1, Rot_2]; ring

theorem Wt.integrable {Ψ : ℝ → ℝ} (hΨ : Wt Ψ) {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) :
    Integrable fun y => f y * Ψ (sq3 y) := by
  obtain ⟨C, hC⟩ := hΨ.bdd
  obtain ⟨R, hR⟩ := hΨ.supp
  set ρ := √(max R 0) + 1
  have hρ : 0 ≤ ρ := by positivity
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin 3 → ℝ) ρ).exists_bound_of_continuousOn
    hf.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Metric.mem_closedBall_self hρ))
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hmeas : Measurable fun y => f y * Ψ (sq3 y) :=
    hf.measurable.mul (hΨ.meas.comp continuous_sq3.measurable)
  have hon : IntegrableOn (fun y => f y * Ψ (sq3 y)) (Metric.closedBall 0 ρ) := by
    refine Measure.integrableOn_of_bounded (M := M * C)
      (measure_closedBall_lt_top (x := (0 : Fin 3 → ℝ)) (r := ρ)).ne hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall fun y hy => ?_)
    rw [norm_mul, Real.norm_eq_abs (Ψ _)]
    exact mul_le_mul (hM y hy) (hC _) (abs_nonneg _) hM0
  refine hon.integrable_of_forall_notMem_eq_zero fun y hy => ?_
  have hs : R < sq3 y := by
    by_contra hle
    push_neg at hle
    apply hy
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hρ]
    intro i
    rw [Real.norm_eq_abs]
    have h1 : y i ^ 2 ≤ max R 0 := by
      have : y i ^ 2 ≤ sq3 y := by
        fin_cases i <;> simp [sq3] <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
      exact this.trans (hle.trans (le_max_left _ _))
    have h2 : |y i| ≤ √(max R 0) := Real.abs_le_sqrt h1
    linarith
  rw [hR _ hs, mul_zero]

def del (i j : Fin 3) : ℝ := if i = j then 1 else 0

def E4 (i j k l : Fin 3) : ℝ := del i j * del k l + del i k * del j l + del i l * del j k

def m2 (Ψ : ℝ → ℝ) : ℝ := ∫ y, y 0 * y 0 * Ψ (sq3 y)

def c4 (Ψ : ℝ → ℝ) : ℝ := ∫ y, y 0 * y 0 * y 1 * y 1 * Ψ (sq3 y)

theorem to_m2 {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : |M.det| = 1) (hs : ∀ y, sq3 (M.mulVec y) = sq3 y)
    (Ψ : ℝ → ℝ) (f : (Fin 3 → ℝ) → ℝ) (hf : ∀ y, f (M.mulVec y) = y 0 * y 0) :
    ∫ y, f y * Ψ (sq3 y) = m2 Ψ := inv_wt hM hs Ψ f _ hf

theorem to_c4 {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : |M.det| = 1) (hs : ∀ y, sq3 (M.mulVec y) = sq3 y)
    (Ψ : ℝ → ℝ) (f : (Fin 3 → ℝ) → ℝ) (hf : ∀ y, f (M.mulVec y) = y 0 * y 0 * y 1 * y 1) :
    ∫ y, f y * Ψ (sq3 y) = c4 Ψ := inv_wt hM hs Ψ f _ hf

theorem one_det : |(1 : Matrix (Fin 3) (Fin 3) ℝ).det| = 1 := by simp
theorem one_sq (y : Fin 3 → ℝ) : sq3 ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec y) = sq3 y := by simp
theorem one_mv (y : Fin 3 → ℝ) (i : Fin 3) : (1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec y i = y i := by simp

theorem lin5 {A B C D E : (Fin 3 → ℝ) → ℝ} (hA : Integrable A) (hB : Integrable B)
    (hC : Integrable C) (hD : Integrable D) (hE : Integrable E) (a b c d e : ℝ) :
    ∫ y, (a * A y - b * B y + c * C y - d * D y + e * E y) =
      a * (∫ y, A y) - b * (∫ y, B y) + c * (∫ y, C y) - d * (∫ y, D y) + e * (∫ y, E y) := by
  have h1 : Integrable fun y => a * A y - b * B y := (hA.const_mul a).sub (hB.const_mul b)
  have h2 : Integrable fun y => a * A y - b * B y + c * C y := h1.add (hC.const_mul c)
  have h3 : Integrable fun y => a * A y - b * B y + c * C y - d * D y := h2.sub (hD.const_mul d)
  rw [integral_add h3 (hE.const_mul e), integral_sub h2 (hD.const_mul d), integral_add h1 (hC.const_mul c),
    integral_sub (hA.const_mul a) (hB.const_mul b), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul]

theorem quartic_eq {Ψ : ℝ → ℝ} (hΨ : Wt Ψ) :
    ∫ y, y 0 * y 0 * y 0 * y 0 * Ψ (sq3 y) = 3 * c4 Ψ := by
  have hrot : ∫ y, y 0 * y 0 * y 0 * y 0 * Ψ (sq3 y) = ∫ y, (3 / 5 * y 0 - 4 / 5 * y 1) *
      (3 / 5 * y 0 - 4 / 5 * y 1) * (3 / 5 * y 0 - 4 / 5 * y 1) * (3 / 5 * y 0 - 4 / 5 * y 1) *
        Ψ (sq3 y) :=
    inv_wt Rot_det Rot_sq Ψ _ _ (fun y => by simp only [Rot_0])
  have e : ∫ y, (3 / 5 * y 0 - 4 / 5 * y 1) * (3 / 5 * y 0 - 4 / 5 * y 1) *
      (3 / 5 * y 0 - 4 / 5 * y 1) * (3 / 5 * y 0 - 4 / 5 * y 1) * Ψ (sq3 y) = ∫ y,
      (81 / 625 * (y 0 * y 0 * y 0 * y 0 * Ψ (sq3 y)) - 432 / 625 * (y 0 * y 0 * y 0 * y 1 * Ψ (sq3 y)) +
        864 / 625 * (y 0 * y 0 * y 1 * y 1 * Ψ (sq3 y)) - 768 / 625 * (y 0 * y 1 * y 1 * y 1 * Ψ (sq3 y)) +
        256 / 625 * (y 1 * y 1 * y 1 * y 1 * Ψ (sq3 y))) := by
    congr 1
    funext y
    ring
  have i1 : Integrable fun y : Fin 3 → ℝ => y 0 * y 0 * y 0 * y 0 * Ψ (sq3 y) :=
    hΨ.integrable (f := fun y => y 0 * y 0 * y 0 * y 0) (by fun_prop)
  have i2 : Integrable fun y : Fin 3 → ℝ => y 0 * y 0 * y 0 * y 1 * Ψ (sq3 y) :=
    hΨ.integrable (f := fun y => y 0 * y 0 * y 0 * y 1) (by fun_prop)
  have i3 : Integrable fun y : Fin 3 → ℝ => y 0 * y 0 * y 1 * y 1 * Ψ (sq3 y) :=
    hΨ.integrable (f := fun y => y 0 * y 0 * y 1 * y 1) (by fun_prop)
  have i4 : Integrable fun y : Fin 3 → ℝ => y 0 * y 1 * y 1 * y 1 * Ψ (sq3 y) :=
    hΨ.integrable (f := fun y => y 0 * y 1 * y 1 * y 1) (by fun_prop)
  have i5 : Integrable fun y : Fin 3 → ℝ => y 1 * y 1 * y 1 * y 1 * Ψ (sq3 y) :=
    hΨ.integrable (f := fun y => y 1 * y 1 * y 1 * y 1) (by fun_prop)
  rw [e, lin5 i1 i2 i3 i4 i5] at hrot
  have z2 : ∫ y, y 0 * y 0 * y 0 * y 1 * Ψ (sq3 y) = 0 :=
    odd_zero R1_det R1_sq Ψ _ (fun y => by simp only [R1_0, R1_1, R1_2]; ring)
  have z4 : ∫ y, y 0 * y 1 * y 1 * y 1 * Ψ (sq3 y) = 0 :=
    odd_zero R1_det R1_sq Ψ _ (fun y => by simp only [R1_0, R1_1, R1_2]; ring)
  have s5 : ∫ y, y 1 * y 1 * y 1 * y 1 * Ψ (sq3 y) = ∫ y, y 0 * y 0 * y 0 * y 0 * Ψ (sq3 y) :=
    inv_wt S01_det S01_sq Ψ _ _ (fun y => by simp only [S01_0, S01_1, S01_2])
  rw [z2, z4, s5] at hrot
  unfold c4
  linarith

theorem to_d4 {Ψ : ℝ → ℝ} (hΨ : Wt Ψ) {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : |M.det| = 1)
    (hs : ∀ y, sq3 (M.mulVec y) = sq3 y) (f : (Fin 3 → ℝ) → ℝ)
    (hf : ∀ y, f (M.mulVec y) = y 0 * y 0 * y 0 * y 0) :
    ∫ y, f y * Ψ (sq3 y) = 3 * c4 Ψ :=
  (inv_wt hM hs Ψ f _ hf).trans (quartic_eq hΨ)

set_option maxHeartbeats 4000000 in

theorem mono2 (Ψ : ℝ → ℝ) (i j : Fin 3) : ∫ y, y i * y j * Ψ (sq3 y) = m2 Ψ * del i j := by
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    first
    | (refine (to_m2 one_det one_sq Ψ _ (fun y => ?_)).trans ?_; all_goals first
        | (simp only [one_mv] <;> ring1) | (simp (config := { decide := true }) [del] <;> ring1))
    | (refine (to_m2 S01_det S01_sq Ψ _ (fun y => ?_)).trans ?_; all_goals first
        | (simp only [S01_0, S01_1, S01_2] <;> ring1) | (simp (config := { decide := true }) [del] <;> ring1))
    | (refine (to_m2 S02_det S02_sq Ψ _ (fun y => ?_)).trans ?_; all_goals first
        | (simp only [S02_0, S02_1, S02_2] <;> ring1) | (simp (config := { decide := true }) [del] <;> ring1))
    | (refine (odd_zero R0_det R0_sq Ψ _ (fun y => ?_)).trans ?_; all_goals first
        | (simp only [R0_0, R0_1, R0_2] <;> ring1) | (simp (config := { decide := true }) [del] <;> ring1))
    | (refine (odd_zero R1_det R1_sq Ψ _ (fun y => ?_)).trans ?_; all_goals first
        | (simp only [R1_0, R1_1, R1_2] <;> ring1) | (simp (config := { decide := true }) [del] <;> ring1))
    | (refine (odd_zero R2_det R2_sq Ψ _ (fun y => ?_)).trans ?_; all_goals first
        | (simp only [R2_0, R2_1, R2_2] <;> ring1) | (simp (config := { decide := true }) [del] <;> ring1))

set_option maxHeartbeats 16000000 in

theorem mono4 {Ψ : ℝ → ℝ} (hΨ : Wt Ψ) (i j k l : Fin 3) :
    ∫ y, y i * y j * y k * y l * Ψ (sq3 y) = c4 Ψ * E4 i j k l := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    first
    | (refine (odd_zero R0_det R0_sq Ψ _ (fun y => ?_)).trans ?_; all_goals first
        | (simp only [R0_0, R0_1, R0_2] <;> ring1) | (simp (config := { decide := true }) [E4, del] <;> ring1))
    | (refine (odd_zero R1_det R1_sq Ψ _ (fun y => ?_)).trans ?_; all_goals first
        | (simp only [R1_0, R1_1, R1_2] <;> ring1) | (simp (config := { decide := true }) [E4, del] <;> ring1))
    | (refine (odd_zero R2_det R2_sq Ψ _ (fun y => ?_)).trans ?_; all_goals first
        | (simp only [R2_0, R2_1, R2_2] <;> ring1) | (simp (config := { decide := true }) [E4, del] <;> ring1))
    | (refine (to_c4 one_det one_sq Ψ _ (fun y => ?_)).trans ?_; all_goals first
        | (simp only [one_mv] <;> ring1) | (simp (config := { decide := true }) [E4, del] <;> ring1))
    | (refine (to_c4 S12_det S12_sq Ψ _ (fun y => ?_)).trans ?_; all_goals first
        | (simp only [S12_0, S12_1, S12_2] <;> ring1) | (simp (config := { decide := true }) [E4, del] <;> ring1))
    | (refine (to_c4 S02_det S02_sq Ψ _ (fun y => ?_)).trans ?_; all_goals first
        | (simp only [S02_0, S02_1, S02_2] <;> ring1) | (simp (config := { decide := true }) [E4, del] <;> ring1))
    | (refine (to_d4 hΨ one_det one_sq _ (fun y => ?_)).trans ?_; all_goals first
        | (simp only [one_mv] <;> ring1) | (simp (config := { decide := true }) [E4, del] <;> ring1))
    | (refine (to_d4 hΨ S01_det S01_sq _ (fun y => ?_)).trans ?_; all_goals first
        | (simp only [S01_0, S01_1, S01_2] <;> ring1) | (simp (config := { decide := true }) [E4, del] <;> ring1))
    | (refine (to_d4 hΨ S02_det S02_sq _ (fun y => ?_)).trans ?_; all_goals first
        | (simp only [S02_0, S02_1, S02_2] <;> ring1) | (simp (config := { decide := true }) [E4, del] <;> ring1))

theorem int_sum2 {Ψ : ℝ → ℝ} (hΨ : Wt Ψ) (c : Fin 3 → Fin 3 → ℝ) :
    ∫ y, ∑ i, ∑ j, c i j * (y i * y j * Ψ (sq3 y)) = ∑ i, ∑ j, c i j * ∫ y, y i * y j * Ψ (sq3 y) := by
  have hi : ∀ i j : Fin 3, Integrable fun y : Fin 3 → ℝ => y i * y j * Ψ (sq3 y) := fun i j =>
    hΨ.integrable (f := fun y => y i * y j) (by fun_prop)
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => (hi i j).const_mul (c i j)))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finset_sum _ (fun j _ => (hi i j).const_mul (c i j))]
  exact Finset.sum_congr rfl (fun j _ => integral_const_mul _ _)

theorem int_sum4 {Ψ : ℝ → ℝ} (hΨ : Wt Ψ) (c : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∫ y, ∑ i, ∑ j, ∑ k, ∑ l, c i j k l * (y i * y j * y k * y l * Ψ (sq3 y)) =
      ∑ i, ∑ j, ∑ k, ∑ l, c i j k l * ∫ y, y i * y j * y k * y l * Ψ (sq3 y) := by
  have hi : ∀ i j k l : Fin 3, Integrable fun y : Fin 3 → ℝ => y i * y j * y k * y l * Ψ (sq3 y) :=
    fun i j k l => hΨ.integrable (f := fun y => y i * y j * y k * y l) (by fun_prop)
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => integrable_finset_sum _
    (fun k _ => integrable_finset_sum _ (fun l _ => (hi i j k l).const_mul (c i j k l)))))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ (fun k _ => integrable_finset_sum _
    (fun l _ => (hi i j k l).const_mul (c i j k l))))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [integral_finset_sum _ (fun k _ => integrable_finset_sum _
    (fun l _ => (hi i j k l).const_mul (c i j k l)))]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [integral_finset_sum _ (fun l _ => (hi i j k l).const_mul (c i j k l))]
  exact Finset.sum_congr rfl (fun l _ => integral_const_mul _ _)

theorem trace2 {Ψ : ℝ → ℝ} (hΨ : Wt Ψ) : ∫ y, sq3 y * Ψ (sq3 y) = 3 * m2 Ψ := by
  have e : ∫ y, sq3 y * Ψ (sq3 y) = ∫ y, ∑ i, ∑ j, del i j * (y i * y j * Ψ (sq3 y)) := by
    congr 1
    funext y
    simp (config := { decide := true }) only [sq3, del, Fin.sum_univ_three, ite_true, ite_false]
    ring
  rw [e, int_sum2 hΨ]
  simp only [mono2]
  simp (config := { decide := true }) only [Fin.sum_univ_three, del, ite_true, ite_false]
  ring

theorem trace4 {Ψ : ℝ → ℝ} (hΨ : Wt Ψ) : ∫ y, sq3 y ^ 2 * Ψ (sq3 y) = 15 * c4 Ψ := by
  have e : ∫ y, sq3 y ^ 2 * Ψ (sq3 y) =
      ∫ y, ∑ i, ∑ j, ∑ k, ∑ l, del i j * del k l * (y i * y j * y k * y l * Ψ (sq3 y)) := by
    congr 1
    funext y
    simp (config := { decide := true }) only [sq3, del, Fin.sum_univ_three, ite_true, ite_false]
    ring
  rw [e, int_sum4 hΨ]
  simp only [mono4 hΨ]
  simp (config := { decide := true }) only [Fin.sum_univ_three, del, E4, ite_true, ite_false]
  ring

theorem mom2 {Ψ : ℝ → ℝ} (hΨ : Wt Ψ) (α γ : Fin 3 → ℝ) :
    ∫ y, dot3 α y * dot3 γ y * Ψ (sq3 y) = dot3 α γ / 3 * ∫ y, sq3 y * Ψ (sq3 y) := by
  have e : ∫ y, dot3 α y * dot3 γ y * Ψ (sq3 y) = ∫ y, ∑ i, ∑ j, α i * γ j * (y i * y j * Ψ (sq3 y)) := by
    congr 1
    funext y
    simp only [dot3, Fin.sum_univ_three]
    ring
  rw [e, int_sum2 hΨ, trace2 hΨ]
  simp only [mono2]
  simp (config := { decide := true }) only [Fin.sum_univ_three, del, dot3, ite_true, ite_false]
  ring

set_option maxHeartbeats 4000000 in

theorem mom4 {Ψ : ℝ → ℝ} (hΨ : Wt Ψ) (α γ δ ε : Fin 3 → ℝ) :
    ∫ y, dot3 α y * dot3 γ y * dot3 δ y * dot3 ε y * Ψ (sq3 y) =
      (dot3 α γ * dot3 δ ε + dot3 α δ * dot3 γ ε + dot3 α ε * dot3 γ δ) / 15 *
        ∫ y, sq3 y ^ 2 * Ψ (sq3 y) := by
  have e : ∫ y, dot3 α y * dot3 γ y * dot3 δ y * dot3 ε y * Ψ (sq3 y) =
      ∫ y, ∑ i, ∑ j, ∑ k, ∑ l, α i * γ j * δ k * ε l * (y i * y j * y k * y l * Ψ (sq3 y)) := by
    congr 1
    funext y
    simp only [dot3, Fin.sum_univ_three]
    ring
  rw [e, int_sum4 hΨ, trace4 hΨ]
  simp only [mono4 hΨ]
  simp (config := { decide := true }) only [Fin.sum_univ_three, E4, del, dot3, ite_true, ite_false]
  ring

end

end Title1DMoments
end SevenGaps
end Gravity
end RecognitionPhysics

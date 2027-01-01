import Mathlib

namespace RecognitionPhysics.Physics.HeldLevels

open MeasureTheory Filter Topology

noncomputable section

abbrev P3 := Fin 3 → ℝ

def rsq (y : P3) : ℝ := y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2

def rad (y : P3) : ℝ := Real.sqrt (rsq y)

def ax (i : Fin 3) : P3 := Pi.single i 1

def fieldV (κ : ℝ) (i : Fin 3) (y : P3) : ℝ := -κ * y i / rad y

def flux (c κ : ℝ) (ψ : P3 → ℝ) (i : Fin 3) (y : P3) : ℝ := c * (ψ y ^ 2 * fieldV κ i y)

def wholeDensity (c g : ℝ) (ψ : P3 → ℝ) (y : P3) : ℝ :=
  c * ∑ i, (fderiv ℝ ψ y (ax i)) ^ 2 - g * ψ y ^ 2 / rad y

def sqPart (c κ : ℝ) (ψ : P3 → ℝ) (y : P3) : ℝ :=
  c * ∑ i, (fderiv ℝ ψ y (ax i) - fieldV κ i y * ψ y) ^ 2

theorem rsq_nonneg (y : P3) : 0 ≤ rsq y := by unfold rsq; positivity

theorem continuous_rsq : Continuous rsq := by
  unfold rsq; fun_prop

theorem continuous_rad : Continuous rad := Real.continuous_sqrt.comp continuous_rsq

theorem contDiff_rsq : ContDiff ℝ 1 rsq := by
  unfold rsq
  have h : ∀ j : Fin 3, ContDiff ℝ 1 (fun y : P3 => y j) := fun j => contDiff_apply ℝ ℝ j
  exact (((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2)

theorem rad_sq (y : P3) : rad y ^ 2 = rsq y := Real.sq_sqrt (rsq_nonneg y)

theorem rsq_ne_of_le {ε : ℝ} (hε : 0 < ε) {y : P3} (hy : ε ≤ rad y) : rsq y ≠ 0 := by
  intro h
  have : rad y = 0 := by unfold rad; rw [h, Real.sqrt_zero]
  linarith

theorem rad_pos_of_le {ε : ℝ} (hε : 0 < ε) {y : P3} (hy : ε ≤ rad y) : 0 < rad y :=
  lt_of_lt_of_le hε hy

theorem contDiffAt_rad {y : P3} (hy : rsq y ≠ 0) : ContDiffAt ℝ 1 rad y :=
  (contDiff_rsq.contDiffAt).sqrt hy

theorem line_apply (y : P3) (i j : Fin 3) (t : ℝ) :
    (y + t • ax i) j = y j + t * (if j = i then 1 else 0) := by
  simp [ax, Pi.single_apply]

theorem rsq_line (y : P3) (i : Fin 3) (t : ℝ) :
    rsq (y + t • ax i) = rsq y + 2 * t * y i + t ^ 2 := by
  unfold rsq
  simp only [line_apply]
  fin_cases i <;> simp <;> ring

theorem hasDerivAt_line (y : P3) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => y + t • ax i) (ax i) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ax i)).const_add y

section Local

variable {ψ : P3 → ℝ} {ε : ℝ}

theorem eventually_zero_near (hε : 0 < ε) (h0 : ∀ y, rad y < ε → ψ y = 0) {y : P3}
    (hy : rad y < ε) : ψ =ᶠ[𝓝 y] 0 := by
  have hU : IsOpen {z : P3 | rad z < ε} := isOpen_lt continuous_rad continuous_const
  filter_upwards [hU.mem_nhds hy] with z hz using h0 z hz

theorem fderiv_zero_near (hε : 0 < ε) (h0 : ∀ y, rad y < ε → ψ y = 0) {y : P3}
    (hy : rad y < ε) : fderiv ℝ ψ y = 0 := by
  rw [(eventually_zero_near hε h0 hy).fderiv_eq]
  exact fderiv_const_apply _ |>.trans rfl

theorem fderiv_zero_off {y : P3} (hy : y ∉ tsupport ψ) : fderiv ℝ ψ y = 0 := by
  rw [(notMem_tsupport_iff_eventuallyEq.mp hy).fderiv_eq]
  exact fderiv_const_apply _ |>.trans rfl

end Local

theorem flux_eventually_zero {c κ : ℝ} {ψ : P3 → ℝ} {i : Fin 3} {y : P3}
    (h : ψ =ᶠ[𝓝 y] 0) : flux c κ ψ i =ᶠ[𝓝 y] 0 := by
  filter_upwards [h] with z hz
  simp [flux, hz]

theorem contDiff_flux (c κ : ℝ) {ψ : P3 → ℝ} (hψ : ContDiff ℝ 1 ψ) {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ y, rad y < ε → ψ y = 0) (i : Fin 3) : ContDiff ℝ 1 (flux c κ ψ i) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : rad y < ε
  · exact contDiffAt_const.congr_of_eventuallyEq
      (flux_eventually_zero (eventually_zero_near hε h0 hy))
  · push_neg at hy
    have hr := rsq_ne_of_le hε hy
    have hrad : rad y ≠ 0 := (rad_pos_of_le hε hy).ne'
    unfold flux fieldV
    have hc : ContDiffAt ℝ 1 (fun z : P3 => z i) y := (contDiff_apply ℝ ℝ i).contDiffAt
    exact contDiffAt_const.mul ((hψ.contDiffAt.pow 2).mul
      ((contDiffAt_const.mul hc).div (contDiffAt_rad hr) hrad))

theorem flux_zero_off {c κ : ℝ} {ψ : P3 → ℝ} {i : Fin 3} {y : P3} (hy : y ∉ tsupport ψ) :
    flux c κ ψ i y = 0 := by
  simp [flux, image_eq_zero_of_notMem_tsupport hy]

theorem outflow_zero (c κ : ℝ) {ψ : P3 → ℝ} (hψ : ContDiff ℝ 1 ψ) (hcs : HasCompactSupport ψ)
    {ε : ℝ} (hε : 0 < ε) (h0 : ∀ y, rad y < ε → ψ y = 0) (i : Fin 3) :
    ∫ y, fderiv ℝ (flux c κ ψ i) y (ax i) = 0 := by
  have hF := contDiff_flux c κ hψ hε h0 i
  have hFd : Differentiable ℝ (flux c κ ψ i) := hF.differentiable one_ne_zero
  have hFc : Continuous (fun y => fderiv ℝ (flux c κ ψ i) y (ax i)) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hFs : HasCompactSupport (fun y => fderiv ℝ (flux c κ ψ i) y (ax i)) := by
    apply HasCompactSupport.intro hcs
    intro y hy
    rw [(flux_eventually_zero (notMem_tsupport_iff_eventuallyEq.mp hy)).fderiv_eq]
    simp
  have hF0s : HasCompactSupport (flux c κ ψ i) :=
    HasCompactSupport.intro hcs (fun y hy => flux_zero_off hy)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : P3 => (1 : ℝ)) (g := flux c κ ψ i) (v := ax i)
    (by simp) (by simpa using hFc.integrable_of_hasCompactSupport hFs)
    (by simpa using hF.continuous.integrable_of_hasCompactSupport hF0s)
    (differentiable_const _) hFd
  simpa using h

theorem fderiv_flux (c κ : ℝ) {ψ : P3 → ℝ} (hψ : ContDiff ℝ 1 ψ) {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ y, rad y < ε → ψ y = 0) (i : Fin 3) {y : P3} (hy : ε ≤ rad y) :
    fderiv ℝ (flux c κ ψ i) y (ax i) =
      c * (2 * ψ y * fderiv ℝ ψ y (ax i) * fieldV κ i y +
        ψ y ^ 2 * (-κ * (1 / rad y - y i ^ 2 / rad y ^ 3))) := by
  have hr := rsq_ne_of_le hε hy
  have hrpos : 0 < rsq y := lt_of_le_of_ne (rsq_nonneg y) (Ne.symm hr)
  have hR : 0 < rad y := rad_pos_of_le hε hy

  have hF := contDiff_flux c κ hψ hε h0 i
  have hFd : HasFDerivAt (flux c κ ψ i) (fderiv ℝ (flux c κ ψ i) y) ((fun t : ℝ => y + t • ax i) 0) := by
    simpa using ((hF.differentiable one_ne_zero) y).hasFDerivAt
  have hchain := hFd.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line y i)

  have hψd : HasFDerivAt ψ (fderiv ℝ ψ y) ((fun t : ℝ => y + t • ax i) 0) := by
    simpa using ((hψ.differentiable one_ne_zero) y).hasFDerivAt
  have hψl := hψd.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line y i)
  have hq : HasDerivAt (fun t : ℝ => rsq y + 2 * t * y i + t ^ 2) (2 * y i) 0 := by
    have h1 := (((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).mul_const (y i)).const_add (rsq y)
    have h2 := hasDerivAt_pow 2 (0 : ℝ)
    convert h1.add h2 using 1 <;> first | (funext t; simp) | simp
  have hq0 : rsq y + 2 * 0 * y i + (0 : ℝ) ^ 2 ≠ 0 := by simpa using hr
  have hs := hq.sqrt hq0
  have hn : HasDerivAt (fun t : ℝ => -κ * (y i + t)) (-κ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add (y i)).const_mul (-κ)
  have hsq0 : Real.sqrt (rsq y + 2 * 0 * y i + (0 : ℝ) ^ 2) ≠ 0 := by
    simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    exact (Real.sqrt_pos.mpr hrpos).ne'
  have hv := hn.div hs hsq0
  have hpsi2 := hψl.pow 2
  have hall := (hpsi2.mul hv).const_mul c
  have hall' : HasDerivAt (flux c κ ψ i ∘ fun t : ℝ => y + t • ax i) _ 0 :=
    hall.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      simp only [Function.comp_apply, flux, fieldV, rad, rsq_line, Pi.div_apply, Pi.pow_apply]
      simp [ax])
  have heq := hchain.unique hall'
  rw [heq]
  simp only [Function.comp_apply, Pi.div_apply, Pi.pow_apply, zero_smul, add_zero, mul_zero,
    zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Nat.cast_ofNat]
  unfold fieldV
  have hRe : Real.sqrt (rsq y) = rad y := rfl
  rw [hRe]
  have hR0 : rad y ≠ 0 := hR.ne'
  field_simp
  ring

theorem square_algebra (c κ ψ R d0 d1 d2 V0 V1 V2 D0 D1 D2 : ℝ)
    (hV : V0 ^ 2 + V1 ^ 2 + V2 ^ 2 = κ ^ 2) (hD : D0 + D1 + D2 = -(2 * κ / R)) :
    c * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2) - 2 * c * κ * ψ ^ 2 / R + (2 * c * κ) ^ 2 / (4 * c) * ψ ^ 2 =
      c * ((d0 - V0 * ψ) ^ 2 + (d1 - V1 * ψ) ^ 2 + (d2 - V2 * ψ) ^ 2) +
        (c * (2 * ψ * d0 * V0 + ψ ^ 2 * D0) + c * (2 * ψ * d1 * V1 + ψ ^ 2 * D1) +
          c * (2 * ψ * d2 * V2 + ψ ^ 2 * D2)) := by
  have h4 : (2 * c * κ) ^ 2 / (4 * c) = c * κ ^ 2 := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · field_simp; ring
  rw [h4]
  linear_combination (-(c * ψ ^ 2)) * hV + (-(c * ψ ^ 2)) * hD

theorem fieldV_sq_sum (κ : ℝ) {y : P3} (hR : rad y ≠ 0) :
    fieldV κ 0 y ^ 2 + fieldV κ 1 y ^ 2 + fieldV κ 2 y ^ 2 = κ ^ 2 := by
  unfold fieldV
  have h2 : rad y ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := rad_sq y
  field_simp
  linear_combination κ ^ 2 * h2.symm

theorem div_sum (κ : ℝ) (y : P3) :
    (-κ * (1 / rad y - y 0 ^ 2 / rad y ^ 3)) + (-κ * (1 / rad y - y 1 ^ 2 / rad y ^ 3)) +
      (-κ * (1 / rad y - y 2 ^ 2 / rad y ^ 3)) = -(2 * κ / rad y) := by
  have h2 : rad y ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := rad_sq y
  calc (-κ * (1 / rad y - y 0 ^ 2 / rad y ^ 3)) + (-κ * (1 / rad y - y 1 ^ 2 / rad y ^ 3)) +
        (-κ * (1 / rad y - y 2 ^ 2 / rad y ^ 3))
      = -κ * (3 / rad y - (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) / rad y ^ 3) := by ring
    _ = -κ * (3 / rad y - rad y ^ 2 / rad y ^ 3) := by rw [← h2]
    _ = -(2 * κ / rad y) := by
      rcases eq_or_ne (rad y) 0 with h | hR
      · rw [h]; simp
      · field_simp; ring

theorem point_identity (c g : ℝ) (hc : 0 < c) {ψ : P3 → ℝ} (hψ : ContDiff ℝ 1 ψ) {ε : ℝ}
    (hε : 0 < ε) (h0 : ∀ y, rad y < ε → ψ y = 0) (y : P3) :
    wholeDensity c g ψ y + g ^ 2 / (4 * c) * ψ y ^ 2 =
      sqPart c (g / (2 * c)) ψ y + ∑ i, fderiv ℝ (flux c (g / (2 * c)) ψ i) y (ax i) := by
  have hc0 : c ≠ 0 := hc.ne'
  set κ := g / (2 * c) with hκ
  have hg : g = 2 * c * κ := by rw [hκ]; field_simp
  by_cases hy : rad y < ε
  · have hz := eventually_zero_near hε h0 hy
    have hψy : ψ y = 0 := h0 y hy
    have hd : fderiv ℝ ψ y = 0 := fderiv_zero_near hε h0 hy
    have hfl : ∀ i, fderiv ℝ (flux c κ ψ i) y = 0 := by
      intro i
      rw [(flux_eventually_zero hz).fderiv_eq]
      simp
    simp [wholeDensity, sqPart, hψy, hd, hfl]
  · push_neg at hy
    have hR : rad y ≠ 0 := (rad_pos_of_le hε hy).ne'
    unfold wholeDensity sqPart
    simp only [Fin.sum_univ_three]
    rw [fderiv_flux c κ hψ hε h0 0 hy, fderiv_flux c κ hψ hε h0 1 hy,
      fderiv_flux c κ hψ hε h0 2 hy]
    have hsa := square_algebra c κ (ψ y) (rad y) (fderiv ℝ ψ y (ax 0)) (fderiv ℝ ψ y (ax 1))
      (fderiv ℝ ψ y (ax 2)) (fieldV κ 0 y) (fieldV κ 1 y) (fieldV κ 2 y)
      (-κ * (1 / rad y - y 0 ^ 2 / rad y ^ 3)) (-κ * (1 / rad y - y 1 ^ 2 / rad y ^ 3))
      (-κ * (1 / rad y - y 2 ^ 2 / rad y ^ 3)) (fieldV_sq_sum κ hR) (div_sum κ y)
    rw [hg]
    rw [← hsa]

theorem continuous_fieldV_mul {κ : ℝ} {ψ : P3 → ℝ} (hψ : ContDiff ℝ 1 ψ) {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ y, rad y < ε → ψ y = 0) (i : Fin 3) :
    Continuous (fun y => fieldV κ i y * ψ y) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : rad y < ε
  · have hz := eventually_zero_near hε h0 hy
    apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [hz] with z hzz
    simp [hzz]
  · push_neg at hy
    have hR : rad y ≠ 0 := (rad_pos_of_le hε hy).ne'
    unfold fieldV
    exact ((continuousAt_const.mul (continuous_apply i).continuousAt).div
      continuous_rad.continuousAt hR).mul hψ.continuous.continuousAt

theorem whole_least_energy (c g : ℝ) (hc : 0 < c) {ψ : P3 → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hcs : HasCompactSupport ψ) {ε : ℝ} (hε : 0 < ε) (h0 : ∀ y, rad y < ε → ψ y = 0) :
    -(g ^ 2 / (4 * c)) * ∫ y, ψ y ^ 2 ≤ ∫ y, wholeDensity c g ψ y := by
  set κ := g / (2 * c) with hκ

  have hψ2 : Integrable (fun y => ψ y ^ 2) volume := by
    apply (hψ.continuous.pow 2).integrable_of_hasCompactSupport
    exact HasCompactSupport.intro hcs (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy])
  have hdc : ∀ i, Continuous (fun y => fderiv ℝ ψ y (ax i)) := fun i =>
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hS : Integrable (sqPart c κ ψ) volume := by
    apply Continuous.integrable_of_hasCompactSupport
    · unfold sqPart
      exact continuous_const.mul (continuous_finset_sum _ (fun i _ =>
        ((hdc i).sub (continuous_fieldV_mul hψ hε h0 i)).pow 2))
    · apply HasCompactSupport.intro hcs
      intro y hy
      have hd : fderiv ℝ ψ y = 0 := fderiv_zero_off (ψ := ψ) hy
      have hz : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
      unfold sqPart
      rw [hd, hz]
      simp
  have hFi : ∀ i, Integrable (fun y => fderiv ℝ (flux c κ ψ i) y (ax i)) volume := by
    intro i
    have hF := contDiff_flux c κ hψ hε h0 i
    apply Continuous.integrable_of_hasCompactSupport
    · exact (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
    · apply HasCompactSupport.intro hcs
      intro y hy
      rw [(flux_eventually_zero (notMem_tsupport_iff_eventuallyEq.mp hy)).fderiv_eq]
      simp
  have hsum : ∫ y, ∑ i, fderiv ℝ (flux c κ ψ i) y (ax i) = 0 := by
    rw [integral_finset_sum _ (fun i _ => hFi i)]
    simp [outflow_zero c κ hψ hcs hε h0]
  have hSnn : 0 ≤ ∫ y, sqPart c κ ψ y := by
    apply integral_nonneg
    intro y
    unfold sqPart
    exact mul_nonneg hc.le (Finset.sum_nonneg (fun i _ => sq_nonneg _))
  have hpt : (fun y => wholeDensity c g ψ y) = fun y =>
      (sqPart c κ ψ y + ∑ i, fderiv ℝ (flux c κ ψ i) y (ax i)) +
        (-(g ^ 2 / (4 * c))) * ψ y ^ 2 := by
    funext y
    have := point_identity c g hc hψ hε h0 y
    linarith
  have hsumi : Integrable (fun y => ∑ i, fderiv ℝ (flux c κ ψ i) y (ax i)) volume :=
    integrable_finset_sum _ (fun i _ => hFi i)
  have e1 : ∫ y, ((sqPart c κ ψ y + ∑ i, fderiv ℝ (flux c κ ψ i) y (ax i)) +
      (-(g ^ 2 / (4 * c))) * ψ y ^ 2) =
      (∫ y, (sqPart c κ ψ y + ∑ i, fderiv ℝ (flux c κ ψ i) y (ax i))) +
        ∫ y, (-(g ^ 2 / (4 * c))) * ψ y ^ 2 :=
    integral_add (f := fun y => sqPart c κ ψ y + ∑ i, fderiv ℝ (flux c κ ψ i) y (ax i))
      (g := fun y => (-(g ^ 2 / (4 * c))) * ψ y ^ 2) (hS.add hsumi) (hψ2.const_mul _)
  have e2 : ∫ y, (sqPart c κ ψ y + ∑ i, fderiv ℝ (flux c κ ψ i) y (ax i)) =
      (∫ y, sqPart c κ ψ y) + ∫ y, ∑ i, fderiv ℝ (flux c κ ψ i) y (ax i) :=
    integral_add (f := fun y => sqPart c κ ψ y)
      (g := fun y => ∑ i, fderiv ℝ (flux c κ ψ i) y (ax i)) hS hsumi
  rw [hpt, e1, e2, hsum, integral_const_mul]
  linarith

end

end RecognitionPhysics.Physics.HeldLevels

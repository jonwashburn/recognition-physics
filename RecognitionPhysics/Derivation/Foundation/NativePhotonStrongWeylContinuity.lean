import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialGram

noncomputable section
set_option maxHeartbeats 400000

set_option synthInstance.maxHeartbeats 100000

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonStrongWeylContinuity

open NativePhotonPhysicalField NativePhotonExponentialVector
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonFiniteWeyl
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialGram
open Filter
open scoped InnerProductSpace Topology

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

theorem amplitude_continuous (g : Sector 1) :
    Continuous (fun z : Sector 1 => amplitude z g) := by
  unfold amplitude
  fun_prop

theorem coherent_kernel_continuous (g : Sector 1) :
    Continuous (fun z : Sector 1 =>
      ((starRingEnd ℂ) (amplitude z g) * amplitude z g *
          Complex.exp (inner ℂ (g + z) (g + z)) -
       (starRingEnd ℂ) (amplitude z g) *
          Complex.exp (inner ℂ (g + z) g) -
       amplitude z g * Complex.exp (inner ℂ g (g + z)) +
       Complex.exp (inner ℂ g g)).re) := by
  have ha : Continuous (fun z : Sector 1 => amplitude z g) :=
    amplitude_continuous g
  have hconj : Continuous (fun z : Sector 1 =>
      (starRingEnd ℂ) (amplitude z g)) :=
    Complex.continuous_conj.comp ha
  have h₁ : Continuous (fun z : Sector 1 => inner ℂ (g + z) (g + z)) := by
    fun_prop
  have h₂ : Continuous (fun z : Sector 1 => inner ℂ (g + z) g) := by
    fun_prop
  have h₃ : Continuous (fun z : Sector 1 => inner ℂ g (g + z)) := by
    fun_prop
  have he₁ := Complex.continuous_exp.comp h₁
  have he₂ := Complex.continuous_exp.comp h₂
  have he₃ := Complex.continuous_exp.comp h₃
  have he₄ : Continuous (fun _ : Sector 1 => Complex.exp (inner ℂ g g)) :=
    continuous_const
  have ht₁ : Continuous (fun z : Sector 1 =>
      (starRingEnd ℂ) (amplitude z g) * amplitude z g *
        Complex.exp (inner ℂ (g + z) (g + z))) :=
    (hconj.mul ha).mul he₁
  have ht₂ : Continuous (fun z : Sector 1 =>
      (starRingEnd ℂ) (amplitude z g) *
        Complex.exp (inner ℂ (g + z) g)) := hconj.mul he₂
  have ht₃ : Continuous (fun z : Sector 1 =>
      amplitude z g * Complex.exp (inner ℂ g (g + z))) := ha.mul he₃
  exact Complex.continuous_re.comp ((ht₁.sub ht₂).sub ht₃ |>.add he₄)

theorem coherent_weyl_norm_sq_formula (z g : Sector 1) :
    ‖fullWeyl z (exponentialVector g) - exponentialVector g‖ ^ 2 =
      ((starRingEnd ℂ) (amplitude z g) * amplitude z g *
          Complex.exp (inner ℂ (g + z) (g + z)) -
       (starRingEnd ℂ) (amplitude z g) *
          Complex.exp (inner ℂ (g + z) g) -
       amplitude z g * Complex.exp (inner ℂ g (g + z)) +
       Complex.exp (inner ℂ g g)).re := by
  rw [@norm_sq_eq_re_inner ℂ Carrier _ _ _]
  simp only [inner_sub_left, inner_sub_right, fullWeyl_generator,
    inner_smul_left, inner_smul_right, exponentialVector_inner]
  have hcomplex :
      amplitude z g *
          ((starRingEnd ℂ) (amplitude z g) *
              Complex.exp (inner ℂ (g + z) (g + z)) -
            Complex.exp (inner ℂ g (g + z))) -
        ((starRingEnd ℂ) (amplitude z g) *
              Complex.exp (inner ℂ (g + z) g) -
            Complex.exp (inner ℂ g g)) =
      (starRingEnd ℂ) (amplitude z g) * amplitude z g *
          Complex.exp (inner ℂ (g + z) (g + z)) -
        (starRingEnd ℂ) (amplitude z g) *
          Complex.exp (inner ℂ (g + z) g) -
        amplitude z g * Complex.exp (inner ℂ g (g + z)) +
      Complex.exp (inner ℂ g g) := by
    let a : ℂ := amplitude z g
    let p : ℂ := Complex.exp (inner ℂ (g + z) (g + z))
    let q : ℂ := Complex.exp (inner ℂ (g + z) g)
    let r : ℂ := Complex.exp (inner ℂ g (g + z))
    let s : ℂ := Complex.exp (inner ℂ g g)
    change a * ((starRingEnd ℂ) a * p - r) -
        ((starRingEnd ℂ) a * q - s) =
      (starRingEnd ℂ) a * a * p - (starRingEnd ℂ) a * q - a * r + s
    ring
  rw [hcomplex]
  rfl

theorem coherent_weyl_norm_sq_tendsto_zero (g : Sector 1) :
    Tendsto (fun z : Sector 1 =>
      ‖fullWeyl z (exponentialVector g) - exponentialVector g‖ ^ 2)
      (𝓝 0) (𝓝 0) := by
  have hk := (coherent_kernel_continuous g).continuousAt (x := (0 : Sector 1)) |>.tendsto
  have hzero :
      ((starRingEnd ℂ) (amplitude 0 g) * amplitude 0 g *
          Complex.exp (inner ℂ (g + 0) (g + 0)) -
       (starRingEnd ℂ) (amplitude 0 g) *
          Complex.exp (inner ℂ (g + 0) g) -
       amplitude 0 g * Complex.exp (inner ℂ g (g + 0)) +
       Complex.exp (inner ℂ g g)).re = 0 := by
    simp [amplitude]
  rw [hzero] at hk
  convert hk using 1
  exact funext (fun z => coherent_weyl_norm_sq_formula z g)

theorem coherent_weyl_tendsto_zero (g : Sector 1) :
    Tendsto (fun z : Sector 1 =>
      fullWeyl z (exponentialVector g) - exponentialVector g)
      (𝓝 0) (𝓝 0) := by
  have hs := (coherent_weyl_norm_sq_tendsto_zero g).sqrt
  have hn : Tendsto (fun z : Sector 1 =>
      ‖fullWeyl z (exponentialVector g) - exponentialVector g‖)
      (𝓝 0) (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hn

theorem exponentialSpan_weyl_tendsto_zero (x : exponentialSpan) :
    Tendsto (fun z : Sector 1 =>
      fullWeyl z (x : Carrier) - (x : Carrier)) (𝓝 0) (𝓝 0) := by
  rcases x with ⟨x, hx⟩
  have hspan : ∀ y : Carrier, y ∈
      Submodule.span ℂ (Set.range (fun g : Sector 1 => exponentialVector g)) →
      Tendsto (fun z : Sector 1 => fullWeyl z y - y) (𝓝 0) (𝓝 0) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨g, rfl⟩ := hy
        exact coherent_weyl_tendsto_zero g
    | zero =>
        simp only [map_zero, sub_self]
        exact tendsto_const_nhds
    | add y v hy hv hy' hv' =>
        have h := hy'.add hv'
        have heq : (fun z : Sector 1 =>
            fullWeyl z (y + v) - (y + v)) =
            (fun z : Sector 1 =>
              (fullWeyl z y - y) + (fullWeyl z v - v)) := by
          funext z
          simp only [map_add]
          abel
        rw [heq]
        simpa only [add_zero] using h
    | smul c y hy hy' =>
        have h := hy'.const_smul c
        have heq : (fun z : Sector 1 =>
            fullWeyl z (c • y) - c • y) =
            (fun z : Sector 1 => c • (fullWeyl z y - y)) := by
          funext z
          simp only [map_smul, smul_sub]
        rw [heq]
        simpa only [smul_zero] using h
  have hx' : x ∈ Submodule.span ℂ
      (Set.range (fun g : Sector 1 => exponentialVector g)) := by
    simpa only [exponentialSpan_eq] using hx
  exact hspan x hx'

private theorem dense_isometry_tendsto_zero
    {A E D : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (W : A → E ≃ₗᵢ[ℂ] E) (l : Filter A) (i : D → E)
    (hi : DenseRange i)
    (h : ∀ d, Tendsto (fun z => W z (i d) - i d) l (𝓝 0))
    (ψ : E) : Tendsto (fun z => W z ψ - ψ) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨x, hx⟩ := (Metric.denseRange_iff.mp hi) ψ (ε / 4) (by linarith)
  have hsmall := (Metric.tendsto_nhds.mp (h x)) (ε / 2) (by linarith)
  filter_upwards [hsmall] with z hz
  rw [dist_eq_norm, sub_zero]
  have hsplit : W z ψ - ψ = (W z ψ - W z (i x)) +
      (W z (i x) - i x) + (i x - ψ) := by abel
  rw [hsplit]
  have hnorm : ‖W z ψ - W z (i x)‖ = ‖ψ - i x‖ := by
    rw [← map_sub]
    exact (W z).norm_map _
  have hx' : ‖ψ - i x‖ < ε / 4 := by
    simpa only [dist_eq_norm] using hx
  have hx'' : ‖i x - ψ‖ < ε / 4 := by
    rwa [norm_sub_rev]
  have hz' : ‖W z (i x) - i x‖ < ε / 2 := by
    simpa only [dist_eq_norm, sub_zero] using hz
  calc
    _ ≤ ‖W z ψ - W z (i x)‖ + ‖W z (i x) - i x‖ + ‖i x - ψ‖ :=
      (norm_add_le _ _).trans (_root_.add_le_add (norm_add_le _ _) le_rfl)
    _ < ε := by rw [hnorm]; linarith

theorem fullWeyl_weyl_tendsto_zero (ψ : Carrier) :
    Tendsto (fun z : Sector 1 => fullWeyl z ψ - ψ) (𝓝 0) (𝓝 0) :=
  dense_isometry_tendsto_zero fullWeyl (𝓝 0) exponentialSpan.subtype
    exponentialSpan_subtype_dense exponentialSpan_weyl_tendsto_zero ψ

theorem fullWeyl_continuous (ψ : Carrier) :
    Continuous (fun z : Sector 1 => fullWeyl z ψ) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  have ht : Tendsto (fun z : Sector 1 => z - z₀) (𝓝 z₀) (𝓝 0) := by
    simpa only [sub_self] using
      ((tendsto_id : Tendsto (fun z : Sector 1 => z) (𝓝 z₀) (𝓝 z₀)).sub_const z₀)
  have hd := (fullWeyl_weyl_tendsto_zero (fullWeyl z₀ ψ)).comp ht
  have hw : Tendsto (fun z : Sector 1 => fullWeyl (z - z₀) (fullWeyl z₀ ψ))
      (𝓝 z₀) (𝓝 (fullWeyl z₀ ψ)) := by
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using
      hd.add_const (fullWeyl z₀ ψ)
  have hc : Continuous (fun z : Sector 1 => cocycle (z - z₀) z₀) := by
    unfold cocycle
    fun_prop
  have hc₀ : cocycle (z₀ - z₀) z₀ = 1 := by
    simp only [sub_self, cocycle, inner_zero_left, Complex.zero_im,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hct : Tendsto (fun z : Sector 1 => cocycle (z - z₀) z₀)
      (𝓝 z₀) (𝓝 1) := by
    simpa only [hc₀] using hc.continuousAt.tendsto (x := z₀)
  have hall := (hct.inv₀ one_ne_zero).smul hw
  have heq (z : Sector 1) :
      (cocycle (z - z₀) z₀)⁻¹ • fullWeyl (z - z₀) (fullWeyl z₀ ψ) =
        fullWeyl z ψ := by
    rw [fullWeyl_comp, sub_add_cancel, smul_smul,
      inv_mul_cancel₀ (show cocycle (z - z₀) z₀ ≠ 0 from Complex.exp_ne_zero _),
      one_smul]
  simpa only [heq, inv_one, one_smul] using hall

end RecognitionPhysics.Derivation.Foundation.NativePhotonStrongWeylContinuity

end

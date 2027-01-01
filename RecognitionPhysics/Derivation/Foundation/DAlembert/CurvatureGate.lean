import Mathlib
import RecognitionPhysics.Derivation.Cost
import RecognitionPhysics.Derivation.Foundation.DAlembert.Counterexamples

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace DAlembert
namespace CurvatureGate

open Real Cost

noncomputable def G_of_F (F : ℝ → ℝ) (t : ℝ) : ℝ := F (Real.exp t)

noncomputable def H_of_F (F : ℝ → ℝ) (t : ℝ) : ℝ := G_of_F F t + 1

noncomputable def Gquad (t : ℝ) : ℝ := t ^ 2 / 2

noncomputable def Gcosh (t : ℝ) : ℝ := Real.cosh t - 1

noncomputable def Gspher (t : ℝ) : ℝ := Real.cos t - 1

def SatisfiesHyperbolicODE (G : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, deriv (deriv G) t = G t + 1

def SatisfiesFlatODE (G : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, deriv (deriv G) t = 1

def SatisfiesSphericalODE (G : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, deriv (deriv G) t = -(G t + 1)

theorem Gquad_satisfies_flat : SatisfiesFlatODE Gquad := by
  intro t

  have h1 : deriv Gquad = fun t => t := by
    ext s
    unfold Gquad
    have hd : HasDerivAt (fun t => t ^ 2 / 2) s s := by
      have := hasDerivAt_pow 2 s
      simp only [Nat.cast_ofNat, pow_one] at this
      have h := this.div_const 2
      convert h using 1
      ring
    exact hd.deriv
  have h2 : deriv (deriv Gquad) t = 1 := by
    rw [h1]
    simp only [deriv_id'']
  exact h2

theorem Gcosh_satisfies_hyperbolic : SatisfiesHyperbolicODE Gcosh := by
  intro t

  have h1 : deriv Gcosh = Real.sinh := by
    ext s
    unfold Gcosh
    rw [deriv_sub_const, Real.deriv_cosh]
  have h2 : deriv (deriv Gcosh) t = Real.cosh t := by
    rw [h1, Real.deriv_sinh]
  rw [h2]
  unfold Gcosh
  ring

theorem Gspher_satisfies_spherical : SatisfiesSphericalODE Gspher := by
  intro t

  have h1 : deriv Gspher = fun t => -Real.sin t := by
    ext s
    unfold Gspher
    rw [deriv_sub_const, Real.deriv_cos]
  have h2 : deriv (deriv Gspher) t = -Real.cos t := by
    rw [h1]
    have hd : HasDerivAt (fun t => -Real.sin t) (-Real.cos t) t := by
      have := Real.hasDerivAt_sin t
      exact this.neg
    exact hd.deriv
  rw [h2]
  unfold Gspher
  ring

theorem Gquad_not_hyperbolic : ¬ SatisfiesHyperbolicODE Gquad := by
  intro h
  have h0 := h 0

  have hflat := Gquad_satisfies_flat 0

  simp only [Gquad] at h0

  have h1 := h 1
  have hflat1 := Gquad_satisfies_flat 1
  simp only [Gquad] at h1

  rw [hflat1] at h1
  norm_num at h1

theorem Gcosh_not_flat : ¬ SatisfiesFlatODE Gcosh := by
  intro h
  have h1 := h 1

  have hhyp := Gcosh_satisfies_hyperbolic 1
  simp only [Gcosh] at hhyp
  rw [h1] at hhyp

  have hcosh1 : Real.cosh 1 > 1 := Real.one_lt_cosh.mpr (by norm_num : (1 : ℝ) ≠ 0)
  linarith

theorem Gspher_nonpositive : ∀ t : ℝ, Gspher t ≤ 0 := by
  intro t
  simp only [Gspher]
  have : Real.cos t ≤ 1 := Real.cos_le_one t
  linarith

theorem Gspher_negative_at_pi : Gspher Real.pi < 0 := by
  simp only [Gspher, Real.cos_pi]
  norm_num

def IsNonNegativeG (G : ℝ → ℝ) : Prop := ∀ t : ℝ, 0 ≤ G t

theorem Gspher_violates_nonnegativity : ¬ IsNonNegativeG Gspher := by
  intro h
  have := h Real.pi
  have hneg := Gspher_negative_at_pi
  linarith

inductive CurvatureType where
  | flat : CurvatureType
  | hyperbolic : CurvatureType
  | spherical : CurvatureType
  deriving DecidableEq, Repr

theorem curvature_gate_main (G : ℝ → ℝ)
    (hSmooth : ContDiff ℝ 2 G)
    (hNorm : G 0 = 0)
    (hCalib : deriv (deriv G) 0 = 1)
    (hEven : ∀ t, G (-t) = G t)
    (hNonNeg : IsNonNegativeG G)
    (hConstCurv : SatisfiesFlatODE G ∨ SatisfiesHyperbolicODE G ∨ SatisfiesSphericalODE G) :

    SatisfiesFlatODE G ∨ SatisfiesHyperbolicODE G := by
  rcases hConstCurv with hFlat | hHyp | hSpher
  · left; exact hFlat
  · right; exact hHyp
  ·

    exfalso

    have hcalib_spher := hSpher 0
    rw [hNorm] at hcalib_spher
    simp at hcalib_spher

    rw [hCalib] at hcalib_spher
    norm_num at hcalib_spher

theorem curvature_gate_dichotomy (G : ℝ → ℝ)
    (hNorm : G 0 = 0)
    (hCalib : deriv (deriv G) 0 = 1)
    (hConstCurv : SatisfiesFlatODE G ∨ SatisfiesHyperbolicODE G ∨ SatisfiesSphericalODE G) :
    SatisfiesFlatODE G ∨ SatisfiesHyperbolicODE G := by
  rcases hConstCurv with hFlat | hHyp | hSpher
  · left; exact hFlat
  · right; exact hHyp
  · exfalso
    have hcalib_spher := hSpher 0
    rw [hNorm] at hcalib_spher
    simp at hcalib_spher
    rw [hCalib] at hcalib_spher
    norm_num at hcalib_spher

theorem curvature_gate_summary :

    SatisfiesFlatODE Gquad ∧ Gquad 0 = 0 ∧ deriv (deriv Gquad) 0 = 1 ∧

    SatisfiesHyperbolicODE Gcosh ∧ Gcosh 0 = 0 ∧ deriv (deriv Gcosh) 0 = 1 ∧

    SatisfiesSphericalODE Gspher ∧ Gspher 0 = 0 ∧ deriv (deriv Gspher) 0 = -1 := by
  refine ⟨Gquad_satisfies_flat, ?_, ?_, Gcosh_satisfies_hyperbolic, ?_, ?_,
          Gspher_satisfies_spherical, ?_, ?_⟩
  · simp [Gquad]
  · have := Gquad_satisfies_flat 0; exact this
  · simp [Gcosh, Real.cosh_zero]
  · have := Gcosh_satisfies_hyperbolic 0
    simp [Gcosh, Real.cosh_zero] at this ⊢
    exact this
  · simp [Gspher, Real.cos_zero]
  · have := Gspher_satisfies_spherical 0
    simp [Gspher, Real.cos_zero] at this ⊢
    exact this

end CurvatureGate
end DAlembert
end Foundation
end RecognitionPhysics.Derivation

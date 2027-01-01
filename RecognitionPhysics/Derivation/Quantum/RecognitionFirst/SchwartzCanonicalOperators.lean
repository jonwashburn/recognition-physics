import Mathlib.Analysis.Distribution.SchwartzSpace
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

noncomputable section

namespace RecognitionPhysics.Derivation.Quantum.RecognitionFirst.SchwartzCanonicalOperators

open MeasureTheory

abbrev Domain := SchwartzMap ℝ ℂ
abbrev Hilbert := Lp ℂ 2 (volume : Measure ℝ)

def position : Domain →L[ℂ] Domain :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ)
    Complex.ofRealCLM.hasTemperateGrowth

def momentum (action : ℝ) : Domain →L[ℂ] Domain :=
  (-Complex.I * (action : ℂ)) • SchwartzMap.derivCLM ℂ

@[simp] theorem position_apply (f : Domain) (x : ℝ) :
    position f x = (x : ℂ) * f x := by
  change f x * (x : ℂ) = _
  ring

@[simp] theorem momentum_apply (action : ℝ) (f : Domain) (x : ℝ) :
    momentum action f x = -Complex.I * (action : ℂ) * deriv f x := rfl

theorem deriv_position (f : Domain) (x : ℝ) :
    deriv (position f) x = f x + (x : ℂ) * deriv f x := by
  have h := (Complex.ofRealCLM.hasDerivAt).mul (f.hasDerivAt x)
  have hp : (position f : ℝ → ℂ) = fun y : ℝ => (y : ℂ) * f y :=
    funext (position_apply f)
  rw [hp]
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using h.deriv

theorem canonical_commutator (action : ℝ) (f : Domain) :
    position (momentum action f) - momentum action (position f) =
      (Complex.I * (action : ℂ)) • f := by
  ext x
  simp only [SchwartzMap.sub_apply, SchwartzMap.smul_apply, position_apply,
    momentum_apply, deriv_position, smul_eq_mul]
  ring

def inclusion : Domain →L[ℂ] Hilbert := SchwartzMap.toLpCLM ℂ ℂ 2 volume

theorem inclusion_injective : Function.Injective inclusion :=
  SchwartzMap.injective_toLp 2 volume

theorem inclusion_dense : DenseRange inclusion := by
  exact SchwartzMap.denseRange_toLpCLM (F := ℂ) (by norm_num : (2 : ENNReal) ≠ ⊤)

theorem inner_inclusion (f g : Domain) :
    inner ℂ (inclusion f) (inclusion g) = ∫ x : ℝ, star (f x) * g x := by
  change inner ℂ (f.toLp 2 volume) (g.toLp 2 volume) = _
  rw [SchwartzMap.inner_toL2_toL2_eq f g volume]
  congr 1
  funext x
  simp only [RCLike.inner_apply', Complex.star_def]

theorem position_symmetric (f g : Domain) :
    inner ℂ (inclusion (position f)) (inclusion g) =
      inner ℂ (inclusion f) (inclusion (position g)) := by
  simp only [inner_inclusion, position_apply]
  congr 1
  funext x
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
  ring

theorem integral_star_deriv (f g : Domain) :
    (∫ x : ℝ, star (f x) * deriv g x) =
      -(∫ x : ℝ, star (deriv f x) * g x) := by
  exact SchwartzMap.integral_bilinear_deriv_right_eq_neg_left f g
    ((ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap)

theorem momentum_symmetric (action : ℝ) (f g : Domain) :
    inner ℂ (inclusion (momentum action f)) (inclusion g) =
      inner ℂ (inclusion f) (inclusion (momentum action g)) := by
  simp only [inner_inclusion, momentum_apply]
  have hl : (fun x : ℝ => star (-Complex.I * (action : ℂ) * deriv f x) * g x) =
      fun x => (Complex.I * (action : ℂ)) * (star (deriv f x) * g x) := by
    funext x
    simp only [star_mul, star_neg, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      neg_neg]
    ring
  have hr : (fun x : ℝ => star (f x) * (-Complex.I * (action : ℂ) * deriv g x)) =
      fun x => (-Complex.I * (action : ℂ)) * (star (f x) * deriv g x) := by
    funext x
    ring
  rw [hl, hr, integral_const_mul, integral_const_mul, integral_star_deriv]
  ring

theorem canonical_commutator_L2 (action : ℝ) (f : Domain) :
    inclusion (position (momentum action f)) -
      inclusion (momentum action (position f)) =
        (Complex.I * (action : ℂ)) • inclusion f := by
  rw [← map_sub, canonical_commutator, map_smul]

end RecognitionPhysics.Derivation.Quantum.RecognitionFirst.SchwartzCanonicalOperators

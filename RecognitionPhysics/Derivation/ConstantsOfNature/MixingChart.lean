import RecognitionPhysics.Derivation.ConstantsOfNature.MixingQuartet

namespace RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing

open ParameterObservables Real
open scoped Real ComplexConjugate
noncomputable section

def Angle (x : ℝ) : Prop := x ∈ Set.Icc 0 (π / 2)

def Phase (t : ℝ) : Prop := t ∈ Set.Ioc (-π) π

def Chart (m : Mixing) : Prop :=
  Angle (m 0) ∧ Angle (m 1) ∧ Angle (m 2) ∧ Phase (m 3)

def pack (x y z t : ℝ) : Mixing := ![x,y,z,t]

theorem pack_slots (m : Mixing) : pack (m 0) (m 1) (m 2) (m 3) = m := by
  ext i
  fin_cases i <;> rfl

def sample (m : Mixing) : Reading := observe (entries (m 0) (m 1) (m 2) (m 3))

def Matches (r : Reading) (m : Mixing) : Prop := Chart m ∧ sample m = r

def center (x y z : ℝ) : ℝ := (sin x * cos z)^2 + (cos x * sin z * sin y)^2

def arm (x y z : ℝ) : ℝ := (sin x * cos z) * (cos x * sin z * sin y)

def strength (x y z : ℝ) : ℝ := cos y ^ 2 * arm x y z

theorem quartet_im (x y z t : ℝ) :
    (quartet (entries x y z t)).im = strength x y z * sin t := by
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin, entries, quartet, strength, arm, Complex.mul_re, Complex.mul_im]
  ring

theorem mu1_square (x y z t : ℝ) :
    Complex.normSq (entries x y z t).mu1 = center x y z + 2 * arm x y z * cos t := by
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin, Complex.normSq_apply, entries, Complex.mul_re, Complex.mul_im, center, arm]
  linear_combination (cos x * sin z * sin y)^2 * sin_sq_add_cos_sq t

theorem sample_pack (x y z t : ℝ) :
    sample (pack x y z t) =
      ⟨sin y ^ 2, sin x ^ 2 * cos y ^ 2, sin z ^ 2 * cos y ^ 2,
       center x y z + 2 * arm x y z * cos t, strength x y z * sin t⟩ := by
  change observe (entries x y z t) = _
  unfold observe
  rw [quartet_im, mu1_square]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin, entries, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  constructor
  · linear_combination sin y ^ 2 * sin_sq_add_cos_sq t
  constructor <;> ring

end
end RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing

import RecognitionPhysics.Derivation.Foundation.NativePhotonStrongWeylContinuity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonWeylScalarDerivative

open NativePhotonPhysicalField NativePhotonExponentialVector
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonFiniteWeyl
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialGram
open scoped InnerProductSpace
set_option maxHeartbeats 600000

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

theorem exponential_weyl_kernel (z f g : Sector 1) :
    inner ℂ (exponentialVector f) (fullWeyl z (exponentialVector g)) =
      Complex.exp (inner ℂ f g + inner ℂ f z - inner ℂ z g - inner ℂ z z / 2) := by
  rw [fullWeyl_generator, inner_smul_right, amplitude, exponentialVector_inner,
    ← Complex.exp_add, inner_add_right]
  congr 1
  ring

theorem real_path_kernel (z f g : Sector 1) (t : ℝ) :
    inner ℂ (exponentialVector f) (fullWeyl (t • z) (exponentialVector g)) =
      Complex.exp (inner ℂ f g + (t : ℂ) * (inner ℂ f z - inner ℂ z g) -
        (t : ℂ)^2 * inner ℂ z z / 2) := by
  rw [exponential_weyl_kernel]
  simp only [inner_smul_left_eq_smul, inner_smul_right_eq_smul,
    Algebra.smul_def]
  change Complex.exp (inner ℂ f g + (t : ℂ) * inner ℂ f z -
    (t : ℂ) * inner ℂ z g - (t : ℂ) * ((t : ℂ) * inner ℂ z z) / 2) = _
  congr 1
  ring

private theorem exp_quadratic_hasDerivAt (c a q : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (c + (s : ℂ)*a - (s : ℂ)^2*q/2))
      (Complex.exp (c + (t : ℂ)*a - (t : ℂ)^2*q/2) * (a - (t : ℂ)*q)) t := by
  have h := ((((hasDerivAt_id (t : ℂ)).mul_const a).const_add c).sub
    (((hasDerivAt_id (t : ℂ)).pow 2).mul_const q |>.div_const 2)).cexp
  have heq : (1 * a - (2 * (t : ℂ) ^ (2-1) * 1) * q / 2) = a - (t : ℂ)*q := by
    norm_num
    ring
  convert h.comp_ofReal using 1 <;>
    simp only [Pi.sub_apply, Pi.pow_apply, id_eq] <;> ring

theorem exponential_weyl_hasDerivAt (z f g : Sector 1) (t : ℝ) :
    HasDerivAt (fun s : ℝ =>
      inner ℂ (exponentialVector f) (fullWeyl (s • z) (exponentialVector g)))
      (inner ℂ (exponentialVector f) (fullWeyl (t • z) (exponentialVector g)) *
        (inner ℂ f z - inner ℂ z g - (t : ℂ) * inner ℂ z z)) t := by
  simp only [real_path_kernel]
  exact exp_quadratic_hasDerivAt _ _ _ _

open NativePhotonCreation NativePhotonFockOperators NativePhotonExponentialEigenvector

def exponentialAntiField (z g : Sector 1) : Carrier :=
  creation z ⟨exponentialVector g, exponentialVector_mem_creation g z⟩ -
    annihilation z ⟨exponentialVector g, exponentialVector_mem_annihilation g z⟩

theorem exponential_creation_inner (z f g : Sector 1) :
    inner ℂ (exponentialVector f)
      (creation z ⟨exponentialVector g, exponentialVector_mem_creation g z⟩) =
      inner ℂ f z * inner ℂ (exponentialVector f) (exponentialVector g) := by
  have hp := NativePhotonFockShift.raising_isFormalAdjoint_lowering
    (fun n => createSector n z)
    ⟨exponentialVector g, exponentialVector_mem_creation g z⟩
    ⟨exponentialVector f, exponentialVector_mem_annihilation f z⟩
  change inner ℂ (creation z ⟨exponentialVector g, _⟩) (exponentialVector f) =
    inner ℂ (exponentialVector g) (annihilation z ⟨exponentialVector f, _⟩) at hp
  rw [annihilation_exponentialVector, inner_smul_right] at hp
  simpa only [map_mul, inner_conj_symm] using congrArg (starRingEnd ℂ) hp

theorem inner_weyl_translate (d : Sector 1) (u v : Carrier) :
    inner ℂ (fullWeyl (-d) u) v = inner ℂ u (fullWeyl d v) := by
  have h := (fullWeyl d).inner_map_map ((fullWeyl d).symm u) v
  rw [LinearIsometryEquiv.apply_symm_apply, fullWeyl_symm_apply] at h
  exact h.symm

theorem weyl_creation_kernel (d z f g : Sector 1) :
    inner ℂ (exponentialVector f)
      (fullWeyl d (creation z ⟨exponentialVector g, exponentialVector_mem_creation g z⟩)) =
      (inner ℂ f z - inner ℂ d z) *
        inner ℂ (exponentialVector f) (fullWeyl d (exponentialVector g)) := by
  rw [← inner_weyl_translate, ← inner_weyl_translate]
  simp only [fullWeyl_generator, inner_smul_left, exponential_creation_inner,
    inner_add_left, inner_neg_left]
  ring

theorem exponential_weyl_generator_hasDerivAt (z f g : Sector 1) (t : ℝ) :
    HasDerivAt (fun s : ℝ =>
      inner ℂ (exponentialVector f) (fullWeyl (s • z) (exponentialVector g)))
      (inner ℂ (exponentialVector f) (fullWeyl (t • z) (exponentialAntiField z g))) t := by
  have hd := exponential_weyl_hasDerivAt z f g t
  have heq : inner ℂ (exponentialVector f)
      (fullWeyl (t • z) (exponentialAntiField z g)) =
      inner ℂ (exponentialVector f) (fullWeyl (t • z) (exponentialVector g)) *
        (inner ℂ f z - inner ℂ z g - (t : ℂ) * inner ℂ z z) := by
    simp only [exponentialAntiField, map_sub, inner_sub_right, weyl_creation_kernel,
      annihilation_exponentialVector, map_smul, inner_smul_right,
      inner_smul_left_eq_smul, Algebra.smul_def]
    change (inner ℂ f z - (t : ℂ) * inner ℂ z z) *
      inner ℂ (exponentialVector f) (fullWeyl (t • z) (exponentialVector g)) -
      inner ℂ z g * inner ℂ (exponentialVector f)
        (fullWeyl (t • z) (exponentialVector g)) = _
    ring
  rw [heq]
  exact hd

end RecognitionPhysics.Derivation.Foundation.NativePhotonWeylScalarDerivative
end

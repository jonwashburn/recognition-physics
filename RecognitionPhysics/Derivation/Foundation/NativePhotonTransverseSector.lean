import RecognitionPhysics.Derivation.Foundation.NativePhotonFreeField
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Topology.Algebra.Module.LinearMap

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonTransverseSector

open MeasureTheory
open NativePhotonDispersion NativePhotonMomentumMeasure NativePhotonFreeField
open scoped BigOperators ENNReal

noncomputable section

abbrev ScalarSector (n : ℕ) : Type := Lp ℂ 2 (sectorMeasure n)

def cubicRow (n : ℕ) (j : Fin n) (a : Fin 3) (k : Fin n → Momentum) : ℂ :=
  1 - Complex.exp (Complex.I * (k j a : ℂ))

theorem cubicRow_continuous (n : ℕ) (j : Fin n) (a : Fin 3) :
    Continuous (cubicRow n j a) := by
  unfold cubicRow
  fun_prop

theorem cubicRow_norm_le (n : ℕ) (j : Fin n) (a : Fin 3) (k : Fin n → Momentum) :
    ‖cubicRow n j a k‖ ≤ 2 := by
  calc
    ‖cubicRow n j a k‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (Complex.I * (k j a : ℂ))‖ :=
      norm_sub_le _ _
    _ = 2 := by
      rw [norm_one, Complex.norm_exp_I_mul_ofReal]
      norm_num

theorem cubicRow_memLp_top (n : ℕ) (j : Fin n) (a : Fin 3) :
    MemLp (cubicRow n j a) ∞ (sectorMeasure n) := by
  apply memLp_top_of_bound (cubicRow_continuous n j a).aestronglyMeasurable 2
  exact Filter.Eventually.of_forall (cubicRow_norm_le n j a)

def rowWeight (n : ℕ) (j : Fin n) (a : Fin 3) : Lp ℂ ∞ (sectorMeasure n) :=
  (cubicRow_memLp_top n j a).toLp (cubicRow n j a)

theorem rowWeight_ae (n : ℕ) (j : Fin n) (a : Fin 3) :
    rowWeight n j a =ᵐ[sectorMeasure n] cubicRow n j a :=
  (cubicRow_memLp_top n j a).coeFn_toLp

def rowMultiplier (n : ℕ) (j : Fin n) (a : Fin 3) : ScalarSector n →L[ℂ] ScalarSector n :=
  ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL
    (sectorMeasure n) ∞ 2 2) (rowWeight n j a)

theorem rowMultiplier_ae (n : ℕ) (j : Fin n) (a : Fin 3) (f : ScalarSector n) :
    rowMultiplier n j a f =ᵐ[sectorMeasure n] fun k => cubicRow n j a k * f k := by
  change (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holder 2
    (rowWeight n j a) f =ᵐ[sectorMeasure n] fun k => cubicRow n j a k * f k
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder
    (r := 2) (rowWeight n j a) f, rowWeight_ae n j a] with k hk hw
  simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, hw] using hk

def coefficientMap (n : ℕ) (p : Fin n → Fin 3) : Polarization n →L[ℂ] ℂ :=
  PiLp.proj (𝕜 := ℂ) (p := 2) (β := fun _ : Fin n → Fin 3 => ℂ) p

@[simp] theorem coefficientMap_apply (n : ℕ) (p : Fin n → Fin 3) (v : Polarization n) :
    coefficientMap n p v = v p := rfl

def coefficient (n : ℕ) (p : Fin n → Fin 3) : RawSector n →L[ℂ] ScalarSector n :=
  (coefficientMap n p).compLpL 2 (sectorMeasure n)

theorem coefficient_ae (n : ℕ) (p : Fin n → Fin 3) (f : RawSector n) :
    coefficient n p f =ᵐ[sectorMeasure n] fun k => f k p := by
  simpa only [coefficient, coefficientMap_apply] using (coefficientMap n p).coeFn_compLpL f

def contractionTerm (n : ℕ) (j : Fin n) (p : Fin n → Fin 3) (a : Fin 3) :
    RawSector n →L[ℂ] ScalarSector n :=
  (rowMultiplier n j a).comp (coefficient n (Function.update p j a))

theorem contractionTerm_ae (n : ℕ) (j : Fin n) (p : Fin n → Fin 3)
    (a : Fin 3) (f : RawSector n) :
    contractionTerm n j p a f =ᵐ[sectorMeasure n]
      fun k => cubicRow n j a k * f k (Function.update p j a) := by
  filter_upwards [rowMultiplier_ae n j a (coefficient n (Function.update p j a) f),
    coefficient_ae n (Function.update p j a) f] with k hm hc
  change rowMultiplier n j a (coefficient n (Function.update p j a) f) k = _
  rw [hm, hc]

def contraction (n : ℕ) (j : Fin n) (p : Fin n → Fin 3) :
    RawSector n →L[ℂ] ScalarSector n := ∑ a : Fin 3, contractionTerm n j p a

def divergenceValue (n : ℕ) (j : Fin n) (p : Fin n → Fin 3)
    (k : Fin n → Momentum) (v : Polarization n) : ℂ :=
  ∑ a : Fin 3, cubicRow n j a k * v (Function.update p j a)

theorem divergenceValue_smul (n : ℕ) (j : Fin n) (p : Fin n → Fin 3)
    (k : Fin n → Momentum) (c : ℂ) (v : Polarization n) :
    divergenceValue n j p k (c • v) = c * divergenceValue n j p k v := by
  unfold divergenceValue
  simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact mul_left_comm _ _ _

private theorem scalar_sum_ae (n : ℕ) (g : Fin 3 → ScalarSector n) (s : Finset (Fin 3)) :
    ((∑ a ∈ s, g a) : ScalarSector n) =ᵐ[sectorMeasure n]
      fun k => ∑ a ∈ s, g a k := by
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using (Lp.coeFn_zero ℂ 2 (sectorMeasure n))
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (g a) (∑ b ∈ s, g b), ih] with k hadd hsum
      exact hadd.trans (congrArg (fun z : ℂ => g a k + z) hsum)

theorem contraction_ae (n : ℕ) (j : Fin n) (p : Fin n → Fin 3) (f : RawSector n) :
    contraction n j p f =ᵐ[sectorMeasure n] fun k => divergenceValue n j p k (f k) := by
  have ht : ∀ᵐ k ∂sectorMeasure n, ∀ a : Fin 3, contractionTerm n j p a f k =
      cubicRow n j a k * f k (Function.update p j a) :=
    ae_all_iff.mpr fun a => contractionTerm_ae n j p a f
  have hs := scalar_sum_ae n (fun a => contractionTerm n j p a f) Finset.univ
  simp only [contraction, ContinuousLinearMap.sum_apply]
  filter_upwards [hs, ht] with k hk ht
  exact hk.trans (Finset.sum_congr rfl fun a _ => ht a)

theorem contraction_ae_explicit (n : ℕ) (j : Fin n) (p : Fin n → Fin 3) (f : RawSector n) :
    contraction n j p f =ᵐ[sectorMeasure n] fun k => ∑ a : Fin 3,
      (1 - Complex.exp (Complex.I * (k j a : ℂ))) * f k (Function.update p j a) :=
  contraction_ae n j p f

theorem contraction_eq_zero_iff (n : ℕ) (j : Fin n) (p : Fin n → Fin 3) (f : RawSector n) :
    contraction n j p f = 0 ↔ ∀ᵐ k ∂sectorMeasure n, divergenceValue n j p k (f k) = 0 := by
  constructor
  · intro hf
    filter_upwards [contraction_ae n j p f, Lp.coeFn_zero ℂ 2 (sectorMeasure n)] with k hk hz
    rw [hf, hz] at hk
    exact hk.symm
  · intro hf
    apply Lp.ext
    filter_upwards [contraction_ae n j p f, hf, Lp.coeFn_zero ℂ 2 (sectorMeasure n)]
      with k hk hf hz
    exact hk.trans (hf.trans hz.symm)

def transverseSubmodule (n : ℕ) : Submodule ℂ (RawSector n) :=
  ⨅ j : Fin n, ⨅ p : Fin n → Fin 3, LinearMap.ker (contraction n j p).toLinearMap

theorem mem_transverseSubmodule (n : ℕ) (f : RawSector n) :
    f ∈ transverseSubmodule n ↔ ∀ (j : Fin n) (p : Fin n → Fin 3), contraction n j p f = 0 := by
  simp only [transverseSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]
  rfl

theorem mem_transverseSubmodule_iff_ae (n : ℕ) (f : RawSector n) :
    f ∈ transverseSubmodule n ↔ ∀ᵐ k ∂sectorMeasure n,
      ∀ (j : Fin n) (p : Fin n → Fin 3), divergenceValue n j p k (f k) = 0 := by
  simp only [mem_transverseSubmodule, contraction_eq_zero_iff, ae_all_iff]

theorem mem_transverseSubmodule_iff_ae_explicit (n : ℕ) (f : RawSector n) :
    f ∈ transverseSubmodule n ↔ ∀ᵐ k ∂sectorMeasure n,
      ∀ (j : Fin n) (p : Fin n → Fin 3),
        (∑ a : Fin 3, (1 - Complex.exp (Complex.I * (k j a : ℂ))) *
          f k (Function.update p j a)) = 0 := mem_transverseSubmodule_iff_ae n f

theorem transverseSubmodule_isClosed (n : ℕ) :
    IsClosed (transverseSubmodule n : Set (RawSector n)) := by
  have heq : (transverseSubmodule n : Set (RawSector n)) =
      ⋂ j : Fin n, ⋂ p : Fin n → Fin 3, {f : RawSector n | contraction n j p f = 0} := by
    ext f
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    exact mem_transverseSubmodule n f
  rw [heq]
  exact isClosed_iInter fun j => isClosed_iInter fun p =>
    isClosed_eq (contraction n j p).continuous continuous_const

abbrev Sector (n : ℕ) : Type := transverseSubmodule n

instance sectorCompleteSpace (n : ℕ) : CompleteSpace (Sector n) :=
  (transverseSubmodule_isClosed n).completeSpace_coe

theorem sectorOperator_mem {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ)
    (f : RawSector n) (hf : f ∈ transverseSubmodule n) :
    sectorOperator hCE n f ∈ transverseSubmodule n := by
  apply (mem_transverseSubmodule_iff_ae n _).mpr
  filter_upwards [sectorOperator_ae hCE n f,
    (mem_transverseSubmodule_iff_ae n f).mp hf] with k he ht
  intro j p
  rw [he, divergenceValue_smul, ht j p, mul_zero]

theorem transverseSubmodule_zero : transverseSubmodule 0 = ⊤ := by
  ext f
  simp only [mem_transverseSubmodule, Submodule.mem_top, iff_true]
  intro j
  exact Fin.elim0 j

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonTransverseSector

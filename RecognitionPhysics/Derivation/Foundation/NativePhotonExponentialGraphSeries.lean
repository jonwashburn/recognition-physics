import RecognitionPhysics.Derivation.Foundation.NativePhotonGraphCore
import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonExponentialGraphSeries

open NativePhotonPhysicalField NativePhotonExponentialVector
open NativePhotonNumberOperator NativePhotonDispersion
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonFiniteWeyl
open scoped BigOperators ENNReal

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

def graphCoefficient {CE : ℝ} (hCE : 0 ≤ CE) (g : Sector 1) (n : ℕ) :
    Carrier × Carrier :=
  (lp.single 2 n (exponentialSector g n),
    lp.single 2 n (energy hCE n (exponentialSector g n)))

def exponentialGraph {CE : ℝ} (hCE : 0 ≤ CE) (g : Sector 1) : Carrier × Carrier :=
  (exponentialVector g,
    freeEnergy hCE ⟨exponentialVector g, exponentialVector_mem_freeEnergy hCE g⟩)

theorem exponentialSector_graph_sq_le {CE : ℝ} (hCE : 0 ≤ CE)
    (g : Sector 1) (n : ℕ) :
    ‖exponentialSector g n‖ ^ 2 +
      ‖energy hCE n (exponentialSector g n)‖ ^ 2 ≤
      (1 + (band CE) ^ 2 * (n : ℝ) ^ 2) *
        ((‖g‖ ^ 2) ^ n / (n.factorial : ℝ)) := by
  have he := energy_norm_sq_le_number hCE n (exponentialSector g n)
  rw [numberSector_norm, mul_pow] at he
  calc
    ‖exponentialSector g n‖ ^ 2 +
        ‖energy hCE n (exponentialSector g n)‖ ^ 2 ≤
        (1 + (band CE) ^ 2 * (n : ℝ) ^ 2) * ‖exponentialSector g n‖ ^ 2 := by
      nlinarith [he]
    _ ≤ _ := mul_le_mul_of_nonneg_left (exponentialSector_norm_sq_le g n)
      (by positivity)

theorem summable_exponentialSector_graph_sq {CE : ℝ} (hCE : 0 ≤ CE)
    (g : Sector 1) :
    Summable (fun n => ‖exponentialSector g n‖ ^ 2 +
      ‖energy hCE n (exponentialSector g n)‖ ^ 2) := by
  have hmajor : Summable (fun n : ℕ =>
      (1 + (band CE) ^ 2 * (n : ℝ) ^ 2) *
        ((‖g‖ ^ 2) ^ n / (n.factorial : ℝ))) := by
    convert (Real.summable_pow_div_factorial (‖g‖ ^ 2)).add
      ((summable_nat_sq_mul_factorial_term (‖g‖ ^ 2)).mul_left ((band CE) ^ 2)) using 1
    ext n
    ring
  exact Summable.of_nonneg_of_le
    (fun n => add_nonneg (sq_nonneg _) (sq_nonneg _))
    (exponentialSector_graph_sq_le hCE g) hmajor

theorem exponentialGraph_hasSum {CE : ℝ} (hCE : 0 ≤ CE) (g : Sector 1) :
    HasSum (graphCoefficient hCE g) (exponentialGraph hCE g) := by
  exact (lp.hasSum_single ENNReal.ofNat_ne_top (exponentialVector g)).prodMk
    (lp.hasSum_single ENNReal.ofNat_ne_top
      (freeEnergy hCE ⟨exponentialVector g, exponentialVector_mem_freeEnergy hCE g⟩))

theorem exponentialGraph_smul_hasSum {CE : ℝ} (hCE : 0 ≤ CE)
    (g : Sector 1) (z : ℂ) :
    HasSum (fun n => z ^ n • graphCoefficient hCE g n)
      (exponentialGraph hCE (z • g)) := by
  have h := exponentialGraph_hasSum hCE (z • g)
  have hc : graphCoefficient hCE (z • g) =
      (fun n => z ^ n • graphCoefficient hCE g n) := by
    funext n
    simp only [graphCoefficient, exponentialSector_smul,
      map_smul, lp.single_smul, Prod.smul_mk]
  rw [hc] at h
  exact h

def coherentFilter (g : Sector 1) (n M : ℕ) (h ζ : ℂ) : Carrier :=
  (((M : ℂ) * h ^ n)⁻¹) •
    ∑ k ∈ Finset.range M, ((ζ ^ k)⁻¹) ^ n •
      exponentialVector ((h * ζ ^ k) • g)

theorem coherentFilter_mem_span (g : Sector 1) (n M : ℕ) (h ζ : ℂ) :
    coherentFilter g n M h ζ ∈ exponentialSpan := by
  apply exponentialSpan.smul_mem
  apply exponentialSpan.sum_mem
  intro k hk
  exact exponentialSpan.smul_mem _ (spanVector ((h * ζ ^ k) • g)).property

theorem coherentFilter_apply (g : Sector 1) (n M : ℕ) (h ζ : ℂ) (m : ℕ) :
    coherentFilter g n M h ζ m =
      ((((M : ℂ) * h ^ n)⁻¹) *
        ∑ k ∈ Finset.range M, ((ζ ^ k)⁻¹) ^ n * (h * ζ ^ k) ^ m) •
          exponentialSector g m := by
  simp only [coherentFilter, lp.coeFn_smul, Pi.smul_apply,
    lp.coeFn_sum, Finset.sum_apply, exponentialVector_apply,
    exponentialSector_smul, smul_smul]
  rw [← Finset.sum_smul, smul_smul]

end RecognitionPhysics.Derivation.Foundation.NativePhotonExponentialGraphSeries
end

import RecognitionPhysics.Derivation.Foundation.NativePhotonInsertionPairing
import RecognitionPhysics.Derivation.Foundation.NativePhotonWeightedInsertion

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonInsertionEnergy

open MeasureTheory
open NativePhotonDispersion NativePhotonMomentumMeasure NativePhotonFreeField
open NativePhotonTensorInsertion NativePhotonPolarizationTensor
open NativePhotonInsertionPairing NativePhotonWeightedInsertion
open scoped BigOperators InnerProductSpace

noncomputable section

theorem sectorOperator_insert {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ)
    (g : RawSector 1) (f : RawSector n) :
    sectorOperator hCE (n + 1) (insert n g f) =
      insert n (sectorOperator hCE 1 g) f + insert n g (sectorOperator hCE n f) := by
  have hh : MeasurePreserving (fun k : Fin (n + 1) → Momentum => fun _ : Fin 1 => k 0)
      (sectorMeasure (n + 1)) (sectorMeasure 1) :=
    oneMomentum_preserves.symm.comp (measurePreserving_fst.comp (headTail_preserves n))
  have ht : MeasurePreserving (fun k : Fin (n + 1) → Momentum => fun i : Fin n => k i.succ)
      (sectorMeasure (n + 1)) (sectorMeasure n) :=
    measurePreserving_snd.comp (headTail_preserves n)
  have hg := hh.quasiMeasurePreserving.ae (sectorOperator_ae hCE 1 g)
  have hf := ht.quasiMeasurePreserving.ae (sectorOperator_ae hCE n f)
  apply Lp.ext
  filter_upwards [sectorOperator_ae hCE (n + 1) (insert n g f), insert_ae n g f,
    insert_ae n (sectorOperator hCE 1 g) f, insert_ae n g (sectorOperator hCE n f),
    Lp.coeFn_add (insert n (sectorOperator hCE 1 g) f)
      (insert n g (sectorOperator hCE n f)), hg, hf]
    with k he hi hleft hright hadd hg hf
  rw [he, hi, hadd, Pi.add_apply, hleft, hright, hg, hf]
  simp only [map_smul, ContinuousLinearMap.smul_apply]
  rw [← add_smul, ← Complex.ofReal_add]
  congr 1
  simp only [sectorEnergy, Fin.sum_univ_succ, Fin.sum_univ_one,
    Fin.sum_univ_zero, add_zero]

theorem insert_energy {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ)
    (g : RawSector 1) (f : RawSector n) :
    (inner ℂ (insert n g f) (sectorOperator hCE (n + 1) (insert n g f))).re =
      (inner ℂ g (sectorOperator hCE 1 g)).re * ‖f‖ ^ 2 +
        ‖g‖ ^ 2 * (inner ℂ f (sectorOperator hCE n f)).re := by
  rw [sectorOperator_insert, inner_add_right, insert_inner, insert_inner,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero]

theorem physical_insert_energy {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ)
    (g : NativePhotonPhysicalField.Sector 1) (f : NativePhotonPhysicalField.Sector n) :
    (inner ℂ (insert n g f) (sectorOperator hCE (n + 1) (insert n g f))).re =
      ‖sqrtOnePhoton hCE g‖ ^ 2 * ‖f‖ ^ 2 +
        ‖g‖ ^ 2 * (inner ℂ f (NativePhotonPhysicalField.energy hCE n f)).re := by
  rw [insert_energy, sqrtOnePhoton_norm_sq]
  rfl

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonInsertionEnergy

import RecognitionPhysics.Derivation.Foundation.NativePhotonCanonicalDomains
import Mathlib.Analysis.InnerProductSpace.LinearMap

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonCanonicalRelation

open NativePhotonPhysicalField NativePhotonCreation
open NativePhotonFreeField NativePhotonTensorInsertion NativePhotonSymmetrization
open NativePhotonCanonicalDomains NativePhotonMixedSwap
open scoped InnerProductSpace
noncomputable section

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance

set_option synthInstance.maxHeartbeats 200000 in
local instance (n m : ℕ) : SMul ℂ (Sector n →L[ℂ] Sector m) := inferInstance

theorem physicalInsert_add_source (n : ℕ) (g h : Sector 1) :
    physicalInsert n (g + h) = physicalInsert n g + physicalInsert n h := by
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  change symmetrizer (n + 1)
    (insert n ((g : RawSector 1) + (h : RawSector 1)) (f : RawSector n)) =
    symmetrizer (n + 1) (insert n g f) + symmetrizer (n + 1) (insert n h f)
  rw [insert_add_left, map_add]

theorem physicalInsert_smul_source (n : ℕ) (c : ℂ) (g : Sector 1) :
    physicalInsert n (c • g) = c • physicalInsert n g := by
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  change symmetrizer (n + 1) (insert n (c • (g : RawSector 1)) (f : RawSector n)) =
    c • symmetrizer (n + 1) (insert n g f)
  rw [insert_smul_left, map_smul]

theorem createSector_add_source (n : ℕ) (g h : Sector 1) :
    createSector n (g + h) = createSector n g + createSector n h := by
  simp only [createSector, physicalInsert_add_source, smul_add]

theorem createSector_smul_source (n : ℕ) (c : ℂ) (g : Sector 1) :
    createSector n (c • g) = c • createSector n g := by
  simp only [createSector, physicalInsert_smul_source]
  exact smul_comm _ _ _

theorem annihilateSector_add_source (n : ℕ) (g h : Sector 1) :
    annihilateSector n (g + h) = annihilateSector n g + annihilateSector n h := by
  unfold annihilateSector
  rw [createSector_add_source, map_add]

theorem annihilateSector_smul_source (n : ℕ) (c : ℂ) (g : Sector 1) :
    annihilateSector n (c • g) = star c • annihilateSector n g := by
  unfold annihilateSector
  rw [createSector_smul_source]
  exact map_smulₛₗ ContinuousLinearMap.adjoint c (createSector n g)

private theorem sesquilinear_zero_of_diagonal
    {V : Type*} [AddCommGroup V] [Module ℂ V] (b : V → V → ℂ)
    (hadd₁ : ∀ x y z, b (x + y) z = b x z + b y z)
    (hadd₂ : ∀ x y z, b x (y + z) = b x y + b x z)
    (hI₁ : ∀ x y, b (Complex.I • x) y = -Complex.I * b x y)
    (hI₂ : ∀ x y, b x (Complex.I • y) = Complex.I * b x y)
    (hdiag : ∀ x, b x x = 0) : ∀ x y, b x y = 0 := by
  intro x y
  have hp : b x y + b y x = 0 := by
    have h := hdiag (x + y)
    simpa only [hadd₁, hadd₂, hdiag, zero_add, add_zero] using h
  have hi : Complex.I * b x y - Complex.I * b y x = 0 := by
    have h := hdiag (x + Complex.I • y)
    simp only [hadd₁, hadd₂, hI₁, hI₂, hdiag, mul_zero, zero_add, add_zero] at h
    linear_combination h
  have htwo : (2 : ℂ) * b x y = 0 := by
    calc
      (2 : ℂ) * b x y = (b x y + b y x) -
          Complex.I * (Complex.I * b x y - Complex.I * b y x) := by
        ring_nf <;> simp [Complex.I_sq] <;> ring
      _ = 0 := by rw [hp, hi]; ring
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

section Abstract
variable {V E F G : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem mixed_relation_of_norm_identity
    (C : V → E →L[ℂ] F) (A : V → E →L[ℂ] G)
    (hCadd : ∀ g h, C (g + h) = C g + C h)
    (hCsmul : ∀ (c : ℂ) g, C (c • g) = c • C g)
    (hAadd : ∀ g h, A (g + h) = A g + A h)
    (hAsmul : ∀ (c : ℂ) g, A (c • g) = star c • A g)
    (hnorm : ∀ g f, ‖C g f‖ ^ 2 = ‖g‖ ^ 2 * ‖f‖ ^ 2 + ‖A g f‖ ^ 2)
    (h g : V) : (C h).adjoint.comp (C g) =
      inner ℂ h g • ContinuousLinearMap.id ℂ E + (A g).adjoint.comp (A h) := by
  have hpair (f : E) : inner ℂ (C h f) (C g f) - inner ℂ (A g f) (A h f) -
      inner ℂ h g * inner ℂ f f = 0 := by
    let b : V → V → ℂ := fun h g => inner ℂ (C h f) (C g f) -
      inner ℂ (A g f) (A h f) - inner ℂ h g * inner ℂ f f
    have hb : ∀ h g, b h g = 0 := by
      refine sesquilinear_zero_of_diagonal b ?_ ?_ ?_ ?_ ?_
      · intro x y z
        simp only [b, hCadd, hAadd, ContinuousLinearMap.add_apply,
          inner_add_left, inner_add_right]
        ring
      · intro x y z
        simp only [b, hCadd, hAadd, ContinuousLinearMap.add_apply,
          inner_add_left, inner_add_right]
        ring
      · intro x y
        simp only [b, hCsmul, hAsmul, ContinuousLinearMap.smul_apply,
          inner_smul_left, inner_smul_right,
          Complex.star_def, map_neg, Complex.conj_I, neg_neg]
        ring
      · intro x y
        simp only [b, hCsmul, hAsmul, ContinuousLinearMap.smul_apply,
          inner_smul_left, inner_smul_right,
          Complex.star_def, map_neg, Complex.conj_I, neg_neg]
        ring
      · intro s
        have hc : (‖C s f‖ : ℂ) ^ 2 =
            (‖s‖ : ℂ) ^ 2 * (‖f‖ : ℂ) ^ 2 + (‖A s f‖ : ℂ) ^ 2 := by
          exact_mod_cast hnorm s f
        simp only [b, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
        rw [hc]
        ring
    exact hb h g
  let D : E →L[ℂ] E := (C h).adjoint.comp (C g) -
    (inner ℂ h g • ContinuousLinearMap.id ℂ E + (A g).adjoint.comp (A h))
  have hDlin : D.toLinearMap = 0 := by
    apply (inner_map_self_eq_zero D.toLinearMap).mp
    intro f
    rw [inner_eq_zero_symm]
    change inner ℂ f ((C h).adjoint (C g f) -
      (inner ℂ h g • f + (A g).adjoint (A h f))) = 0
    rw [inner_sub_right, inner_add_right, inner_smul_right,
      (C h).adjoint_inner_right, (A g).adjoint_inner_right]
    linear_combination hpair f
  have hD : D = 0 := by
    apply ContinuousLinearMap.ext
    intro f
    exact congrArg (fun T : E →ₗ[ℂ] E => T f) hDlin
  change (C h).adjoint.comp (C g) -
    (inner ℂ h g • ContinuousLinearMap.id ℂ E + (A g).adjoint.comp (A h)) = 0 at hD
  exact sub_eq_zero.mp hD
end Abstract

theorem canonicalRelation_succ (n : ℕ) (h g : Sector 1) :
    (annihilateSector (n + 1) h).comp (createSector (n + 1) g) =
      inner ℂ h g • ContinuousLinearMap.id ℂ (Sector (n + 1)) +
      (createSector n g).comp (annihilateSector n h) := by
  have H := mixed_relation_of_norm_identity
    (createSector (n + 1)) (annihilateSector n)
    (createSector_add_source (n + 1)) (createSector_smul_source (n + 1))
    (annihilateSector_add_source n) (annihilateSector_smul_source n)
    (fun g f => createSector_norm_sq_succ n g f) h g
  simpa only [annihilateSector, ContinuousLinearMap.adjoint_adjoint] using H

theorem canonicalRelation_zero (h g : Sector 1) :
    (annihilateSector 0 h).comp (createSector 0 g) =
      inner ℂ h g • ContinuousLinearMap.id ℂ (Sector 0) := by
  have H := mixed_relation_of_norm_identity (createSector 0)
    (fun _ : Sector 1 => (0 : Sector 0 →L[ℂ] Sector 0))
    (createSector_add_source 0) (createSector_smul_source 0)
    (by intro g h; simp) (by intro c g; simp)
    (by intro g f
        simpa only [ContinuousLinearMap.zero_apply, norm_zero,
          zero_pow (by decide : 2 ≠ 0), add_zero] using createSector_norm_sq_zero g f) h g
  simpa [annihilateSector] using H

theorem annihilate_create_succ (n : ℕ) (h g : Sector 1) (f : Sector (n + 1)) :
    annihilateSector (n + 1) h (createSector (n + 1) g f) =
      inner ℂ h g • f + createSector n g (annihilateSector n h f) := by
  exact congrArg (fun T : Sector (n + 1) →L[ℂ] Sector (n + 1) => T f)
    (canonicalRelation_succ n h g)

theorem annihilate_create_zero (h g : Sector 1) (f : Sector 0) :
    annihilateSector 0 h (createSector 0 g f) = inner ℂ h g • f := by
  exact congrArg (fun T : Sector 0 →L[ℂ] Sector 0 => T f) (canonicalRelation_zero h g)

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonCanonicalRelation

import RecognitionPhysics.Derivation.Foundation.NativePhotonCreationCommutation
import RecognitionPhysics.Derivation.Foundation.NativePhotonCanonicalRelation
import RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalProductDensity
import Mathlib.Analysis.Calculus.Deriv.Mul

noncomputable section
set_option maxHeartbeats 600000

namespace RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialSectorTotality

open Foundation NativePhotonPhysicalField NativePhotonCreation
open NativePhotonCreationVacuum NativePhotonCanonicalRelation
open NativePhotonCreationCommutation NativePhotonExponentialVector
open NativePhotonPhysicalProductDensity NativePhotonPhysicalVacuum

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance (n m : ℕ) : NormedSpace ℂ (Sector n →L[ℂ] Sector m) := inferInstance

theorem createSector_line_hasDerivAt (n : ℕ) (g h : Sector 1) (t : ℂ) :
    HasDerivAt (fun z : ℂ => createSector n (g + z • h)) (createSector n h) t := by
  simp_rw [createSector_add_source, createSector_smul_source]
  simpa only [one_smul] using
    ((hasDerivAt_id t).smul_const (createSector n h)).const_add (createSector n g)

theorem exponentialSector_line_hasDerivAt (n : ℕ) (g h : Sector 1) (t : ℂ) :
    HasDerivAt (fun z : ℂ => exponentialSector (g + z • h) (n + 1))
      (createSector n h (exponentialSector (g + t • h) n)) t := by
  induction n with
  | zero =>
      have hf : (fun z : ℂ => exponentialSector (g + z • h) (0 + 1)) =
          (fun z : ℂ => g + z • h) := funext (fun z => exponentialSector_one _)
      rw [hf, exponentialSector_zero, createSector_vacuum]
      simpa only [one_smul, id_eq] using
        ((hasDerivAt_id t).smul_const h).const_add g
  | succ n ih =>
      have h₁ : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have h₂ : ((n + 1 + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
      have hs : (1 / ((n + 1 + 1 : ℕ) : ℂ)) * (1 / ((n + 1 : ℕ) : ℂ)) +
          (1 / ((n + 1 + 1 : ℕ) : ℂ)) =
          1 / ((n + 1 : ℕ) : ℂ) := by
        push_cast at h₁ h₂ ⊢
        (field_simp [h₁, h₂]; ring)
      have hd := ((createSector_line_hasDerivAt (n + 1) g h t).clm_apply ih).const_smul
        (1 / ((n + 1 + 1 : ℕ) : ℂ))
      have he : (1 / ((n + 1 + 1 : ℕ) : ℂ)) •
          (createSector (n + 1) h (exponentialSector (g + t • h) (n + 1)) +
           createSector (n + 1) (g + t • h)
            (createSector n h (exponentialSector (g + t • h) n))) =
          createSector (n + 1) h (exponentialSector (g + t • h) (n + 1)) := by
        rw [createSector_commute, exponentialSector_succ]
        simp only [map_smul]
        rw [smul_add, smul_smul, ← add_smul, hs]
      rw [he] at hd
      exact hd

theorem exponentialSector_orthogonal_eq_zero (n : ℕ) :
    ∀ F : Sector n,
      (∀ g : Sector 1, inner ℂ (exponentialSector g n) F = 0) → F = 0 := by
  induction n with
  | zero =>
      intro F hF
      apply ext_inner_left ℂ
      intro f
      obtain ⟨c, rfl⟩ := zeroSector_eq_smul f
      have hv : inner ℂ vacuumSector F = 0 := hF 0
      rw [inner_smul_left, hv, mul_zero, inner_zero_right]
  | succ n ih =>
      intro F hF
      apply createSector_orthogonal_eq_zero n F
      intro h f
      have hz : annihilateSector n h F = 0 := by
        apply ih
        intro g
        have hd := (innerSL ℂ F).hasFDerivAt.comp_hasDerivAt 0
          (exponentialSector_line_hasDerivAt n g h 0)
        have he : (fun z : ℂ => inner ℂ F (exponentialSector (g + z • h) (n + 1))) =
            (fun _ : ℂ => 0) := by
          funext z
          exact inner_eq_zero_symm.mp (hF (g + z • h))
        have hd' : HasDerivAt (fun _ : ℂ => (0 : ℂ))
            (inner ℂ F (createSector n h (exponentialSector g n))) 0 := by
          simpa only [Function.comp_def, innerSL_apply_apply, zero_smul, add_zero, he] using hd
        have hzero := hd'.unique (hasDerivAt_const (0 : ℂ) (0 : ℂ))
        rw [← annihilateSector_adjoint]
        exact inner_eq_zero_symm.mp hzero
      rw [annihilateSector_adjoint, hz, inner_zero_right]

theorem exponentialSectors_span_dense (n : ℕ) :
    (Submodule.span ℂ (Set.range (fun g : Sector 1 => exponentialSector g n))).topologicalClosure =
      ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro F hF
  apply exponentialSector_orthogonal_eq_zero n F
  intro g
  exact hF _ (Submodule.subset_span ⟨g, rfl⟩)

end RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialSectorTotality

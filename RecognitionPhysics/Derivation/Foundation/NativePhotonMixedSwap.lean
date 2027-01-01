import RecognitionPhysics.Derivation.Foundation.NativePhotonRawProductDensity
import RecognitionPhysics.Derivation.Foundation.NativePhotonInsertionPairing
import RecognitionPhysics.Derivation.Foundation.NativePhotonRawContraction
import RecognitionPhysics.Derivation.Foundation.NativePhotonInsertionCosets

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonMixedSwap
open MeasureTheory
open NativePhotonDispersion NativePhotonMomentumMeasure NativePhotonFreeField
open NativePhotonTensorInsertion NativePhotonBosonicSector
open NativePhotonInsertionPairing NativePhotonRawProductDensity
open NativePhotonInsertionCosets NativePhotonOrthogonalSymmetrization
open NativePhotonSymmetrization NativePhotonCreation NativePhotonRawContraction
open scoped BigOperators InnerProductSpace
noncomputable section

theorem swap_insert_insert (n : ℕ) (g h : RawSector 1) (f : RawSector n) :
    permutation (n + 2) (Equiv.swap 0 1) (insert (n + 1) g (insert n h f)) =
      insert (n + 1) h (insert n g f) := by
  let σ : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 1
  have hσ0 : σ 0 = 1 := Equiv.swap_apply_left _ _
  have hσ1 : σ 1 = 0 := Equiv.swap_apply_right _ _
  have hσss (i : Fin n) : σ i.succ.succ = i.succ.succ := by
    apply Equiv.swap_apply_of_ne_of_ne
    · exact Fin.succ_ne_zero _
    · intro hi
      have hv := congrArg Fin.val hi
      simp only [Fin.val_succ, Fin.val_one] at hv
      omega
  have ht : MeasurePreserving
      (fun k : Fin (n + 2) → Momentum => fun i : Fin (n + 1) => k i.succ)
      (sectorMeasure (n + 2)) (sectorMeasure (n + 1)) :=
    measurePreserving_snd.comp (headTail_preserves (n + 1))
  have hoL : ∀ᵐ k ∂sectorMeasure (n + 2), ∀ p : Fin (n + 2) → Fin 3,
      insert (n + 1) g (insert n h f) (k ∘ σ) p =
        g (fun _ : Fin 1 => (k ∘ σ) 0) (fun _ : Fin 1 => p 0) *
          insert n h f (fun i => (k ∘ σ) i.succ) (fun i => p i.succ) := by
    simpa only [momentumRelabel_apply] using
      (momentumRelabel_preserves (n + 2) σ).quasiMeasurePreserving.ae
        (insert_coefficients_ae (n + 1) g (insert n h f))
  have hiL := (ht.comp (momentumRelabel_preserves (n + 2) σ)).quasiMeasurePreserving.ae
    (insert_coefficients_ae n h f)
  simp only [Function.comp_apply, momentumRelabel_apply] at hiL
  have hiR := ht.quasiMeasurePreserving.ae (insert_coefficients_ae n g f)
  change permutation (n + 2) σ (insert (n + 1) g (insert n h f)) =
    insert (n + 1) h (insert n g f)
  apply Lp.ext
  filter_upwards [permutation_coordinates_ae (n + 2) σ (insert (n + 1) g (insert n h f)),
    hoL, hiL, insert_coefficients_ae (n + 1) h (insert n g f), hiR]
    with k hp hoL hiL hoR hiR
  ext p
  simp only [Function.comp_def] at hp hoL hiL hoR hiR
  rw [hp p, hoL (fun i => p (σ i)), hiL (fun i => p (σ i.succ)),
    hoR p, hiR (fun i => p i.succ)]
  simp only [Function.comp_apply, Fin.succ_zero_eq_one, hσ0, hσ1, hσss]
  ring

theorem mixed_swap_products (n : ℕ) (g h k : RawSector 1) (f v : RawSector n) :
    inner ℂ (insert (n + 1) g (insert n h f))
        (permutation (n + 2) (Equiv.swap 0 1) (insert (n + 1) g (insert n k v))) =
      inner ℂ ((insertCLM n g).adjoint (insert n h f))
        ((insertCLM n g).adjoint (insert n k v)) := by
  rw [swap_insert_insert, insert_inner, insert_inner, adjoint_insert, adjoint_insert,
    inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

private theorem clm_eq_zero_of_inserted_products (n : ℕ)
    (D : RawSector (n + 1) →L[ℂ] RawSector (n + 1))
    (hD : ∀ (g : RawSector 1) (f : RawSector n), D (insert n g f) = 0) : D = 0 := by
  have ha : ∀ F : RawSector (n + 1), D.adjoint F = 0 := by
    intro F
    apply insert_orthogonal_eq_zero n
    intro g f
    rw [D.adjoint_inner_right, hD, inner_zero_left]
  apply ContinuousLinearMap.ext
  intro F
  change D F = 0
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  calc
    inner ℂ (D F) (D F) = inner ℂ F (D.adjoint (D F)) :=
      (D.adjoint_inner_right F (D F)).symm
    _ = 0 := by rw [ha, inner_zero_right]

theorem mixed_swap (n : ℕ) (g : RawSector 1) (F G : RawSector (n + 1)) :
    inner ℂ (insert (n + 1) g F)
        (permutation (n + 2) (Equiv.swap 0 1) (insert (n + 1) g G)) =
      inner ℂ ((insertCLM n g).adjoint F) ((insertCLM n g).adjoint G) := by
  let A := insertCLM (n + 1) g
  let T := insertCLM n g
  let U := permutation (n + 2) (Equiv.swap 0 1)
  let D : RawSector (n + 1) →L[ℂ] RawSector (n + 1) :=
    A.adjoint.comp (U.comp A) - T.comp T.adjoint
  have hD : D = 0 := by
    apply clm_eq_zero_of_inserted_products n D
    intro h f
    apply insert_orthogonal_eq_zero n
    intro k v
    change inner ℂ (insert n k v)
      (A.adjoint (U (A (insert n h f))) - T (T.adjoint (insert n h f))) = 0
    rw [inner_sub_right, A.adjoint_inner_right, ← T.adjoint_inner_left]
    exact sub_eq_zero.mpr (mixed_swap_products n g k h v f)
  have hG := congrArg (fun L : RawSector (n + 1) →L[ℂ] RawSector (n + 1) => L G) hD
  change A.adjoint (U (A G)) - T (T.adjoint G) = 0 at hG
  have hG' := sub_eq_zero.mp hG
  change inner ℂ (A F) (U (A G)) = inner ℂ (T.adjoint F) (T.adjoint G)
  calc
    inner ℂ (A F) (U (A G)) = inner ℂ F (A.adjoint (U (A G))) :=
      (A.adjoint_inner_right F (U (A G))).symm
    _ = inner ℂ F (T (T.adjoint G)) := by rw [hG']
    _ = inner ℂ (T.adjoint F) (T.adjoint G) :=
      (T.adjoint_inner_left (T.adjoint G) F).symm

theorem mixed_swap_self (n : ℕ) (g : RawSector 1) (F : RawSector (n + 1)) :
    inner ℂ (insert (n + 1) g F)
        (permutation (n + 2) (Equiv.swap 0 1) (insert (n + 1) g F)) =
      (‖(insertCLM n g).adjoint F‖ : ℂ) ^ 2 := by
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] using mixed_swap n g F F

theorem swap_succ_inner (n : ℕ) (g : RawSector 1) (F : RawSector (n + 1))
    (hF : F ∈ symmetricSubmodule (n + 1)) (j : Fin (n + 1)) :
    inner ℂ (insert (n + 1) g F)
        (permutation (n + 2) (Equiv.swap 0 j.succ) (insert (n + 1) g F)) =
      (‖(insertCLM n g).adjoint F‖ : ℂ) ^ 2 := by
  let τ : Equiv.Perm (Fin (n + 2)) := tailPermutation (n + 1) (Equiv.swap 0 j)
  let V : RawSector (n + 2) := insert (n + 1) g F
  have hτ0 : τ 0 = 0 := tailPermutation_apply_zero _ _
  have hτ1 : τ 1 = j.succ := by
    change tailPermutation (n + 1) (Equiv.swap 0 j) 1 = j.succ
    rw [← Fin.succ_zero_eq_one, tailPermutation_apply_succ, Equiv.swap_apply_left]
  have hfix : permutation (n + 2) τ V = V :=
    tailPermutation_insert_of_symmetric (n + 1) (Equiv.swap 0 j) g F hF
  have hrel : τ * Equiv.swap 0 1 = Equiv.swap 0 j.succ * τ := by
    simpa only [hτ0, hτ1] using Equiv.mul_swap_eq_swap_mul τ 0 1
  have hact : permutation (n + 2) τ (permutation (n + 2) (Equiv.swap 0 1) V) =
      permutation (n + 2) (Equiv.swap 0 j.succ) V := by
    rw [permutation_mul, hrel, ← permutation_mul, hfix]
  change inner ℂ V (permutation (n + 2) (Equiv.swap 0 j.succ) V) = _
  calc
    inner ℂ V (permutation (n + 2) (Equiv.swap 0 j.succ) V) =
        inner ℂ (permutation (n + 2) τ V)
          (permutation (n + 2) τ (permutation (n + 2) (Equiv.swap 0 1) V)) := by rw [hfix, hact]
    _ = inner ℂ V (permutation (n + 2) (Equiv.swap 0 1) V) :=
      (permutationIsometry (n + 2) τ).inner_map_map
        V (permutation (n + 2) (Equiv.swap 0 1) V)
    _ = (‖(insertCLM n g).adjoint F‖ : ℂ) ^ 2 := mixed_swap_self n g F

theorem symmetrized_insert_norm_sq_succ (n : ℕ) (g : RawSector 1)
    (F : RawSector (n + 1)) (hF : F ∈ symmetricSubmodule (n + 1)) :
    (n + 1 + 1 : ℝ) * ‖symmetrizer (n + 2) (insert (n + 1) g F)‖ ^ 2 =
      ‖g‖ ^ 2 * ‖F‖ ^ 2 + (n + 1 : ℝ) * ‖(insertCLM n g).adjoint F‖ ^ 2 := by
  classical
  have hN : (n + 1 + 1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + 1 + 1 ≠ 0)
  have havg := symmetrizer_insert_eq_swap_average (n + 1) g F hF
  simp only [Nat.cast_add, Nat.cast_one] at havg
  have hsum : (n + 1 + 1 : ℂ) * inner ℂ (insert (n + 1) g F)
        (symmetrizer (n + 2) (insert (n + 1) g F)) =
      (‖g‖ : ℂ) ^ 2 * (‖F‖ : ℂ) ^ 2 +
        (n + 1 : ℂ) * (‖(insertCLM n g).adjoint F‖ : ℂ) ^ 2 := by
    rw [havg, inner_smul_right, inner_sum, ← mul_assoc, mul_inv_cancel₀ hN,
      one_mul, Fin.sum_univ_succ]
    simp only [Equiv.swap_self, ← Equiv.Perm.one_def, permutation_one, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, insert_norm, Complex.ofReal_mul, mul_pow]
    simp_rw [swap_succ_inner n g F hF]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have horth : inner ℂ (insert (n + 1) g F)
      (symmetrizer (n + 2) (insert (n + 1) g F)) =
      (‖symmetrizer (n + 2) (insert (n + 1) g F)‖ : ℂ) ^ 2 := by
    simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] using
      (inner_symmetrizer_of_symmetric (n + 2) (insert (n + 1) g F)
      (symmetrizer (n + 2) (insert (n + 1) g F))
      (symmetrizer_mem_symmetric (n + 2) (insert (n + 1) g F))).symm
  rw [horth] at hsum
  exact_mod_cast hsum

theorem createSector_norm_sq_succ (n : ℕ) (g : NativePhotonPhysicalField.Sector 1)
    (F : NativePhotonPhysicalField.Sector (n + 1)) :
    ‖createSector (n + 1) g F‖ ^ 2 = ‖g‖ ^ 2 * ‖F‖ ^ 2 + ‖annihilateSector n g F‖ ^ 2 := by
  have hc : ‖createSector (n + 1) g F‖ ^ 2 = (n + 1 + 1 : ℝ) *
      ‖symmetrizer (n + 2) (insert (n + 1) g F)‖ ^ 2 := by
    change ‖(Real.sqrt ((n + 1 : ℕ) + 1) : ℂ) •
      symmetrizer (n + 2) (insert (n + 1) g F)‖ ^ 2 = _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (by positivity)]
    simp only [Nat.cast_add, Nat.cast_one]
  have ha : ‖annihilateSector n g F‖ ^ 2 = (n + 1 : ℝ) *
      ‖(insertCLM n (g : RawSector 1)).adjoint (F : RawSector (n + 1))‖ ^ 2 := by
    rw [annihilateSector_eq_raw, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]
    rfl
  rw [hc, ha]
  exact symmetrized_insert_norm_sq_succ n g F F.property.1

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonMixedSwap

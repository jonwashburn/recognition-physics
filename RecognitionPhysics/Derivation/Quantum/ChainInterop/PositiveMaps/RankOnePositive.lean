import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.PhaseDependence

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

theorem pure_smul {B : Type*} (c : ℂ) (v : B → ℂ) :
    pure (c • v) = (Complex.normSq c : ℂ) • pure v := by
  ext i j
  change (c * v i) * star (c * v j) = (Complex.normSq c : ℂ) * (v i * star (v j))
  rw [StarMul.star_mul]
  calc
    _ = (c * star c) * (v i * star (v j)) := by ring
    _ = _ := by rw [Complex.star_def, Complex.mul_conj]

theorem sum_pure_scalars {B I : Type*} [Fintype I]
    (c : I → ℂ) (v : B → ℂ) :
    ∑ k, pure (c k • v) =
      pure ((Real.sqrt (∑ k, Complex.normSq (c k)) : ℂ) • v) := by
  have hs : 0 ≤ ∑ k, Complex.normSq (c k) :=
    Finset.sum_nonneg (fun k _ => Complex.normSq_nonneg (c k))
  simp_rw [pure_smul]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum]
  congr 1
  rw [Complex.normSq_ofReal, Real.mul_self_sqrt hs]

theorem positive_range_one_eq_pure {B : Type*} [Fintype B] [DecidableEq B]
    {R : Operator B} (hR : R.PosSemidef)
    (hd : Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin R)) = 1) :
    ∃ v : B → ℂ, R = pure v := by
  obtain ⟨n, v, hv⟩ := positive_sum_pure hR
  let T := Matrix.toEuclideanLin R
  obtain ⟨u, hu⟩ := submodule_one_generator (LinearMap.range T) hd.le
  have hmem (k : Fin n) : WithLp.toLp 2 (v k) ∈ LinearMap.range T := by
    have horth : ∀ w, R *ᵥ w = 0 → star w ⬝ᵥ v k = 0 := by
      intro w hw
      have hk := sum_pure_kernel v w (by rwa [← hv]) k
      rw [Matrix.star_dotProduct w (v k), hk, star_zero]
    obtain ⟨w, hw⟩ := (hermitian_range_iff_kernel_orthogonal R hR.1 (v k)).mpr horth
    refine ⟨WithLp.toLp 2 w, ?_⟩
    simp only [T, Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, hw]
  choose c hc using fun k => hu (WithLp.toLp 2 (v k)) (hmem k)
  have he (k : Fin n) : v k = c k • WithLp.ofLp u := by
    simpa only [WithLp.ofLp_toLp, WithLp.ofLp_smul] using congrArg WithLp.ofLp (hc k)
  refine ⟨(Real.sqrt (∑ k, Complex.normSq (c k)) : ℂ) • WithLp.ofLp u, ?_⟩
  rw [hv]
  simp_rw [he]
  exact sum_pure_scalars c (WithLp.ofLp u)

theorem positive_three_kernel_two_eq_pure {R : Operator (Fin 3)}
    (hR : R.PosSemidef)
    (hk : Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin R)) = 2) :
    ∃ v : Fin 3 → ℂ, R = pure v := by
  apply positive_range_one_eq_pure hR
  have hd := (Matrix.toEuclideanLin R).finrank_range_add_finrank_ker
  rw [hk, finrank_euclideanSpace] at hd
  norm_num at hd
  omega

theorem trace_pure_eq {B : Type*} [Fintype B] [DecidableEq B] (v : B → ℂ) :
    Matrix.trace (pure v) = star v ⬝ᵥ v := by
  simpa only [Matrix.mul_one, Matrix.one_mulVec] using trace_pure_mul v (1 : Operator B)

theorem equal_norm_smul_pure {B : Type*} [Fintype B] [DecidableEq B]
    (x y : B → ℂ) (c : ℂ) (hx : x ≠ 0) (hy : y = c • x)
    (hn : star x ⬝ᵥ x = star y ⬝ᵥ y) : pure y = pure x := by
  have hz : star x ⬝ᵥ x ≠ 0 := fun h => hx (dotProduct_star_self_eq_zero.mp h)
  have hs : (Complex.normSq c : ℂ) * (star x ⬝ᵥ x) = star x ⬝ᵥ x := by
    calc
      _ = Matrix.trace (pure (c • x)) := by
        rw [pure_smul, Matrix.trace_smul, trace_pure_eq, smul_eq_mul]
      _ = star y ⬝ᵥ y := by rw [← hy, trace_pure_eq]
      _ = _ := hn.symm
  have hc : (Complex.normSq c : ℂ) = 1 :=
    mul_right_cancel₀ hz (hs.trans (one_mul _).symm)
  rw [hy, pure_smul, hc, one_smul]

theorem equal_norm_distinct_pures_independent {B : Type*} [Fintype B] [DecidableEq B]
    (x y : B → ℂ) (hn : star x ⬝ᵥ x = star y ⬝ᵥ y)
    (hne : pure x ≠ pure y) :
    ∀ r s : ℂ, r • x + s • y = 0 → r = 0 ∧ s = 0 := by
  have hx : x ≠ 0 := by
    intro hx
    have hy : y = 0 := dotProduct_star_self_eq_zero.mp
      (hn.symm.trans (by rw [hx]; simp))
    exact hne (by rw [hx, hy])
  intro r s hr
  by_cases hs : s = 0
  · subst s
    have hrx : r • x = 0 := by simpa only [zero_smul, add_zero] using hr
    exact ⟨(smul_eq_zero.mp hrx).resolve_right hx, rfl⟩
  · have hy : y = (-r / s) • x := by
      ext i
      have hi := congrFun hr i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      apply (mul_left_cancel₀ hs)
      field_simp
      linear_combination hi
    exact False.elim (hne (equal_norm_smul_pure x y (-r / s) hx hy hn).symm)

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps

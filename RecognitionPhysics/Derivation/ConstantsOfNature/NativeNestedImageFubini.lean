import RecognitionPhysics.Derivation.Foundation.NativePhotonUnboundedDirectSum
import RecognitionPhysics.Quantum.HilbertFiberOperators
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
open scoped ENNReal BigOperators
namespace RecognitionPhysics.Derivation.ConstantsOfNature.NativeNestedImageFubini
open Foundation RecognitionPhysics.Quantum.HilbertFiberOperators

theorem memlp_two_iff_sq {I E : Type*} [NormedAddCommGroup E] (f : I → E) :
    Memℓp f 2 ↔ Summable (fun i => ‖f i‖^2) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

theorem memlp_row {I J E : Type*} [NormedAddCommGroup E]
    (f : I × J → E) (hf : Memℓp f 2) (i : I) :
    Memℓp (fun j => f (i,j)) 2 := by
  rw [memlp_two_iff_sq] at hf ⊢
  exact ((summable_prod_of_nonneg (fun p => sq_nonneg ‖f p‖)).mp hf).1 i

theorem memlp_nested_iff {I J E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (f : I → J → E) (hf : ∀ i, Memℓp (f i) 2) :
    Memℓp (fun i => (⟨f i,hf i⟩ : lp (fun _ : J => E) 2)) 2 ↔
      Memℓp (fun p : I × J => f p.1 p.2) 2 := by
  simp only [memlp_two_iff_sq]
  rw [summable_prod_of_nonneg (fun p : I × J => sq_nonneg ‖f p.1 p.2‖)]
  have hi : ∀ i, Summable (fun j => ‖f i j‖^2) :=
    fun i => (memlp_two_iff_sq (f i)).mp (hf i)
  simp only [norm_sq_eq_tsum]
  constructor
  · intro h
    exact ⟨hi,h⟩
  · rintro ⟨_,h⟩
    exact h

theorem nested_operator_domain {I J E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (A : I → J → E →ₗ.[ℂ] E)
    (v : lp (fun _ : I => lp (fun _ : J => E) 2) 2) :
    v ∈ (NativePhotonUnboundedDirectSum.operator
      (fun i => NativePhotonUnboundedDirectSum.operator (A i))).domain ↔
    ∃ hp : ∀ i j, v i j ∈ (A i j).domain,
      Memℓp (fun p : I × J => A p.1 p.2 ⟨v p.1 p.2,hp p.1 p.2⟩) 2 := by
  constructor
  · rintro ⟨hi,hout⟩
    let hp := fun i => (hi i).choose
    have hrows : ∀ i, Memℓp (fun j => A i j ⟨v i j,hp i j⟩) 2 :=
      fun i => (hi i).choose_spec
    refine ⟨hp, (memlp_nested_iff _ hrows).mp ?_⟩
    exact hout
  · rintro ⟨hp,hflat⟩
    have hrows : ∀ i, Memℓp (fun j => A i j ⟨v i j,hp i j⟩) 2 :=
      fun i => memlp_row _ hflat i
    refine ⟨fun i => ⟨hp i,hrows i⟩, ?_⟩
    exact (memlp_nested_iff _ hrows).mpr hflat

theorem finite_positive_sum_iff {I J : Type*} [Fintype J]
    (f : I → J → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    Memℓp (fun i => ∑ j, f i j) 2 ↔
      Memℓp (fun p : I × J => f p.1 p.2) 2 := by
  classical
  constructor
  · intro h
    rw [memlp_two_iff_sq]
    apply (summable_prod_of_nonneg (fun p : I × J => sq_nonneg ‖f p.1 p.2‖)).mpr
    refine ⟨fun _ => Summable.of_finite, ?_⟩
    simp only [tsum_fintype, Real.norm_eq_abs, sq_abs]
    have hs : Summable (fun i => (∑ j, f i j)^2) := by
      simpa only [Real.norm_eq_abs, sq_abs] using (memlp_two_iff_sq _).mp h
    exact Summable.of_nonneg_of_le
      (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (fun i => Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => hf i j)) hs
  · intro h
    have hcol : ∀ j ∈ (Finset.univ : Finset J), Memℓp (fun i => f i j) 2 := by
      intro j _
      rw [memlp_two_iff_sq]
      have hs : Summable (fun p : I × J => ‖f p.1 p.2‖^2) :=
        (memlp_two_iff_sq _).mp h
      simpa only [Function.comp_def] using hs.comp_injective
        (i := fun i : I => (i,j)) (fun i i' h' => congrArg Prod.fst h')
    simpa only [Finset.sum_apply] using Memℓp.finset_sum Finset.univ hcol

theorem memlp_reindex_iff {I J E : Type*} [NormedAddCommGroup E]
    (e : I ≃ J) (f : J → E) :
    Memℓp (fun i => f (e i)) 2 ↔ Memℓp f 2 := by
  simp only [memlp_two_iff_sq]
  exact e.summable_iff (f := fun j => ‖f j‖^2)

theorem finite_square_fubini {I J : Type*} [Fintype J] (f : I × J → ℝ) :
    Memℓp f 2 ↔ Summable (fun i => ∑ j, (f (i,j))^2) := by
  rw [memlp_two_iff_sq, summable_prod_of_nonneg (fun p => sq_nonneg ‖f p‖)]
  simp only [tsum_fintype, Real.norm_eq_abs, sq_abs]
  exact and_iff_right (fun _ => Summable.of_finite)

end RecognitionPhysics.Derivation.ConstantsOfNature.NativeNestedImageFubini
end

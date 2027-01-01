import RecognitionPhysics.Derivation.Cost.Ndim.Projector
import RecognitionPhysics.Derivation.Cost.Ndim.ScalarCertificates

namespace RecognitionPhysics.Derivation
namespace Cost
namespace Ndim

noncomputable section

noncomputable def Dinv {n : ℕ} (t : Vec n) : Fin n → Fin n → ℝ :=
  fun i j => if i = j then (Real.cosh (t i))⁻¹ else 0

def TwoSparse {n : ℕ} (α : Vec n) (i0 i1 : Fin n) : Prop :=
  ∀ k : Fin n, k ≠ i0 → k ≠ i1 → α k = 0

def e {n : ℕ} (i0 : Fin n) : Vec n := fun j => if j = i0 then 1 else 0

@[simp] theorem dot_e {n : ℕ} (α : Vec n) (i0 : Fin n) : dot α (e i0) = α i0 := by
  unfold dot e
  rw [Finset.sum_eq_single i0]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ i0) h

theorem sharp_Dinv_apply {n : ℕ} (t : Vec n) (α : Vec n) (i : Fin n) :
    sharp (Dinv t) α i = (Real.cosh (t i))⁻¹ * α i := by
  unfold sharp Dinv
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    have : ¬ (i = b) := fun h => hb h.symm
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem sum_twoSparse {n : ℕ} (α : Vec n) (i0 i1 : Fin n) (hne : i0 ≠ i1)
    (h2 : TwoSparse α i0 i1) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i * α i ^ 2 = f i0 * α i0 ^ 2 + f i1 * α i1 ^ 2 := by
  have hsub : ({i0, i1} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hzero : ∀ x ∈ (Finset.univ : Finset (Fin n)),
      x ∉ ({i0, i1} : Finset (Fin n)) → f x * α x ^ 2 = 0 := by
    intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rw [h2 x hx.1 hx.2]
    ring
  rw [← Finset.sum_subset hsub hzero, Finset.sum_pair hne]

theorem mu_Dinv_twoSparse {n : ℕ} (t : Vec n) (α : Vec n) (lam : ℝ)
    (i0 i1 : Fin n) (hne : i0 ≠ i1) (h2 : TwoSparse α i0 i1) :
    mu lam (Dinv t) α =
      lam * ((Real.cosh (t i0))⁻¹ * α i0 ^ 2 + (Real.cosh (t i1))⁻¹ * α i1 ^ 2) := by
  unfold mu
  have hpt : ∀ i : Fin n, α i * sharp (Dinv t) α i = (Real.cosh (t i))⁻¹ * α i ^ 2 := by
    intro i
    rw [sharp_Dinv_apply]
    ring
  have hdot : dot α (sharp (Dinv t) α) = ∑ i : Fin n, (Real.cosh (t i))⁻¹ * α i ^ 2 := by
    unfold dot
    exact Finset.sum_congr rfl (fun i _ => hpt i)
  rw [hdot, sum_twoSparse α i0 i1 hne h2 (fun i => (Real.cosh (t i))⁻¹)]

theorem PApply_e_eq_P00Gen {n : ℕ} (t : Vec n) (α : Vec n) (lam : ℝ)
    (i0 i1 : Fin n) (hne : i0 ≠ i1) (h2 : TwoSparse α i0 i1)
    (ha : α i0 ≠ 0) (hlam : lam ≠ 0) (ht1 : t i1 = 0) :
    PApply lam (Dinv t) α (e i0) i0 = P00Gen (α i0) (α i1) (t i0) := by
  have hc : (0 : ℝ) < Real.cosh (t i0) := Real.cosh_pos _
  have hc' : Real.cosh (t i0) ≠ 0 := ne_of_gt hc
  have ha2 : (0 : ℝ) < α i0 ^ 2 := sq_pos_of_ne_zero ha
  have hAA : AApply lam (Dinv t) α (e i0) i0
      = lam * ((Real.cosh (t i0))⁻¹ * α i0) * α i0 := by
    show lam * sharp (Dinv t) α i0 * dot α (e i0) = _
    rw [sharp_Dinv_apply, dot_e]
  have hmu : mu lam (Dinv t) α
      = lam * ((Real.cosh (t i0))⁻¹ * α i0 ^ 2 + α i1 ^ 2) := by
    rw [mu_Dinv_twoSparse t α lam i0 i1 hne h2, ht1, Real.cosh_zero]
    norm_num
  have hmu_pos_part : (0 : ℝ) < (Real.cosh (t i0))⁻¹ * α i0 ^ 2 + α i1 ^ 2 := by
    have h1 : (0 : ℝ) < (Real.cosh (t i0))⁻¹ * α i0 ^ 2 := mul_pos (inv_pos.mpr hc) ha2
    nlinarith [sq_nonneg (α i1)]
  have hdenom_pos : (0 : ℝ) < α i0 ^ 2 + α i1 ^ 2 * Real.cosh (t i0) := by
    nlinarith [sq_nonneg (α i1), mul_nonneg (sq_nonneg (α i1)) (le_of_lt hc)]
  have hPapply : PApply lam (Dinv t) α (e i0) i0
      = (mu lam (Dinv t) α)⁻¹ * AApply lam (Dinv t) α (e i0) i0 := by
    show (mu lam (Dinv t) α)⁻¹ • AApply lam (Dinv t) α (e i0) i0 = _
    rw [smul_eq_mul]
  rw [hPapply, hAA, hmu]
  unfold P00Gen
  rw [eq_div_iff (ne_of_gt hdenom_pos)]
  field_simp

theorem PApply_not_parallel_gen {n : ℕ} (t : Vec n) (α : Vec n) (lam : ℝ)
    (i0 i1 : Fin n) (hne : i0 ≠ i1) (h2 : TwoSparse α i0 i1)
    (ha : α i0 ≠ 0) (hb : α i1 ≠ 0) (hlam : lam ≠ 0) (ht1 : t i1 = 0) (s : ℝ) :
    HasDerivAt (fun s' => PApply lam (Dinv (Function.update t i0 s')) α (e i0) i0)
        (dP00Gen (α i0) (α i1) s) s
      ∧ (s ≠ 0 → dP00Gen (α i0) (α i1) s ≠ 0) := by
  have hfun_eq : (fun s' => PApply lam (Dinv (Function.update t i0 s')) α (e i0) i0)
      = P00Gen (α i0) (α i1) := by
    funext s'
    have ht1' : Function.update t i0 s' i1 = 0 := by
      rw [Function.update_of_ne (Ne.symm hne)]
      exact ht1
    have hred := PApply_e_eq_P00Gen (Function.update t i0 s') α lam i0 i1 hne h2 ha hlam ht1'
    rwa [Function.update_self] at hred
  refine ⟨?_, fun hs => dP00Gen_ne_zero (α i0) (α i1) s ha hb hs⟩
  rw [hfun_eq]
  exact hasDerivAt_P00Gen (α i0) (α i1) s ha

end

end Ndim
end Cost
end RecognitionPhysics.Derivation

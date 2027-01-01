import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.PPTPeeling
import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.BoundaryReduction

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

theorem separable_zero (A B : Type*) : Separable (0 : Bipartite A B) := by
  refine ⟨0, Fin.elim0, Fin.elim0, ?_⟩
  simp

theorem Separable.prepend {A B : Type*} {X : Bipartite A B} (hX : Separable X)
    (u : A → ℂ) (v : B → ℂ) (t : ℝ) (ht : 0 ≤ t) :
    Separable (t • pure (productVector u v) + X) := by
  obtain ⟨n,a,b,h⟩ := hX
  have hs : pure (productVector ((Real.sqrt t : ℂ) • u) v) =
      t • pure (productVector u v) := by
    have he : productVector ((Real.sqrt t : ℂ) • u) v =
        (Real.sqrt t : ℂ) • productVector u v := by
      ext i
      simp only [productVector, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [he, pure_smul, Complex.normSq_ofReal, Real.mul_self_sqrt ht]
    rfl
  refine ⟨n+1, Fin.cons ((Real.sqrt t : ℂ) • u) a, Fin.cons v b, ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, hs]
  rw [← h]

theorem PPT.small_separable (n : ℕ) (hd : n ≤ 3)
    {X : Bipartite (Fin 2) (Fin n)} (hX : PPT X) : Separable X := by
  have h : ∀ k : ℕ, ∀ Z : Bipartite (Fin 2) (Fin n),
      pptRank Z = k → PPT Z → Separable Z := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro Z hk hZ
      by_cases hz : Z = 0
      · rw [hz]
        exact separable_zero _ _
      obtain ⟨u,v,t,ht,hY,hr⟩ := hZ.peel_common_product
        (hZ.small_common_product n hd hz)
      have hsep := ih (pptRank (Z - t • pure (productVector u v)))
        (by omega) (Z - t • pure (productVector u v)) rfl hY
      have hs := hsep.prepend u v t ht.le
      convert hs using 1 <;> abel
  exact h (pptRank X) X rfl hX

theorem ppt_complete_two_small (n : ℕ) (hd : n ≤ 3) : PPTComplete 2 n :=
  fun _ hX => hX.small_separable n hd

theorem ppt_complete_two_two : PPTComplete 2 2 :=
  ppt_complete_two_small 2 (by decide)

theorem ppt_complete_two_three : PPTComplete 2 3 :=
  ppt_complete_two_small 3 (by decide)

theorem ppt_boundary : PPTBoundaryTarget :=
  ppt_boundary_iff_two_three.mpr ppt_complete_two_three

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps

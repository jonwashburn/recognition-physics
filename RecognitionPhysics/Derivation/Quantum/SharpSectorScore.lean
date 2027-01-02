import RecognitionPhysics.Derivation.Quantum.SharpSectorPair

/-! # Convert the guessing score into a coherence modulus -/

namespace RecognitionPhysics.Derivation.Quantum.SectorRecovery

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open SharpCoherence ErasedDecision SharpDephasing SharpUpdate SharpRate UnitaryStep Matrix
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {I O A B C : Type} [Fintype I] [Fintype O] [Fintype A] [Fintype B] [Fintype C]


variable {P : Matrix I I ℂ} {K : A → Matrix O I ℂ}
  {u v : I → ℂ} {G : Matrix O O ℂ}

def cross (K : A → Matrix O I ℂ) (G : Matrix O O ℂ) (u v : I → ℂ) : ℂ :=
  ∑ i, star (K i *ᵥ v) ⬝ᵥ (G *ᵥ (K i *ᵥ u))

theorem diagonal (K : A → Matrix O I ℂ) (G : Matrix O O ℂ) (u : I → ℂ) :
    effectProbability K (halfOuter u) G = (cross K G u u).re / 2 := by
  have hh (i : A) :
      (G * (K i * halfOuter u * (K i)ᴴ)).trace =
      (2 : ℂ)⁻¹ * (star (K i *ᵥ u) ⬝ᵥ (G *ᵥ (K i *ᵥ u))) := by
    rw [halfOuter,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,
      Matrix.mul_vecMulVec,trace_smul,trace_vecMulVec,dotProduct_comm,smul_eq_mul]
  rw [effectProbability,krausReport,Matrix.mul_sum,trace_sum]
  simp only [hh,← Finset.mul_sum]
  rw [inv_mul_eq_div]
  change (_ / (2:ℂ)).re = _
  simp [cross]

theorem cross_re (hG : G.IsHermitian) :
    (cross K G u v).re = (cross K G v u).re := by
  have hs : cross K G u v = star (cross K G v u) := by
    unfold cross
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.star_dotProduct,Matrix.star_mulVec,hG.eq,← dotProduct_mulVec]
  rw [hs,Complex.star_def,Complex.conj_re]

theorem sign_contrast (hG : G.IsHermitian) :
    effectProbability K (halfOuter (u+v)) G - effectProbability K (halfOuter (u-v)) G =
      (cross K G u v).re + (cross K G u v).re := by
  have he : cross K G (u+v) (u+v) - cross K G (u-v) (u-v) =
      cross K G u v + cross K G u v + (cross K G v u + cross K G v u) := by
    simp only [cross,Matrix.mulVec_add,Matrix.mulVec_sub,star_add,star_sub,add_dotProduct,
      sub_dotProduct,dotProduct_add,dotProduct_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    abel
  rw [diagonal,diagonal,← sub_div,← Complex.sub_re,he,Complex.add_re,Complex.add_re,
    Complex.add_re,cross_re (u := v) (v := u) hG]
  ring

theorem cross_one [DecidableEq I] [DecidableEq O] (ht : KrausTracePreserving K) :
    cross K 1 u v = star v ⬝ᵥ u := by
  simp only [cross, Matrix.one_mulVec, transport]
  rw [← dotProduct_sum,← Matrix.sum_mulVec,ht,one_mulVec]

theorem score [DecidableEq I] [DecidableEq O] (hP : P.IsHermitian) (h : Pair P u v)
    (ht : KrausTracePreserving K) (hg : IsBinaryEffect G)
    {L R : Matrix B O ℂ} (he : Rᴴ * L = G + G - 1) :
    2 * guessingSuccess K (halfOuter (u+v)) (halfOuter (u-v)) G - 1 =
      (overlap (coeff L K u) (coeff R K v)).re := by
  have hv := (h.pure hP).2.1.trace_one
  have hd : overlap (coeff L K u) (coeff R K v) = cross K (G + G - 1) u v := by
    rw [overlap,Fintype.sum_prod_type,Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (L *ᵥ (K i *ᵥ u)) ⬝ᵥ star (R *ᵥ (K i *ᵥ v)) = _
    rw [dotProduct_comm,transport,he]
  have hs : cross K (G + G - 1) u v = cross K G u v + cross K G u v - cross K 1 u v := by
    simp only [cross,Matrix.sub_mulVec,Matrix.add_mulVec,dotProduct_sub,dotProduct_add,
      Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [hd,hs,cross_one ht,(h.orthogonal hP).2,sub_zero,Complex.add_re,
    ← sign_contrast hg.1.isHermitian,guessingSuccess,effectProbability_complement K ht hv]
  ring

end
end RecognitionPhysics.Derivation.Quantum.SectorRecovery

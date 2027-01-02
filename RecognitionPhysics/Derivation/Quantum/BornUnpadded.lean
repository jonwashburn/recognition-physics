import RecognitionPhysics.Derivation.Quantum.BornThreshold
import RecognitionPhysics.Derivation.Quantum.SharpUpdate

/-!
# Reading the actual coordinates of a branch

A real splitting law on the real and imaginary parts of just the given
coordinates suffices. To use the existing decision theorems we exhibit an
extension to the larger space used by `BornBridge.ReadLaw.split`.
The extension is a construction, with no added physical premises.
-/

namespace RecognitionPhysics.Derivation.Quantum.PassThreshold

open Foundation.BornLawFromThePass Foundation.BornLawCarrierScope
open BornBridge Matrix SharpUpdate
open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery

noncomputable section

variable {ι : Type} [Fintype ι]

def read (L : PassLaw (EuclideanSpace ℝ (ι × Bool))) (x : ι → ℂ) : ℝ :=
  L.count (realify (WithLp.toLp 2 x))

def original (v : EuclideanSpace ℝ ((ι ⊕ Bool) × Bool)) : EuclideanSpace ℝ (ι × Bool) :=
  WithLp.toLp 2 (fun p => v (Sum.inl p.1,p.2))

def extra (v : EuclideanSpace ℝ ((ι ⊕ Bool) × Bool)) : EuclideanSpace ℝ (Bool × Bool) :=
  WithLp.toLp 2 (fun p => v (Sum.inr p.1,p.2))

theorem separate (v : EuclideanSpace ℝ ((ι ⊕ Bool) × Bool)) :
    ‖original v‖ ^ 2 + ‖extra v‖ ^ 2 = ‖v‖ ^ 2 := by
  simp [original,extra,EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,Fintype.sum_sum_type]

def count (L : PassLaw (EuclideanSpace ℝ (ι × Bool)))
    (v : EuclideanSpace ℝ ((ι ⊕ Bool) × Bool)) : ℝ :=
  L.count (original v) + ‖extra v‖ ^ 2

theorem count_ball (L : PassLaw (EuclideanSpace ℝ (ι × Bool)))
    (v : EuclideanSpace ℝ ((ι ⊕ Bool) × Bool)) (hv : ‖v‖ ≤ 1) :
    count L v = ‖v‖ ^ 2 := by
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (ι × Bool)) ≠ 1 := by
    rw [finrank_euclideanSpace,Fintype.card_prod,Fintype.card_bool]
    omega
  have hle : ‖original v‖ ≤ 1 := by
    nlinarith [separate v,norm_nonneg v,sq_nonneg ‖extra v‖]
  rw [count,square L hd _ hle,separate]

/-- Extend by adding the squared norm of the two unused coordinates.
The original law need only satisfy its own unit-ball splitting condition. -/
def extend (L : PassLaw (EuclideanSpace ℝ (ι × Bool))) :
    PassLaw (EuclideanSpace ℝ ((ι ⊕ Bool) × Bool)) where
  count := count L
  nonneg v := add_nonneg (L.nonneg _) (sq_nonneg _)
  unit v h := by rw [count_ball L v h.le,h,one_pow]
  split v w ho hl := by
    have he := norm_add_sq_real v w
    rw [ho] at he
    have hv : ‖v‖ ≤ 1 := by nlinarith [sq_nonneg ‖w‖,norm_nonneg (v+w)]
    have hw : ‖w‖ ≤ 1 := by nlinarith [sq_nonneg ‖v‖,norm_nonneg (v+w)]
    rw [count_ball L _ hl,count_ball L _ hv,count_ball L _ hw,he]
    ring

/-- Agreement as functions, even for inputs outside the unit ball. -/
theorem read_law (L : PassLaw (EuclideanSpace ℝ (ι × Bool))) : ReadLaw (read L) := by
  have e : geometric (extend L) = read L := by
    funext x
    have hl : original (realify (padded x)) = realify (WithLp.toLp 2 x) := by
      ext p
      simp [original,realify,padded]
    have hr : extra (realify (padded x)) = 0 := by
      ext p
      simp [extra,realify,padded]
    change count L _ = _
    simp [count,read,hl,hr]
  exact e ▸ ReadLaw.split (extend L)

/-- A sharp outcome probability with no extra amplitude coordinates.
The trace-preserving preparation, factorization and sharp update are
explicit hypotheses. -/
theorem sharp_weight {I A M R T : Type} [Fintype I] [DecidableEq I] [Fintype A]
    [Fintype M] [DecidableEq M] [Fintype R] [Fintype T]
    {K : A → Matrix I I ℂ} {P : Matrix I I ℂ}
    (hk : Corner K P) (hP : P.IsHermitian) (hp : P * P = P)
    {J : T → Matrix I M ℂ} {ρ : Matrix M M ℂ} {C : Matrix M R ℂ}
    (L : PassLaw (EuclideanSpace ℝ ((T × I × R) × Bool)))
    (hj : KrausTracePreserving J) (hρ : IsDensity ρ) (hc : C * Cᴴ = ρ) :
    read L (amplitudes J C P) = (krausReport K (krausReport J ρ)).trace.re :=
  hk.read_eq_weight hP hp (read_law L) hj hρ hc

end
end RecognitionPhysics.Derivation.Quantum.PassThreshold

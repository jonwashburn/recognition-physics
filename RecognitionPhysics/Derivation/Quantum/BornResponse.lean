import RecognitionPhysics.Physics.BornRuleForcing
import RecognitionPhysics.Derivation.Foundation.BornRuleForcing
import RecognitionPhysics.Derivation.Foundation.BornLawCarrierScope

namespace RecognitionPhysics.Derivation.Quantum.BornBridge

open RecognitionPhysics.Physics.BornRule
open RecognitionPhysics.Physics.BornRuleForcing
open RecognitionPhysics.Derivation.Foundation.BornLawFromThePass
open RecognitionPhysics.Derivation.Foundation.BornLawCarrierScope
open Matrix
open scoped ComplexOrder

noncomputable section

/-- A reading of a branch is a real number assigned to its complex
amplitudes. The register models below apply one response function
across all coordinates and add the contributions. -/
def registers {ι : Type} [Fintype ι] (g : ℝ → ℝ) (x : ι → ℂ) : ℝ :=
  ∑ i, g ‖x i‖

/-- Keep the geometric branch in a complex space with at least two
coordinates, even when only one coordinate is occupied. -/
def padded {ι : Type} (x : ι → ℂ) : EuclideanSpace ℂ (ι ⊕ Bool) :=
  WithLp.toLp 2 (Sum.elim x (fun _ => 0))

def geometric {ι : Type} [Fintype ι]
    (L : PassLaw (EuclideanSpace ℝ ((ι ⊕ Bool) × Bool))) (x : ι → ℂ) : ℝ :=
  L.count (realify (padded x))

/-- Each alternative gives sufficient premises for a branch reading.
In each register case the same function g witnessed on eight modes is
used for the additional coordinates. The last case uses the geometric
orthogonal splitting law on the indicated finite carrier instead. -/
inductive ReadLaw {ι : Type} [Fintype ι] : ((ι → ℂ) → ℝ) → Prop where
  | ledger (μ : Signal8 → Finset (Fin 8) → ℝ)
      (L : LedgerReadWitness μ) (R : RegisterLocalWitness μ) (P : ProbabilityLedgerLaws μ) :
      ReadLaw (registers R.g)
  | calibrated (μ : Signal8 → Finset (Fin 8) → ℝ) (W : ModeLocalWitness μ)
      (normed : ∀ ψ, IsNormalized ψ → μ ψ Finset.univ = 1)
      (cal : ∀ r : TwoBranchRotation, μ (twoBranchSignal r) {0} = (Real.cos r.θ_s)^2) :
      ReadLaw (registers W.g)
  | action (μ : Signal8 → Finset (Fin 8) → ℝ)
      (W : Foundation.BornRuleForcing.ModeLocalWitness μ)
      (normed : ∀ ψ, IsNormalized ψ → μ ψ Finset.univ = 1)
      (cal : ∀ r : Measurement.TwoBranchRotation,
        μ (Foundation.BornRuleForcing.twoBranchSignal r) {0} =
          Verification.TwoOutcomeBorn.P_cos r) :
      ReadLaw (registers W.g)
  | split (L : PassLaw (EuclideanSpace ℝ ((ι ⊕ Bool) × Bool))) :
      ReadLaw (geometric L)


variable {ι : Type} [Fintype ι]

/-- Every individual amplitude in a branch of total squared norm at
most one can occur in a normalized eight-mode signal. -/
theorem complete_singleton {z : ℂ} (hz : ‖z‖ ^ 2 ≤ 1) :
    ∃ ψ : Signal8, IsNormalized ψ ∧ ψ 0 = z := by
  refine ⟨![z, (Real.sqrt (1 - ‖z‖ ^ 2) : ℂ), 0, 0, 0, 0, 0, 0], ?_, rfl⟩
  simp [IsNormalized, Fin.sum_univ_eight, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (sub_nonneg.mpr hz)]

private theorem registers_sum (g : ℝ → ℝ)
    (h : ∀ ψ : Signal8, IsNormalized ψ → g ‖ψ 0‖ = ‖ψ 0‖ ^ 2)
    (x : ι → ℂ) (hx : ∑ i, ‖x i‖ ^ 2 ≤ 1) :
    registers g x = ∑ i, ‖x i‖ ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨ψ,hψ,hz⟩ := complete_singleton
    ((Finset.single_le_sum (fun j _ => sq_nonneg ‖x j‖) (Finset.mem_univ i)).trans hx)
  rw [← hz]
  exact h ψ hψ

theorem padded_sq (x : ι → ℂ) : ‖padded x‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, padded, Fintype.sum_sum_type]

/-- The square rule follows on the entire closed unit ball, including
subnormalized branches and zero. -/
theorem ReadLaw.born {read : (ι → ℂ) → ℝ} (h : ReadLaw read)
    (x : ι → ℂ) (hx : ∑ i, ‖x i‖ ^ 2 ≤ 1) :
    read x = ∑ i, ‖x i‖ ^ 2 := by
  cases h with
  | ledger μ L R P =>
    apply registers_sum _ _ x hx
    intro ψ hψ
    rw [← R.singleton_eq, born_rule_from_ledger_primitives μ L R P ψ hψ,
      sectorMeasure_singleton]
  | calibrated μ W normed cal =>
    apply registers_sum _ _ x hx
    intro ψ hψ
    have hh := modeLocal_born_unique μ W normed cal ψ hψ {0}
    rw [W.eq, Finset.sum_singleton, sectorMeasure_singleton] at hh
    exact hh
  | action μ W normed cal =>
    apply registers_sum _ _ x hx
    intro ψ hψ
    have hh := Foundation.BornRuleForcing.modeLocal_born_unique μ W normed cal ψ hψ {0}
    rw [W.eq, Finset.sum_singleton, Foundation.BornRuleForcing.sectorMeasure_singleton] at hh
    exact hh
  | split L =>
    have hc : 2 ≤ Fintype.card (ι ⊕ Bool) := by simp
    have hp : ‖padded x‖ ≤ 1 := by nlinarith [padded_sq x]
    exact (count_realify_eq_hermitian_sq hc L (padded x) hp).trans (padded_sq x)

end
end RecognitionPhysics.Derivation.Quantum.BornBridge

import RecognitionPhysics.Derivation.Foundation.NativePhotonContinuumAnnihilationRead

set_option maxHeartbeats 800000

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonContinuumNumberCriterion

open NativePhotonFreeField NativePhotonPhysicalField NativePhotonCreation
open NativePhotonFockOperators NativePhotonVacuumBound NativePhotonFockNumberBounds
open NativePhotonContinuumAnnihilationRead
open scoped ENNReal

noncomputable section

theorem finiteNumber_of_summable_frame_read {I : Type*}
    (b : HilbertBasis I ℂ (RawSector 1)) (ψ : Carrier)
    (hd : ∀ i, ψ ∈ (annihilation (framePacket b i)).domain)
    (hs : Summable (fun i =>
      ‖annihilation (framePacket b i) ⟨ψ, hd i⟩‖ ^ 2)) :
    HasFiniteNumber ψ := by
  let f : I × ℕ → ℝ := fun p =>
    ‖annihilateSector p.2 (framePacket b p.1) (ψ (p.2 + 1))‖ ^ 2
  have hf (i : I) : HasSum (fun n => f (i, n))
      (‖annihilation (framePacket b i) ⟨ψ, hd i⟩‖ ^ 2) :=
    hasSum_norm_sq (annihilation (framePacket b i) ⟨ψ, hd i⟩)
  have hrows : Summable (fun i => ∑' n, f (i, n)) := by
    have he : (fun i => ∑' n, f (i, n)) =
        (fun i => ‖annihilation (framePacket b i) ⟨ψ, hd i⟩‖ ^ 2) :=
      funext (fun i => (hf i).tsum_eq)
    rw [he]
    exact hs
  have hp : Summable f := (summable_prod_of_nonneg (fun p => sq_nonneg _)).mpr
    ⟨fun i => (hf i).summable, hrows⟩
  have hn : Summable (fun n : ℕ =>
      ((n : ℝ) + 1) * ‖ψ (n + 1)‖ ^ 2) :=
    (hp.prod_symm.hasSum.prod_fiberwise
      (fun n => hasSum_annihilateSector_frame n b (ψ (n + 1)))).summable
  change Summable (fun n : ℕ => (n : ℝ) * ‖ψ n‖ ^ 2)
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.cast_add, Nat.cast_one] using hn

theorem finiteNumber_iff_frame_read {I : Type*}
    (b : HilbertBasis I ℂ (RawSector 1)) (ψ : Carrier) :
    HasFiniteNumber ψ ↔
      ∃ hd : ∀ i, ψ ∈ (annihilation (framePacket b i)).domain,
        Summable (fun i =>
          ‖annihilation (framePacket b i) ⟨ψ, hd i⟩‖ ^ 2) := by
  constructor
  · intro hψ
    exact ⟨fun i => finiteNumber_mem_annihilation (framePacket b i) ψ hψ,
      (hasSum_annihilation_frame b ψ hψ).summable⟩
  · rintro ⟨hd, hs⟩
    exact finiteNumber_of_summable_frame_read b ψ hd hs

theorem numberMoment_eq_of_hasSum_frame_read {I : Type*}
    (b : HilbertBasis I ℂ (RawSector 1)) (ψ : Carrier)
    (hd : ∀ i, ψ ∈ (annihilation (framePacket b i)).domain) (κ : ℝ)
    (hκ : HasSum (fun i =>
      ‖annihilation (framePacket b i) ⟨ψ, hd i⟩‖ ^ 2) κ) :
    HasFiniteNumber ψ ∧ numberMoment ψ = κ := by
  have hψ := finiteNumber_of_summable_frame_read b ψ hd hκ.summable
  exact ⟨hψ, (hasSum_annihilation_frame b ψ hψ).unique hκ⟩

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonContinuumNumberCriterion

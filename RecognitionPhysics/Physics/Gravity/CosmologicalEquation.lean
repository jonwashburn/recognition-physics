import RecognitionPhysics.Physics.Gravity.CosmologicalAction

namespace RecognitionPhysics.Physics.Gravity.CosmologicalEquation

noncomputable section

open scoped ContDiff Topology Matrix.Norms.Elementwise

open CosmologicalAction TraceFreeStationarity TraceFreeTests EinsteinFactor VolumeDirection

def StationaryAt (g : SmoothMetric) (c : ℝ) : Prop :=
  ∀ h : CompactSmoothVariation, deriv (shiftedAction g c h) 0 = 0

variable (g : SmoothMetric) (c : ℝ)

theorem ricci_iff : StationaryAt g c ↔ Proportional g (fun _ => c) := by
  constructor
  · intro hs
    have hv : Stationary g := by
      rw [global_trace_iff]
      intro h ht
      have he := hs h
      rwa [(first_variation g c h).deriv, ht, mul_zero, add_zero] at he
    obtain ⟨r, hr, _⟩ := (stationary_iff g).mp hv
    obtain ⟨v, hvv⟩ := exists_test g
    have he := hs v
    rw [(first_variation g c v).deriv, action_of_constant g (c := r) hr, ← add_mul] at he
    have hrc := (mul_eq_zero.mp he).resolve_right hvv
    exact (show r = c by linarith) ▸ hr
  · intro hr h
    rw [(first_variation g c h).deriv, action_of_constant g hr]
    ring

theorem einstein_iff : StationaryAt g c ↔
    ∀ x i j, einstein g x i j + c * g.val x i j = 0 := by
  rw [ricci_iff]
  constructor
  · intro hr x i j
    rw [einstein_eq g hr]
    ring
  · intro he x i j
    have ht : pair (g.inv x) (einstein g x) = -ricciScalar g x := einstein_trace g x
    have hs : (einstein g x : Mat4) = -c • g.val x := by
      apply Matrix.ext
      intro a b
      change einstein g x a b = -c * g.val x a b
      linarith [he x a b]
    have hq : pair (g.inv x) (g.val x) = 4 := by
      rw [← metric_pair g x]
      simp only [pair, mul_comm (g.inv x _ _)]
    rw [hs, pair_smul, hq] at ht
    have hf := he x i j
    change ricci g x i j - 1 / 2 * ricciScalar g x * g.val x i j +
      c * g.val x i j = 0 at hf
    rw [show ricciScalar g x = 4 * c by linarith] at hf
    linarith

theorem unique_shift : Stationary g ↔ ∃! r : ℝ, StationaryAt g r := by
  rw [stationary_iff]
  simp only [ExistsUnique, ricci_iff, Proportional]

theorem every_shift (r : ℝ) : ∃ m : SmoothMetric, StationaryAt m r := by
  obtain ⟨m, hm⟩ := CosmologicalExample.all_factors r
  exact ⟨m, (ricci_iff m r).mpr hm⟩

end

end RecognitionPhysics.Physics.Gravity.CosmologicalEquation

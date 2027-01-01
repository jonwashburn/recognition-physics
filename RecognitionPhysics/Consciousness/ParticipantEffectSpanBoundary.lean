import Mathlib

namespace RecognitionPhysics.Consciousness.ParticipantEffectSpanBoundary

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {I : Type*}

def participantSpan (probe : I → V) : Submodule ℝ V :=
  Submodule.span ℝ (Set.range probe)

def EffectSufficient (probe : I → V) (effect : V) : Prop :=
  ∀ x y : V,
    (∀ i, inner ℝ (probe i) x = inner ℝ (probe i) y) →
      inner ℝ effect x = inner ℝ effect y

def residual (probe : I → V) (effect : V) : V :=
  effect - (participantSpan probe).starProjection effect

theorem residual_orthogonal (probe : I → V) (effect : V) :
    residual probe effect ∈ (participantSpan probe)ᗮ :=
  (participantSpan probe).sub_starProjection_mem_orthogonal effect

theorem residual_ne_zero_of_not_mem (probe : I → V) (effect : V)
    (h : effect ∉ participantSpan probe) : residual probe effect ≠ 0 := by
  intro hz
  apply h
  have heq : effect = (participantSpan probe).starProjection effect :=
    sub_eq_zero.mp hz
  rw [heq]
  exact (participantSpan probe).starProjection_apply_mem effect

theorem probe_blind_to_residual (probe : I → V) (effect : V) (i : I) :
    inner ℝ (probe i) (residual probe effect) = 0 := by
  have hi : probe i ∈ participantSpan probe := by
    change probe i ∈ Submodule.span ℝ (Set.range probe)
    exact Submodule.subset_span (Set.mem_range_self i)
  exact Submodule.inner_right_of_mem_orthogonal hi
    (residual_orthogonal probe effect)

theorem effect_detects_residual (probe : I → V) (effect : V)
    (h : effect ∉ participantSpan probe) :
    0 < inner ℝ effect (residual probe effect) := by
  have hdecomp : effect =
      (participantSpan probe).starProjection effect + residual probe effect := by
    unfold residual
    abel
  have hzero : inner ℝ ((participantSpan probe).starProjection effect)
      (residual probe effect) = 0 := by
    apply Submodule.inner_right_of_mem_orthogonal
    · exact (participantSpan probe).starProjection_apply_mem effect
    · exact residual_orthogonal probe effect
  calc
    inner ℝ effect (residual probe effect) =
        inner ℝ ((participantSpan probe).starProjection effect + residual probe effect)
          (residual probe effect) :=
      congrArg (fun v => inner ℝ v (residual probe effect)) hdecomp
    _ = inner ℝ (residual probe effect) (residual probe effect) := by
      rw [inner_add_left, hzero, zero_add]
    _ > 0 := real_inner_self_pos.mpr
      (residual_ne_zero_of_not_mem probe effect h)

theorem unspanned_effect_has_linear_witness (probe : I → V) (effect : V)
    (h : effect ∉ participantSpan probe) :
    ∃ x y : V,
      (∀ i, inner ℝ (probe i) x = inner ℝ (probe i) y) ∧
        inner ℝ effect x ≠ inner ℝ effect y := by
  refine ⟨0, residual probe effect, ?_, ?_⟩
  · intro i
    rw [inner_zero_right, probe_blind_to_residual]
  · rw [inner_zero_right]
    exact (ne_of_gt (effect_detects_residual probe effect h)).symm

theorem sufficient_implies_mem_span (probe : I → V) (effect : V)
    (h : EffectSufficient probe effect) : effect ∈ participantSpan probe := by
  by_contra hmem
  obtain ⟨x, y, hprobes, heffect⟩ :=
    unspanned_effect_has_linear_witness probe effect hmem
  exact heffect (h x y hprobes)

theorem mem_span_implies_sufficient (probe : I → V) (effect : V)
    (h : effect ∈ participantSpan probe) : EffectSufficient probe effect := by
  intro x y hprobes
  change effect ∈ Submodule.span ℝ (Set.range probe) at h
  induction h using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact hprobes i
  | zero =>
      simp only [inner_zero_left]
  | add a b _ _ ha hb =>
      simpa only [inner_add_left, ha, hb]
  | smul r a _ ha =>
      simpa only [inner_smul_left, ha]

theorem effect_sufficient_iff_mem_span (probe : I → V) (effect : V) :
    EffectSufficient probe effect ↔ effect ∈ participantSpan probe :=
  ⟨sufficient_implies_mem_span probe effect,
    mem_span_implies_sufficient probe effect⟩

end

end RecognitionPhysics.Consciousness.ParticipantEffectSpanBoundary

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

namespace RecognitionPhysics.Ethics.OperationalEffectClosure

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

local instance (S : Submodule ℝ E) : CompleteSpace S :=
  FiniteDimensional.complete ℝ S

def Equivalent (S : Submodule ℝ E) (x y : E) : Prop :=
  ∀ f ∈ S, inner ℝ f x = inner ℝ f y

def Preserves (S : Submodule ℝ E) (T : E →ₗ[ℝ] E) : Prop :=
  ∀ x y, Equivalent S x y → Equivalent S (T x) (T y)

def PullbackInvariant (S : Submodule ℝ E) (T : E →ₗ[ℝ] E) : Prop :=
  ∀ f ∈ S, T.adjoint f ∈ S

theorem equivalent_iff_sub_mem_orthogonal (S : Submodule ℝ E) (x y : E) :
    Equivalent S x y ↔ x - y ∈ Sᗮ := by
  constructor
  · intro h
    apply (S.mem_orthogonal _).mpr
    intro f hf
    rw [inner_sub_right, h f hf, sub_self]
  · intro h f hf
    have hz := (S.mem_orthogonal _).mp h f hf
    rw [inner_sub_right] at hz
    exact sub_eq_zero.mp hz

def residual (S : Submodule ℝ E) (g : E) : E :=
  g - S.starProjection g

theorem residual_mem_orthogonal (S : Submodule ℝ E) (g : E) :
    residual S g ∈ Sᗮ :=
  S.sub_starProjection_mem_orthogonal g

theorem residual_equivalent_zero (S : Submodule ℝ E) (g : E) :
    Equivalent S (residual S g) 0 := by
  intro f hf
  rw [inner_zero_right]
  exact (S.mem_orthogonal _).mp (residual_mem_orthogonal S g) f hf

theorem residual_ne_zero (S : Submodule ℝ E) (g : E) (hg : g ∉ S) :
    residual S g ≠ 0 := by
  intro hz
  have he : g = S.starProjection g := sub_eq_zero.mp hz
  apply hg
  rw [he]
  exact S.starProjection_apply_mem g

theorem residual_pairing (S : Submodule ℝ E) (g : E) :
    inner ℝ g (residual S g) = inner ℝ (residual S g) (residual S g) := by
  have hz : inner ℝ (S.starProjection g) (residual S g) = 0 :=
    (S.mem_orthogonal _).mp (residual_mem_orthogonal S g)
      (S.starProjection g) (S.starProjection_apply_mem g)
  change inner ℝ g (residual S g) =
    inner ℝ (g - S.starProjection g) (residual S g)
  rw [inner_sub_left, hz, sub_zero]

theorem separating_residual (S : Submodule ℝ E) (T : E →ₗ[ℝ] E)
    (f : E) (hf : f ∈ S) (hfail : T.adjoint f ∉ S) :
    let d := residual S (T.adjoint f)
    d ≠ 0 ∧ Equivalent S d 0 ∧
      inner ℝ f (T d) = inner ℝ d d ∧ 0 < inner ℝ f (T d) := by
  dsimp only
  have hn := residual_ne_zero S (T.adjoint f) hfail
  have hp : inner ℝ f (T (residual S (T.adjoint f))) =
      inner ℝ (residual S (T.adjoint f)) (residual S (T.adjoint f)) := by
    calc
      inner ℝ f (T (residual S (T.adjoint f))) =
          inner ℝ (T.adjoint f) (residual S (T.adjoint f)) :=
        (LinearMap.adjoint_inner_left T (residual S (T.adjoint f)) f).symm
      _ = inner ℝ (residual S (T.adjoint f)) (residual S (T.adjoint f)) :=
        residual_pairing S (T.adjoint f)
  refine ⟨hn, residual_equivalent_zero S (T.adjoint f), hp, ?_⟩
  rw [hp]
  exact real_inner_self_pos.mpr hn

theorem preserves_iff_pullbackInvariant (S : Submodule ℝ E) (T : E →ₗ[ℝ] E) :
    Preserves S T ↔ PullbackInvariant S T := by
  constructor
  · intro h f hf
    by_contra hfail
    obtain ⟨_, he, _, hp⟩ := separating_residual S T f hf hfail
    have hz := h (residual S (T.adjoint f)) 0 he f hf
    rw [map_zero, inner_zero_right] at hz
    exact (ne_of_gt hp) hz
  · intro h x y hxy f hf
    calc
      inner ℝ f (T x) = inner ℝ (T.adjoint f) x :=
        (LinearMap.adjoint_inner_left T x f).symm
      _ = inner ℝ (T.adjoint f) y := hxy _ (h f hf)
      _ = inner ℝ f (T y) := LinearMap.adjoint_inner_left T y f

theorem separation_of_not_invariant (S : Submodule ℝ E) (T : E →ₗ[ℝ] E)
    (hfail : ¬ PullbackInvariant S T) :
    ∃ f ∈ S, ∃ d : E, d = residual S (T.adjoint f) ∧ d ≠ 0 ∧
      Equivalent S d 0 ∧ ¬ Equivalent S (T d) (T 0) := by
  classical
  have hex : ∃ f ∈ S, T.adjoint f ∉ S := by
    by_contra h
    apply hfail
    intro f hf
    by_contra hg
    exact h ⟨f, hf, hg⟩
  obtain ⟨f, hf, hg⟩ := hex
  obtain ⟨hn, he, _, hp⟩ := separating_residual S T f hf hg
  refine ⟨f, hf, residual S (T.adjoint f), rfl, hn, he, ?_⟩
  intro h
  have hz := h f hf
  rw [map_zero, inner_zero_right] at hz
  exact (ne_of_gt hp) hz

end

end RecognitionPhysics.Ethics.OperationalEffectClosure

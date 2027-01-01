import Mathlib
import RecognitionPhysics.Derivation.Constants.AlphaGenesis.SeedSeam

namespace RecognitionPhysics.Derivation
namespace Constants
namespace AlphaGenesis
namespace WalkSeedDepthEpsStability

open SeedSeam

structure WalkSeedDepthEps (ε : ℕ) (d : Edge → ℕ) : Prop where
  seed_le : d seedEdge ≤ ε
  lipschitz : ∀ e ∈ edgeList, ∀ f ∈ edgeList, walkStep e f → d f ≤ d e + 1
  descent : ∀ e ∈ edgeList, e ≠ seedEdge →
    ∃ f ∈ edgeList, walkStep e f ∧ d f + 1 = d e

theorem depth_ge_seed_of_eps {ε : ℕ} {d : Edge → ℕ}
    (h : WalkSeedDepthEps ε d) :
    ∀ n : ℕ, ∀ e ∈ edgeList, d e ≤ n → d seedEdge ≤ d e := by
  intro n
  induction n with
  | zero =>
    intro e he hle
    have he0 : d e = 0 := Nat.eq_zero_of_le_zero hle
    by_cases hs : e = seedEdge
    · subst hs; exact Nat.le_refl _
    · obtain ⟨f, hf, _hstep, hdf⟩ := h.descent e he hs
      omega
  | succ n ih =>
    intro e he hle
    by_cases hs : e = seedEdge
    · subst hs; exact Nat.le_refl _
    · obtain ⟨f, hf, _hstep, hdf⟩ := h.descent e he hs
      have hf_le : d f ≤ n := by omega
      have hge : d seedEdge ≤ d f := ih f hf hf_le
      omega

theorem eps_to_IsSeedDepth {ε : ℕ} {d : Edge → ℕ}
    (h : WalkSeedDepthEps ε d) :
    IsSeedDepth walkStep (fun e => d e - d seedEdge) := by
  have hge : ∀ e ∈ edgeList, d seedEdge ≤ d e := fun e he =>
    depth_ge_seed_of_eps h (d e) e he le_rfl
  refine ⟨?seed_zero, ?lipschitz, ?descent⟩
  · exact Nat.sub_self _
  · intro e he f hf hstep
    have hlip := h.lipschitz e he f hf hstep
    have hke := hge e he
    have hkf := hge f hf
    omega
  · intro e he hs
    obtain ⟨f, hf, hstep, hdf⟩ := h.descent e he hs
    refine ⟨f, hf, hstep, ?_⟩
    have hke := hge e he
    have hkf := hge f hf
    omega

theorem walkSeedDepth_eps_pair_bound
    {ε : ℕ} {d₁ d₂ : Edge → ℕ}
    (h₁ : WalkSeedDepthEps ε d₁) (h₂ : WalkSeedDepthEps ε d₂) :
    ∀ e ∈ edgeList, Nat.dist (d₁ e) (d₂ e) ≤ ε := by
  intro e he
  let k₁ := d₁ seedEdge
  let k₂ := d₂ seedEdge
  have hk1 : k₁ ≤ ε := h₁.seed_le
  have hk2 : k₂ ≤ ε := h₂.seed_le
  have hs1 : IsSeedDepth walkStep (fun x => d₁ x - k₁) := eps_to_IsSeedDepth h₁
  have hs2 : IsSeedDepth walkStep (fun x => d₂ x - k₂) := eps_to_IsSeedDepth h₂
  have eq1 := walkDepth_unique hs1
  have eq2 := walkDepth_unique hs2
  have hge1 := depth_ge_seed_of_eps h₁ (d₁ e) e he le_rfl
  have hge2 := depth_ge_seed_of_eps h₂ (d₂ e) e he le_rfl
  have hd1 : d₁ e = walkDepth e + k₁ := by
    have := eq1 e he
    omega
  have hd2 : d₂ e = walkDepth e + k₂ := by
    have := eq2 e he
    omega
  have hdist : Nat.dist (d₁ e) (d₂ e) = Nat.dist k₁ k₂ := by
    rw [hd1, hd2, Nat.dist_add_add_left]
  have hkk : Nat.dist k₁ k₂ ≤ ε := by
    cases le_total k₁ k₂ with
    | inl hle =>
      have : Nat.dist k₁ k₂ = k₂ - k₁ := Nat.dist_eq_sub_of_le hle
      omega
    | inr hle =>
      have : Nat.dist k₁ k₂ = k₁ - k₂ := Nat.dist_eq_sub_of_le_right hle
      omega
  exact hdist ▸ hkk

end WalkSeedDepthEpsStability
end AlphaGenesis
end Constants
end RecognitionPhysics.Derivation

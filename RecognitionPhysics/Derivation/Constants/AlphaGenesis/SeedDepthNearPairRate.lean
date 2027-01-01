import Mathlib
import RecognitionPhysics.Derivation.Constants.AlphaGenesis.SeedSeam

namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.SeedDepthNearPairRate

open RecognitionPhysics.Derivation.Constants.AlphaGenesis.SeedSeam

structure IsSeedDepthNear (step : Edge → Edge → Prop) (eps : ℕ) (d : Edge → ℕ) : Prop where
  seed_zero : d seedEdge = 0
  lipschitz : ∀ e ∈ edgeList, ∀ f ∈ edgeList, step e f → d f ≤ d e + 1 + eps
  descent : ∀ e ∈ edgeList, e ≠ seedEdge →
    ∃ f ∈ edgeList, step e f ∧ d f + 1 ≤ d e ∧ d e ≤ d f + 1 + eps

theorem exact_to_near {step : Edge → Edge → Prop} {eps : ℕ} {d : Edge → ℕ}
    (h : IsSeedDepth step d) : IsSeedDepthNear step eps d where
  seed_zero := h.seed_zero
  lipschitz := by
    intro e he f hf hstep
    have := h.lipschitz e he f hf hstep
    omega
  descent := by
    intro e he hs
    obtain ⟨f, hf, hstep, hdf⟩ := h.descent e he hs
    refine ⟨f, hf, hstep, ?_, ?_⟩
    · omega
    · omega

theorem near_ge_exact {step : Edge → Edge → Prop}
    (hsymm : ∀ e ∈ edgeList, ∀ f ∈ edgeList, step e f → step f e)
    {eps : ℕ} {d δ : Edge → ℕ}
    (hd : IsSeedDepthNear step eps d) (hδ : IsSeedDepth step δ) :
    ∀ n : ℕ, ∀ e ∈ edgeList, d e ≤ n → δ e ≤ d e := by
  intro n
  induction n with
  | zero =>
    intro e he hle
    have he0 : d e = 0 := Nat.eq_zero_of_le_zero hle
    by_cases hs : e = seedEdge
    · subst hs
      rw [hδ.seed_zero]
      exact Nat.zero_le _
    · obtain ⟨f, hf, hstep, hdf, _⟩ := hd.descent e he hs
      omega
  | succ n ih =>
    intro e he hle
    by_cases hs : e = seedEdge
    · subst hs
      rw [hδ.seed_zero]
      exact Nat.zero_le _
    · obtain ⟨f, hf, hstep, hde, _⟩ := hd.descent e he hs
      have hf_le : d f ≤ n := by omega
      have hδf : δ f ≤ d f := ih f hf hf_le
      have hlip : δ e ≤ δ f + 1 :=
        hδ.lipschitz f hf e he (hsymm e he f hf hstep)
      omega

theorem near_le_exact {step : Edge → Edge → Prop}
    (hsymm : ∀ e ∈ edgeList, ∀ f ∈ edgeList, step e f → step f e)
    {eps : ℕ} {d δ : Edge → ℕ}
    (hd : IsSeedDepthNear step eps d) (hδ : IsSeedDepth step δ) :
    ∀ n : ℕ, ∀ e ∈ edgeList, δ e ≤ n → d e ≤ δ e + eps * δ e := by
  intro n
  induction n with
  | zero =>
    intro e he hle
    have hδ0 : δ e = 0 := Nat.eq_zero_of_le_zero hle
    by_cases hs : e = seedEdge
    · subst hs
      rw [hd.seed_zero, hδ0]
      exact Nat.zero_le _
    · obtain ⟨f, hf, hstep, hdf⟩ := hδ.descent e he hs
      omega
  | succ n ih =>
    intro e he hle
    by_cases hs : e = seedEdge
    · subst hs
      rw [hd.seed_zero]
      exact Nat.zero_le _
    · obtain ⟨f, hf, hstep, hdf⟩ := hδ.descent e he hs
      have hf_le : δ f ≤ n := by omega
      have ihf : d f ≤ δ f + eps * δ f := ih f hf hf_le
      have hlip : d e ≤ d f + 1 + eps :=
        hd.lipschitz f hf e he (hsymm e he f hf hstep)
      have hδe : δ e = δ f + 1 := by omega
      calc
        d e ≤ d f + 1 + eps := hlip
        _ ≤ δ f + eps * δ f + 1 + eps := by omega
        _ = δ e + eps * δ e := by
          rw [hδe]
          ring

theorem dist_of_interval {a b lo hi : ℕ} (ha : lo ≤ a) (ha' : a ≤ hi)
    (hb : lo ≤ b) (hb' : b ≤ hi) : Nat.dist a b ≤ hi - lo := by
  cases le_total a b with
  | inl hab =>
      rw [Nat.dist_eq_sub_of_le hab]
      omega
  | inr hba =>
      rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hba]
      omega

theorem seedDepth_near_pair_rate {step : Edge → Edge → Prop}
    (hsymm : ∀ e ∈ edgeList, ∀ f ∈ edgeList, step e f → step f e)
    {eps : ℕ} {d₁ d₂ δ₁ δ₂ : Edge → ℕ}
    (hd₁ : IsSeedDepthNear step eps d₁)
    (hd₂ : IsSeedDepthNear step eps d₂)
    (hδ₁ : IsSeedDepth step δ₁)
    (hδ₂ : IsSeedDepth step δ₂) :
    ∀ e ∈ edgeList, Nat.dist (d₁ e) (d₂ e) ≤ eps * δ₁ e := by
  intro e he
  have hpin := seedDepth_unique hsymm hδ₁ hδ₂ e he
  have hge1 := near_ge_exact hsymm hd₁ hδ₁ (d₁ e) e he le_rfl
  have hge2 := near_ge_exact hsymm hd₂ hδ₂ (d₂ e) e he le_rfl
  have hle1 := near_le_exact hsymm hd₁ hδ₁ (δ₁ e) e he le_rfl
  have hle2 := near_le_exact hsymm hd₂ hδ₂ (δ₂ e) e he le_rfl
  have hge2' : δ₁ e ≤ d₂ e := by
    rw [hpin]
    exact hge2
  have hle2' : d₂ e ≤ δ₁ e + eps * δ₁ e := by
    rw [hpin]
    exact hle2
  have hdist :=
    dist_of_interval hge1 hle1 hge2' hle2'
  have hhi : δ₁ e + eps * δ₁ e - δ₁ e = eps * δ₁ e := Nat.add_sub_cancel_left _ _
  rw [hhi] at hdist
  exact hdist

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.SeedDepthNearPairRate

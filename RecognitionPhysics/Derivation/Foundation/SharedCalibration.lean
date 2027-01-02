import RecognitionPhysics.Derivation.Foundation.CalibrationBand

namespace RecognitionPhysics.Derivation.Foundation.SharedCalibration

noncomputable section

open RecognitionPhysics.Foundation.NativeReporting CountBrackets OrderedCost LiteralCalibration CalibrationBand

def FitsGain (F : ℝ → ℝ) (ε g : ℝ) : Prop :=
  ∀ x, 0 < x → |F x - g * Jcost x| ≤ ε

def CompatiblePairs (F : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ x y, 0 < x → 0 < y → (F x - ε) * Jcost y ≤ (F y + ε) * Jcost x

theorem within_iff {F : ℝ → ℝ} {κ ε : ℝ} (hk : 0 < κ) (he : 0 ≤ ε)
    (hF : Bracketed F) : Within F κ ε ↔ FitsGain F ε (2 / κ) := by
  have h : Within F κ ε ↔ Varying F κ κ ε := by
    simp [Within, Varying]
  rw [h, varying_iff hk le_rfl he hF]
  simp only [FitsGain, Band, abs_le]
  constructor
  · intro h x hx
    have hh := h x hx
    constructor <;> linarith
  · intro h x hx
    have hh := h x hx
    constructor <;> linarith

theorem pair_bound {F : ℝ → ℝ} {ε g : ℝ} (h : FitsGain F ε g) : CompatiblePairs F ε := by
  intro x y hx hy
  have hxg : F x - ε ≤ g * Jcost x := by linarith [(abs_le.mp (h x hx)).2]
  have hyg : g * Jcost y ≤ F y + ε := by linarith [(abs_le.mp (h y hy)).1]
  calc
    _ ≤ g * Jcost x * Jcost y := mul_le_mul_of_nonneg_right hxg (cost_nonneg hy)
    _ = g * Jcost y * Jcost x := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hyg (cost_nonneg hx)

/-- Include the lower endpoint so the set is nonempty even if no informative
    row is available. A zero cost never appears in a denominator. -/
def lowerSet (F : ℝ → ℝ) (ε lo : ℝ) : Set ℝ :=
  {g | g = lo ∨ ∃ x, 0 < x ∧ 0 < Jcost x ∧ g = (F x - ε) / Jcost x}

theorem least_gain {F : ℝ → ℝ} {L U ε : ℝ} (hL : 0 < L) (ho : L ≤ U)
    (hb : ∀ x, 0 < x → Band F L U ε x) (hc : CompatiblePairs F ε) :
    IsLeast {g | g ∈ Set.Icc (2 / U) (2 / L) ∧ FitsGain F ε g}
      (sSup (lowerSet F ε (2 / U))) := by
  let s := lowerSet F ε (2 / U)
  have hmem : 2 / U ∈ s := Or.inl rfl
  have hn : s.Nonempty := ⟨_, hmem⟩
  have hupper : ∀ a ∈ s, a ≤ 2 / L := by
    rintro a (rfl | ⟨x, hx, hp, rfl⟩)
    · exact div_le_div_of_nonneg_left (by norm_num) hL ho
    · exact (div_le_iff₀ hp).2 (by linarith [(hb x hx).2])
  have hbd : BddAbove s := ⟨_, hupper⟩
  refine ⟨⟨⟨le_csSup hbd hmem, csSup_le hn hupper⟩, ?_⟩, ?_⟩
  · intro x hx
    change |F x - sSup s * Jcost x| ≤ ε
    rcases (cost_nonneg hx).eq_or_lt with hz | hp
    · have hh := hb x hx
      simp only [Band, ← hz, mul_zero] at hh
      rw [← hz, mul_zero, abs_le]
      constructor <;> linarith
    have h₁ : sSup s ≤ (F x + ε) / Jcost x := by
      apply csSup_le hn
      rintro a (rfl | ⟨y, hy, hp₁, rfl⟩)
      · exact (le_div_iff₀ hp).2 (by linarith [(hb x hx).1])
      · exact (div_le_div_iff₀ hp₁ hp).2 (hc y x hy hx)
    have h₂ : (F x - ε) / Jcost x ≤ sSup s :=
      le_csSup hbd (Or.inr ⟨x, hx, hp, rfl⟩)
    rw [abs_le]
    constructor <;> linarith [(le_div_iff₀ hp).1 h₁, (div_le_iff₀ hp).1 h₂]
  · rintro g ⟨hg, hf⟩
    apply csSup_le hn
    rintro a (rfl | ⟨x, hx, hp, rfl⟩)
    · exact hg.1
    · exact (div_le_iff₀ hp).2 (by linarith [(abs_le.mp (hf x hx)).2])

/-- A single reference fits all counts exactly when the individual bands fit
    and no two readings require mutually incompatible gains. -/
theorem shared_iff {F : ℝ → ℝ} {L U ε : ℝ} (hL : 0 < L) (ho : L ≤ U)
    (he : 0 ≤ ε) (hF : Bracketed F) :
    (∃ κ ∈ Set.Icc L U, Within F κ ε) ↔
      (∀ x, 0 < x → Band F L U ε x) ∧ CompatiblePairs F ε := by
  constructor
  · rintro ⟨κ, hk, hr⟩
    exact ⟨(varying_iff hL ho he hF).1 (shared_varying hk hr),
      pair_bound ((within_iff (hL.trans_le hk.1) he hF).1 hr)⟩
  · rintro ⟨hb, hc⟩
    obtain ⟨hg, hf⟩ := (least_gain hL ho hb hc).1
    obtain ⟨κ, hk, heq⟩ := realize_gain hL (hL.trans_le ho) hg
    exact ⟨κ, hk, (within_iff (hL.trans_le hk.1) he hF).2 (by rwa [heq])⟩

end

end RecognitionPhysics.Derivation.Foundation.SharedCalibration

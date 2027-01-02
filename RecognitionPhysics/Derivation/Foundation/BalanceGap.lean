import RecognitionPhysics.Derivation.Foundation.DiscretenessForcing

/-!
# When is there a gap above balance?

The cost has a strict local minimum at 1 on the full positive line.
This does not separate that point from the other configurations.
For positive configurations containing 1, isolation of 1 is equivalent
to a uniform positive lower bound on the cost of every alternative.
The endpoints at each prescribed cost are reciprocal.
-/

namespace RecognitionPhysics.Derivation.Foundation.DiscretenessForcing

open LawOfExistence Set

noncomputable section

/-- The increase in cost at the upper endpoint 1 + r. -/
def threshold (r : ℝ) : ℝ := r ^ 2 / (2 * (1 + r))

theorem threshold_pos {r : ℝ} (hr : 0 < r) : 0 < threshold r := by
  unfold threshold
  positivity

theorem threshold_attained {r : ℝ} (hr : 0 < r) :
    defect (1 + r) = threshold r ∧ defect (1 + r)⁻¹ = threshold r := by
  unfold defect J threshold
  rw [inv_inv]
  constructor <;> field_simp <;> ring

/-- Solve for both endpoints without a local approximation. -/
theorem threshold_iff {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    threshold r ≤ defect x ↔ x ≤ (1 + r)⁻¹ ∨ 1 + r ≤ x := by
  have hp : 0 < 1 + r := by positivity
  have e : defect x - threshold r =
      (x - (1 + r)) * (x - (1 + r)⁻¹) / (2 * x) := by
    unfold defect J threshold
    field_simp
    ring
  have hl : (1 + r)⁻¹ < 1 := (inv_lt_one₀ hp).mpr (by linarith)
  rw [← sub_nonneg, e, le_div_iff₀ (by positivity), zero_mul, mul_nonneg_iff]
  simp only [sub_nonneg, sub_nonpos]
  constructor
  · rintro (⟨h,_⟩|⟨_,h⟩)
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h|h)
    · exact Or.inr ⟨by linarith,h⟩
    · exact Or.inl ⟨h,by linarith⟩

/-- Every positive cost occurs at such a pair of reciprocal endpoints. -/
theorem threshold_inverse {d : ℝ} (hd : 0 < d) :
    0 < d + Real.sqrt (d ^ 2 + 2 * d) ∧
    threshold (d + Real.sqrt (d ^ 2 + 2 * d)) = d := by
  refine ⟨by positivity, ?_⟩
  unfold threshold
  rw [div_eq_iff (by positivity)]
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ d ^ 2 + 2 * d)]

/-- A uniform gap among the alternatives to 1. -/
def HasGap (S : Set ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ x ∈ S, x ≠ 1 → d ≤ defect x

theorem isolated_iff_gap {S : Set ℝ} (hp : ∀ x ∈ S, 0 < x) :
    RSExists_stable 1 S ↔ HasGap S := by
  constructor
  · rintro ⟨_,r,hr,iso⟩
    refine ⟨threshold r,threshold_pos hr,?_⟩
    intro x hx ne
    apply (threshold_iff (hp x hx) hr).mpr
    rcases lt_abs.mp (iso x hx ne) with h|h
    · exact Or.inr (by linarith)
    · left
      rw [← one_div, le_div_iff₀ (by positivity)]
      have : x < 1 - r := by linarith
      nlinarith [mul_lt_mul_of_pos_right this (by positivity : 0 < 1 + r)]
  rintro ⟨d,hd,lower⟩
  let r := d + Real.sqrt (d ^ 2 + 2 * d)
  obtain ⟨hr,h⟩ := threshold_inverse hd
  have hp1 : 0 < 1 + r := by unfold r; positivity
  have hi : (1 + r)⁻¹ < 1 := (inv_lt_one₀ hp1).mpr (by unfold r; linarith)
  let e := min r (1 - (1 + r)⁻¹)
  have he : 0 < e := lt_min hr (sub_pos.mpr hi)
  refine ⟨defect_at_one,e/2,by positivity,?_⟩
  intro x hx ne
  have le : threshold r ≤ defect x := h.le.trans (lower x hx ne)
  apply lt_of_lt_of_le (show e/2 < e by linarith)
  rcases (threshold_iff (hp x hx) hr).mp le with lt|gt
  · apply (min_le_right _ _).trans
    linarith [neg_le_abs (x-1)]
  · apply (min_le_left _ _).trans
    linarith [le_abs_self (x-1)]

/-- Requiring the stable point to belong to the set makes the membership
of 1 explicit. Only that point must be isolated. -/
theorem stable_member_iff {S : Set ℝ} (hp : ∀ x ∈ S, 0 < x) :
    (∃ x ∈ S, RSExists_stable x S) ↔ 1 ∈ S ∧ HasGap S := by
  constructor
  · rintro ⟨x,hx,h⟩
    have he := (defect_zero_iff_one (hp x hx)).mp h.1
    subst x
    exact ⟨hx,(isolated_iff_gap hp).mp h⟩
  · rintro ⟨h1,h⟩
    exact ⟨1,h1,(isolated_iff_gap hp).mpr h⟩

/-- Without a gap one can demand small displacement and small cost
at once. The two tolerances can be chosen independently. -/
theorem no_gap_iff {S : Set ℝ} (hp : ∀ x ∈ S, 0 < x) :
    ¬ HasGap S ↔ ∀ r d : ℝ, 0 < r → 0 < d →
      ∃ x ∈ S, x ≠ 1 ∧ |x - 1| < r ∧ defect x < d := by
  constructor
  · intro h r d hr hd
    have lt : 0 < min d (threshold r) := lt_min hd (threshold_pos hr)
    unfold HasGap at h
    push_neg at h
    obtain ⟨x,hx,ne,small⟩ := h _ lt
    obtain ⟨cost,b⟩ := lt_min_iff.mp small
    refine ⟨x,hx,ne,?_,cost⟩
    have inside := mt (threshold_iff (hp x hx) hr).mpr b.not_ge
    push_neg at inside
    have h1 : 1 - r ≤ (1 + r)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity)]
      nlinarith
    exact abs_lt.mpr ⟨by linarith [inside.1],by linarith [inside.2]⟩
  · rintro h ⟨d,hd,lb⟩
    obtain ⟨x,hx,ne,_,lt⟩ := h 1 d one_pos hd
    exact lt.not_ge (lb x hx ne)

/-- Finiteness and positivity alone provide the missing uniform gap.
There is no obligation to include balance or a competing point. -/
theorem finite_gap (F : Finset ℝ) (hp : ∀ x ∈ F, 0 < x) : HasGap (F : Set ℝ) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert x F _ ih =>
    obtain ⟨d,hd,lb⟩ := ih (fun y hy => hp y (Finset.mem_insert_of_mem hy))
    by_cases h : x = 1
    · refine ⟨d,hd,?_⟩
      intro y hy ne
      rcases Finset.mem_insert.mp hy with rfl|hF
      · exact (ne h).elim
      · exact lb y hF ne
    have hx := defect_pos_of_ne_one (hp x (Finset.mem_insert_self _ _)) h
    refine ⟨min d (defect x),lt_min hd hx,?_⟩
    intro y hy ne
    rcases Finset.mem_insert.mp hy with rfl|hF
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (lb y hF ne)

theorem finite_config (F : Finset ℝ) (hp : ∀ x ∈ F, 0 < x) :
    ∃ D : DiscreteConfigSpace, D.configs = F := by
  obtain ⟨d,hd,lb⟩ := finite_gap F hp
  exact ⟨⟨F,hp,d,hd,lb⟩,rfl⟩

/-- Strict local minimality coexists with arbitrarily cheap alternatives. -/
theorem strict_without_gap : IsStable 1 ∧ ¬ HasGap (Ioi 0) := by
  constructor
  · refine ⟨1,one_pos,?_⟩
    intro y ne near
    rw [defect_at_one]
    exact defect_pos_of_ne_one (by linarith [(abs_lt.mp near).1]) ne
  · intro gap
    obtain ⟨_,r,hr,sep⟩ := (isolated_iff_gap (S := Ioi 0) (fun _ h => h)).mpr gap
    have hn : 1 + r ≠ 1 := by linarith
    have e := sep _ (mem_Ioi.mpr (show 0 < 1 + r by positivity)) hn
    rw [add_sub_cancel_left, abs_of_pos hr] at e
    exact lt_irrefl _ e

/-- A sharp gap of one quarter at 1 can coexist with a whole interval
of alternatives. Every neighborhood of 2 contains another one. -/
theorem gap_with_interval :
    let S := insert (1:ℝ) (Ici 2)
    1 ∈ S ∧ (∀ x ∈ S, 0 < x) ∧ RSExists_stable 1 S ∧
      IsLeast {d : ℝ | ∃ x ∈ S, x ≠ 1 ∧ d = defect x} (1 / 4) ∧
      2 ∈ S ∧ (∀ ε : ℝ, 0 < ε → ∃ y ∈ S, y ≠ 2 ∧ |y - 2| < ε) := by
  intro S
  have hp (x : ℝ) (hx : x ∈ S) : 0 < x := by
    rcases hx with rfl | hy
    · exact one_pos
    · exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hy
  have he : (2:ℝ) ∈ S := Or.inr (Set.mem_Ici.mpr le_rfl)
  have lb (x : ℝ) (hx : x ∈ S) (ne : x ≠ 1) : 1 / 4 ≤ defect x := by
    have h : 2 ≤ x := Or.resolve_left hx ne
    have e := (threshold_iff (hp x hx) one_pos).mpr (Or.inr (by linarith))
    norm_num [threshold] at e
    exact e
  refine ⟨Or.inl rfl,hp,(isolated_iff_gap hp).mpr ⟨1/4,by norm_num,lb⟩,?_,he,?_⟩
  · refine ⟨⟨2,he,by norm_num,by norm_num [defect, J]⟩,?_⟩
    rintro _ ⟨x,hx,ne,rfl⟩
    exact lb x hx ne
  intro ε hε
  refine ⟨2 + ε / 2,Or.inr (mem_Ici.mpr (by linarith)),by linarith,?_⟩
  rw [add_sub_cancel_left, abs_of_pos (by positivity)]
  linarith

end
end RecognitionPhysics.Derivation.Foundation.DiscretenessForcing

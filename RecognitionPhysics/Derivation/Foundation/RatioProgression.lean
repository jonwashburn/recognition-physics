import RecognitionPhysics.Derivation.Foundation.BalanceGap

/-!
# When isolation forces a geometric progression

A gap at balance does not control other ratios in an arbitrary set.
Suppose instead that each comparison of two available ratios is itself
available. Taking logarithms turns the comparisons into differences.
A least positive difference now fixes every step and the minimum cost.
In its absence there is an available ratio in every positive open interval.
-/

namespace RecognitionPhysics.Derivation.Foundation.DiscretenessForcing

open LawOfExistence Set Real

noncomputable section

/-- The readings include balance and permit division of any two members. -/
structure RatioFamily (S : Set ℝ) : Prop where
  positive : ∀ x ∈ S, 0 < x
  balance : (1 : ℝ) ∈ S
  compare : ∀ x ∈ S, ∀ y ∈ S, x / y ∈ S

namespace RatioFamily

variable {S : Set ℝ}

/-- The logarithmic steps form an additive subgroup. -/
def steps (h : RatioFamily S) : AddSubgroup ℝ where
  carrier := {t | exp t ∈ S}
  zero_mem' := by simpa using h.balance
  neg_mem' := by
    intro a ha
    change exp a ∈ S at ha
    change exp (-a) ∈ S
    simpa [exp_neg] using h.compare 1 h.balance _ ha
  add_mem' := by
    intro a b ha hb
    change exp a ∈ S at ha
    change exp b ∈ S at hb
    change exp (a + b) ∈ S
    simpa [exp_add] using h.compare _ ha _ (h.compare 1 h.balance _ hb)

theorem log_mem (h : RatioFamily S) {x : ℝ} (hx : x ∈ S) : log x ∈ h.steps := by
  change exp (log x) ∈ S
  rwa [exp_log (h.positive _ hx)]

theorem nontrivial_steps (h : RatioFamily S) (alt : ∃ x ∈ S, x ≠ 1) :
    h.steps ≠ ⊥ := by
  rintro eq
  obtain ⟨x,hx,hne⟩ := alt
  have mem := h.log_mem hx
  rw [eq, AddSubgroup.mem_bot] at mem
  exact hne (by rw [← exp_log (h.positive _ hx),mem,exp_zero])

/-- Density in log space is exactly the ability to enter each positive interval. -/
theorem dense_steps_iff (h : RatioFamily S) :
    Dense (h.steps : Set ℝ) ↔
      ∀ a b : ℝ, 0 < a → a < b → ∃ x ∈ S, a < x ∧ x < b := by
  rw [dense_iff_exists_between]
  constructor
  · intro d a b ha hab
    obtain ⟨t,ht,hl,hu⟩ := d (log a) (log b) (log_lt_log ha hab)
    refine ⟨exp t,ht,?_,?_⟩
    · simpa [exp_log ha] using exp_lt_exp.mpr hl
    · simpa [exp_log (ha.trans hab)] using exp_lt_exp.mpr hu
  intro d a b hab
  obtain ⟨x,hx,hl,hu⟩ := d (exp a) (exp b) (exp_pos _) (exp_lt_exp.mpr hab)
  refine ⟨log x,h.log_mem hx,?_,?_⟩
  · simpa using log_lt_log (exp_pos a) hl
  · simpa using log_lt_log (h.positive _ hx) hu

theorem not_dense (h : RatioFamily S) (gap : HasGap S) : ¬ Dense (h.steps : Set ℝ) := by
  obtain ⟨_,r,hr,iso⟩ := (isolated_iff_gap h.positive).mpr gap
  intro dense
  obtain ⟨x,hx,hl,hu⟩ :=
    h.dense_steps_iff.mp dense 1 (1 + r) one_pos (by linarith)
  have sep := iso x hx hl.ne'
  rw [abs_of_pos (sub_pos.mpr hl)] at sep
  linarith

/-- A single missing open interval forces a first step above balance. -/
theorem least_of_not_dense (h : RatioFamily S) (alt : ∃ x ∈ S, x ≠ 1)
    (miss : ¬ Dense (h.steps : Set ℝ)) :
    ∃ b : ℝ, IsLeast {x | x ∈ S ∧ 1 < x} b := by
  have m : ∃ a : ℝ, IsLeast {t | t ∈ h.steps ∧ 0 < t} a := by
    by_contra none
    exact miss (h.steps.dense_of_no_min (h.nontrivial_steps alt) none)
  obtain ⟨a,⟨ha,hp⟩,least⟩ := m
  refine ⟨exp a,⟨ha,one_lt_exp_iff.mpr hp⟩,?_⟩
  rintro x ⟨hx,hgt⟩
  have ha' := least (show log x ∈ {t | t ∈ h.steps ∧ 0 < t} from
    ⟨h.log_mem hx,log_pos hgt⟩)
  simpa [exp_log (h.positive _ hx)] using exp_le_exp.mpr ha'

/-- The first positive step generates all ratios, in both directions. -/
theorem progression (h : RatioFamily S) {b : ℝ} (first : IsLeast {x | x ∈ S ∧ 1 < x} b) :
    S = range (fun n : ℤ => b ^ n) := by
  obtain ⟨⟨hb,hb1⟩,least⟩ := first
  have bp := h.positive _ hb
  have logFirst : IsLeast {t | t ∈ h.steps ∧ 0 < t} (log b) := by
    refine ⟨⟨h.log_mem hb,log_pos hb1⟩,?_⟩
    rintro t ⟨ht,hp⟩
    have lb : b ≤ exp t := least ⟨ht,one_lt_exp_iff.mpr hp⟩
    simpa using log_le_log bp lb
  have eq : h.steps = AddSubgroup.zmultiples (log b) := by
    rw [AddSubgroup.zmultiples_eq_closure]
    exact AddSubgroup.cyclic_of_min logFirst
  ext x
  constructor
  · intro hx
    have mem := h.log_mem hx
    rw [eq,AddSubgroup.mem_zmultiples_iff] at mem
    obtain ⟨n,hn⟩ := mem
    rw [zsmul_eq_mul,← log_zpow] at hn
    refine ⟨n,?_⟩
    simpa only [exp_log (h.positive _ hx),exp_log (zpow_pos bp n)] using congrArg exp hn
  rintro ⟨n,rfl⟩
  have mem : log (b ^ n) ∈ h.steps := by
    rw [eq,AddSubgroup.mem_zmultiples_iff]
    exact ⟨n,by rw [zsmul_eq_mul,log_zpow]⟩
  change exp (log (b ^ n)) ∈ S at mem
  rwa [exp_log (zpow_pos bp n)] at mem

theorem first_power {b : ℝ} (hb : 1 < b) :
    IsLeast {x | x ∈ range (fun n : ℤ => b ^ n) ∧ 1 < x} b := by
  have bp : 0 < b := zero_lt_one.trans hb
  refine ⟨⟨⟨1,zpow_one _⟩,hb⟩,?_⟩
  rintro _ ⟨⟨n,rfl⟩,gt⟩
  have lp := log_pos hb
  have ln := log_pos gt
  rw [log_zpow] at ln
  have npos : (0 : ℝ) < n := pos_of_mul_pos_left ln lp.le
  have hpos : (0 : ℤ) < n := by exact_mod_cast npos
  have one : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
  rw [← log_le_log_iff bp (zpow_pos bp n),log_zpow]
  exact le_mul_of_one_le_left lp.le one

/-- The least cost away from balance is attained at the first step. -/
theorem least_cost (h : RatioFamily S) {b : ℝ} (first : IsLeast {x | x ∈ S ∧ 1 < x} b) :
    IsLeast (defect '' (S \ {1})) (threshold (b - 1)) := by
  obtain ⟨⟨hb,hb1⟩,least⟩ := first
  have hr := sub_pos.mpr hb1
  have e : 1 + (b - 1) = b := by ring
  refine ⟨⟨b,⟨hb,hb1.ne'⟩,by simpa only [e] using (threshold_attained hr).1⟩,?_⟩
  rintro _ ⟨x,⟨hx,ne⟩,rfl⟩
  have hp := h.positive _ hx
  rw [threshold_iff hp hr,e]
  rcases lt_or_gt_of_ne (show x ≠ 1 from ne) with lo|hi
  · have mem : x⁻¹ ∈ S := by simpa using h.compare 1 h.balance x hx
    have bound : b ≤ x⁻¹ := least ⟨mem,(one_lt_inv₀ hp).mpr lo⟩
    left
    simpa using (inv_anti₀ (h.positive b hb) bound)
  · exact Or.inr (least ⟨hx,hi⟩)

theorem gap_of_first (h : RatioFamily S) {b : ℝ} (first : IsLeast {x | x ∈ S ∧ 1 < x} b) :
    HasGap S := by
  refine ⟨threshold (b-1),threshold_pos (sub_pos.mpr first.1.2),?_⟩
  exact fun x hx ne => (h.least_cost first).2 ⟨x,⟨hx,ne⟩,rfl⟩

/-- An isolated balance forces a unique scale factor on any nontrivial family. -/
theorem gap_iff (h : RatioFamily S) (alt : ∃ x ∈ S, x ≠ 1) :
    HasGap S ↔ ∃! b : ℝ, 1 < b ∧ S = range (fun n : ℤ => b ^ n) := by
  constructor
  · intro gap
    obtain ⟨b,hb⟩ := h.least_of_not_dense alt (h.not_dense gap)
    refine ⟨b,⟨hb.1.2,h.progression hb⟩,?_⟩
    rintro y ⟨hy,eq⟩
    exact IsLeast.unique (by rw [eq]; exact first_power hy) hb
  rintro ⟨b,⟨hb,eq⟩,_⟩
  apply h.gap_of_first (b := b)
  rw [eq]
  exact first_power hb

/-- The alternative to a gap is density throughout the positive line. -/
theorem no_gap_iff_dense (h : RatioFamily S) :
    ¬ HasGap S ↔ ∀ a b : ℝ, 0 < a → a < b → ∃ x ∈ S, a < x ∧ x < b := by
  rw [← h.dense_steps_iff]
  refine ⟨fun no => ?_,fun dense gap => h.not_dense gap dense⟩
  by_contra miss
  have alt : ∃ x ∈ S, x ≠ 1 := by
    by_contra none
    exact no ⟨1,one_pos,fun x hx ne => (none ⟨x,hx,ne⟩).elim⟩
  obtain ⟨_,first⟩ := h.least_of_not_dense alt miss
  exact no (h.gap_of_first first)

end RatioFamily

end

end RecognitionPhysics.Derivation.Foundation.DiscretenessForcing

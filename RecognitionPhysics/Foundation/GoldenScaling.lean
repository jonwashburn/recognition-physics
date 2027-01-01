import Mathlib

/-!
# Golden scaling from an additive reading

An update preserves every positive signed comparison in an additive group.
A rational number between two proposed ratios would give an integer
combination whose sign the update reverses. Hence the update multiplies
all readings by a common factor.

On one orbit, level two is a sum of two earlier levels. Positive cost
excludes taking the same level twice. The common factor therefore solves
the golden quadratic. The conclusion applies to every state, even one
outside the orbit on which the join was given.
-/

namespace RecognitionPhysics.Foundation.GoldenScaling

noncomputable section

variable {G : Type*} [AddCommGroup G]

/-- Two additive readings that preserve the same positive comparisons differ
by a single scalar. Rational cuts compare integer combinations of actual
carrier elements, without completing the carrier to the real line. -/
theorem ratio_eq_of_positive (L M : G →+ ℝ) (e : G) (he : 0 < L e)
    (hpos : ∀ x : G, 0 < L x → 0 < M x) (x : G) :
    M x / M e = L x / L e := by
  have hMe : 0 < M e := hpos e he
  apply le_antisymm
  · by_contra h
    have hsep : L x / L e < M x / M e := lt_of_not_ge h
    obtain ⟨q, hLq, hqM⟩ := exists_rat_btwn hsep
    have hd : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
    have hnum : (q.num : ℝ) = (q : ℝ) * (q.den : ℝ) := by
      rw [Rat.cast_def]
      field_simp [ne_of_gt hd]
    let y : G := q.num • e - q.den • x
    have hLy : L y = (q.num : ℝ)*L e - (q.den : ℝ)*L x := by
      dsimp only [y]
      rw [map_sub, map_zsmul, map_nsmul]
      simp only [zsmul_eq_mul, nsmul_eq_mul]
    have hMy : M y = (q.num : ℝ)*M e - (q.den : ℝ)*M x := by
      dsimp only [y]
      rw [map_sub, map_zsmul, map_nsmul]
      simp only [zsmul_eq_mul, nsmul_eq_mul]
    have hLq' : L x < (q : ℝ)*L e := (div_lt_iff₀ he).mp hLq
    have hqM' : (q : ℝ)*M e < M x := (lt_div_iff₀ hMe).mp hqM
    have hy : 0 < L y := by
      rw [hLy, hnum]
      nlinarith [mul_pos hd (sub_pos.mpr hLq')]
    have hm := hpos y hy
    rw [hMy, hnum] at hm
    nlinarith [mul_pos hd (sub_pos.mpr hqM')]
  · by_contra h
    have hsep : M x / M e < L x / L e := lt_of_not_ge h
    obtain ⟨q, hMq, hqL⟩ := exists_rat_btwn hsep
    have hd : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
    have hnum : (q.num : ℝ) = (q : ℝ) * (q.den : ℝ) := by
      rw [Rat.cast_def]
      field_simp [ne_of_gt hd]
    let y : G := q.den • x - q.num • e
    have hLy : L y = (q.den : ℝ)*L x - (q.num : ℝ)*L e := by
      dsimp only [y]
      rw [map_sub, map_nsmul, map_zsmul]
      simp only [zsmul_eq_mul, nsmul_eq_mul]
    have hMy : M y = (q.den : ℝ)*M x - (q.num : ℝ)*M e := by
      dsimp only [y]
      rw [map_sub, map_nsmul, map_zsmul]
      simp only [zsmul_eq_mul, nsmul_eq_mul]
    have hMq' : M x < (q : ℝ)*M e := (div_lt_iff₀ hMe).mp hMq
    have hqL' : (q : ℝ)*L e < L x := (lt_div_iff₀ he).mp hqL
    have hy : 0 < L y := by
      rw [hLy, hnum]
      nlinarith [mul_pos hd (sub_pos.mpr hqL')]
    have hm := hpos y hy
    rw [hMy, hnum] at hm
    nlinarith [mul_pos hd (sub_pos.mpr hMq')]

theorem scalar_of_positive (L M : G →+ ℝ) (e : G) (he : 0 < L e)
    (hpos : ∀ x : G, 0 < L x → 0 < M x) (x : G) :
    M x = (M e / L e) * L x := by
  have hMe : 0 < M e := hpos e he
  have hcross := (div_eq_div_iff hMe.ne' he.ne').mp
    (ratio_eq_of_positive L M e he hpos x)
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff he.ne').mpr
  simpa only [mul_comm] using hcross

/-! ## Observable states and their successive levels -/

/-- The framework includes countability and a conserved charge. The scaling
argument uses only the update, the observable and its positivity. -/
structure ClosedObservableFramework where
  S : Type
  T : S → S
  r : S → ℝ
  r_pos : ∀ s, 0 < r s
  nontrivial : ∃ s₁ s₂ : S, r s₁ ≠ r s₂
  S_countable : ∃ (f : ℕ → S), Function.Surjective f
  no_continuous_moduli : ∀ (embed : ℝ → S), ¬ Function.Injective embed
  charge : S → ℝ
  charge_conserved : ∀ s, charge (T s) = charge s

/-- Read the observable after `k` updates from `base`. -/
def orbitLevels (F : ClosedObservableFramework) (base : F.S) (k : ℕ) : ℝ :=
  F.r (F.T^[k] base)

/-- Uniform ratios along the orbit. -/
def OrbitUniform (F : ClosedObservableFramework) (base : F.S) : Prop :=
  ∀ k, orbitLevels F base (k + 2) / orbitLevels F base (k + 1) =
    orbitLevels F base (k + 1) / orbitLevels F base k

theorem orbitLevels_pos (F : ClosedObservableFramework) (base : F.S) (k : ℕ) :
    0 < orbitLevels F base k := F.r_pos _

theorem orbitLevels_succ (F : ClosedObservableFramework) (base : F.S) (k : ℕ) :
    orbitLevels F base (k + 1) = F.r (F.T (F.T^[k] base)) := by
  unfold orbitLevels
  rw [Function.iterate_succ_apply']

/-- **Similarity.** The step rescales every reading by one factor. -/
def Similarity (F : ClosedObservableFramework) : Prop :=
  ∃ ρ : ℝ, ∀ s, F.r (F.T s) = ρ * F.r s

theorem similarity_levels_succ {F : ClosedObservableFramework} {ρ : ℝ}
    (h : ∀ s, F.r (F.T s) = ρ * F.r s) (base : F.S) (k : ℕ) :
    orbitLevels F base (k + 1) = ρ * orbitLevels F base k := by
  rw [orbitLevels_succ, h]
  rfl

theorem similarity_levels_pow {F : ClosedObservableFramework} {ρ : ℝ}
    (h : ∀ s, F.r (F.T s) = ρ * F.r s) (base : F.S) (k : ℕ) :
    orbitLevels F base k = ρ ^ k * orbitLevels F base 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [similarity_levels_succ h, ih]; ring

theorem similarity_ratio_pos {F : ClosedObservableFramework} {ρ : ℝ}
    (h : ∀ s, F.r (F.T s) = ρ * F.r s) (base : F.S) : 0 < ρ := by
  have h1 := similarity_levels_succ h base 0
  have p0 := orbitLevels_pos F base 0
  have p1 := orbitLevels_pos F base 1
  by_contra hneg
  replace hneg := le_of_not_gt hneg
  nlinarith

/-- Similarity gives uniform ratios along every orbit. -/
theorem orbitUniform_of_similarity (F : ClosedObservableFramework) (h : Similarity F)
    (base : F.S) : OrbitUniform F base := by
  obtain ⟨ρ, hρ⟩ := h
  intro k
  have h1 : orbitLevels F base (k + 2) = ρ * orbitLevels F base (k + 1) :=
    similarity_levels_succ hρ base (k + 1)
  have h2 := similarity_levels_succ hρ base k
  have p1 : orbitLevels F base (k + 1) ≠ 0 := (orbitLevels_pos F base _).ne'
  have p0 : orbitLevels F base k ≠ 0 := (orbitLevels_pos F base _).ne'
  rw [h1, mul_div_assoc, div_self p1, mul_one, h2, mul_div_assoc, div_self p0, mul_one]

/-! ## The first join -/

def Jcost (x : ℝ) : ℝ := (x + x⁻¹) / 2 - 1

/-- Compare two levels separated by the gap `b - a`, starting at level `n`. -/
def joinRatio (s : ℕ → ℝ) (a b n : ℕ) : ℝ := s (n + (b - a)) / s n

/-- The recognition cost the join posts as a comparison of its two sides. -/
def joinCost (s : ℕ → ℝ) (a b n : ℕ) : ℝ := Jcost (joinRatio s a b n)

/-! ## Equal parts are balanced -/

/-- Equal parts have ratio one. -/
theorem joinRatio_equal (s : ℕ → ℝ) (hs : ∀ n, 0 < s n) (b n : ℕ) :
    joinRatio s b b n = 1 := by
  unfold joinRatio
  rw [Nat.sub_self, Nat.add_zero]
  exact div_self (hs n).ne'

/-- Equal parts give zero cost at every level. -/
theorem joinCost_equal_zero (s : ℕ → ℝ) (hs : ∀ n, 0 < s n) (b n : ℕ) :
    joinCost s b b n = 0 := by
  unfold joinCost
  rw [joinRatio_equal s hs b n]
  norm_num [Jcost]

/-- Level two is a sum of two earlier levels and the join has positive cost. -/
def InitialCostlyJoin (s : ℕ → ℝ) : Prop :=
  ∃ a b : ℕ, a ≤ b ∧ b < 2 ∧ s 2 = s a + s b ∧ 0 < joinCost s a b 0

/-- Positive cost excludes a repeated part. Only the base and its first
successor can contribute to level two. -/
theorem initialCostlyJoin_additive (s : ℕ → ℝ) (hs : ∀ n, 0 < s n)
    (hj : InitialCostlyJoin s) : s 2 = s 1 + s 0 := by
  obtain ⟨a, b, hab, hb, hj, hc⟩ := hj
  have hne : a ≠ b := by
    intro heq
    subst b
    rw [joinCost_equal_zero s hs a 0] at hc
    exact (lt_irrefl 0) hc
  have ha : a = 0 := by omega
  have hb' : b = 1 := by omega
  subst a
  subst b
  exact hj.trans (add_comm _ _)

/-! ## The unique positive scale -/

def φ : ℝ := (1 + Real.sqrt 5) / 2

theorem phi_equation : φ ^ 2 = φ + 1 := by
  unfold φ
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

/-- φ > 1. -/
theorem phi_gt_one : φ > 1 := by
  simp only [φ]
  have h5 : Real.sqrt 5 > 2 := by
    have h4 : (4 : ℝ) < 5 := by norm_num
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    calc Real.sqrt 5 > Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) h4
      _ = 2 := hsqrt4
  linarith

theorem phi_unique_self_similar {r : ℝ} (hr : 0 < r) (h : r ^ 2 = r + 1) :
    r = φ := by
  have hz : (r - φ) * (r + φ - 1) = 0 := by nlinarith [phi_equation]
  have hp : 0 < r + φ - 1 := by linarith [phi_gt_one]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hp.ne')

/-- The levels are readings on an actual orbit. Their ratios agree, the
first step grows and the first two steps obey the additive relation. -/
structure RealizedHierarchy (F : ClosedObservableFramework) where
  baseState : F.S
  levels : ℕ → ℝ := fun k => F.r (F.T^[k] baseState)
  levels_eq : ∀ k, levels k = F.r (F.T^[k] baseState)
  levels_pos : ∀ k, 0 < levels k
  growth : 1 < levels 1 / levels 0
  ratio_self_similar :
    ∀ k, levels (k + 2) / levels (k + 1) = levels (k + 1) / levels k
  additive_posting : levels 2 = levels 1 + levels 0

/-- The state reading intertwines the update with an additive endomorphism.
Its additive value recovers the observable. -/
structure AdditiveReading (F : ClosedObservableFramework) (A : G →+ G) where
  reading : F.S → G
  value : G →+ ℝ
  value_eq : ∀ s, value (reading s) = F.r s
  successor : ∀ s, reading (F.T s) = A (reading s)

variable (F : ClosedObservableFramework) (base : F.S) (A : G →+ G)
    (R : AdditiveReading F A)

theorem base_value_pos : 0 < R.value (R.reading base) := by
  rw [R.value_eq]
  exact F.r_pos base

include base in
/-- Preserving positive comparisons gives a common scale even when the
additive update is not invertible. -/
theorem similarity_of_additive_reading
    (hpos : ∀ x : G, 0 < R.value x → 0 < R.value (A x)) : Similarity F := by
  let r := R.value (A (R.reading base)) / R.value (R.reading base)
  have hs : ∀ x, R.value (A x) = r * R.value x :=
    scalar_of_positive R.value (R.value.comp A)
      (R.reading base) (base_value_pos F base A R) hpos
  refine ⟨r, ?_⟩
  intro s
  rw [← R.value_eq (F.T s), R.successor, hs, R.value_eq]

/-- One costly join determines the scale of the update on every state. -/
theorem framework_scales_phi
    (hpos : ∀ x : G, 0 < R.value x → 0 < R.value (A x))
    (hj : InitialCostlyJoin (orbitLevels F base)) :
    ∀ s, F.r (F.T s) = φ * F.r s := by
  obtain ⟨r, hs⟩ := similarity_of_additive_reading F base A R hpos
  have hr := similarity_ratio_pos hs base
  have hrel := initialCostlyJoin_additive _ (orbitLevels_pos F base) hj
  have hp := similarity_levels_pow hs base
  rw [hp 2, hp 1, pow_one] at hrel
  have hzero : (r*r-r-1) * orbitLevels F base 0 = 0 := by nlinarith [hrel]
  have hc : r*r-r-1 = 0 :=
    (mul_eq_zero.mp hzero).resolve_right (orbitLevels_pos F base 0).ne'
  have hrphi : r = φ := phi_unique_self_similar hr (by nlinarith [hc])
  simpa only [hrphi] using hs

/-- Construct the hierarchy directly from the given orbit. -/
def hierarchyOfRecognizingJoin
    (hpos : ∀ x : G, 0 < R.value x → 0 < R.value (A x))
    (hj : InitialCostlyJoin (orbitLevels F base)) : RealizedHierarchy F where
  baseState := base
  levels := orbitLevels F base
  levels_eq := fun _ => rfl
  levels_pos := orbitLevels_pos F base
  growth := by
    have hs := framework_scales_phi F base A R hpos hj
    have h1 := similarity_levels_succ hs base 0
    rw [h1, mul_div_assoc, div_self (orbitLevels_pos F base 0).ne', mul_one]
    exact phi_gt_one
  ratio_self_similar := orbitUniform_of_similarity F
    (similarity_of_additive_reading F base A R hpos) base
  additive_posting := initialCostlyJoin_additive _ (orbitLevels_pos F base) hj

/-- The same scale applies to every orbit, including those starting elsewhere. -/
theorem levels_eq_phi_pow
    (hpos : ∀ x : G, 0 < R.value x → 0 < R.value (A x))
    (hj : InitialCostlyJoin (orbitLevels F base)) (s : F.S) (k : ℕ) :
    orbitLevels F s k = φ ^ k * orbitLevels F s 0 :=
  similarity_levels_pow (framework_scales_phi F base A R hpos hj) s k

/-- Relative weight is the initial reading divided by the current reading. -/
theorem relative_weight
    (hpos : ∀ x : G, 0 < R.value x → 0 < R.value (A x))
    (hj : InitialCostlyJoin (orbitLevels F base)) (s : F.S) (k : ℕ) :
    orbitLevels F s 0 / orbitLevels F s k = (φ ^ k)⁻¹ := by
  apply (div_eq_iff (orbitLevels_pos F s k).ne').mpr
  have hp : 0 < φ := lt_trans zero_lt_one phi_gt_one
  rw [levels_eq_phi_pow F base A R hpos hj s k, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero k hp.ne'), one_mul]

end

end RecognitionPhysics.Foundation.GoldenScaling

import RecognitionPhysics.Derivation.Constants.AlphaGenesis.FiniteBalanceKernel

/-!
# Existence and uniqueness for finite balance

A nonnegative symmetric coupling and positive weights give a unique
positive solution of the stated finite balance equations. This result
applies once the entries and weights have been supplied.
-/

namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.FiniteBalanceSolvability
noncomputable section
open scoped BigOperators
open FiniteBalanceKernel
variable {S : Type*} [Fintype S] [DecidableEq S]

def PositiveBalance (adj : S → S → ℝ) (w g : S → ℝ) : Prop :=
  (∀ i, 0 < g i) ∧ ∀ i, g i * (g i + ∑ j, adj i j * g j) = w i

def root (w b : ℝ) : ℝ := (Real.sqrt (b ^ 2 + 4 * w) - b) / 2

theorem root_pos {w b : ℝ} (hw : 0 < w) : 0 < root w b := by
  have hs := Real.sqrt_nonneg (b ^ 2 + 4 * w)
  have he := Real.sq_sqrt (by positivity : 0 ≤ b ^ 2 + 4 * w)
  unfold root
  nlinarith

theorem root_balance {w b : ℝ} (hw : 0 < w) :
    root w b * (root w b + b) = w := by
  have he := Real.sq_sqrt (by positivity : 0 ≤ b ^ 2 + 4 * w)
  unfold root
  nlinarith

theorem root_unique {w b z : ℝ} (hw : 0 < w) (hb : 0 ≤ b)
    (hz : 0 ≤ z) (he : z * (z + b) = w) : root w b = z := by
  have hp := root_pos (b := b) hw
  have hr := root_balance (b := b) hw
  nlinarith

theorem root_le_sqrt {w b : ℝ} (hw : 0 < w) (hb : 0 ≤ b) :
    root w b ≤ Real.sqrt w := by
  have hp := root_pos (b := b) hw
  have hr := root_balance (b := b) hw
  have hs := Real.sqrt_nonneg w
  have he := Real.sq_sqrt hw.le
  nlinarith [mul_nonneg hp.le hb]

theorem root_antitone {w b c : ℝ} (hw : 0 < w) (hb : 0 ≤ b)
    (hbc : b ≤ c) : root w c ≤ root w b := by
  have hp := root_pos (b := b) hw
  have hq := root_pos (b := c) hw
  have hr := root_balance (b := b) hw
  have hs := root_balance (b := c) hw
  nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hbc)]

abbrev Box (w : S → ℝ) := ∀ i, Set.Icc (0 : ℝ) (Real.sqrt (w i))
local instance (a : ℝ) : Fact (0 ≤ Real.sqrt a) := ⟨Real.sqrt_nonneg a⟩

def update (adj : S → S → ℝ) (w : S → ℝ)
    (ha : ∀ i j, 0 ≤ adj i j) (hw : ∀ i, 0 < w i) (x : Box w) : Box w :=
  fun i => ⟨root (w i) (∑ j, adj i j * (x j : ℝ)),
    (root_pos (hw i)).le,
    root_le_sqrt (hw i) (Finset.sum_nonneg fun j _ => mul_nonneg (ha i j) (x j).2.1)⟩

theorem update_antitone (adj : S → S → ℝ) (w : S → ℝ)
    (ha : ∀ i j, 0 ≤ adj i j) (hw : ∀ i, 0 < w i) :
    Antitone (update adj w ha hw) := by
  intro x y hxy i
  apply root_antitone (hw i)
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (ha i j) (x j).2.1
  · exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxy j) (ha i j)

theorem update_balance (adj : S → S → ℝ) (w : S → ℝ)
    (ha : ∀ i j, 0 ≤ adj i j) (hw : ∀ i, 0 < w i) (x : Box w) (i : S) :
    (update adj w ha hw x i : ℝ) *
      ((update adj w ha hw x i : ℝ) + ∑ j, adj i j * (x j : ℝ)) = w i :=
  root_balance (hw i)

def squaredUpdate (adj : S → S → ℝ) (w : S → ℝ)
    (ha : ∀ i j, 0 ≤ adj i j) (hw : ∀ i, 0 < w i) : Box w →o Box w where
  toFun x := update adj w ha hw (update adj w ha hw x)
  monotone' _ _ h := update_antitone adj w ha hw (update_antitone adj w ha hw h)

theorem ordered_cycle_eq (adj : S → S → ℝ) (w x y : S → ℝ)
    (hs : ∀ i j, adj i j = adj j i) (hx : ∀ i, 0 ≤ x i)
    (hxy : ∀ i, x i ≤ y i)
    (heX : ∀ i, x i * (x i + ∑ j, adj i j * y j) = w i)
    (heY : ∀ i, y i * (y i + ∑ j, adj i j * x j) = w i) : x = y := by
  have hcross : (∑ i, ∑ j, x i * (adj i j * y j)) =
      ∑ i, ∑ j, y i * (adj i j * x j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hs j i]
    ring
  have hX := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => heX i)
  have hY := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => heY i)
  simp_rw [mul_add, Finset.mul_sum] at hX hY
  rw [Finset.sum_add_distrib] at hX hY
  have hz : ∑ i, (y i ^ 2 - x i ^ 2) = 0 := by
    rw [Finset.sum_sub_distrib]
    simp only [pow_two]
    linarith
  have hn (i : S) : 0 ≤ y i ^ 2 - x i ^ 2 := by
    have := hx i
    have := hxy i
    nlinarith
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hz i
    (Finset.mem_univ i)
  have := hx i
  have := hxy i
  nlinarith

theorem exists_unique_positiveBalance (adj : S → S → ℝ) (w : S → ℝ)
    (ha : ∀ i j, 0 ≤ adj i j) (hs : ∀ i j, adj i j = adj j i)
    (hw : ∀ i, 0 < w i) : ∃! g : S → ℝ, PositiveBalance adj w g := by
  let F := update adj w ha hw
  let T := squaredUpdate adj w ha hw
  let x : Box w := T.lfp
  have h2 : F (F x) = x := T.map_lfp
  have hFx : T (F x) = F x := congrArg F h2
  have hle : x ≤ F x := T.lfp_le_fixed hFx
  have hval : (fun i => (x i : ℝ)) = fun i => (F x i : ℝ) := by
    apply ordered_cycle_eq adj w _ _ hs (fun i => (x i).2.1) (fun i => hle i)
    · intro i
      have h := update_balance adj w ha hw (F x) i
      change (F (F x) i : ℝ) * ((F (F x) i : ℝ) + ∑ j, adj i j * (F x j : ℝ)) = w i at h
      simpa only [h2] using h
    · exact update_balance adj w ha hw x
  have hfixed : F x = x := by
    funext i
    apply Subtype.ext
    exact (congrFun hval i).symm
  refine ⟨fun i => (x i : ℝ), ⟨?_, ?_⟩, ?_⟩
  · intro i
    have h : 0 < (F x i : ℝ) := root_pos (hw i)
    simpa only [hfixed] using h
  · intro i
    have h := update_balance adj w ha hw x i
    change (F x i : ℝ) * ((F x i : ℝ) + ∑ j, adj i j * (x j : ℝ)) = w i at h
    simpa only [hfixed] using h
  · intro g hg
    have hbound (i : S) : g i ≤ Real.sqrt (w i) := by
      have he := hg.2 i
      have hb : 0 ≤ ∑ j, adj i j * g j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (ha i j) (hg.1 j).le
      have hroot := root_unique (hw i) hb (hg.1 i).le he
      rw [← hroot]
      exact root_le_sqrt (hw i) hb
    let z : Box w := fun i => ⟨g i, (hg.1 i).le, hbound i⟩
    have hz : F z = z := by
      funext i
      apply Subtype.ext
      exact root_unique (hw i)
        (Finset.sum_nonneg fun j _ => mul_nonneg (ha i j) (hg.1 j).le)
        (hg.1 i).le (hg.2 i)
    have hxz : x ≤ z := T.lfp_le_fixed (by change F (F z) = z; rw [hz, hz])
    have hzx : z ≤ x := by
      have h := update_antitone adj w ha hw hxz
      change F z ≤ F x at h
      simpa only [hz, hfixed] using h
    have heq : z = x := le_antisymm hzx hxz
    exact congrArg (fun v : Box w => fun i => (v i : ℝ)) heq

variable [Nonempty S]

theorem exactBalanceSolutionExists (adj : S → S → ℝ) (w : S → ℝ)
    (ha : ∀ i j, 0 ≤ adj i j) (hs : ∀ i j, adj i j = adj j i)
    (hd : ∀ i, adj i i = 0) (hw : ∀ i, 0 < w i) :
    ExactBalanceSolutionExists adj w := by
  obtain ⟨g, hg, _⟩ := exists_unique_positiveBalance adj w ha hs hw
  exact ⟨ha, hs, hd, hw, g, hg⟩

def data (adj : S → S → ℝ) (w : S → ℝ)
    (ha : ∀ i j, 0 ≤ adj i j) (hs : ∀ i j, adj i j = adj j i)
    (hd : ∀ i, adj i i = 0) (hw : ∀ i, 0 < w i) : Data (S := S) where
  adj := adj
  w := w
  g := (exists_unique_positiveBalance adj w ha hs hw).choose
  adj_nonneg := ha
  adj_symm := hs
  adj_diag_zero := hd
  w_pos := hw
  g_pos := (exists_unique_positiveBalance adj w ha hs hw).choose_spec.1.1
  balance := (exists_unique_positiveBalance adj w ha hs hw).choose_spec.1.2

theorem data_g_unique (adj : S → S → ℝ) (w : S → ℝ)
    (ha : ∀ i j, 0 ≤ adj i j) (hs : ∀ i j, adj i j = adj j i)
    (hd : ∀ i, adj i i = 0) (hw : ∀ i, 0 < w i)
    (g : S → ℝ) (hg : PositiveBalance adj w g) :
    g = (data adj w ha hs hd hw).g :=
  (exists_unique_positiveBalance adj w ha hs hw).choose_spec.2 g hg

end
end RecognitionPhysics.Derivation.Constants.AlphaGenesis.FiniteBalanceSolvability

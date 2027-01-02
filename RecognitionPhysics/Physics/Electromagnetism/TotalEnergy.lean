import RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC

/-!
# Nonnegative total energy on a finite set of sites

Consider just the linear map in middle degree and its square law.
Require the sum of the local energies to be nonnegative for every field.
A nonnegative square coefficient still fixes the map. With a negative
coefficient the sum must vanish for every field, although individual
terms can have either sign.
-/

namespace RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC.TotalEnergy

noncomputable section

variable {ι : Type} [Fintype ι]

def energy (T : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, x i * T x i

def sizeSq (x : ι → ℝ) : ℝ := ∑ i, (x i) ^ 2

theorem sizeSq_zero {x : ι → ℝ} (h : sizeSq x ≤ 0) (i : ι) : x i = 0 := by
  have hx : x i ^ 2 ≤ sizeSq x :=
    Finset.single_le_sum (f := fun j => (x j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith

variable (T : (ι → ℝ) → ι → ℝ) (σ : ℝ)
  (add : ∀ x y, T (fun i => x i + y i) = fun i => T x i + T y i)
  (mul : ∀ c x, T (fun i => c * x i) = fun i => c * T x i)
  (sq : ∀ x, T (T x) = fun i => σ * x i)

include add mul sq in
/-- Test the energy on the line through x in the direction T x. -/
theorem on_line (x : ι → ℝ) (c : ℝ) :
    energy T (fun i => x i + c * T x i) =
      (1 + σ * c ^ 2) * energy T x + c * (sizeSq (T x) + σ * sizeSq x) := by
  unfold energy sizeSq
  rw [add, mul, sq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

include add mul in
/-- A map with zero square must be zero if every field has nonnegative energy. -/
theorem zero_square (sq₀ : ∀ x, T (T x) = fun _ => 0)
    (pos : ∀ x, 0 ≤ energy T x) (x : ι → ℝ) (i : ι) : T x i = 0 := by
  have h : ∀ y, T (T y) = fun j => (0 : ℝ) * y j := by simpa using sq₀
  apply sizeSq_zero (x := T x) _ i
  by_contra! hpos
  let c := -(energy T x + 1) / sizeSq (T x)
  have hc : c * sizeSq (T x) = -(energy T x + 1) := div_mul_cancel₀ _ hpos.ne'
  have hp := pos (fun j => x j + c * T x j)
  rw [on_line T 0 add mul h, zero_mul, add_zero, one_mul, zero_mul, add_zero, hc] at hp
  linarith

include add mul sq in
/-- The vector T x − r x has eigenvalue −r when T² = r² I. -/
theorem positive_square (hs : 0 < σ) (pos : ∀ x, 0 ≤ energy T x)
    (x : ι → ℝ) (i : ι) : T x i = Real.sqrt σ * x i := by
  let r := Real.sqrt σ
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  have hr2 : r ^ 2 = σ := Real.sq_sqrt hs.le
  let y := fun j => T x j + (-r) * x j
  have hy : T y = fun j => (-r) * y j := by
    unfold y
    rw [add, mul, sq]
    funext j
    rw [← hr2]
    ring
  have hi : energy T y = (-r) * sizeSq y := by
    unfold energy sizeSq
    rw [hy, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hn : sizeSq y ≤ 0 := by
    have hp := pos y
    rw [hi] at hp
    by_contra! h
    exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr) h)
  have he := sizeSq_zero hn i
  change T x i + (-r) * x i = 0 at he
  change T x i = r * x i
  linarith

include add mul sq in
/-- For every nonnegative coefficient, the summed condition fixes every site. -/
theorem nonnegative_iff (hs : 0 ≤ σ) :
    (∀ x, 0 ≤ energy T x) ↔ ∀ x i, T x i = Real.sqrt σ * x i := by
  constructor
  · intro pos
    rcases hs.eq_or_lt with e|h
    · subst σ
      simp only [zero_mul] at sq
      simpa using zero_square T add mul sq pos
    · exact positive_square T σ add mul sq h pos
  · intro eq x
    apply Finset.sum_nonneg
    intro i _
    rw [eq, mul_left_comm]
    exact mul_nonneg (Real.sqrt_nonneg _) (mul_self_nonneg _)

include sq in
theorem mapped (x : ι → ℝ) : energy T (T x) = σ * energy T x := by
  unfold energy
  rw [sq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

include add mul sq in
/-- For negative square the only nonnegative total is zero, for every field.
The norm rescaling is also fixed. -/
theorem negative_iff (hs : σ < 0) :
    (∀ x, 0 ≤ energy T x) ↔
      (∀ x, energy T x = 0) ∧ ∀ x, sizeSq (T x) = -σ * sizeSq x := by
  constructor
  · intro pos
    have hz : ∀ x, energy T x = 0 := by
      intro x
      apply le_antisymm _ (pos x)
      by_contra! h
      have hp := pos (T x)
      rw [mapped T σ sq] at hp
      exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos hs h)
    refine ⟨hz,fun x => ?_⟩
    have he := on_line T σ add mul sq x 1
    rw [hz, hz] at he
    linarith
  · rintro ⟨hz,_⟩ x
    exact (hz x).ge

/-- A pair of orientations with a quarter turn. This is a map on site
values, without the pointwise condition from HasHodge. -/
def turn (x : Bool → ℝ) (i : Bool) : ℝ :=
  if i then x false else -x true

theorem turn_example :
    (∀ x y, turn (fun i => x i + y i) = fun i => turn x i + turn y i) ∧
    (∀ (c : ℝ) x, turn (fun i => c * x i) = fun i => c * turn x i) ∧
    (∀ x, turn (turn x) = fun i => (-1 : ℝ) * x i) ∧
    (∀ x, energy turn x = 0) ∧
    ∃ x i, x i * turn x i < 0 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x y
    funext i
    cases i <;> simp [turn, add_comm]
  · intro c x
    funext i
    cases i <;> simp [turn]
  · intro x
    funext i
    cases i <;> simp [turn]
  · intro x
    simp [energy, turn]
    ring
  · exact ⟨fun _ => 1,false,by norm_num [turn]⟩

end
end RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC.TotalEnergy

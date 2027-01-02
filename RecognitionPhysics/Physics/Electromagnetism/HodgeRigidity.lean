import RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC

/-!
# The pointwise energy condition determines the middle-degree Hodge map

This concerns the abstract real functions on oriented simplices in MaxwellDEC.
Positivity is imposed separately at each simplex for every function.
Positivity of a sum over sites would be a different hypothesis.
-/

namespace RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC

noncomputable section

variable {ι α : Type}

/-- Pointwise positivity and linearity eliminate all dependence on other sites.
The constant function one then reads off the diagonal multiplier. -/
theorem pointwise_diagonal (T : (ι → ℝ) → ι → ℝ)
    (add : ∀ x y, T (fun i => x i + y i) = fun i => T x i + T y i)
    (mul : ∀ c x, T (fun i => c * x i) = fun i => c * T x i)
    (pos : ∀ x i, 0 ≤ x i * T x i) (x : ι → ℝ) (i : ι) :
    T x i = T (fun _ => 1) i * x i := by
  let u : ι → ℝ := fun _ => 1
  have zero (z : ι → ℝ) (hz : z i = 0) : T z i = 0 := by
    by_contra h
    let c := -(T u i + 1) / T z i
    have hc : c * T z i = -(T u i + 1) := div_mul_cancel₀ _ h
    have hp := pos (fun j => u j + c * z j) i
    rw [add, mul, hz, mul_zero, add_zero, show u i = 1 from rfl, one_mul] at hp
    change 0 ≤ T u i + c * T z i at hp
    rw [hc] at hp
    linarith
  have e := zero (fun j => x j + (-x i) * u j) (by simp [u])
  rw [add, mul] at e
  change T x i = T u i * x i
  linarith

/-- The square law forces a common multiplier, also for infinitely many sites. -/
theorem pointwise_square (T : (ι → ℝ) → ι → ℝ) (σ : ℝ)
    (add : ∀ x y, T (fun i => x i + y i) = fun i => T x i + T y i)
    (mul : ∀ c x, T (fun i => c * x i) = fun i => c * T x i)
    (pos : ∀ x i, 0 ≤ x i * T x i)
    (sq : ∀ x, T (T x) = fun i => σ * x i) (i : ι) :
    0 ≤ σ ∧ ∀ x, T x i = Real.sqrt σ * x i := by
  let u : ι → ℝ := fun _ => 1
  have hu : 0 ≤ T u i := by simpa only [u, one_mul] using pos u i
  have e : σ = (T u i) ^ 2 := by
    have h := pointwise_diagonal T add mul pos (T u) i
    rw [sq] at h
    simpa only [u, mul_one, pow_two] using h
  rw [e, Real.sqrt_sq hu]
  exact ⟨sq_nonneg _,fun x => pointwise_diagonal T add mul pos x i⟩

/-- The transport in the public Hodge interface disappears at degree two. -/
def middle (H : HasHodge α) (h : H.n = 4) (x : DForm α 2) : DForm α 2 :=
  (show H.n - 2 = 2 by omega) ▸ (H.star x)

/-- The sign is the coefficient of the square of star in degree two. -/
theorem middle_rigidity (H : HasHodge α) (h : H.n = 4) (s : Simplex α 2) :
    0 ≤ H.signature 2 ∧
      ∀ x, middle H h x s = Real.sqrt (H.signature 2) * x s := by
  cases H with
  | mk n star add zero mul σ sq pos =>
    change n = 4 at h
    subst n
    exact pointwise_square (@star 2) (σ 2) (@add 2) (@mul 2) (pos rfl) (@sq 2 rfl) s

/-- Hence every local energy has the same coefficient, fixed by the square law. -/
theorem energy_formula [H : HasHodge α] (h : H.n - 2 = 2)
    (x : DForm α 2) (s : Simplex α 2) :
    energy2 x h s = Real.sqrt (H.signature 2) * (x s) ^ 2 := by
  have hn : H.n = 4 := by omega
  change x s * middle H hn x s = _
  rw [(middle_rigidity H hn s).2, pow_two, mul_left_comm]

theorem middle_identity (H : HasHodge α) (h : H.n = 4)
    (hs : H.signature 2 = 1) (x : DForm α 2) : middle H h x = x := by
  funext s
  rw [(middle_rigidity H h s).2 x, hs, Real.sqrt_one, one_mul]

theorem negative_square_impossible [Nonempty α] (H : HasHodge α) (h : H.n = 4) :
    H.signature 2 ≠ -1 := by
  obtain ⟨a⟩ := ‹Nonempty α›
  have hs := (middle_rigidity H h ⟨a,true⟩).1
  linarith

/-- A common rescaling supplies all degrees of the abstract Hodge interface.
The displayed indices of a simplex do not restrict its label or orientation. -/
def scalarHodge (α : Type) (c : ℝ) (hc : 0 ≤ c) : HasHodge α where
  n := 4
  star := fun x s => c * x ⟨s.id,s.orient⟩
  star_add := by intros; funext s; exact mul_add _ _ _
  star_zero := by intros; funext s; exact mul_zero _
  star_smul := by intros; funext s; exact mul_left_comm _ _ _
  signature := fun _ => c ^ 2
  star_star := by
    intro k h x
    have transport (m : ℕ) (e : m = k) :
        e ▸ (fun s : Simplex α m => c * (c * x ⟨s.id,s.orient⟩)) =
          (fun s : Simplex α k => c ^ 2 * x s) := by
      subst m
      funext s
      simp [pow_two, mul_assoc]
    exact transport _ h
  star2_psd := by
    intro _ x s
    change 0 ≤ x s * (c * x s)
    rw [mul_left_comm]
    exact mul_nonneg hc (mul_self_nonneg _)

/-- An exact existence test for the full interface on any nonempty label type. -/
theorem signature_iff [Nonempty α] (σ : ℝ) :
    (∃ H : HasHodge α, H.n = 4 ∧ H.signature 2 = σ) ↔ 0 ≤ σ := by
  constructor
  · rintro ⟨H,h,rfl⟩
    obtain ⟨a⟩ := ‹Nonempty α›
    exact (middle_rigidity H h ⟨a,false⟩).1
  · intro h
    exact ⟨scalarHodge α (Real.sqrt σ) (Real.sqrt_nonneg _), rfl, Real.sq_sqrt h⟩

/-- One finite label, both orientations and an identity middle-degree star. -/
theorem unit_example :
    ∃ H : HasHodge Unit, ∃ h : H.n = 4, H.signature 2 = 1 ∧ ∀ x, middle H h x = x := by
  obtain ⟨H,h,hs⟩ := (signature_iff (α := Unit) 1).mpr zero_le_one
  exact ⟨H,h,hs,middle_identity H h hs⟩

/-- Without any simplex the square law can have either sign. -/
theorem empty_example (σ : ℝ) :
    ∃ H : HasHodge Empty, H.n = 4 ∧ H.signature 2 = σ := by
  let H : HasHodge Empty := {
    scalarHodge Empty 1 zero_le_one with
    signature := fun _ => σ
    star_star := by
      intro k h x
      funext s
      exact Empty.elim s.id }
  exact ⟨H,rfl,rfl⟩

end
end RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC

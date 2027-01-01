import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace RecognitionPhysics.Physics.ThreeMirrors

open Matrix

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

def stepRead (S : Matrix n n ℂ) (k : ℕ) (u w : n → ℂ) : ℂ := star w ⬝ᵥ ((S ^ k) *ᵥ u)

def survival (S : Matrix n n ℂ) (k : ℕ) (u : n → ℂ) : ℂ := stepRead S k u u

def turnRead (W : Matrix n n ℂ) (u : n → ℂ) : n → ℂ := W *ᵥ star u

def TurnReversesTheStep (W S : Matrix n n ℂ) : Prop := Wᴴ * S * W = Sᵀ

theorem turn_reverses_every_power (W S : Matrix n n ℂ) (hW : W * Wᴴ = 1) (h : TurnReversesTheStep W S)
    (k : ℕ) : Wᴴ * S ^ k * W = (S ^ k)ᵀ := by
  induction k with
  | zero =>
    simp only [pow_zero, Matrix.mul_one, transpose_one]
    exact Matrix.mul_eq_one_comm.mp hW
  | succ k ih =>
    calc Wᴴ * S ^ (k + 1) * W = (Wᴴ * S ^ k * W) * (Wᴴ * S * W) := by
          rw [pow_succ]
          calc Wᴴ * (S ^ k * S) * W = Wᴴ * S ^ k * (W * Wᴴ) * S * W := by
                rw [hW]; simp only [Matrix.mul_one, Matrix.mul_assoc]
            _ = (Wᴴ * S ^ k * W) * (Wᴴ * S * W) := by simp only [Matrix.mul_assoc]
      _ = (S ^ k)ᵀ * Sᵀ := by rw [ih, show Wᴴ * S * W = Sᵀ from h]
      _ = (S ^ (k + 1))ᵀ := by rw [pow_succ', transpose_mul]

theorem turned_passage (W S : Matrix n n ℂ) (hW : W * Wᴴ = 1) (h : TurnReversesTheStep W S) (k : ℕ)
    (u w : n → ℂ) : stepRead S k (turnRead W u) (turnRead W w) = stepRead S k w u := by
  unfold stepRead turnRead
  rw [star_mulVec, star_star, mulVec_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.mul_assoc,
    turn_reverses_every_power W S hW h k, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]

theorem turned_survival (W S : Matrix n n ℂ) (hW : W * Wᴴ = 1) (h : TurnReversesTheStep W S) (k : ℕ)
    (u : n → ℂ) : survival S k (turnRead W u) = survival S k u :=
  turned_passage W S hW h k u u

theorem turned_survival_chance (W S : Matrix n n ℂ) (hW : W * Wᴴ = 1) (h : TurnReversesTheStep W S) (k : ℕ)
    (u : n → ℂ) : Complex.normSq (survival S k (turnRead W u)) = Complex.normSq (survival S k u) := by
  rw [turned_survival W S hW h k u]

def turnedHistory (W : Matrix n n ℂ) (hist : ℤ → n → ℂ) : ℤ → n → ℂ := fun t => turnRead W (hist (-t))

omit [DecidableEq n] in
theorem star_mulVec_entrywise (M : Matrix n n ℂ) (v : n → ℂ) : star (M *ᵥ v) = M.map star *ᵥ star v := by
  ext i
  simp [mulVec, dotProduct, star_sum, Pi.star_apply, mul_comm]

theorem turned_history_is_history (W S : Matrix n n ℂ) (hW : W * Wᴴ = 1) (hS : S * Sᴴ = 1)
    (h : TurnReversesTheStep W S) (hist : ℤ → n → ℂ) (hh : ∀ t, hist (t + 1) = S *ᵥ hist t) (t : ℤ) :
    turnedHistory W hist (t + 1) = S *ᵥ turnedHistory W hist t := by

  have h1 : Wᴴ * Sᴴ * W = S.map star := by
    have := congrArg Matrix.conjTranspose (show Wᴴ * S * W = Sᵀ from h)
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at this
    rw [Matrix.mul_assoc, this]
    ext i j; simp [conjTranspose_apply]
  have h2 : W * S.map star = Sᴴ * W := by
    rw [← h1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hW, Matrix.one_mul]
  have h3 : S * W * S.map star = W := by
    rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, hS, Matrix.one_mul]
  unfold turnedHistory turnRead
  have e : -t = (-(t + 1)) + 1 := by ring
  rw [e, hh, star_mulVec_entrywise]
  simp only [mulVec_mulVec, ← Matrix.mul_assoc]
  rw [h3]

theorem turn_reverses_generated_step (W H : Matrix n n ℂ) (hW : W * Wᴴ = 1) (h : TurnReversesTheStep W H) (t : ℂ) :
    TurnReversesTheStep W (NormedSpace.exp ℂ (t • H)) := by
  unfold TurnReversesTheStep at h ⊢
  let u : (Matrix n n ℂ)ˣ := ⟨Wᴴ, W, Matrix.mul_eq_one_comm.mp hW, hW⟩
  have e1 := Matrix.exp_units_conj ℂ u (t • H)
  change NormedSpace.exp ℂ (Wᴴ * (t • H) * W) = Wᴴ * NormedSpace.exp ℂ (t • H) * W at e1
  rw [← e1, Matrix.mul_smul, Matrix.smul_mul, h, ← Matrix.transpose_smul, Matrix.exp_transpose]

theorem real_time_survival (W H : Matrix n n ℂ) (hW : W * Wᴴ = 1) (h : TurnReversesTheStep W H) (c : ℂ) (k : ℕ)
    (u : n → ℂ) :
    survival (NormedSpace.exp ℂ ((-Complex.I * c) • H)) k (turnRead W u) =
      survival (NormedSpace.exp ℂ ((-Complex.I * c) • H)) k u :=
  turned_survival W _ hW (turn_reverses_generated_step W H hW h _) k u

theorem symmetric_law_reversed (H : Matrix n n ℂ) (hH : Hᵀ = H) : TurnReversesTheStep 1 H := by
  unfold TurnReversesTheStep
  rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hH]

section Uniform

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def uniformLaw (K : G → ℂ) : Matrix G G ℂ := Matrix.of fun x y => K (y - x)

def negTurn : Matrix G G ℂ := Matrix.of fun x y => if y = -x then 1 else 0

theorem negTurn_apply' (x y : G) : (negTurn : Matrix G G ℂ) x y = if x = -y then 1 else 0 := by
  unfold negTurn
  simp only [Matrix.of_apply]
  congr 1
  exact propext ⟨fun h => by rw [h, neg_neg], fun h => by rw [h, neg_neg]⟩

theorem negTurn_unitary : (negTurn : Matrix G G ℂ) * negTurnᴴ = 1 := by
  ext x y
  simp only [Matrix.mul_apply, conjTranspose_apply]
  simp only [negTurn, Matrix.of_apply]
  simp only [apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.one_apply]
  by_cases hxy : x = y
  · simp [hxy]
  · have : ¬ (-x = -y) := fun h => hxy (neg_injective h)
    simp [this, hxy, Ne.symm hxy]

theorem uniform_law_reversed (K : G → ℂ) : TurnReversesTheStep (negTurn : Matrix G G ℂ) (uniformLaw K) := by
  unfold TurnReversesTheStep
  ext x y
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.transpose_apply, uniformLaw, Matrix.of_apply]
  simp only [negTurn_apply', apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 1
  abel

theorem uniform_law_survival (K : G → ℂ) (c : ℂ) (k : ℕ) (u : G → ℂ) :
    survival (NormedSpace.exp ℂ ((-Complex.I * c) • uniformLaw K)) k (turnRead negTurn u) =
      survival (NormedSpace.exp ℂ ((-Complex.I * c) • uniformLaw K)) k u :=
  real_time_survival negTurn (uniformLaw K) negTurn_unitary (uniform_law_reversed K) c k u

end Uniform

def TurnRelates (W S S' : Matrix n n ℂ) : Prop := Wᴴ * S * W = S'ᵀ

theorem turn_relates_every_power (W S S' : Matrix n n ℂ) (hW : W * Wᴴ = 1) (h : TurnRelates W S S')
    (k : ℕ) : Wᴴ * S ^ k * W = (S' ^ k)ᵀ := by
  induction k with
  | zero =>
    simp only [pow_zero, Matrix.mul_one, transpose_one]
    exact Matrix.mul_eq_one_comm.mp hW
  | succ k ih =>
    calc Wᴴ * S ^ (k + 1) * W = (Wᴴ * S ^ k * W) * (Wᴴ * S * W) := by
          rw [pow_succ]
          calc Wᴴ * (S ^ k * S) * W = Wᴴ * S ^ k * (W * Wᴴ) * S * W := by
                rw [hW]; simp only [Matrix.mul_one, Matrix.mul_assoc]
            _ = (Wᴴ * S ^ k * W) * (Wᴴ * S * W) := by simp only [Matrix.mul_assoc]
      _ = (S' ^ k)ᵀ * S'ᵀ := by rw [ih, show Wᴴ * S * W = S'ᵀ from h]
      _ = (S' ^ (k + 1))ᵀ := by rw [pow_succ', transpose_mul]

theorem related_passage (W S S' : Matrix n n ℂ) (hW : W * Wᴴ = 1) (h : TurnRelates W S S') (k : ℕ)
    (u w : n → ℂ) : stepRead S k (turnRead W u) (turnRead W w) = stepRead S' k w u := by
  unfold stepRead turnRead
  rw [star_mulVec, star_star, mulVec_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.mul_assoc,
    turn_relates_every_power W S S' hW h k, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]

theorem turn_relates_generated_steps (W H H' : Matrix n n ℂ) (hW : W * Wᴴ = 1) (h : TurnRelates W H H') (t : ℂ) :
    TurnRelates W (NormedSpace.exp ℂ (t • H)) (NormedSpace.exp ℂ (t • H')) := by
  unfold TurnRelates at h ⊢
  let u : (Matrix n n ℂ)ˣ := ⟨Wᴴ, W, Matrix.mul_eq_one_comm.mp hW, hW⟩
  have e1 := Matrix.exp_units_conj ℂ u (t • H)
  change NormedSpace.exp ℂ (Wᴴ * (t • H) * W) = Wᴴ * NormedSpace.exp ℂ (t • H) * W at e1
  rw [← e1, Matrix.mul_smul, Matrix.smul_mul, h, ← Matrix.transpose_smul, Matrix.exp_transpose]

section Hop

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def hopLaw (K : G → ℂ) (L : G → G → ℂ) : Matrix G G ℂ := Matrix.of fun x y => K (y - x) * L x (y - x)

def turnedLinks (L : G → G → ℂ) : G → G → ℂ := fun z c => L (-z - c) c

theorem hop_law_related (K : G → ℂ) (L : G → G → ℂ) :
    TurnRelates (negTurn : Matrix G G ℂ) (hopLaw K L) (hopLaw K (turnedLinks L)) := by
  unfold TurnRelates
  ext x y
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.transpose_apply, hopLaw, turnedLinks, Matrix.of_apply]
  simp only [negTurn_apply', apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have e1 : -y - -x = x - y := by abel
  have e2 : -y - (x - y) = -x := by abel
  rw [e1, e2]

theorem turnedLinks_turnedLinks (L : G → G → ℂ) : turnedLinks (turnedLinks L) = L := by
  funext z c; unfold turnedLinks; congr 1; abel

theorem hop_law_survival (K : G → ℂ) (L : G → G → ℂ) (c : ℂ) (k : ℕ) (u : G → ℂ) :
    survival (NormedSpace.exp ℂ ((-Complex.I * c) • hopLaw K L)) k (turnRead negTurn u) =
      survival (NormedSpace.exp ℂ ((-Complex.I * c) • hopLaw K (turnedLinks L))) k u :=
  related_passage negTurn _ _ negTurn_unitary
    (turn_relates_generated_steps negTurn _ _ negTurn_unitary (hop_law_related K L) _) k u u

theorem hop_law_survival_of_kept (K : G → ℂ) (L : G → G → ℂ) (hL : turnedLinks L = L) (c : ℂ) (k : ℕ) (u : G → ℂ) :
    survival (NormedSpace.exp ℂ ((-Complex.I * c) • hopLaw K L)) k (turnRead negTurn u) =
      survival (NormedSpace.exp ℂ ((-Complex.I * c) • hopLaw K L)) k u := by
  have := hop_law_survival K L c k u
  rwa [hL] at this

end Hop

def pairSwap : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

theorem pairSwap_unitary : pairSwap * pairSwapᴴ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pairSwap, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]

theorem pair_turn_reverses_iff (S : Matrix (Fin 2) (Fin 2) ℂ) :
    TurnReversesTheStep pairSwap S ↔ S 0 0 = S 1 1 := by
  unfold TurnReversesTheStep
  constructor
  · intro h
    have := congrFun (congrFun h 0) 0
    simpa [pairSwap, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, eq_comm] using this
  · intro h
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pairSwap, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, h]

theorem closed_pair_flips_alike (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : S * Sᴴ = 1) :
    Complex.normSq (S 0 1) = Complex.normSq (S 1 0) := by
  have hS' : Sᴴ * S = 1 := Matrix.mul_eq_one_comm.mp hS
  have a := congrFun (congrFun hS 0) 0
  have b := congrFun (congrFun hS' 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Matrix.one_apply_eq] at a b
  have a' := congrArg Complex.re a
  have b' := congrArg Complex.re b
  simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.one_re] at a' b'
  simp only [Complex.normSq_apply]
  nlinarith [a', b']

def openPair : Matrix (Fin 2) (Fin 2) ℂ := !![1/2, 1/2; 1/4, 1/2]

theorem open_pair_example :
    TurnReversesTheStep pairSwap openPair ∧
    (∀ k (u : Fin 2 → ℂ), survival openPair k (turnRead pairSwap u) = survival openPair k u) ∧
    openPair 0 1 ≠ openPair 1 0 := by
  have hT : TurnReversesTheStep pairSwap openPair := (pair_turn_reverses_iff openPair).mpr (by simp [openPair])
  refine ⟨hT, fun k u => turned_survival pairSwap openPair pairSwap_unitary hT k u, ?_⟩
  simp [openPair]

end

end RecognitionPhysics.Physics.ThreeMirrors

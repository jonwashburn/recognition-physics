import Mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RecognitionPhysics.Derivation.Foundation.TurningKept

open Matrix

noncomputable section

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def stepM (B : Matrix ι ι ℝ) (p c : ι → ℝ) : ι → ℝ := (2 : ℝ) • (B *ᵥ c) - p

def pairM (S : Matrix ι ι ℝ) (p c : ι → ℝ) : ℝ := p ⬝ᵥ (S *ᵥ c)

def turnDir (R : Matrix ι ι ℝ) : Matrix ι ι ℝ := R - Rᵀ

def turnPairing (R : Matrix ι ι ℝ) (p c : ι → ℝ) : ℝ := pairM (turnDir R) p c

theorem turnDir_transpose (R : Matrix ι ι ℝ) : (turnDir R)ᵀ = -turnDir R := by
  simp [turnDir, Matrix.transpose_sub]

theorem quad_antisymm_zero (A : Matrix ι ι ℝ) (hA : Aᵀ = -A) (c : ι → ℝ) : c ⬝ᵥ (A *ᵥ c) = 0 := by
  have h1 : c ⬝ᵥ (A *ᵥ c) = (Aᵀ *ᵥ c) ⬝ᵥ c := by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  have h2 : (A *ᵥ c) ⬝ᵥ c = c ⬝ᵥ (A *ᵥ c) := dotProduct_comm _ _
  rw [hA, Matrix.neg_mulVec, neg_dotProduct, h2] at h1
  linarith

theorem quad_zero_antisymm (A : Matrix ι ι ℝ) (h : ∀ c : ι → ℝ, c ⬝ᵥ (A *ᵥ c) = 0) : Aᵀ = -A := by
  have key : ∀ i j : ι, Pi.single i (1 : ℝ) ⬝ᵥ (A *ᵥ Pi.single j 1) = A i j := by
    intro i j
    rw [Matrix.mulVec_single_one, single_one_dotProduct]
    rfl
  ext i j
  have hi := h (Pi.single i 1)
  have hj := h (Pi.single j 1)
  have hij := h (Pi.single i 1 + Pi.single j 1)
  rw [key] at hi hj
  rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, key, key, key, key] at hij
  simp only [Matrix.transpose_apply, Matrix.neg_apply]
  linarith

theorem pair_change (B S : Matrix ι ι ℝ) (hS : Sᵀ = -S) (p c : ι → ℝ) :
    pairM S c (stepM B p c) - pairM S p c = 2 * (c ⬝ᵥ ((S * B) *ᵥ c)) := by
  unfold pairM stepM
  have hcp : c ⬝ᵥ (S *ᵥ p) = -(p ⬝ᵥ (S *ᵥ c)) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, hcp, ← Matrix.mulVec_mulVec]
  simp only [smul_eq_mul]
  ring

theorem pair_kept_iff (B S : Matrix ι ι ℝ) (hB : Bᵀ = B) (hS : Sᵀ = -S) :
    (∀ p c : ι → ℝ, pairM S c (stepM B p c) = pairM S p c) ↔ S * B = B * S := by
  constructor
  · intro hkeep
    have hq : ∀ c : ι → ℝ, c ⬝ᵥ ((S * B) *ᵥ c) = 0 := by
      intro c
      have h := pair_change B S hS 0 c
      rw [hkeep 0 c] at h
      linarith
    have hanti := quad_zero_antisymm (S * B) hq
    rw [Matrix.transpose_mul, hS, hB] at hanti
    have : B * S = S * B := by
      have h2 : -(B * S) = -(S * B) := by rw [← hanti, Matrix.mul_neg]
      exact neg_inj.mp h2
    exact this.symm
  · intro hcomm p c
    have hanti : (S * B)ᵀ = -(S * B) := by
      rw [Matrix.transpose_mul, hS, hB, Matrix.mul_neg, hcomm]
    have h := pair_change B S hS p c
    rw [quad_antisymm_zero (S * B) hanti c] at h
    linarith

theorem turn_kept_iff (B R : Matrix ι ι ℝ) (hB : Bᵀ = B) :
    (∀ p c : ι → ℝ, turnPairing R c (stepM B p c) = turnPairing R p c) ↔ turnDir R * B = B * turnDir R :=
  pair_kept_iff B (turnDir R) hB (turnDir_transpose R)

theorem turn_kept_of_commute (B R : Matrix ι ι ℝ) (hB : Bᵀ = B) (h : R * B = B * R) (p c : ι → ℝ) :
    turnPairing R c (stepM B p c) = turnPairing R p c := by
  have hT : Rᵀ * B = B * Rᵀ := by
    have := congrArg Matrix.transpose h
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hB] at this
    exact this.symm
  have hc : turnDir R * B = B * turnDir R := by
    unfold turnDir
    rw [Matrix.sub_mul, Matrix.mul_sub, h, hT]
  exact (turn_kept_iff B R hB).mpr hc p c

theorem half_turn_reads_nothing (R : Matrix ι ι ℝ) (hR : Rᵀ = R) (p c : ι → ℝ) : turnPairing R p c = 0 := by
  simp [turnPairing, pairM, turnDir, hR]

end General

section Lattice

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

def lawOf (w : G → ℝ) : Matrix G G ℝ := fun x y => w (y - x)

def relabel (ρ : G ≃+ G) : Matrix G G ℝ := fun x y => if y = ρ x then 1 else 0

theorem relabel_mul_law (ρ : G ≃+ G) (w : G → ℝ) (x y : G) : (relabel ρ * lawOf w) x y = w (y - ρ x) := by
  simp [Matrix.mul_apply, relabel, lawOf]

theorem law_mul_relabel (ρ : G ≃+ G) (w : G → ℝ) (x y : G) : (lawOf w * relabel ρ) x y = w (ρ.symm y - x) := by
  simp only [Matrix.mul_apply, relabel, lawOf, mul_ite, mul_one, mul_zero]
  have : ∀ z : G, (y = ρ z) ↔ (z = ρ.symm y) := by
    intro z; constructor
    · rintro rfl; simp
    · rintro rfl; simp
  simp_rw [this]
  simp

theorem relabel_commute_iff (ρ : G ≃+ G) (w : G → ℝ) :
    relabel ρ * lawOf w = lawOf w * relabel ρ ↔ ∀ d : G, w (ρ d) = w d := by
  constructor
  · intro h d
    have := congrFun (congrFun h 0) (ρ d)
    rw [relabel_mul_law, law_mul_relabel] at this
    simpa using this
  · intro h
    ext x y
    rw [relabel_mul_law, law_mul_relabel]
    have e : y - ρ x = ρ (ρ.symm y - x) := by simp [map_sub]
    rw [e, h]

theorem lawOf_transpose (w : G → ℝ) (hw : ∀ d, w (-d) = w d) : (lawOf w)ᵀ = lawOf w := by
  ext x y
  simp only [Matrix.transpose_apply, lawOf]
  rw [← hw, neg_sub]

theorem table_turn_pairing_kept (ρ : G ≃+ G) (w : G → ℝ) (hw : ∀ d, w (-d) = w d) (hρ : ∀ d, w (ρ d) = w d)
    (p c : G → ℝ) : turnPairing (relabel ρ) c (stepM (lawOf w) p c) = turnPairing (relabel ρ) p c :=
  turn_kept_of_commute (lawOf w) (relabel ρ) (lawOf_transpose w hw) ((relabel_commute_iff ρ w).mpr hρ) p c

end Lattice

section Six

open Classical

variable (N : ℕ) [NeZero N]

abbrev Cell := ZMod N × ZMod N × ZMod N

def isBond (d : Cell N) : Prop :=
  (d.2.1 = 0 ∧ d.2.2 = 0 ∧ (d.1 = 1 ∨ d.1 = -1)) ∨ (d.1 = 0 ∧ d.2.2 = 0 ∧ (d.2.1 = 1 ∨ d.2.1 = -1)) ∨
    (d.1 = 0 ∧ d.2.1 = 0 ∧ (d.2.2 = 1 ∨ d.2.2 = -1))

def sixW (d : Cell N) : ℝ := if isBond N d then 1 / 6 else 0

def quarterZ : Cell N ≃+ Cell N where
  toFun d := (-d.2.1, d.1, d.2.2)
  invFun d := (d.2.1, -d.1, d.2.2)
  left_inv d := by simp
  right_inv d := by simp
  map_add' x y := by simp [add_comm]

def quarterX : Cell N ≃+ Cell N where
  toFun d := (d.1, -d.2.2, d.2.1)
  invFun d := (d.1, d.2.2, -d.2.1)
  left_inv d := by simp
  right_inv d := by simp
  map_add' x y := by simp [add_comm]

theorem isBond_neg (d : Cell N) : isBond N (-d) ↔ isBond N d := by
  obtain ⟨a, b, c⟩ := d
  simp only [isBond, Prod.fst_neg, Prod.snd_neg, neg_eq_iff_eq_neg, neg_neg, neg_zero]
  tauto

theorem isBond_quarterZ (d : Cell N) : isBond N (quarterZ N d) ↔ isBond N d := by
  obtain ⟨a, b, c⟩ := d
  simp only [isBond, quarterZ, AddEquiv.coe_mk, Equiv.coe_fn_mk, neg_eq_iff_eq_neg, neg_neg, neg_zero]
  tauto

theorem isBond_quarterX (d : Cell N) : isBond N (quarterX N d) ↔ isBond N d := by
  obtain ⟨a, b, c⟩ := d
  simp only [isBond, quarterX, AddEquiv.coe_mk, Equiv.coe_fn_mk, neg_eq_iff_eq_neg, neg_neg, neg_zero]
  tauto

theorem sixW_neg (d : Cell N) : sixW N (-d) = sixW N d := by
  unfold sixW; rw [if_congr (isBond_neg N d) rfl rfl]

theorem six_quarter_turn_z (d : Cell N) : sixW N (quarterZ N d) = sixW N d := by
  unfold sixW; rw [if_congr (isBond_quarterZ N d) rfl rfl]

theorem six_quarter_turn_x (d : Cell N) : sixW N (quarterX N d) = sixW N d := by
  unfold sixW; rw [if_congr (isBond_quarterX N d) rfl rfl]

theorem six_turn_pairing_kept_z (p c : Cell N → ℝ) :
    turnPairing (relabel (quarterZ N)) c (stepM (lawOf (sixW N)) p c) = turnPairing (relabel (quarterZ N)) p c :=
  table_turn_pairing_kept (quarterZ N) (sixW N) (sixW_neg N) (six_quarter_turn_z N) p c

theorem six_turn_pairing_kept_x (p c : Cell N → ℝ) :
    turnPairing (relabel (quarterX N)) c (stepM (lawOf (sixW N)) p c) = turnPairing (relabel (quarterX N)) p c :=
  table_turn_pairing_kept (quarterX N) (sixW N) (sixW_neg N) (six_quarter_turn_x N) p c

theorem kept_turn_sends_bonds_to_bonds (ρ : Cell N ≃+ Cell N)
    (h : relabel ρ * lawOf (sixW N) = lawOf (sixW N) * relabel ρ) (d : Cell N) (hd : isBond N d) :
    isBond N (ρ d) := by
  have e := (relabel_commute_iff ρ (sixW N)).mp h d
  unfold sixW at e
  rw [if_pos hd] at e
  by_contra hn
  rw [if_neg hn] at e
  norm_num at e

end Six

end

end RecognitionPhysics.Derivation.Foundation.TurningKept

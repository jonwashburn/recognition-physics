import Mathlib
import RecognitionPhysics.Quantum.SuGeneration
import RecognitionPhysics.Derivation.Quantum.TwoChannelLieClosure

namespace RecognitionPhysics.Derivation
namespace Quantum
namespace RegisterOperators

open Matrix Kronecker
open TwoChannelLieClosure (M8 S8 F8 sgn flip)

abbrev Idx (n : ℕ) := Fin n → Fin 8

abbrev RM (n : ℕ) := Matrix (Idx n) (Idx n) ℂ

noncomputable section

def split1 (n : ℕ) : Idx (n + 1) ≃ Fin 8 × Idx n := (Fin.consEquiv fun _ => Fin 8).symm

@[simp] theorem split1_apply {n : ℕ} (x : Idx (n + 1)) : split1 n x = (x 0, Fin.tail x) := rfl

@[simp] theorem split1_symm_apply {n : ℕ} (p : Fin 8 × Idx n) :
    (split1 n).symm p = Fin.cons p.1 p.2 := rfl

def reindexL (n : ℕ) : Matrix (Fin 8 × Idx n) (Fin 8 × Idx n) ℂ ≃ₐ[ℂ] RM (n + 1) :=
  Matrix.reindexAlgEquiv ℂ ℂ (split1 n).symm

theorem reindexL_apply {n : ℕ} (A : Matrix (Fin 8 × Idx n) (Fin 8 × Idx n) ℂ)
    (x y : Idx (n + 1)) : reindexL n A x y = A (split1 n x) (split1 n y) := by
  simp [reindexL, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply]

def embedL {n : ℕ} (M : M8) : RM (n + 1) :=
  reindexL n (M ⊗ₖ (1 : Matrix (Idx n) (Idx n) ℂ))

def embedR {n : ℕ} (Z : RM n) : RM (n + 1) :=
  reindexL n ((1 : M8) ⊗ₖ Z)

theorem embedL_apply {n : ℕ} (M : M8) (x y : Idx (n + 1)) :
    embedL M x y = M (x 0) (y 0) * (if Fin.tail x = Fin.tail y then 1 else 0) := by
  simp [embedL, reindexL_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem embedR_apply {n : ℕ} (Z : RM n) (x y : Idx (n + 1)) :
    embedR Z x y = (if x 0 = y 0 then 1 else 0) * Z (Fin.tail x) (Fin.tail y) := by
  simp [embedR, reindexL_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem embedL_mul {n : ℕ} (M N : M8) : embedL (n := n) (M * N) = embedL M * embedL N := by
  unfold embedL
  rw [← map_mul, ← Matrix.mul_kronecker_mul, one_mul]

theorem embedR_mul {n : ℕ} (Y Z : RM n) : embedR (Y * Z) = embedR Y * embedR Z := by
  unfold embedR
  rw [← map_mul, ← Matrix.mul_kronecker_mul, one_mul]

theorem embedL_add {n : ℕ} (M N : M8) : embedL (n := n) (M + N) = embedL M + embedL N := by
  unfold embedL
  rw [← map_add, Matrix.add_kronecker]

theorem embedR_add {n : ℕ} (Y Z : RM n) : embedR (Y + Z) = embedR Y + embedR Z := by
  unfold embedR
  rw [← map_add, Matrix.kronecker_add]

theorem embedL_smul {n : ℕ} (c : ℂ) (M : M8) : embedL (n := n) (c • M) = c • embedL M := by
  unfold embedL
  rw [← map_smul, Matrix.smul_kronecker]

theorem embedR_smul {n : ℕ} (c : ℂ) (Z : RM n) : embedR (c • Z) = c • embedR Z := by
  unfold embedR
  rw [← map_smul, Matrix.kronecker_smul]

theorem embedL_neg {n : ℕ} (M : M8) : embedL (n := n) (-M) = -embedL M := by
  rw [← neg_one_smul ℂ M, embedL_smul, neg_one_smul]

theorem embedR_neg {n : ℕ} (Z : RM n) : embedR (-Z) = -embedR Z := by
  rw [← neg_one_smul ℂ Z, embedR_smul, neg_one_smul]

theorem embedL_sub {n : ℕ} (M N : M8) : embedL (n := n) (M - N) = embedL M - embedL N := by
  rw [sub_eq_add_neg, embedL_add, embedL_neg, sub_eq_add_neg]

theorem embedR_sub {n : ℕ} (Y Z : RM n) : embedR (Y - Z) = embedR Y - embedR Z := by
  rw [sub_eq_add_neg, embedR_add, embedR_neg, sub_eq_add_neg]

theorem embedL_one {n : ℕ} : embedL (n := n) (1 : M8) = 1 := by
  unfold embedL
  rw [Matrix.one_kronecker_one, map_one]

theorem embedR_one {n : ℕ} : embedR (1 : RM n) = 1 := by
  unfold embedR
  rw [Matrix.one_kronecker_one, map_one]

theorem embedL_conjTranspose {n : ℕ} (M : M8) : (embedL (n := n) M)ᴴ = embedL Mᴴ := by
  ext x y
  simp [embedL_apply, Matrix.conjTranspose_apply, eq_comm, apply_ite (starRingEnd ℂ)]

theorem embedR_conjTranspose {n : ℕ} (Z : RM n) : (embedR Z)ᴴ = embedR Zᴴ := by
  ext x y
  simp [embedR_apply, Matrix.conjTranspose_apply, eq_comm, apply_ite (starRingEnd ℂ)]

theorem embedL_mul_embedR {n : ℕ} (M : M8) (Z : RM n) :
    embedL M * embedR Z = embedR Z * embedL M := by
  unfold embedL embedR
  rw [← map_mul, ← map_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [one_mul, mul_one]

def chan : {n : ℕ} → Fin n → M8 → RM n
  | 0, k, _ => k.elim0
  | n + 1, k, M => Fin.cases (embedL M) (fun k' => embedR (chan (n := n) k' M)) k

@[simp] theorem chan_zero {n : ℕ} (M : M8) : chan (0 : Fin (n + 1)) M = embedL M := rfl

@[simp] theorem chan_succ {n : ℕ} (k : Fin n) (M : M8) :
    chan k.succ M = embedR (chan k M) := by
  simp [chan]

theorem chan_mul : ∀ {n : ℕ} (k : Fin n) (M N : M8), chan k (M * N) = chan k M * chan k N
  | 0, k, _, _ => k.elim0
  | n + 1, k, M, N => by
      cases k using Fin.cases with
      | zero => simp [embedL_mul]
      | succ k => simp [chan_mul k, embedR_mul]

theorem chan_add : ∀ {n : ℕ} (k : Fin n) (M N : M8), chan k (M + N) = chan k M + chan k N
  | 0, k, _, _ => k.elim0
  | n + 1, k, M, N => by
      cases k using Fin.cases with
      | zero => simp [embedL_add]
      | succ k => simp [chan_add k, embedR_add]

theorem chan_sub : ∀ {n : ℕ} (k : Fin n) (M N : M8), chan k (M - N) = chan k M - chan k N
  | 0, k, _, _ => k.elim0
  | n + 1, k, M, N => by
      cases k using Fin.cases with
      | zero => simp [embedL_sub]
      | succ k => simp [chan_sub k, embedR_sub]

theorem chan_smul : ∀ {n : ℕ} (k : Fin n) (c : ℂ) (M : M8), chan k (c • M) = c • chan k M
  | 0, k, _, _ => k.elim0
  | n + 1, k, c, M => by
      cases k using Fin.cases with
      | zero => simp [embedL_smul]
      | succ k => simp [chan_smul k, embedR_smul]

theorem chan_one : ∀ {n : ℕ} (k : Fin n), chan k (1 : M8) = 1
  | 0, k => k.elim0
  | n + 1, k => by
      cases k using Fin.cases with
      | zero => simp [embedL_one]
      | succ k => simp [chan_one k, embedR_one]

theorem chan_conjTranspose : ∀ {n : ℕ} (k : Fin n) (M : M8), (chan k M)ᴴ = chan k Mᴴ
  | 0, k, _ => k.elim0
  | n + 1, k, M => by
      cases k using Fin.cases with
      | zero => simp [embedL_conjTranspose]
      | succ k => simp [chan_conjTranspose k, embedR_conjTranspose]

theorem chan_comm : ∀ {n : ℕ} (k l : Fin n), k ≠ l → ∀ (A B : M8),
    chan k A * chan l B = chan l B * chan k A
  | 0, k, _, _, _, _ => k.elim0
  | n + 1, k, l, hkl, A, B => by
      cases k using Fin.cases with
      | zero =>
          cases l using Fin.cases with
          | zero => exact absurd rfl hkl
          | succ l => simp [embedL_mul_embedR]
      | succ k =>
          cases l using Fin.cases with
          | zero => simp [embedL_mul_embedR]
          | succ l =>
              have h : k ≠ l := fun h => hkl (by rw [h])
              simp [← embedR_mul, chan_comm k l h]

theorem chan_real_smul : ∀ {n : ℕ} (k : Fin n) (r : ℝ) (M : M8), chan k (r • M) = r • chan k M := by
  intro n k r M
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), chan_smul, ← RCLike.real_smul_eq_coe_smul (K := ℂ)]

theorem chan_apply : ∀ {n : ℕ} (k : Fin n) (M : M8) (x y : Idx n),
    chan k M x y = if (∀ l, l ≠ k → x l = y l) then M (x k) (y k) else 0
  | 0, k, _, _, _ => k.elim0
  | n + 1, k, M, x, y => by
      cases k using Fin.cases with
      | zero =>
          rw [chan_zero, embedL_apply]
          have : (∀ l : Fin (n + 1), l ≠ 0 → x l = y l) ↔ Fin.tail x = Fin.tail y := by
            rw [Fin.forall_fin_succ]
            simp [Fin.tail, funext_iff]
          by_cases h : Fin.tail x = Fin.tail y
          · simp [h, this]
          · simp [h, this]
      | succ k =>
          rw [chan_succ, embedR_apply, chan_apply k]
          have h0k : (0 : Fin (n + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
          have : (∀ l : Fin (n + 1), l ≠ k.succ → x l = y l) ↔
              (x 0 = y 0 ∧ ∀ l : Fin n, l ≠ k → Fin.tail x l = Fin.tail y l) := by
            rw [Fin.forall_fin_succ]
            simp [Fin.tail, Fin.succ_inj, h0k]
          by_cases h0 : x 0 = y 0
          · by_cases h1 : ∀ l : Fin n, l ≠ k → Fin.tail x l = Fin.tail y l
            · simp [h0, this, Fin.tail]
            · simp [h0, h1, this]
          · simp [h0, this]

def crossing {n : ℕ} (k l : Fin n) : RM n := chan k S8 * chan l F8

theorem chan_unitary {n : ℕ} (k : Fin n) (U : M8) (hU : Uᴴ * U = 1) :
    (chan k U)ᴴ * chan k U = 1 := by
  rw [chan_conjTranspose, ← chan_mul, hU, chan_one]

theorem crossing_unitary_all {n : ℕ} (k l : Fin n) :
    (crossing k l)ᴴ * crossing k l = 1 := by
  have hS := chan_unitary k S8 (by rw [TwoChannelLieClosure.S8_conjTranspose,
    TwoChannelLieClosure.S8_mul_S8])
  have hF := chan_unitary l F8 (by rw [TwoChannelLieClosure.F8_conjTranspose,
    TwoChannelLieClosure.F8_mul_F8])
  simp only [crossing, Matrix.conjTranspose_mul]
  calc
    (chan l F8)ᴴ * (chan k S8)ᴴ * (chan k S8 * chan l F8) =
        (chan l F8)ᴴ * ((chan k S8)ᴴ * chan k S8) * chan l F8 := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hS, Matrix.mul_one, hF]

def ent {n : ℕ} (k l : Fin n) : RM n :=
  (Real.sqrt 2 / 2 : ℝ) • (1 + Complex.I • crossing k l)

def adj {n : ℕ} (X Y : RM n) : RM n :=
  (1 / 2 : ℂ) • (Y + X * Y * X) + (Complex.I / 2) • (X * Y - Y * X)

theorem crossing_mul_self {n : ℕ} {k l : Fin n} (hkl : k ≠ l) :
    crossing k l * crossing k l = 1 := by
  unfold crossing
  calc chan k S8 * chan l F8 * (chan k S8 * chan l F8)
      = chan k S8 * (chan l F8 * chan k S8) * chan l F8 := by
          simp only [Matrix.mul_assoc]
    _ = chan k S8 * (chan k S8 * chan l F8) * chan l F8 := by
          rw [chan_comm l k (Ne.symm hkl)]
    _ = (chan k S8 * chan k S8) * (chan l F8 * chan l F8) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [← chan_mul, ← chan_mul, TwoChannelLieClosure.S8_mul_S8,
            TwoChannelLieClosure.F8_mul_F8, chan_one, chan_one, one_mul]

theorem crossing_conjTranspose {n : ℕ} {k l : Fin n} (hkl : k ≠ l) :
    (crossing k l)ᴴ = crossing k l := by
  unfold crossing
  rw [Matrix.conjTranspose_mul, chan_conjTranspose, chan_conjTranspose,
    TwoChannelLieClosure.S8_conjTranspose, TwoChannelLieClosure.F8_conjTranspose,
    chan_comm l k (Ne.symm hkl)]

theorem adj_eq_conj {n : ℕ} (X : RM n) (hXh : Xᴴ = X) (Y : RM n) :
    adj X Y = ((Real.sqrt 2 / 2 : ℝ) • (1 + Complex.I • X)) * Y *
      ((Real.sqrt 2 / 2 : ℝ) • (1 + Complex.I • X))ᴴ := by
  have hs : (Real.sqrt 2 / 2 : ℝ) * (Real.sqrt 2 / 2 : ℝ) = 1 / 2 := by
    have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [div_mul_div_comm, this]; norm_num
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, hXh, star_trivial, Complex.star_def, Complex.conj_I,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hs]
  simp only [adj, mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm,
    smul_smul, neg_smul, mul_neg, Complex.I_mul_I, neg_neg, neg_one_smul, one_smul,
    smul_add, smul_sub, smul_neg]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply,
    smul_eq_mul, Complex.real_smul]
  push_cast
  ring

theorem adj_one_eq_one_iff {n : ℕ} (X : RM n) :
    adj X 1 = 1 ↔ X * X = 1 := by
  constructor
  · intro h
    ext i j
    have hij := congrArg (fun A : RM n => A i j) h
    simp only [adj, Matrix.mul_one, Matrix.one_mul, sub_self, smul_zero, add_zero,
      Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul] at hij
    linear_combination 2 * hij
  · intro h
    simp only [adj, Matrix.mul_one, Matrix.one_mul, h, sub_self, smul_zero, add_zero]
    rw [← two_smul ℂ (1 : RM n), smul_smul]
    norm_num

theorem ent_conj {n : ℕ} {k l : Fin n} (hkl : k ≠ l) (Y : RM n) :
    ent k l * Y * (ent k l)ᴴ = adj (crossing k l) Y := by
  rw [adj_eq_conj _ (crossing_conjTranspose hkl)]; rfl

theorem ent_mul_conjTranspose {n : ℕ} {k l : Fin n} (hkl : k ≠ l) :
    ent k l * (ent k l)ᴴ = 1 := by
  have h := ent_conj hkl 1
  rw [Matrix.mul_one] at h
  rw [h]
  simp only [adj, Matrix.mul_one, Matrix.one_mul, crossing_mul_self hkl, sub_self, smul_zero,
    add_zero]
  rw [← two_smul ℂ (1 : RM n), smul_smul]
  norm_num

theorem ent_unitary {n : ℕ} {k l : Fin n} (hkl : k ≠ l) : (ent k l)ᴴ * ent k l = 1 :=
  Matrix.mul_eq_one_comm.mp (ent_mul_conjTranspose hkl)

end

end RegisterOperators
end Quantum
end RecognitionPhysics.Derivation

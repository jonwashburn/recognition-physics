import Mathlib
import RecognitionPhysics.Derivation.Foundation.BornLawFromThePass

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace ReadingIsOrthogonal

open scoped BigOperators
open RecognitionPhysics.Derivation.Patterns
open RecognitionPhysics.Derivation.Foundation.BornLawFromThePass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def sgnR (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma sgnR_true : sgnR true = 1 := rfl

@[simp] lemma sgnR_false : sgnR false = -1 := rfl

lemma sgnR_mul_self (b : Bool) : sgnR b * sgnR b = 1 := by
  cases b <;> norm_num [sgnR]

lemma sgnR_of_ne {b c : Bool} (h : b ≠ c) : sgnR c = - sgnR b := by
  cases b <;> cases c <;> simp_all [sgnR]

noncomputable def outcomePart (b : Bool) (A : Module.End ℝ E) : Module.End ℝ E :=
  (2:ℝ)⁻¹ • (1 + sgnR b • A)

lemma outcomePart_apply (b : Bool) (A : Module.End ℝ E) (x : E) :
    outcomePart b A x = (2:ℝ)⁻¹ • (x + sgnR b • A x) := rfl

lemma outcomePart_add_eq_one (A : Module.End ℝ E) :
    outcomePart true A + outcomePart false A = 1 := by
  have hcore : (1 + sgnR true • A) + (1 + sgnR false • A) = (2:ℝ) • (1 : Module.End ℝ E) := by
    simp only [sgnR_true, sgnR_false, one_smul, neg_smul, two_smul]
    abel
  simp only [outcomePart]
  rw [← smul_add, hcore, smul_smul]
  norm_num

lemma outcomePart_mul_ne {A : Module.End ℝ E} (hA : A * A = 1) {b c : Bool} (hbc : b ≠ c) :
    outcomePart b A * outcomePart c A = 0 := by
  have hkey : ∀ B : Module.End ℝ E, (1 + B) * (1 - B) = 1 - B * B := by
    intro B; noncomm_ring
  have hBB : (sgnR b • A) * (sgnR b • A) = 1 := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hA, sgnR_mul_self, one_smul]
  have hc : (1 : Module.End ℝ E) + sgnR c • A = 1 - sgnR b • A := by
    rw [sgnR_of_ne hbc, neg_smul, sub_eq_add_neg]
  simp only [outcomePart, hc]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, hkey, hBB, sub_self, smul_zero]

lemma outcomePart_comm {A B : Module.End ℝ E} (b : Bool) (h : A * B = B * A) :
    outcomePart b A * B = B * outcomePart b A := by
  have hcore : (1 + sgnR b • A) * B = B * (1 + sgnR b • A) := by
    rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, h]
  simp only [outcomePart]
  rw [smul_mul_assoc, mul_smul_comm, hcore]

lemma isSymmetric_mul {S T : Module.End ℝ E} (hS : S.IsSymmetric) (hT : T.IsSymmetric)
    (hc : S * T = T * S) : (S * T).IsSymmetric := by
  intro x y
  have hcy : S (T y) = T (S y) := LinearMap.congr_fun hc y
  show inner ℝ (S (T x)) y = inner ℝ x (S (T y))
  rw [hS (T x) y, hT x (S y), hcy]

lemma outcomePart_isSymmetric (b : Bool) {A : Module.End ℝ E} (hA : A.IsSymmetric) :
    (outcomePart b A).IsSymmetric := by
  intro x y
  rw [outcomePart_apply, outcomePart_apply, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hA x y]

noncomputable def readingPart :
    ∀ (m : ℕ), (Fin m → Module.End ℝ E) → (Fin m → Bool) → Module.End ℝ E
  | 0, _, _ => 1
  | m + 1, A, s =>
      outcomePart (s 0) (A 0) * readingPart m (fun i => A i.succ) (fun i => s i.succ)

@[simp] lemma readingPart_zero (A : Fin 0 → Module.End ℝ E) (s : Fin 0 → Bool) :
    readingPart 0 A s = 1 := rfl

@[simp] lemma readingPart_succ (m : ℕ) (A : Fin (m + 1) → Module.End ℝ E)
    (s : Fin (m + 1) → Bool) :
    readingPart (m + 1) A s
      = outcomePart (s 0) (A 0) * readingPart m (fun i => A i.succ) (fun i => s i.succ) := rfl

lemma readingPart_comm_of :
    ∀ (m : ℕ) (A : Fin m → Module.End ℝ E) (B : Module.End ℝ E),
      (∀ i, A i * B = B * A i) → ∀ s : Fin m → Bool,
        readingPart m A s * B = B * readingPart m A s := by
  intro m
  induction m with
  | zero => intro A B _ s; simp
  | succ m ih =>
      intro A B hAB s
      have hP : outcomePart (s 0) (A 0) * B = B * outcomePart (s 0) (A 0) :=
        outcomePart_comm (s 0) (hAB 0)
      have hR := ih (fun i => A i.succ) B (fun i => hAB i.succ) (fun i => s i.succ)
      rw [readingPart_succ]
      calc outcomePart (s 0) (A 0) * readingPart m (fun i => A i.succ) (fun i => s i.succ) * B
          = outcomePart (s 0) (A 0)
              * (readingPart m (fun i => A i.succ) (fun i => s i.succ) * B) := mul_assoc _ _ _
        _ = outcomePart (s 0) (A 0)
              * (B * readingPart m (fun i => A i.succ) (fun i => s i.succ)) := by rw [hR]
        _ = outcomePart (s 0) (A 0) * B
              * readingPart m (fun i => A i.succ) (fun i => s i.succ) := (mul_assoc _ _ _).symm
        _ = B * outcomePart (s 0) (A 0)
              * readingPart m (fun i => A i.succ) (fun i => s i.succ) := by rw [hP]
        _ = B * (outcomePart (s 0) (A 0)
              * readingPart m (fun i => A i.succ) (fun i => s i.succ)) := mul_assoc _ _ _

lemma readingPart_isSymmetric :
    ∀ (m : ℕ) (A : Fin m → Module.End ℝ E),
      (∀ i, (A i).IsSymmetric) → (∀ i j, A i * A j = A j * A i) →
      ∀ s : Fin m → Bool, (readingPart m A s).IsSymmetric := by
  intro m
  induction m with
  | zero =>
      intro A _ _ s x y
      simp
  | succ m ih =>
      intro A hsym hcomm s
      have hcross : readingPart m (fun i => A i.succ) (fun i => s i.succ)
          * outcomePart (s 0) (A 0)
          = outcomePart (s 0) (A 0)
            * readingPart m (fun i => A i.succ) (fun i => s i.succ) :=
        readingPart_comm_of m (fun i => A i.succ) (outcomePart (s 0) (A 0))
          (fun i => (outcomePart_comm (s 0) (hcomm 0 i.succ)).symm) (fun i => s i.succ)
      rw [readingPart_succ]
      exact isSymmetric_mul (outcomePart_isSymmetric (s 0) (hsym 0))
        (ih (fun i => A i.succ) (fun i => hsym i.succ)
          (fun i j => hcomm i.succ j.succ) (fun i => s i.succ)) hcross.symm

lemma mul_shuffle (P Q R S : Module.End ℝ E) (h : R * Q = Q * R) :
    P * R * (Q * S) = P * Q * (R * S) := by
  rw [mul_assoc P R (Q * S), ← mul_assoc R Q S, h, mul_assoc Q R S, ← mul_assoc P Q (R * S)]

lemma readingPart_mul_of_ne :
    ∀ (m : ℕ) (A : Fin m → Module.End ℝ E),
      (∀ i, A i * A i = 1) → (∀ i j, A i * A j = A j * A i) →
      ∀ s t : Fin m → Bool, s ≠ t → readingPart m A s * readingPart m A t = 0 := by
  intro m
  induction m with
  | zero =>
      intro A _ _ s t hst
      exact absurd (funext fun i => Fin.elim0 i) hst
  | succ m ih =>
      intro A hinv hcomm s t hst
      have hRsQ : readingPart m (fun i => A i.succ) (fun i => s i.succ)
            * outcomePart (t 0) (A 0)
          = outcomePart (t 0) (A 0)
            * readingPart m (fun i => A i.succ) (fun i => s i.succ) :=
        readingPart_comm_of m (fun i => A i.succ) (outcomePart (t 0) (A 0))
          (fun i => (outcomePart_comm (t 0) (hcomm 0 i.succ)).symm) (fun i => s i.succ)
      rw [readingPart_succ, readingPart_succ,
        mul_shuffle (outcomePart (s 0) (A 0))
          (outcomePart (t 0) (A 0))
          (readingPart m (fun i => A i.succ) (fun i => s i.succ))
          (readingPart m (fun i => A i.succ) (fun i => t i.succ)) hRsQ]
      by_cases h0 : s 0 = t 0
      · have htail : (fun i : Fin m => s i.succ) ≠ (fun i : Fin m => t i.succ) := by
          intro he
          refine hst (funext fun i => ?_)
          refine Fin.cases ?_ ?_ i
          · exact h0
          · intro j; exact congrFun he j
        have hzero := ih (fun i => A i.succ) (fun i => hinv i.succ)
          (fun i j => hcomm i.succ j.succ) (fun i => s i.succ) (fun i => t i.succ) htail
        rw [hzero, mul_zero]
      · rw [outcomePart_mul_ne (hinv 0) h0, zero_mul]

def consEquivBool (m : ℕ) : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) where
  toFun bt := Fin.cons bt.1 bt.2
  invFun s := (s 0, fun i => s i.succ)
  left_inv := by rintro ⟨b, t⟩; simp
  right_inv := by
    intro s
    funext i
    refine Fin.cases ?_ ?_ i <;> simp

lemma readingPart_sum :
    ∀ (m : ℕ) (A : Fin m → Module.End ℝ E),
      ∑ s : Fin m → Bool, readingPart m A s = 1 := by
  intro m
  induction m with
  | zero =>
      intro A
      have hone : ∀ s : Fin 0 → Bool, readingPart 0 A s = 1 := fun _ => rfl
      rw [Finset.sum_congr rfl (fun s _ => hone s), Finset.sum_const, Finset.card_univ]
      have hcard : Fintype.card (Fin 0 → Bool) = 1 := by simp
      rw [hcard, one_smul]
  | succ m ih =>
      intro A
      have hsplit : ∑ s : Fin (m + 1) → Bool, readingPart (m + 1) A s
          = ∑ x : Bool × (Fin m → Bool),
              outcomePart x.1 (A 0) * readingPart m (fun i => A i.succ) x.2 := by
        refine (Equiv.sum_comp (consEquivBool m) (fun s => readingPart (m + 1) A s)).symm.trans ?_
        refine Finset.sum_congr rfl ?_
        rintro ⟨b, t⟩ -
        simp [consEquivBool]
      rw [hsplit, Fintype.sum_prod_type]
      have hinner : ∀ b : Bool,
          (∑ t : Fin m → Bool, outcomePart b (A 0) * readingPart m (fun i => A i.succ) t)
            = outcomePart b (A 0) := by
        intro b
        rw [← Finset.mul_sum, ih (fun i => A i.succ), mul_one]
      rw [Finset.sum_congr rfl (fun b _ => hinner b), Fintype.sum_bool]
      exact outcomePart_add_eq_one (A 0)

theorem readingPart_orthogonal (m : ℕ) (A : Fin m → Module.End ℝ E)
    (hsym : ∀ i, (A i).IsSymmetric) (hinv : ∀ i, A i * A i = 1)
    (hcomm : ∀ i j, A i * A j = A j * A i) (ψ : E) {s t : Fin m → Bool} (hst : s ≠ t) :
    inner ℝ (readingPart m A s ψ) (readingPart m A t ψ) = (0:ℝ) := by
  have hsymS := readingPart_isSymmetric m A hsym hcomm s
  have hzero := readingPart_mul_of_ne m A hinv hcomm s t hst
  have hstep : inner ℝ (readingPart m A s ψ) (readingPart m A t ψ)
      = inner ℝ ψ (readingPart m A s (readingPart m A t ψ)) := hsymS ψ _
  have happ : readingPart m A s (readingPart m A t ψ)
      = (readingPart m A s * readingPart m A t) ψ := rfl
  rw [hstep, happ, hzero]
  simp

theorem sum_readingPart (m : ℕ) (A : Fin m → Module.End ℝ E) (ψ : E) :
    ∑ s : Fin m → Bool, readingPart m A s ψ = ψ := by
  rw [← LinearMap.sum_apply, readingPart_sum m A]
  rfl

theorem count_of_ledger_reading [FiniteDimensional ℝ E] (L : PassLaw E)
    (hrank : 3 ≤ Module.finrank ℝ E) (m : ℕ) (A : Fin m → Module.End ℝ E)
    (hsym : ∀ i, (A i).IsSymmetric) (hinv : ∀ i, A i * A i = 1)
    (hcomm : ∀ i j, A i * A j = A j * A i) (ψ : E) (hψ : ‖ψ‖ = 1) :
    (∀ s : Fin m → Bool, L.count (readingPart m A s ψ) = ‖readingPart m A s ψ‖ ^ 2)
      ∧ ∑ s : Fin m → Bool, L.count (readingPart m A s ψ) = 1 := by
  refine L.count_of_reading hrank (v := fun s => readingPart m A s ψ)
    (fun s t hst => readingPart_orthogonal m A hsym hinv hcomm ψ hst) ?_
  rw [sum_readingPart]
  exact hψ

lemma end_mul_apply (S T : Module.End ℝ E) (x : E) : (S * T) x = S (T x) := rfl

lemma end_one_apply (x : E) : (1 : Module.End ℝ E) x = x := rfl

section Ledger

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def matrixAct (M : ι → ι → ℝ) : Module.End ℝ (EuclideanSpace ℝ ι) where
  toFun ψ := WithLp.toLp 2 (fun p : ι => ∑ q : ι, M p q * ψ q)
  map_add' ψ φ := by
    ext p
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext p
    simp [Finset.mul_sum, mul_left_comm]

@[simp] lemma matrixAct_apply (M : ι → ι → ℝ) (ψ : EuclideanSpace ℝ ι) (p : ι) :
    (matrixAct M ψ) p = ∑ q : ι, M p q * ψ q := rfl

lemma matrixAct_isSymmetric {M : ι → ι → ℝ} (hM : ∀ p q, M p q = M q p) :
    (matrixAct M).IsSymmetric := by
  intro x y
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matrixAct_apply,
    Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hM b a]
  ring

lemma matrixAct_mul_self {M : ι → ι → ℝ}
    (hM : ∀ p r, (∑ q : ι, M p q * M q r) = if p = r then 1 else 0) :
    matrixAct M * matrixAct M = 1 := by
  classical
  refine LinearMap.ext fun ψ => ?_
  ext p
  rw [end_mul_apply, end_one_apply]
  simp only [matrixAct_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hrow : ∀ r : ι, (∑ q : ι, M p q * (M q r * ψ r)) = (if p = r then 1 else 0) * ψ r := by
    intro r
    have h1 : ∀ q : ι, M p q * (M q r * ψ r) = (M p q * M q r) * ψ r :=
      fun q => (mul_assoc _ _ _).symm
    rw [Finset.sum_congr rfl (fun q _ => h1 q), ← Finset.sum_mul, hM p r]
  rw [Finset.sum_congr rfl (fun r _ => hrow r)]
  simp

lemma matrixAct_comm {M N : ι → ι → ℝ}
    (h : ∀ p r, (∑ q : ι, M p q * N q r) = ∑ q : ι, N p q * M q r) :
    matrixAct M * matrixAct N = matrixAct N * matrixAct M := by
  refine LinearMap.ext fun ψ => ?_
  ext p
  rw [end_mul_apply, end_mul_apply]
  simp only [matrixAct_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hL : ∀ q : ι, M p q * (N q r * ψ r) = (M p q * N q r) * ψ r :=
    fun q => (mul_assoc _ _ _).symm
  have hR : ∀ q : ι, N p q * (M q r * ψ r) = (N p q * M q r) * ψ r :=
    fun q => (mul_assoc _ _ _).symm
  rw [Finset.sum_congr rfl (fun q _ => hL q), Finset.sum_congr rfl (fun q _ => hR q),
    ← Finset.sum_mul, ← Finset.sum_mul, h p r]

theorem count_of_matrix_reading (L : PassLaw (EuclideanSpace ℝ ι))
    (hcard : 3 ≤ Fintype.card ι) (m : ℕ) (M : Fin m → ι → ι → ℝ)
    (hsymm : ∀ i p q, M i p q = M i q p)
    (hinvol : ∀ i p r, (∑ q : ι, M i p q * M i q r) = if p = r then 1 else 0)
    (hcomm : ∀ i j p r, (∑ q : ι, M i p q * M j q r) = ∑ q : ι, M j p q * M i q r)
    (ψ : EuclideanSpace ℝ ι) (hψ : ‖ψ‖ = 1) :
    (∀ s : Fin m → Bool, L.count (readingPart m (fun i => matrixAct (M i)) s ψ)
        = ‖readingPart m (fun i => matrixAct (M i)) s ψ‖ ^ 2)
      ∧ ∑ s : Fin m → Bool, L.count (readingPart m (fun i => matrixAct (M i)) s ψ) = 1 := by
  have hrank : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ ι) := by
    rw [finrank_euclideanSpace]; exact hcard
  exact count_of_ledger_reading L hrank m (fun i => matrixAct (M i))
    (fun i => matrixAct_isSymmetric (hsymm i)) (fun i => matrixAct_mul_self (hinvol i))
    (fun i j => matrixAct_comm (hcomm i j)) ψ hψ

noncomputable def diagAct (f : ι → Bool) : Module.End ℝ (EuclideanSpace ℝ ι) where
  toFun ψ := WithLp.toLp 2 (fun p : ι => sgnR (f p) * ψ p)
  map_add' ψ φ := by ext p; simp [mul_add]
  map_smul' c ψ := by ext p; simp [mul_left_comm]

@[simp] lemma diagAct_apply (f : ι → Bool) (ψ : EuclideanSpace ℝ ι) (p : ι) :
    (diagAct f ψ) p = sgnR (f p) * ψ p := rfl

lemma diagAct_isSymmetric (f : ι → Bool) : (diagAct f).IsSymmetric := by
  intro x y
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, diagAct_apply]
  exact Finset.sum_congr rfl (fun p _ => by ring)

lemma diagAct_mul_self (f : ι → Bool) : diagAct f * diagAct f = 1 := by
  refine LinearMap.ext fun ψ => ?_
  ext p
  rw [end_mul_apply, diagAct_apply, diagAct_apply, ← mul_assoc, sgnR_mul_self, one_mul,
    end_one_apply]

lemma diagAct_comm (f g : ι → Bool) : diagAct f * diagAct g = diagAct g * diagAct f := by
  refine LinearMap.ext fun ψ => ?_
  ext p
  rw [end_mul_apply, end_mul_apply, diagAct_apply, diagAct_apply, diagAct_apply, diagAct_apply]
  ring

lemma readingPart_diagAct_apply :
    ∀ (m : ℕ) (f : Fin m → ι → Bool) (s : Fin m → Bool) (ψ : EuclideanSpace ℝ ι) (p : ι),
      (readingPart m (fun i => diagAct (f i)) s ψ) p
        = if (fun i => f i p) = s then ψ p else 0 := by
  intro m
  induction m with
  | zero =>
      intro f s ψ p
      have hs : (fun i : Fin 0 => f i p) = s := funext fun i => Fin.elim0 i
      rw [if_pos hs]
      rfl
  | succ m ih =>
      intro f s ψ p
      have hiff : ((fun i => f i p) = s)
          ↔ (f 0 p = s 0 ∧ (fun i : Fin m => f i.succ p) = (fun i : Fin m => s i.succ)) := by
        constructor
        · intro h
          exact ⟨congrFun h 0, funext fun i => congrFun h i.succ⟩
        · rintro ⟨h0, ht⟩
          funext i
          refine Fin.cases ?_ ?_ i
          · exact h0
          · intro j; exact congrFun ht j
      have hstep : (readingPart (m + 1) (fun i => diagAct (f i)) s ψ) p
          = (2:ℝ)⁻¹ * ((readingPart m (fun i => diagAct (f i.succ)) (fun i => s i.succ) ψ) p
              + sgnR (s 0) * (sgnR (f 0 p)
                * (readingPart m (fun i => diagAct (f i.succ)) (fun i => s i.succ) ψ) p)) := by
        rw [readingPart_succ, end_mul_apply, outcomePart_apply]
        simp
        ring
      rw [hstep, ih (fun i => f i.succ) (fun i => s i.succ) ψ p]
      by_cases h0 : f 0 p = s 0
      · have hsg : sgnR (s 0) * sgnR (f 0 p) = 1 := by rw [h0, sgnR_mul_self]
        by_cases ht : (fun i : Fin m => f i.succ p) = (fun i : Fin m => s i.succ)
        · rw [if_pos ht, if_pos (hiff.mpr ⟨h0, ht⟩), ← mul_assoc, hsg, one_mul]
          ring
        · rw [if_neg ht, if_neg (fun h => ht (hiff.mp h).2)]
          ring
      · have hsg : sgnR (s 0) * sgnR (f 0 p) = -1 := by
          rw [sgnR_of_ne (fun h => h0 h.symm), mul_neg, sgnR_mul_self]
        rw [if_neg (fun h => h0 (hiff.mp h).1), ← mul_assoc, hsg]
        ring

theorem readingPart_diagAct (m : ℕ) (f : Fin m → ι → Bool) (s : Fin m → Bool)
    (ψ : EuclideanSpace ℝ ι) :
    readingPart m (fun i => diagAct (f i)) s ψ = blockPart (fun p i => f i p) s ψ := by
  ext p
  rw [readingPart_diagAct_apply, blockPart_apply]

theorem count_of_pure_readings (L : PassLaw (EuclideanSpace ℝ ι))
    (hcard : 3 ≤ Fintype.card ι) (m : ℕ) (f : Fin m → ι → Bool)
    (ψ : EuclideanSpace ℝ ι) (hψ : ‖ψ‖ = 1) :
    (∀ s : Fin m → Bool, L.count (readingPart m (fun i => diagAct (f i)) s ψ)
        = ∑ p ∈ Finset.univ.filter (fun p => (fun i => f i p) = s), (ψ p) ^ 2)
      ∧ ∑ s : Fin m → Bool, L.count (readingPart m (fun i => diagAct (f i)) s ψ) = 1 := by
  classical
  have hrank : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ ι) := by
    rw [finrank_euclideanSpace]; exact hcard
  obtain ⟨hsq, htot⟩ :=
    count_of_ledger_reading L hrank m (fun i => diagAct (f i))
      (fun i => diagAct_isSymmetric (f i)) (fun i => diagAct_mul_self (f i))
      (fun i j => diagAct_comm (f i) (f j)) ψ hψ
  refine ⟨fun s => ?_, htot⟩
  rw [hsq s, readingPart_diagAct m f s ψ, sq_norm_blockPart (fun p i => f i p) ψ s]

end Ledger

def bitRead (d : ℕ) : Fin d → Pattern d → Bool := fun i p => p i

theorem count_of_complete_cube_reading {d : ℕ} (hd : 2 ≤ d)
    (L : PassLaw (EuclideanSpace ℝ (Pattern d))) (ψ : EuclideanSpace ℝ (Pattern d))
    (hψ : ‖ψ‖ = 1) :
    (∀ s : Pattern d, L.count (readingPart d (fun i => diagAct (bitRead d i)) s ψ)
        = (ψ s) ^ 2)
      ∧ ∑ s : Pattern d, L.count (readingPart d (fun i => diagAct (bitRead d i)) s ψ) = 1 := by
  classical
  have hcardP : Fintype.card (Pattern d) = 2 ^ d := by simp [Pattern]
  have h4 : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have hcard : 3 ≤ Fintype.card (Pattern d) := by rw [hcardP]; omega
  obtain ⟨hsq, htot⟩ :=
    count_of_pure_readings L hcard d (bitRead d) ψ hψ
  refine ⟨fun s => ?_, htot⟩
  have hfilter : (Finset.univ.filter (fun p : Pattern d => (fun i => bitRead d i p) = s))
      = {s} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => h, fun h => h⟩
  rw [hsq s, hfilter, Finset.sum_singleton]

noncomputable def evenCube : EuclideanSpace ℝ (Pattern 2) :=
  WithLp.toLp 2 (fun _ : Pattern 2 => (1/2 : ℝ))

lemma evenCube_apply (p : Pattern 2) : evenCube p = (1/2 : ℝ) := rfl

lemma evenCube_norm : ‖evenCube‖ = 1 := by
  have hcard : Fintype.card (Pattern 2) = 4 := by simp [Pattern]
  have hsq : ‖evenCube‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, evenCube_apply]
    rw [Finset.sum_const, Finset.card_univ, hcard]
    norm_num
  have hnn : 0 ≤ ‖evenCube‖ := norm_nonneg _
  nlinarith

theorem count_evenCube (L : PassLaw (EuclideanSpace ℝ (Pattern 2))) :
    (∀ s : Pattern 2, L.count (readingPart 2 (fun i => diagAct (bitRead 2 i)) s evenCube)
        = 1/4)
      ∧ ∑ s : Pattern 2,
          L.count (readingPart 2 (fun i => diagAct (bitRead 2 i)) s evenCube) = 1 := by
  obtain ⟨hsq, htot⟩ :=
    count_of_complete_cube_reading (d := 2) (by norm_num) L evenCube evenCube_norm
  refine ⟨fun s => ?_, htot⟩
  rw [hsq s, evenCube_apply]
  norm_num

noncomputable def permAct {ι : Type*} [Fintype ι] (σ : ι → ι) :
    Module.End ℝ (EuclideanSpace ℝ ι) where
  toFun ψ := WithLp.toLp 2 (fun p : ι => ψ (σ p))
  map_add' ψ φ := by ext p; simp
  map_smul' c ψ := by ext p; simp

@[simp] lemma permAct_apply {ι : Type*} [Fintype ι] (σ : ι → ι)
    (ψ : EuclideanSpace ℝ ι) (p : ι) : (permAct σ ψ) p = ψ (σ p) := rfl

lemma permAct_mul_self {ι : Type*} [Fintype ι] {σ : ι → ι} (hσ : ∀ p, σ (σ p) = p) :
    permAct σ * permAct σ = 1 := by
  refine LinearMap.ext fun ψ => ?_
  ext p
  rw [end_mul_apply, permAct_apply, permAct_apply, hσ, end_one_apply]

lemma permAct_isSymmetric {ι : Type*} [Fintype ι] {σ : ι → ι} (hσ : ∀ p, σ (σ p) = p) :
    (permAct σ).IsSymmetric := by
  intro x y
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, permAct_apply]
  rw [← Equiv.sum_comp (Function.Involutive.toPerm σ hσ) (fun p => y p * x (σ p))]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [hσ]

def swap01 : Fin 3 → Fin 3 := fun p => if p = 0 then 1 else if p = 1 then 0 else p

lemma swap01_involutive : ∀ p, swap01 (swap01 p) = p := by decide

def readFirst : Fin 3 → Bool := fun p => p = 0

noncomputable def decoyActs : Fin 2 → Module.End ℝ (EuclideanSpace ℝ (Fin 3)) :=
  ![diagAct readFirst, permAct swap01]

noncomputable def decoyState : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1:ℝ)

@[simp] lemma decoyState_apply (p : Fin 3) : decoyState p = if p = 0 then (1:ℝ) else 0 := by
  simp [decoyState, EuclideanSpace.single_apply]

lemma decoyState_norm : ‖decoyState‖ = 1 := by
  simp [decoyState]

lemma decoyActs_isSymmetric : ∀ i, (decoyActs i).IsSymmetric := by
  intro i
  fin_cases i
  · exact diagAct_isSymmetric readFirst
  · exact permAct_isSymmetric swap01_involutive

lemma decoyActs_mul_self : ∀ i, decoyActs i * decoyActs i = 1 := by
  intro i
  fin_cases i
  · exact diagAct_mul_self readFirst
  · exact permAct_mul_self swap01_involutive

theorem decoyActs_not_comm : ¬ (∀ i j, decoyActs i * decoyActs j = decoyActs j * decoyActs i) := by
  intro h
  have h01 := congrArg (fun M : Module.End ℝ (EuclideanSpace ℝ (Fin 3)) => (M decoyState) 1)
    (h 0 1)
  simp [decoyActs, readFirst, swap01, sgnR] at h01
  exact absurd h01 (by norm_num)

lemma decoy_part_eq (s : Fin 2 → Bool) (h0 : s 0 = true) :
    readingPart 2 decoyActs s decoyState = (2:ℝ)⁻¹ • decoyState := by
  ext p
  rw [readingPart_succ, end_mul_apply, outcomePart_apply, readingPart_succ, end_mul_apply,
    outcomePart_apply, readingPart_zero, end_one_apply]
  cases hs1 : s 1 <;> fin_cases p <;>
    simp [decoyActs, readFirst, swap01, h0, hs1, sgnR] <;> norm_num

theorem decoy_not_orthogonal :
    (∀ i, (decoyActs i).IsSymmetric)
      ∧ (∀ i, decoyActs i * decoyActs i = 1)
      ∧ ¬ (∀ i j, decoyActs i * decoyActs j = decoyActs j * decoyActs i)
      ∧ inner ℝ (readingPart 2 decoyActs ![true, true] decoyState)
          (readingPart 2 decoyActs ![true, false] decoyState) = (1/4 : ℝ) := by
  refine ⟨decoyActs_isSymmetric, decoyActs_mul_self, decoyActs_not_comm, ?_⟩
  rw [decoy_part_eq ![true, true] rfl, decoy_part_eq ![true, false] rfl,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, decoyState_norm]
  norm_num

noncomputable def stretchActs : Fin 1 → Module.End ℝ E := fun _ => (2:ℝ) • 1

lemma stretchActs_isSymmetric : ∀ i, (stretchActs (E := E) i).IsSymmetric := by
  intro i x y
  show inner ℝ ((2:ℝ) • x) y = inner ℝ x ((2:ℝ) • y)
  rw [real_inner_smul_left, real_inner_smul_right]

lemma stretchActs_comm :
    ∀ i j, stretchActs (E := E) i * stretchActs (E := E) j
      = stretchActs (E := E) j * stretchActs (E := E) i := by
  intro i j
  simp [stretchActs]

lemma stretchActs_part (s : Fin 1 → Bool) (ψ : E) :
    readingPart 1 (stretchActs (E := E)) s ψ
      = ((2:ℝ)⁻¹ * (1 + 2 * sgnR (s 0))) • ψ := by
  rw [readingPart_succ, end_mul_apply, readingPart_zero, end_one_apply, outcomePart_apply]
  show (2:ℝ)⁻¹ • (ψ + sgnR (s 0) • ((2:ℝ) • ψ)) = _
  have hsum : ψ + (sgnR (s 0) * 2) • ψ = (1 + sgnR (s 0) * 2) • ψ := by
    rw [add_smul, one_smul]
  rw [smul_smul, hsum, smul_smul]
  congr 1
  ring

theorem decoy_not_involutive (ψ : E) (hψ : ‖ψ‖ = 1) :
    (∀ i, (stretchActs (E := E) i).IsSymmetric)
      ∧ (∀ i j, stretchActs (E := E) i * stretchActs (E := E) j
          = stretchActs (E := E) j * stretchActs (E := E) i)
      ∧ ¬ (∀ i, stretchActs (E := E) i * stretchActs (E := E) i = 1)
      ∧ (∑ s : Fin 1 → Bool, readingPart 1 (stretchActs (E := E)) s ψ = ψ)
      ∧ inner ℝ (readingPart 1 (stretchActs (E := E)) ![true] ψ)
          (readingPart 1 (stretchActs (E := E)) ![false] ψ) = (-3/4 : ℝ) := by
  refine ⟨stretchActs_isSymmetric, stretchActs_comm, ?_, sum_readingPart 1 _ ψ, ?_⟩
  · intro h
    have hc := LinearMap.congr_fun (h 0) ψ
    rw [end_one_apply] at hc
    have hleft : (stretchActs (E := E) 0 * stretchActs (E := E) 0) ψ = (4:ℝ) • ψ := by
      show (2:ℝ) • ((2:ℝ) • ψ) = (4:ℝ) • ψ
      rw [smul_smul]
      norm_num
    rw [hleft] at hc
    have hn : ‖(4:ℝ) • ψ‖ = 4 := by
      rw [norm_smul, hψ]
      norm_num
    rw [hc, hψ] at hn
    norm_num at hn
  · rw [stretchActs_part, stretchActs_part, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hψ]
    norm_num [sgnR]

end ReadingIsOrthogonal
end Foundation
end RecognitionPhysics.Derivation

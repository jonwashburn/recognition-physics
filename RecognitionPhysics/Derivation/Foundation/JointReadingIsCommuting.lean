import Mathlib
import RecognitionPhysics.Derivation.Foundation.ReadingIsOrthogonal

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace JointReadingIsCommuting

open scoped BigOperators
open RecognitionPhysics.Derivation.Foundation.BornLawFromThePass
open RecognitionPhysics.Derivation.Foundation.ReadingIsOrthogonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def AdmitsJointReading (m : ℕ) (A : Fin m → Module.End ℝ E) : Prop :=
  (∀ (ψ : E) (s t : Fin m → Bool), s ≠ t →
      inner ℝ (readingPart m A s ψ) (readingPart m A t ψ) = (0:ℝ))
    ∧ (∀ ψ : E, ∑ s : Fin m → Bool, readingPart m A s ψ = ψ)

theorem readingPart_always_sums (m : ℕ) (A : Fin m → Module.End ℝ E) (ψ : E) :
    ∑ s : Fin m → Bool, readingPart m A s ψ = ψ :=
  sum_readingPart m A ψ

theorem admitsJointReading_of_comm (m : ℕ) (A : Fin m → Module.End ℝ E)
    (hsym : ∀ i, (A i).IsSymmetric) (hinv : ∀ i, A i * A i = 1)
    (hcomm : ∀ i j, A i * A j = A j * A i) :
    AdmitsJointReading m A :=
  ⟨fun ψ _ _ hst => readingPart_orthogonal m A hsym hinv hcomm ψ hst,
    readingPart_always_sums m A⟩

lemma outcomePart_idem {A : Module.End ℝ E} (hA : A * A = 1) (b : Bool) :
    outcomePart b A * outcomePart b A = outcomePart b A := by
  have hsum : outcomePart true A + outcomePart false A = 1 := outcomePart_add_eq_one A
  cases b with
  | false =>
      have hz : outcomePart false A * outcomePart true A = 0 :=
        outcomePart_mul_ne hA (by simp)
      have hkey : outcomePart false A * (outcomePart true A + outcomePart false A)
          = outcomePart false A := by rw [hsum, mul_one]
      rw [mul_add, hz, zero_add] at hkey
      exact hkey
  | true =>
      have hz : outcomePart true A * outcomePart false A = 0 :=
        outcomePart_mul_ne hA (by simp)
      have hkey : outcomePart true A * (outcomePart true A + outcomePart false A)
          = outcomePart true A := by rw [hsum, mul_one]
      rw [mul_add, hz, add_zero] at hkey
      exact hkey

lemma outcomePart_signedSum (A : Module.End ℝ E) :
    sgnR true • outcomePart true A + sgnR false • outcomePart false A = A := by
  simp only [outcomePart, sgnR_true, sgnR_false, one_smul, neg_smul]
  module

lemma readingPart_idem (m : ℕ) (A : Fin m → Module.End ℝ E)
    (hinv : ∀ i, A i * A i = 1) (hcomm : ∀ i j, A i * A j = A j * A i)
    (s : Fin m → Bool) :
    readingPart m A s * readingPart m A s = readingPart m A s := by
  have hone : (∑ t : Fin m → Bool, readingPart m A t) = 1 := readingPart_sum m A
  have hkey : readingPart m A s = readingPart m A s * readingPart m A s := by
    calc readingPart m A s
        = readingPart m A s * 1 := (mul_one _).symm
      _ = readingPart m A s * ∑ t : Fin m → Bool, readingPart m A t := by rw [hone]
      _ = ∑ t : Fin m → Bool, readingPart m A s * readingPart m A t := by
            rw [Finset.mul_sum]
      _ = readingPart m A s * readingPart m A s := by
            refine Finset.sum_eq_single s
              (fun t _ ht => readingPart_mul_of_ne m A hinv hcomm s t (Ne.symm ht)) ?_
            intro hnm
            exact absurd (Finset.mem_univ s) hnm
  exact hkey.symm

lemma readingPart_cons (m : ℕ) (A : Fin (m + 1) → Module.End ℝ E) (b : Bool)
    (t : Fin m → Bool) :
    readingPart (m + 1) A (Fin.cons b t)
      = outcomePart b (A 0) * readingPart m (fun i => A i.succ) t := by
  have h0 : (Fin.cons b t : Fin (m + 1) → Bool) 0 = b := by simp
  have h1 : (fun i : Fin m => (Fin.cons b t : Fin (m + 1) → Bool) i.succ) = t := by
    funext i
    simp
  rw [readingPart_succ, h0, h1]

lemma cons_ne_cons {m : ℕ} (b : Bool) {u v : Fin m → Bool} (huv : u ≠ v) :
    (Fin.cons b u : Fin (m + 1) → Bool) ≠ Fin.cons b v := by
  intro hcv
  refine huv (funext fun i => ?_)
  have hi := congrFun hcv i.succ
  simpa using hi

lemma readingPart_signedSum :
    ∀ (m : ℕ) (A : Fin m → Module.End ℝ E) (i : Fin m),
      ∑ s : Fin m → Bool, sgnR (s i) • readingPart m A s = A i := by
  intro m
  induction m with
  | zero =>
      intro A i
      exact Fin.elim0 i
  | succ m ih =>
      intro A i
      have hsplit : ∀ f : (Fin (m + 1) → Bool) → Module.End ℝ E,
          ∑ s : Fin (m + 1) → Bool, f s
            = ∑ x : Bool × (Fin m → Bool), f (Fin.cons x.1 x.2) :=
        fun f => (Equiv.sum_comp (consEquivBool m) f).symm
      refine Fin.cases ?_ ?_ i
      · rw [hsplit (fun s => sgnR (s 0) • readingPart (m + 1) A s)]
        have hterm : ∀ x : Bool × (Fin m → Bool),
            sgnR ((Fin.cons x.1 x.2 : Fin (m + 1) → Bool) 0)
                • readingPart (m + 1) A (Fin.cons x.1 x.2)
              = sgnR x.1 • (outcomePart x.1 (A 0)
                  * readingPart m (fun j => A j.succ) x.2) := by
          rintro ⟨b, t⟩
          rw [readingPart_cons]
          simp
        rw [Finset.sum_congr rfl (fun x _ => hterm x), Fintype.sum_prod_type]
        have hinner : ∀ b : Bool,
            (∑ t : Fin m → Bool,
                sgnR b • (outcomePart b (A 0) * readingPart m (fun j => A j.succ) t))
              = sgnR b • outcomePart b (A 0) := by
          intro b
          rw [← Finset.smul_sum, ← Finset.mul_sum, readingPart_sum m (fun j => A j.succ),
            mul_one]
        rw [Finset.sum_congr rfl (fun b _ => hinner b), Fintype.sum_bool]
        exact outcomePart_signedSum (A 0)
      · intro j
        rw [hsplit (fun s => sgnR (s j.succ) • readingPart (m + 1) A s)]
        have hterm : ∀ x : Bool × (Fin m → Bool),
            sgnR ((Fin.cons x.1 x.2 : Fin (m + 1) → Bool) j.succ)
                • readingPart (m + 1) A (Fin.cons x.1 x.2)
              = outcomePart x.1 (A 0)
                  * (sgnR (x.2 j) • readingPart m (fun k => A k.succ) x.2) := by
          rintro ⟨b, t⟩
          rw [readingPart_cons]
          simp
        rw [Finset.sum_congr rfl (fun x _ => hterm x), Fintype.sum_prod_type]
        have hinner : ∀ b : Bool,
            (∑ t : Fin m → Bool,
                outcomePart b (A 0) * (sgnR (t j) • readingPart m (fun k => A k.succ) t))
              = outcomePart b (A 0) * A j.succ := by
          intro b
          rw [← Finset.mul_sum, ih (fun k => A k.succ) j]
        rw [Finset.sum_congr rfl (fun b _ => hinner b), Fintype.sum_bool, ← add_mul,
          outcomePart_add_eq_one, one_mul]

theorem admitsJointReading_tail (m : ℕ) (A : Fin (m + 1) → Module.End ℝ E)
    (hsym0 : (A 0).IsSymmetric) (hinv0 : A 0 * A 0 = 1)
    (h : AdmitsJointReading (m + 1) A) :
    AdmitsJointReading m (fun i => A i.succ) := by
  refine ⟨fun ψ u v huv => ?_, readingPart_always_sums m _⟩
  have hb : ∀ b : Bool,
      inner ℝ (readingPart m (fun i => A i.succ) u ψ)
          (outcomePart b (A 0) (readingPart m (fun i => A i.succ) v ψ)) = (0:ℝ) := by
    intro b
    have hfull := h.1 ψ (Fin.cons b u) (Fin.cons b v) (cons_ne_cons b huv)
    rw [readingPart_cons, readingPart_cons, end_mul_apply, end_mul_apply] at hfull
    have hstep : inner ℝ
          (outcomePart b (A 0) (readingPart m (fun i => A i.succ) u ψ))
          (outcomePart b (A 0) (readingPart m (fun i => A i.succ) v ψ))
        = inner ℝ (readingPart m (fun i => A i.succ) u ψ)
          (outcomePart b (A 0) (outcomePart b (A 0)
            (readingPart m (fun i => A i.succ) v ψ))) :=
      outcomePart_isSymmetric b hsym0 _ _
    have hidem : outcomePart b (A 0) (outcomePart b (A 0)
        (readingPart m (fun i => A i.succ) v ψ))
        = outcomePart b (A 0) (readingPart m (fun i => A i.succ) v ψ) := by
      have := LinearMap.congr_fun (outcomePart_idem hinv0 b)
        (readingPart m (fun i => A i.succ) v ψ)
      rwa [end_mul_apply] at this
    rw [hstep, hidem] at hfull
    exact hfull
  have hsum : (outcomePart true (A 0) + outcomePart false (A 0))
      (readingPart m (fun i => A i.succ) v ψ)
      = readingPart m (fun i => A i.succ) v ψ := by
    rw [outcomePart_add_eq_one]
    rfl
  calc inner ℝ (readingPart m (fun i => A i.succ) u ψ)
        (readingPart m (fun i => A i.succ) v ψ)
      = inner ℝ (readingPart m (fun i => A i.succ) u ψ)
          ((outcomePart true (A 0) + outcomePart false (A 0))
            (readingPart m (fun i => A i.succ) v ψ)) := by rw [hsum]
    _ = inner ℝ (readingPart m (fun i => A i.succ) u ψ)
            (outcomePart true (A 0) (readingPart m (fun i => A i.succ) v ψ))
          + inner ℝ (readingPart m (fun i => A i.succ) u ψ)
            (outcomePart false (A 0) (readingPart m (fun i => A i.succ) v ψ)) := by
          rw [LinearMap.add_apply, inner_add_right]
    _ = (0:ℝ) := by rw [hb true, hb false]; ring

theorem head_annihilates (m : ℕ) (A : Fin (m + 1) → Module.End ℝ E)
    (hsym : ∀ i, (A i).IsSymmetric) (hinv : ∀ i, A i * A i = 1)
    (htail : ∀ i j : Fin m, A i.succ * A j.succ = A j.succ * A i.succ)
    (h : AdmitsJointReading (m + 1) A) {u v : Fin m → Bool} (huv : u ≠ v) :
    readingPart m (fun i => A i.succ) u * A 0 * readingPart m (fun i => A i.succ) v = 0 := by
  have hsymT : ∀ i : Fin m, (A i.succ).IsSymmetric := fun i => hsym i.succ
  have hinvT : ∀ i : Fin m, A i.succ * A i.succ = 1 := fun i => hinv i.succ
  have hsymR : ∀ w : Fin m → Bool, (readingPart m (fun i => A i.succ) w).IsSymmetric :=
    fun w => readingPart_isSymmetric m (fun i => A i.succ) hsymT htail w

  have hquad : ∀ ψ : E,
      inner ℝ (readingPart m (fun i => A i.succ) u ψ)
        (A 0 (readingPart m (fun i => A i.succ) v ψ)) = (0:ℝ) := by
    intro ψ
    have horth : inner ℝ (readingPart m (fun i => A i.succ) u ψ)
        (readingPart m (fun i => A i.succ) v ψ) = (0:ℝ) :=
      readingPart_orthogonal m (fun i => A i.succ) hsymT hinvT htail ψ huv
    have hfull := h.1 ψ (Fin.cons true u) (Fin.cons true v) (cons_ne_cons true huv)
    rw [readingPart_cons, readingPart_cons, end_mul_apply, end_mul_apply] at hfull
    have hstep : inner ℝ
          (outcomePart true (A 0) (readingPart m (fun i => A i.succ) u ψ))
          (outcomePart true (A 0) (readingPart m (fun i => A i.succ) v ψ))
        = inner ℝ (readingPart m (fun i => A i.succ) u ψ)
          (outcomePart true (A 0) (outcomePart true (A 0)
            (readingPart m (fun i => A i.succ) v ψ))) :=
      outcomePart_isSymmetric true (hsym 0) _ _
    have hidem : outcomePart true (A 0) (outcomePart true (A 0)
        (readingPart m (fun i => A i.succ) v ψ))
        = outcomePart true (A 0) (readingPart m (fun i => A i.succ) v ψ) := by
      have := LinearMap.congr_fun (outcomePart_idem (hinv 0) true)
        (readingPart m (fun i => A i.succ) v ψ)
      rwa [end_mul_apply] at this
    rw [hstep, hidem, outcomePart_apply, sgnR_true, one_smul, real_inner_smul_right,
      inner_add_right, horth, zero_add] at hfull
    have h2 : ((2:ℝ)⁻¹) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp hfull).resolve_left h2

  have hpol : ∀ x y : E,
      inner ℝ (readingPart m (fun i => A i.succ) u x)
          (A 0 (readingPart m (fun i => A i.succ) v y))
        + inner ℝ (readingPart m (fun i => A i.succ) u y)
          (A 0 (readingPart m (fun i => A i.succ) v x)) = (0:ℝ) := by
    intro x y
    have hxy := hquad (x + y)
    simp only [map_add, inner_add_left, inner_add_right] at hxy
    have hx := hquad x
    have hy := hquad y
    linarith

  have hcross : ∀ x z : E,
      inner ℝ (readingPart m (fun i => A i.succ) u z)
        (A 0 (readingPart m (fun i => A i.succ) v x)) = (0:ℝ) := by
    intro x z
    have hvu : readingPart m (fun i => A i.succ) v
        * readingPart m (fun i => A i.succ) u = 0 :=
      readingPart_mul_of_ne m (fun i => A i.succ) hinvT htail v u (Ne.symm huv)
    have huu : readingPart m (fun i => A i.succ) u
        * readingPart m (fun i => A i.succ) u = readingPart m (fun i => A i.succ) u :=
      readingPart_idem m (fun i => A i.succ) hinvT htail u
    have h1 : readingPart m (fun i => A i.succ) v
        (readingPart m (fun i => A i.succ) u z) = 0 := by
      have := LinearMap.congr_fun hvu z
      rwa [end_mul_apply] at this
    have h2 : readingPart m (fun i => A i.succ) u
        (readingPart m (fun i => A i.succ) u z)
        = readingPart m (fun i => A i.succ) u z := by
      have := LinearMap.congr_fun huu z
      rwa [end_mul_apply] at this
    have hp := hpol x (readingPart m (fun i => A i.succ) u z)
    rw [h1, h2, map_zero, inner_zero_right, zero_add] at hp
    exact hp

  refine LinearMap.ext fun x => ?_
  have hzero : inner ℝ
      ((readingPart m (fun i => A i.succ) u * A 0 * readingPart m (fun i => A i.succ) v) x)
      ((readingPart m (fun i => A i.succ) u * A 0
        * readingPart m (fun i => A i.succ) v) x) = (0:ℝ) := by
    set y := (readingPart m (fun i => A i.succ) u * A 0
      * readingPart m (fun i => A i.succ) v) x with hy
    have hyeq : y = readingPart m (fun i => A i.succ) u
        (A 0 (readingPart m (fun i => A i.succ) v x)) := by
      rw [hy, end_mul_apply, end_mul_apply]
    rw [hyeq, ← hsymR u]
    exact hcross x y
  have := inner_self_eq_zero (𝕜 := ℝ).mp hzero
  simpa using this

theorem head_comm_tail (m : ℕ) (A : Fin (m + 1) → Module.End ℝ E)
    (hsym : ∀ i, (A i).IsSymmetric) (hinv : ∀ i, A i * A i = 1)
    (htail : ∀ i j : Fin m, A i.succ * A j.succ = A j.succ * A i.succ)
    (h : AdmitsJointReading (m + 1) A) (w : Fin m → Bool) :
    A 0 * readingPart m (fun i => A i.succ) w
      = readingPart m (fun i => A i.succ) w * A 0 := by
  have hone : (∑ t : Fin m → Bool, readingPart m (fun i => A i.succ) t) = 1 :=
    readingPart_sum m (fun i => A i.succ)
  have hleft : readingPart m (fun i => A i.succ) w * A 0
      = readingPart m (fun i => A i.succ) w * A 0 * readingPart m (fun i => A i.succ) w := by
    conv_lhs => rw [← mul_one (readingPart m (fun i => A i.succ) w * A 0), ← hone]
    rw [Finset.mul_sum]
    refine Finset.sum_eq_single w (fun t _ ht => ?_) ?_
    · exact head_annihilates m A hsym hinv htail h (Ne.symm ht)
    · intro hnm
      exact absurd (Finset.mem_univ w) hnm
  have hright : A 0 * readingPart m (fun i => A i.succ) w
      = readingPart m (fun i => A i.succ) w * A 0 * readingPart m (fun i => A i.succ) w := by
    conv_lhs => rw [← one_mul (A 0 * readingPart m (fun i => A i.succ) w), ← hone]
    rw [Finset.sum_mul]
    refine Finset.sum_eq_single w (fun t _ ht => ?_) ?_
    · rw [← mul_assoc]
      exact head_annihilates m A hsym hinv htail h ht
    · intro hnm
      exact absurd (Finset.mem_univ w) hnm
  exact hright.trans hleft.symm

theorem comm_of_admitsJointReading :
    ∀ (m : ℕ) (A : Fin m → Module.End ℝ E),
      (∀ i, (A i).IsSymmetric) → (∀ i, A i * A i = 1) → AdmitsJointReading m A →
      ∀ i j, A i * A j = A j * A i := by
  intro m
  induction m with
  | zero =>
      intro A _ _ _ i
      exact Fin.elim0 i
  | succ m ih =>
      intro A hsym hinv h
      have htail : ∀ i j : Fin m, A i.succ * A j.succ = A j.succ * A i.succ :=
        ih (fun i => A i.succ) (fun i => hsym i.succ) (fun i => hinv i.succ)
          (admitsJointReading_tail m A (hsym 0) (hinv 0) h)
      have hhead : ∀ j : Fin m, A 0 * A j.succ = A j.succ * A 0 := by
        intro j
        have hpart : ∀ w : Fin m → Bool,
            A 0 * readingPart m (fun i => A i.succ) w
              = readingPart m (fun i => A i.succ) w * A 0 :=
          head_comm_tail m A hsym hinv htail h
        have hrec : ∑ w : Fin m → Bool,
            sgnR (w j) • readingPart m (fun i => A i.succ) w = A j.succ :=
          readingPart_signedSum m (fun i => A i.succ) j
        calc A 0 * A j.succ
            = A 0 * ∑ w : Fin m → Bool,
                sgnR (w j) • readingPart m (fun i => A i.succ) w := by rw [hrec]
          _ = ∑ w : Fin m → Bool,
                sgnR (w j) • (A 0 * readingPart m (fun i => A i.succ) w) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun w _ => (mul_smul_comm _ _ _)
          _ = ∑ w : Fin m → Bool,
                sgnR (w j) • (readingPart m (fun i => A i.succ) w * A 0) := by
                exact Finset.sum_congr rfl fun w _ => by rw [hpart w]
          _ = (∑ w : Fin m → Bool,
                sgnR (w j) • readingPart m (fun i => A i.succ) w) * A 0 := by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun w _ => (smul_mul_assoc _ _ _).symm
          _ = A j.succ * A 0 := by rw [hrec]
      intro i j
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · rfl
        · intro k
          exact hhead k
      · intro k
        refine Fin.cases ?_ ?_ j
        · exact (hhead k).symm
        · intro l
          exact htail k l

theorem symmetricInvolutions_admitsJointReading_iff_comm (m : ℕ)
    (A : Fin m → Module.End ℝ E) (hsym : ∀ i, (A i).IsSymmetric)
    (hinv : ∀ i, A i * A i = 1) :
    AdmitsJointReading m A ↔ ∀ i j, A i * A j = A j * A i :=
  ⟨comm_of_admitsJointReading m A hsym hinv, admitsJointReading_of_comm m A hsym hinv⟩

theorem count_of_joint_reading [FiniteDimensional ℝ E] (L : PassLaw E)
    (hrank : 3 ≤ Module.finrank ℝ E) (m : ℕ) (A : Fin m → Module.End ℝ E)
    (hsym : ∀ i, (A i).IsSymmetric) (hinv : ∀ i, A i * A i = 1)
    (hjoint : AdmitsJointReading m A) (ψ : E) (hψ : ‖ψ‖ = 1) :
    (∀ s : Fin m → Bool, L.count (readingPart m A s ψ) = ‖readingPart m A s ψ‖ ^ 2)
      ∧ ∑ s : Fin m → Bool, L.count (readingPart m A s ψ) = 1 :=
  count_of_ledger_reading L hrank m A hsym hinv
    (comm_of_admitsJointReading m A hsym hinv hjoint) ψ hψ

section Ledger

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem diagAct_admitsJointReading (m : ℕ) (f : Fin m → ι → Bool) :
    AdmitsJointReading m (fun i => diagAct (f i)) :=
  admitsJointReading_of_comm m (fun i => diagAct (f i))
    (fun i => diagAct_isSymmetric (f i)) (fun i => diagAct_mul_self (f i))
    (fun i j => diagAct_comm (f i) (f j))

end Ledger

theorem decoy_has_no_joint_reading : ¬ AdmitsJointReading 2 decoyActs := by
  intro h
  exact decoyActs_not_comm
    (comm_of_admitsJointReading 2 decoyActs decoyActs_isSymmetric decoyActs_mul_self h)

theorem joint_reading_separates :
    (¬ AdmitsJointReading 2 decoyActs)
      ∧ AdmitsJointReading 2
          (fun i => diagAct (![readFirst, fun p : Fin 3 => decide (p = 1)] i)) :=
  ⟨decoy_has_no_joint_reading,
    diagAct_admitsJointReading 2 ![readFirst, fun p : Fin 3 => decide (p = 1)]⟩

end JointReadingIsCommuting
end Foundation
end RecognitionPhysics.Derivation

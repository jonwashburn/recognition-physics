import Mathlib

namespace RecognitionPhysics.Consciousness.JointRecordRecovery

noncomputable section
open Matrix
open scoped BigOperators ComplexOrder

abbrev Bit := Fin 2
abbrev Pair := Bit × Bit
abbrev JointState := Matrix Pair Pair ℂ
abbrev LocalState := Matrix Bit Bit ℂ

def bell (negative : Bool) : JointState := fun i j =>
  if i.1 = i.2 ∧ j.1 = j.2 then
    if i.1 = j.1 then 1/2 else if negative then -1/2 else 1/2
  else 0

def marginalA (ρ : JointState) : LocalState := fun i j => ∑ r : Bit, ρ (i,r) (j,r)
def marginalR (ρ : JointState) : LocalState := fun i j => ∑ a : Bit, ρ (a,i) (a,j)
def localData (ρ : JointState) := (marginalA ρ, marginalR ρ)

def amplitude : ℂ := (Real.sqrt 2 : ℂ) / 2

theorem amplitude_star : (starRingEnd ℂ) amplitude = amplitude := by
  simp [amplitude, map_ofNat]

theorem amplitude_sq : amplitude ^ 2 = (1:ℂ)/2 := by
  have h : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  simp [amplitude, div_pow, h]
  norm_num

def decoder : JointState := fun i j =>
  if i.2 = j.1 + j.2 then
    if i.1 = 0 ∨ j.1 = 0 then amplitude else -amplitude
  else 0

theorem bell_density (negative : Bool) :
    (bell negative).PosSemidef ∧ (bell negative).trace = 1 := by
  have he : (bell negative)ᴴ * bell negative = bell negative := by
    ext ⟨i,r⟩ ⟨j,s⟩
    cases negative <;> fin_cases i <;> fin_cases r <;> fin_cases j <;> fin_cases s <;>
      norm_num [bell, Matrix.conjTranspose_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat]
  refine ⟨?_, ?_⟩
  · simpa only [he] using Matrix.posSemidef_conjTranspose_mul_self (bell negative)
  · cases negative <;> norm_num [bell, Matrix.trace, Fintype.sum_prod_type,
      Fin.sum_univ_two]

theorem bell_same_local_data : localData (bell false) = localData (bell true) := by
  apply Prod.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [localData, marginalA, marginalR, bell, Fin.sum_univ_two]

theorem bell_distinct : bell false ≠ bell true := by
  intro h
  have he := congrArg (fun ρ : JointState => ρ (0,0) (1,1)) h
  norm_num [bell] at he

theorem decoder_columns : decoderᴴ * decoder = 1 := by
  have hbit : (1:Bit) + 1 = 0 := by decide
  ext ⟨i,r⟩ ⟨j,s⟩
  fin_cases i <;> fin_cases r <;> fin_cases j <;> fin_cases s <;>
    norm_num [decoder, Matrix.conjTranspose_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply,
      amplitude_star, hbit] <;> ring_nf <;> norm_num [amplitude_sq]

theorem decoder_rows : decoder * decoderᴴ = 1 := by
  have hbit : (1:Bit) + 1 = 0 := by decide
  ext ⟨i,r⟩ ⟨j,s⟩
  fin_cases i <;> fin_cases r <;> fin_cases j <;> fin_cases s <;>
    norm_num [decoder, Matrix.conjTranspose_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply,
      amplitude_star, hbit] <;> ring_nf <;> norm_num [amplitude_sq]

def interact (ρ : JointState) : JointState := decoder * ρ * decoderᴴ
def recover (ρ : JointState) : JointState := decoderᴴ * ρ * decoder

theorem interact_recover (ρ : JointState) : recover (interact ρ) = ρ := by
  unfold recover interact
  calc
    decoderᴴ * (decoder * ρ * decoderᴴ) * decoder =
        (decoderᴴ * decoder) * ρ * (decoderᴴ * decoder) := by
      simp only [Matrix.mul_assoc]
    _ = ρ := by rw [decoder_columns, Matrix.one_mul, Matrix.mul_one]

def firstZero (ρ : JointState) : ℝ := ((marginalA ρ) 0 0).re

theorem decoder_reads_sign :
    firstZero (interact (bell false)) = 1 ∧
    firstZero (interact (bell true)) = 0 := by
  have hbit : (1:Bit) + 1 = 0 := by decide
  constructor <;>
    norm_num [firstZero, marginalA, interact, decoder, bell,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, amplitude_star, hbit, amplitude] <;>
    ring_nf <;> norm_num [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem no_local_data_recovery :
    ¬ ∃ f : LocalState × LocalState → JointState,
      ∀ ρ, ρ.PosSemidef → ρ.trace = 1 → f (localData ρ) = ρ := by
  rintro ⟨f,h⟩
  have h0 := h (bell false) (bell_density false).1 (bell_density false).2
  have h1 := h (bell true) (bell_density true).1 (bell_density true).2
  rw [bell_same_local_data] at h0
  exact bell_distinct (h0.symm.trans h1)

theorem no_local_data_response :
    ¬ ∃ f : LocalState × LocalState → ℝ,
      ∀ b, f (localData (bell b)) = firstZero (interact (bell b)) := by
  rintro ⟨f,h⟩
  have h0 := h false
  have h1 := h true
  rw [bell_same_local_data, decoder_reads_sign.1] at h0
  rw [decoder_reads_sign.2] at h1
  linarith

theorem response_forces_joint_distinction {S : Type*}
    (encode : JointState → S) (read : S → ℝ)
    (h : ∀ b, read (encode (bell b)) = firstZero (interact (bell b))) :
    encode (bell false) ≠ encode (bell true) := by
  intro he
  have h0 := h false
  have h1 := h true
  rw [he, decoder_reads_sign.1] at h0
  rw [decoder_reads_sign.2] at h1
  linarith

def DecoderAccessSpec (admitted : Set (JointState → JointState)) : Prop :=
  interact ∈ admitted

end
end RecognitionPhysics.Consciousness.JointRecordRecovery

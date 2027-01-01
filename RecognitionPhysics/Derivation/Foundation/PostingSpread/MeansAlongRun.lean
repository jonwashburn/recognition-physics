import Mathlib
import RecognitionPhysics.Derivation.Foundation.PostingSpread.ShiftAndPlace

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.PostingSpread

open ComplexConjugate

variable {n : ℕ}

theorem shift_add (u v : Fin (n + 1) → ℂ) : shift (u + v) = shift u + shift v := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem shift_smul (c : ℂ) (u : Fin (n + 1) → ℂ) : shift (c • u) = c • shift u := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem shiftBack_add (u v : Fin (n + 1) → ℂ) : shiftBack (u + v) = shiftBack u + shiftBack v := by
  funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem shiftBack_smul (c : ℂ) (u : Fin (n + 1) → ℂ) : shiftBack (c • u) = c • shiftBack u := by
  funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

noncomputable def shiftL : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) where
  toFun := shift
  map_add' := shift_add
  map_smul' := shift_smul

noncomputable def shiftBackL : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) where
  toFun := shiftBack
  map_add' := shiftBack_add
  map_smul' := shiftBack_smul

noncomputable def placeL : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) where
  toFun := placeRead
  map_add' u v := by funext i; simp [placeRead, mul_add]
  map_smul' c u := by funext i; simp [placeRead]; ring

noncomputable def hopL (κ : ℝ) : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) :=
  (κ : ℂ) • ((2 : ℂ) • LinearMap.id - shiftL - shiftBackL)

noncomputable def speedL (κ ħ : ℝ) : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) :=
  (Complex.I * κ / ħ) • (shiftL - shiftBackL)

theorem ip_add_right (u v w : Fin (n + 1) → ℂ) : ip u (v + w) = ip u v + ip u w := by
  unfold ip; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun i _ => by simp [mul_add])

theorem ip_sub_right (u v w : Fin (n + 1) → ℂ) : ip u (v - w) = ip u v - ip u w := by
  unfold ip; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun i _ => by simp [mul_sub])

theorem ip_smul_right (c : ℂ) (u v : Fin (n + 1) → ℂ) : ip u (c • v) = c * ip u v := by
  unfold ip; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by simp; ring)

theorem ip_smul_left (c : ℂ) (u v : Fin (n + 1) → ℂ) : ip (c • u) v = conj c * ip u v := by
  unfold ip; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by simp; ring)

theorem ip_add_left (u v w : Fin (n + 1) → ℂ) : ip (u + v) w = ip u w + ip v w := by
  unfold ip; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun i _ => by simp [add_mul])

theorem ip_sub_left (u v w : Fin (n + 1) → ℂ) : ip (u - v) w = ip u w - ip v w := by
  unfold ip; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun i _ => by simp [sub_mul])

theorem shift_adjoint (u v : Fin (n + 1) → ℂ) : ip (shift u) v = ip u (shiftBack v) := by
  rw [ip_conj, ← shiftBack_adjoint, ← ip_conj]

theorem ip_hop_symm (κ : ℝ) (u v : Fin (n + 1) → ℂ) : ip (hopL κ u) v = ip u (hopL κ v) := by
  simp only [hopL, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply]
  rw [ip_smul_left, ip_smul_right, ip_sub_left, ip_sub_left, ip_sub_right, ip_sub_right, ip_smul_left, ip_smul_right]
  simp only [shiftL, shiftBackL, LinearMap.coe_mk, AddHom.coe_mk]
  rw [shift_adjoint, shiftBack_adjoint, Complex.conj_ofReal]
  simp only [map_ofNat]
  ring

theorem mean_run {κ ħ : ℝ} (A : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (ψ : ℝ → Fin (n + 1) → ℂ) (t : ℝ)
    (hψ : HasDerivAt ψ (-(Complex.I / ħ) • hopL κ (ψ t)) t) :
    HasDerivAt (fun s => ip (ψ s) (A (ψ s)))
      (ip (ψ t) ((Complex.I / ħ) • (hopL κ (A (ψ t)) - A (hopL κ (ψ t))))) t := by
  set ψ' := -(Complex.I / ħ) • hopL κ (ψ t)
  have hA : HasDerivAt (fun s => A (ψ s)) (A ψ') t := by
    have hc := ((LinearMap.toContinuousLinearMap A).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hψ
    simpa using hc
  have hcomp : ∀ i, HasDerivAt (fun s => ψ s i) (ψ' i) t := fun i => hasDerivAt_pi.1 hψ i
  have hAcomp : ∀ i, HasDerivAt (fun s => A (ψ s) i) (A ψ' i) t := fun i => hasDerivAt_pi.1 hA i
  have hsum : HasDerivAt (fun s => ∑ i, conj (ψ s i) * A (ψ s) i)
      (∑ i, (conj (ψ' i) * A (ψ t) i + conj (ψ t i) * A ψ' i)) t := by
    have := HasDerivAt.sum (u := Finset.univ) (A := fun i s => conj (ψ s i) * A (ψ s) i)
      (fun i _ => ((hcomp i).star).mul (hAcomp i))
    convert this using 1
    funext s; simp [Finset.sum_apply]
  convert hsum using 1

  have e1 : (∑ i, (conj (ψ' i) * A (ψ t) i + conj (ψ t i) * A ψ' i)) = ip ψ' (A (ψ t)) + ip (ψ t) (A ψ') := by
    unfold ip; rw [Finset.sum_add_distrib]
  rw [e1]
  simp only [ψ', map_smul, ip_smul_left, ip_smul_right, ip_hop_symm, ip_sub_right, map_neg, ip_smul_right]
  rw [map_div₀, Complex.conj_I, Complex.conj_ofReal]
  ring

theorem place_shiftBack_comm (ψ : Fin (n + 1) → ℂ) :
    placeRead (shiftBack ψ) - shiftBack (placeRead ψ) = -shiftBack ψ := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [placeRead]
  · simp only [Pi.sub_apply, Pi.neg_apply, placeRead, shiftBack_castSucc, place_succ]
    push_cast
    ring

theorem hop_place_window (κ ħ : ℝ) (hħ : ħ ≠ 0) (ψ : Fin (n + 1) → ℂ) :
    (Complex.I / ħ) • (hopL κ (placeL ψ) - placeL (hopL κ ψ)) = speedL κ ħ ψ := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have h1 := shift_commutator ψ
  have h2 := place_shiftBack_comm ψ
  funext i
  have h1i := congrFun h1 i
  have h2i := congrFun h2 i
  simp only [hopL, speedL, placeL, shiftL, shiftBackL, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.neg_apply] at h1i h2i ⊢
  have hlin : placeRead ((κ : ℂ) • ((2 : ℂ) • ψ - shift ψ - shiftBack ψ)) i =
      (κ : ℂ) * (2 * placeRead ψ i - placeRead (shift ψ) i - placeRead (shiftBack ψ) i) := by
    simp only [placeRead, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [hlin]
  linear_combination (Complex.I * κ / ħ) * h1i + (Complex.I * κ / ħ) * h2i

theorem hop_placeSq_window (κ ħ : ℝ) (hħ : ħ ≠ 0) (ψ : Fin (n + 1) → ℂ) :
    (Complex.I / ħ) • (hopL κ (placeL (placeL ψ)) - placeL (placeL (hopL κ ψ))) =
      placeL (speedL κ ħ ψ) + speedL κ ħ (placeL ψ) := by
  rw [← hop_place_window κ ħ hħ ψ, ← hop_place_window κ ħ hħ (placeL ψ)]
  simp only [map_smul, map_sub]
  rw [← smul_add]
  congr 1
  abel

theorem place_mean_moves {κ ħ : ℝ} (hħ : ħ ≠ 0) (ψ : ℝ → Fin (n + 1) → ℂ) (t : ℝ)
    (hψ : HasDerivAt ψ (-(Complex.I / ħ) • hopL κ (ψ t)) t) :
    HasDerivAt (fun s => ip (ψ s) (placeL (ψ s))) (ip (ψ t) (speedL κ ħ (ψ t))) t := by
  have := mean_run (κ := κ) placeL ψ t hψ
  rwa [hop_place_window κ ħ hħ] at this

theorem place_sq_moves {κ ħ : ℝ} (hħ : ħ ≠ 0) (ψ : ℝ → Fin (n + 1) → ℂ) (t : ℝ)
    (hψ : HasDerivAt ψ (-(Complex.I / ħ) • hopL κ (ψ t)) t) :
    HasDerivAt (fun s => ip (ψ s) (placeL (placeL (ψ s))))
      (ip (ψ t) (placeL (speedL κ ħ (ψ t)) + speedL κ ħ (placeL (ψ t)))) t := by
  have := mean_run (κ := κ) (placeL ∘ₗ placeL) ψ t hψ
  simp only [LinearMap.comp_apply] at this
  rwa [hop_placeSq_window κ ħ hħ] at this

end RecognitionPhysics.Derivation.Foundation.PostingSpread

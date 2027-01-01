import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.PostingSpread

noncomputable def hopGen (κ : ℝ) (ψ : ℤ → ℂ) : ℤ → ℂ := fun n => (κ : ℂ) * (2 * ψ n - ψ (n - 1) - ψ (n + 1))

def placeOp (ψ : ℤ → ℂ) : ℤ → ℂ := fun n => (n : ℂ) * ψ n

noncomputable def speedOp (κ ħ : ℝ) (ψ : ℤ → ℂ) : ℤ → ℂ :=
  fun n => Complex.I * (κ : ℂ) / (ħ : ℂ) * (ψ (n - 1) - ψ (n + 1))

noncomputable def hopChange (κ ħ : ℝ) (A : (ℤ → ℂ) → ℤ → ℂ) (ψ : ℤ → ℂ) : ℤ → ℂ :=
  fun n => Complex.I / (ħ : ℂ) * (hopGen κ (A ψ) n - A (hopGen κ ψ) n)

def placeSqOp (ψ : ℤ → ℂ) : ℤ → ℂ := placeOp (placeOp ψ)

noncomputable def crossOp (κ ħ : ℝ) (ψ : ℤ → ℂ) : ℤ → ℂ :=
  fun n => placeOp (speedOp κ ħ ψ) n + speedOp κ ħ (placeOp ψ) n

noncomputable def speedSq2Op (κ ħ : ℝ) (ψ : ℤ → ℂ) : ℤ → ℂ := fun n => 2 * speedOp κ ħ (speedOp κ ħ ψ) n

theorem int_sub_add_one (n : ℤ) : n - 1 + 1 = n := by ring
theorem int_add_sub_one (n : ℤ) : n + 1 - 1 = n := by ring

theorem hop_place_comm (κ ħ : ℝ) (hħ : ħ ≠ 0) : hopChange κ ħ placeOp = speedOp κ ħ := by
  funext ψ n
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  simp only [hopChange, hopGen, placeOp, speedOp]
  push_cast
  field_simp
  ring_nf
  try (simp only [Complex.I_sq]; ring_nf)

theorem hop_speed_comm (κ ħ : ℝ) : hopChange κ ħ (speedOp κ ħ) = fun _ _ => 0 := by
  funext ψ n
  simp only [hopChange, hopGen, speedOp]
  have e1 : n - 1 - 1 = n - 2 := by ring
  have e2 : n - 1 + 1 = n := by ring
  have e3 : n + 1 - 1 = n := by ring
  have e4 : n + 1 + 1 = n + 2 := by ring
  rw [e1, e2, e3, e4]
  ring

theorem hop_place_sq_comm (κ ħ : ℝ) (hħ : ħ ≠ 0) : hopChange κ ħ placeSqOp = crossOp κ ħ := by
  funext ψ n
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  simp only [hopChange, hopGen, placeSqOp, placeOp, crossOp, speedOp]
  push_cast
  field_simp
  ring_nf
  try (simp only [Complex.I_sq]; ring_nf)

theorem hop_cross_comm (κ ħ : ℝ) (hħ : ħ ≠ 0) : hopChange κ ħ (crossOp κ ħ) = speedSq2Op κ ħ := by
  funext ψ n
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  simp only [hopChange, hopGen, crossOp, placeOp, speedOp, speedSq2Op]
  have e1 : n - 1 - 1 = n - 2 := by ring
  have e2 : n - 1 + 1 = n := by ring
  have e3 : n + 1 - 1 = n := by ring
  have e4 : n + 1 + 1 = n + 2 := by ring
  rw [e1, e2, e3, e4]
  push_cast
  field_simp
  ring_nf
  try (simp only [Complex.I_sq]; ring_nf)

theorem hop_speedSq2_comm (κ ħ : ℝ) : hopChange κ ħ (speedSq2Op κ ħ) = fun _ _ => 0 := by
  funext ψ n
  simp only [hopChange, hopGen, speedOp, speedSq2Op]
  have e1 : n - 1 - 1 = n - 2 := by ring
  have e2 : n - 1 + 1 = n := by ring
  have e3 : n + 1 - 1 = n := by ring
  have e4 : n + 1 + 1 = n + 2 := by ring
  have e5 : n - 2 - 1 = n - 3 := by ring
  have e6 : n - 2 + 1 = n - 1 := by ring
  have e7 : n + 2 - 1 = n + 1 := by ring
  have e8 : n + 2 + 1 = n + 3 := by ring
  have e9 : n - 1 - 1 - 1 = n - 3 := by ring
  have e10 : n + 1 + 1 + 1 = n + 3 := by ring
  simp only [e9, e10, e1, e2, e3, e4, e5, e6, e7, e8, sub_add_cancel, add_sub_cancel_right]
  ring

def EvolvesByHop (κ ħ : ℝ) (ev : ℝ → ((ℤ → ℂ) → ℤ → ℂ) → ℂ) : Prop :=
  ∀ (A : (ℤ → ℂ) → ℤ → ℂ) (t : ℝ), HasDerivAt (fun s => ev s A) (ev t (hopChange κ ħ A)) t

def MeanOfZero (ev : ℝ → ((ℤ → ℂ) → ℤ → ℂ) → ℂ) : Prop := ∀ t, ev t (fun _ _ => 0) = 0

theorem const_of_deriv_zero {f : ℝ → ℂ} (h : ∀ t, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0

theorem kept_read {κ ħ : ℝ} {ev : ℝ → ((ℤ → ℂ) → ℤ → ℂ) → ℂ} (hE : EvolvesByHop κ ħ ev) (h0 : MeanOfZero ev)
    (A : (ℤ → ℂ) → ℤ → ℂ) (hA : hopChange κ ħ A = fun _ _ => 0) (t : ℝ) : ev t A = ev 0 A := by
  refine const_of_deriv_zero (f := fun s => ev s A) (fun s => ?_) t
  have := hE A s
  rwa [hA, h0] at this

theorem quad_of_deriv {f : ℝ → ℂ} {a b : ℂ} (h : ∀ t : ℝ, HasDerivAt f (a + b * (t : ℂ)) t) (t : ℝ) :
    f t = f 0 + a * t + b / 2 * t ^ 2 := by
  have hg : ∀ s, HasDerivAt (fun s : ℝ => f s - (a * s + b / 2 * s ^ 2)) 0 s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => a * (s : ℂ) + b / 2 * (s : ℂ) ^ 2) (a + b * s) s := by
      have hs : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      have := (hs.const_mul a).add ((hs.pow 2).const_mul (b / 2))
      convert this using 1
      push_cast; ring
    convert (h s).sub h1 using 1
    ring
  have := const_of_deriv_zero hg t
  simp at this
  linear_combination this

theorem place_mean_run {κ ħ : ℝ} (hħ : ħ ≠ 0) {ev : ℝ → ((ℤ → ℂ) → ℤ → ℂ) → ℂ} (hE : EvolvesByHop κ ħ ev)
    (h0 : MeanOfZero ev) (t : ℝ) : ev t placeOp = ev 0 placeOp + ev 0 (speedOp κ ħ) * t := by
  have hV := kept_read hE h0 (speedOp κ ħ) (hop_speed_comm κ ħ)
  have h : ∀ s : ℝ, HasDerivAt (fun s => ev s placeOp) (ev 0 (speedOp κ ħ) + 0 * (s : ℂ)) s := by
    intro s
    have := hE placeOp s
    rw [hop_place_comm κ ħ hħ, hV] at this
    simpa using this
  have := quad_of_deriv h t
  simpa using this

theorem place_sq_run {κ ħ : ℝ} (hħ : ħ ≠ 0) {ev : ℝ → ((ℤ → ℂ) → ℤ → ℂ) → ℂ} (hE : EvolvesByHop κ ħ ev)
    (h0 : MeanOfZero ev) (t : ℝ) :
    ev t placeSqOp = ev 0 placeSqOp + ev 0 (crossOp κ ħ) * t + ev 0 (speedSq2Op κ ħ) / 2 * t ^ 2 := by
  have hW := kept_read hE h0 (speedSq2Op κ ħ) (hop_speedSq2_comm κ ħ)
  have hC : ∀ s : ℝ, ev s (crossOp κ ħ) = ev 0 (crossOp κ ħ) + 0 + ev 0 (speedSq2Op κ ħ) * (s : ℂ) := by
    intro s
    have h : ∀ u : ℝ, HasDerivAt (fun u => ev u (crossOp κ ħ)) (ev 0 (speedSq2Op κ ħ) + 0 * (u : ℂ)) u := by
      intro u
      have := hE (crossOp κ ħ) u
      rw [hop_cross_comm κ ħ hħ, hW] at this
      simpa using this
    have := quad_of_deriv h s
    rw [this]; ring
  have h : ∀ s : ℝ, HasDerivAt (fun s => ev s placeSqOp) (ev 0 (crossOp κ ħ) + ev 0 (speedSq2Op κ ħ) * (s : ℂ)) s := by
    intro s
    have := hE placeSqOp s
    rw [hop_place_sq_comm κ ħ hħ, hC s] at this
    simpa using this
  exact quad_of_deriv h t

noncomputable def oneCellChain (c : ℤ) : ℤ → ℂ := fun n => if n = c then 1 else 0

def StartsOnOneCell (ev : ℝ → ((ℤ → ℂ) → ℤ → ℂ) → ℂ) (c : ℤ) : Prop :=
  ∀ A : (ℤ → ℂ) → ℤ → ℂ, ev 0 A = A (oneCellChain c) c

theorem one_cell_spreads {κ ħ : ℝ} (hħ : ħ ≠ 0) {ev : ℝ → ((ℤ → ℂ) → ℤ → ℂ) → ℂ} (hE : EvolvesByHop κ ħ ev)
    (h0 : MeanOfZero ev) {c : ℤ} (hs : StartsOnOneCell ev c) (t : ℝ) :
    ev t placeSqOp - ev t placeOp ^ 2 = 2 * ((κ : ℂ) * t / ħ) ^ 2 := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  rw [place_sq_run hħ hE h0 t, place_mean_run hħ hE h0 t, hs, hs, hs, hs, hs]
  have hne1 : c - 1 ≠ c := by omega
  have hne2 : c + 1 ≠ c := by omega
  have hne3 : c - 1 - 1 ≠ c := by omega
  have hne4 : c + 1 + 1 ≠ c := by omega
  have hc1 : c - 1 + 1 = c := by ring
  have hc2 : c + 1 - 1 = c := by ring
  simp only [placeSqOp, placeOp, crossOp, speedOp, speedSq2Op, oneCellChain, hne1, hne2, hne3, hne4, hc1, hc2,
    if_true, if_false]
  field_simp
  ring_nf
  try (simp only [Complex.I_sq]; ring_nf)

end RecognitionPhysics.Derivation.Foundation.PostingSpread

import Mathlib
import RecognitionPhysics.Derivation.Cost
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.BondFlux

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

variable {G V : Type*} [AddCommGroup G] [AddCommGroup V] [Module ℂ V]

noncomputable section

def shiftFlux (h : G → V → V) (f : G → V →+ ℂ) (χ : G → V) (a b x : G) : ℂ :=
  bondFlux h f (fun y => χ (y + a)) b x

def costFlux (h : G → V → V) (f : G → V →+ ℂ) (χ : G → V) (a b x : G) : ℂ :=
  (shiftFlux h f χ a b x + shiftFlux h f χ (-a) b x) / 2 - shiftFlux h f χ 0 b x

def rateFlux (h : G → V → V) (f : G → V →+ ℂ) (χ : G → V) (a b x : G) : ℂ :=
  (shiftFlux h f χ a b x - shiftFlux h f χ (-a) b x) / 2

theorem shiftFlux_wave (h : G → V → V) (f : G → V →+ ℂ) (hh : ∀ b (c : ℂ) v, h b (c • v) = c • h b v)
    (hf : ∀ x (c : ℂ) w, f x (c • w) = c * f x w) (χ : G → V) (a : G) (c : ℂ) (hχ : ∀ y, χ (y + a) = c • χ y)
    (b x : G) : shiftFlux h f χ a b x = c * shiftFlux h f χ 0 b x := by
  show f x (h b (χ (x + b + a))) = c * f x (h b (χ (x + b + 0)))
  rw [hχ (x + b), hh, hf, add_zero]

theorem wave_back_gen (χ : G → V) (a : G) (c : ℂ) (hc : c ≠ 0) (hχ : ∀ y, χ (y + a) = c • χ y) :
    ∀ y, χ (y + -a) = c⁻¹ • χ y := by
  intro y
  have e := hχ (y + -a)
  rw [neg_add_cancel_right] at e
  rw [e, inv_smul_smul₀ hc]

theorem costFlux_wave (h : G → V → V) (f : G → V →+ ℂ) (hh : ∀ b (c : ℂ) v, h b (c • v) = c • h b v)
    (hf : ∀ x (c : ℂ) w, f x (c • w) = c * f x w) (χ : G → V) (a : G) (c : ℂ) (hc : c ≠ 0)
    (hχ : ∀ y, χ (y + a) = c • χ y) (b x : G) :
    costFlux h f χ a b x = ((c + c⁻¹) / 2 - 1) * shiftFlux h f χ 0 b x := by
  unfold costFlux
  rw [shiftFlux_wave h f hh hf χ a c hχ, shiftFlux_wave h f hh hf χ (-a) c⁻¹ (wave_back_gen χ a c hc hχ)]
  ring

theorem rateFlux_wave (h : G → V → V) (f : G → V →+ ℂ) (hh : ∀ b (c : ℂ) v, h b (c • v) = c • h b v)
    (hf : ∀ x (c : ℂ) w, f x (c • w) = c * f x w) (χ : G → V) (a : G) (c : ℂ) (hc : c ≠ 0)
    (hχ : ∀ y, χ (y + a) = c • χ y) (b x : G) :
    rateFlux h f χ a b x = ((c - c⁻¹) / 2) * shiftFlux h f χ 0 b x := by
  unfold rateFlux
  rw [shiftFlux_wave h f hh hf χ a c hχ, shiftFlux_wave h f hh hf χ (-a) c⁻¹ (wave_back_gen χ a c hc hχ)]
  ring

theorem rate_sq_cost (h : G → V → V) (f : G → V →+ ℂ) (hh : ∀ b (c : ℂ) v, h b (c • v) = c • h b v)
    (hf : ∀ x (c : ℂ) w, f x (c • w) = c * f x w) (χ : G → V) (a : G) (c : ℂ) (hc : c ≠ 0)
    (hχ : ∀ y, χ (y + a) = c • χ y) (b x : G) :
    rateFlux h f χ a b x ^ 2 = costFlux h f χ a b x * (costFlux h f χ a b x + 2 * shiftFlux h f χ 0 b x) := by
  rw [rateFlux_wave h f hh hf χ a c hc hχ, costFlux_wave h f hh hf χ a c hc hχ]
  field_simp
  ring

theorem costFlux_real (h : G → V → V) (f : G → V →+ ℂ) (hh : ∀ b (c : ℂ) v, h b (c • v) = c • h b v)
    (hf : ∀ x (c : ℂ) w, f x (c • w) = c * f x w) (χ : G → V) (a : G) (t : ℝ)
    (hχ : ∀ y, χ (y + a) = ((Real.exp t : ℝ) : ℂ) • χ y) (b x : G) :
    costFlux h f χ a b x = ((RecognitionPhysics.Derivation.Cost.Jcost (Real.exp t) : ℝ) : ℂ) * shiftFlux h f χ 0 b x := by
  have hc : ((Real.exp t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos t).ne'
  rw [costFlux_wave h f hh hf χ a _ hc hχ]
  congr 1
  rw [RecognitionPhysics.Derivation.Cost.Jcost_exp_cosh, Real.cosh_eq, Real.exp_neg]
  push_cast
  ring

theorem rateFlux_real (h : G → V → V) (f : G → V →+ ℂ) (hh : ∀ b (c : ℂ) v, h b (c • v) = c • h b v)
    (hf : ∀ x (c : ℂ) w, f x (c • w) = c * f x w) (χ : G → V) (a : G) (t : ℝ)
    (hχ : ∀ y, χ (y + a) = ((Real.exp t : ℝ) : ℂ) • χ y) (b x : G) :
    rateFlux h f χ a b x = ((Real.sinh t : ℝ) : ℂ) * shiftFlux h f χ 0 b x := by
  have hc : ((Real.exp t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos t).ne'
  rw [rateFlux_wave h f hh hf χ a _ hc hχ]
  congr 1
  rw [Real.sinh_eq, Real.exp_neg]
  push_cast
  ring

theorem rc_list_sum_map_add {α : Type*} (l : List α) (f g : α → ℂ) :
    (l.map fun i => f i + g i).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem rc_list_sum_map_sub {α : Type*} (l : List α) (f g : α → ℂ) :
    (l.map fun i => f i - g i).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem rc_list_sum_map_mul_left {α : Type*} (l : List α) (a : ℂ) (f : α → ℂ) :
    (l.map fun i => a * f i).sum = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

omit [Module ℂ V] in

theorem costFlux_kept (s : V → V) (h : G → V → V) (L : List G) (f : G → V →+ ℂ) (χ : G → V)
    (hχ : ∀ x, bondLaw s h L χ x = 0) (hf0 : ∀ x v, bondDual s h L f x v = 0) (a x : G) :
    (L.map (fun b => costFlux h f χ a b x - costFlux h f χ a b (x - b))).sum = 0 := by
  have h1 := displacement_flux_conserved s h L f χ hχ hf0 a x
  have h2 := displacement_flux_conserved s h L f χ hχ hf0 (-a) x
  have h3 := displacement_flux_conserved s h L f χ hχ hf0 0 x
  have e : (fun b => costFlux h f χ a b x - costFlux h f χ a b (x - b)) =
      fun b => (2 : ℂ)⁻¹ * (shiftFlux h f χ a b x - shiftFlux h f χ a b (x - b)) +
        ((2 : ℂ)⁻¹ * (shiftFlux h f χ (-a) b x - shiftFlux h f χ (-a) b (x - b)) -
          (shiftFlux h f χ 0 b x - shiftFlux h f χ 0 b (x - b))) := by
    funext b
    unfold costFlux
    ring
  rw [e, rc_list_sum_map_add, rc_list_sum_map_sub, rc_list_sum_map_mul_left, rc_list_sum_map_mul_left]
  unfold shiftFlux
  rw [h1, h2, h3]
  ring

omit [Module ℂ V] in

theorem rateFlux_kept (s : V → V) (h : G → V → V) (L : List G) (f : G → V →+ ℂ) (χ : G → V)
    (hχ : ∀ x, bondLaw s h L χ x = 0) (hf0 : ∀ x v, bondDual s h L f x v = 0) (a x : G) :
    (L.map (fun b => rateFlux h f χ a b x - rateFlux h f χ a b (x - b))).sum = 0 := by
  have h1 := displacement_flux_conserved s h L f χ hχ hf0 a x
  have h2 := displacement_flux_conserved s h L f χ hχ hf0 (-a) x
  have e : (fun b => rateFlux h f χ a b x - rateFlux h f χ a b (x - b)) =
      fun b => (2 : ℂ)⁻¹ * (shiftFlux h f χ a b x - shiftFlux h f χ a b (x - b)) -
        (2 : ℂ)⁻¹ * (shiftFlux h f χ (-a) b x - shiftFlux h f χ (-a) b (x - b)) := by
    funext b
    unfold rateFlux
    ring
  rw [e, rc_list_sum_map_sub, rc_list_sum_map_mul_left, rc_list_sum_map_mul_left]
  unfold shiftFlux
  rw [h1, h2]
  ring

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

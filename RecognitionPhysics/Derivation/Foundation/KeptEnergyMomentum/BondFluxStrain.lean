import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

variable {G V R : Type*} [AddCommGroup G] [AddCommGroup V] [AddCommGroup R]

def strainLaw (s : G → V → V) (h : G → G → V → V) (L : List G) (χ : G → V) (x : G) : V :=
  s x (χ x) - (L.map (fun b => h b x (χ (x + b)))).sum

def strainDual (s : G → V → V) (h : G → G → V → V) (L : List G) (f : G → V →+ R) (x : G) (v : V) : R :=
  f x (s x v) - (L.map (fun b => f (x - b) (h b (x - b) v))).sum

def strainFlux (h : G → G → V → V) (f : G → V →+ R) (χ : G → V) (b x : G) : R := f x (h b x (χ (x + b)))

theorem strain_flux_sum (h : G → G → V → V) (f : G → V →+ R) (χ : G → V) (x : G) (L : List G) :
    f x (L.map (fun b => h b x (χ (x + b)))).sum - (L.map (fun b => f (x - b) (h b (x - b) (χ x)))).sum =
      (L.map (fun b => strainFlux h f χ b x - strainFlux h f χ b (x - b))).sum := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [List.map_cons, List.sum_cons, map_add]
    rw [← ih]
    simp only [strainFlux, sub_add_cancel]
    abel

theorem strain_flux_balance (s : G → V → V) (h : G → G → V → V) (L : List G) (f : G → V →+ R) (χ : G → V) (x : G) :
    f x (strainLaw s h L χ x) - strainDual s h L f x (χ x) =
      -(L.map (fun b => strainFlux h f χ b x - strainFlux h f χ b (x - b))).sum := by
  rw [← strain_flux_sum]
  unfold strainLaw strainDual
  rw [map_sub]
  abel

theorem strain_flux_conserved (s : G → V → V) (h : G → G → V → V) (L : List G) (f : G → V →+ R) (χ : G → V)
    (hχ : ∀ x, strainLaw s h L χ x = 0) (hf : ∀ x v, strainDual s h L f x v = 0) (x : G) :
    (L.map (fun b => strainFlux h f χ b x - strainFlux h f χ b (x - b))).sum = 0 := by
  have hb := strain_flux_balance s h L f χ x
  rw [hχ x, map_zero, hf x (χ x), sub_zero] at hb
  exact neg_eq_zero.mp hb.symm

def lawDefect (s : G → V → V) (h : G → G → V → V) (L : List G) (χ : G → V) (a x : G) : V :=
  (s x (χ (x + a)) - s (x + a) (χ (x + a))) -
    (L.map (fun b => h b x (χ (x + a + b)) - h b (x + a) (χ (x + a + b)))).sum

omit [AddCommGroup G] in
theorem list_sum_sub_V {α : Type*} (L : List α) (u w : α → V) :
    (L.map (fun b => u b - w b)).sum = (L.map u).sum - (L.map w).sum := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    abel

theorem displaced_law_defect (s : G → V → V) (h : G → G → V → V) (L : List G) (χ : G → V) (a x : G) :
    strainLaw s h L (fun y => χ (y + a)) x = lawDefect s h L χ a x + strainLaw s h L χ (x + a) := by
  unfold strainLaw lawDefect
  have e : ∀ b, x + b + a = x + a + b := fun b => add_right_comm x b a
  simp only [e]
  rw [list_sum_sub_V]
  abel

theorem displacement_array_balance (s : G → V → V) (h : G → G → V → V) (L : List G) (f : G → V →+ R) (χ : G → V)
    (hχ : ∀ x, strainLaw s h L χ x = 0) (hf : ∀ x v, strainDual s h L f x v = 0) (a x : G) :
    (L.map (fun b => strainFlux h f (fun y => χ (y + a)) b x -
      strainFlux h f (fun y => χ (y + a)) b (x - b))).sum = -f x (lawDefect s h L χ a x) := by
  have hb := strain_flux_balance s h L f (fun y => χ (y + a)) x
  rw [displaced_law_defect, hχ (x + a), add_zero, hf x _, sub_zero] at hb
  rw [← neg_neg ((L.map _).sum), ← hb]

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

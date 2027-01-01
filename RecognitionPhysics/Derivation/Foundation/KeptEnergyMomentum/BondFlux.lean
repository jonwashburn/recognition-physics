import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

variable {G V R : Type*} [AddCommGroup G] [AddCommGroup V] [AddCommGroup R]

def bondLaw (s : V → V) (h : G → V → V) (L : List G) (χ : G → V) (x : G) : V :=
  s (χ x) - (L.map (fun b => h b (χ (x + b)))).sum

def bondDual (s : V → V) (h : G → V → V) (L : List G) (f : G → V →+ R) (x : G) (v : V) : R :=
  f x (s v) - (L.map (fun b => f (x - b) (h b v))).sum

def bondFlux (h : G → V → V) (f : G → V →+ R) (χ : G → V) (b x : G) : R := f x (h b (χ (x + b)))

theorem flux_sum (h : G → V → V) (f : G → V →+ R) (χ : G → V) (x : G) (L : List G) :
    f x (L.map (fun b => h b (χ (x + b)))).sum - (L.map (fun b => f (x - b) (h b (χ x)))).sum =
      (L.map (fun b => bondFlux h f χ b x - bondFlux h f χ b (x - b))).sum := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [List.map_cons, List.sum_cons, map_add]
    rw [← ih]
    simp only [bondFlux, sub_add_cancel]
    abel

theorem bond_flux_balance (s : V → V) (h : G → V → V) (L : List G) (f : G → V →+ R) (χ : G → V) (x : G) :
    f x (bondLaw s h L χ x) - bondDual s h L f x (χ x) =
      -(L.map (fun b => bondFlux h f χ b x - bondFlux h f χ b (x - b))).sum := by
  rw [← flux_sum]
  unfold bondLaw bondDual
  rw [map_sub]
  abel

theorem bond_flux_conserved (s : V → V) (h : G → V → V) (L : List G) (f : G → V →+ R) (χ : G → V)
    (hχ : ∀ x, bondLaw s h L χ x = 0) (hf : ∀ x v, bondDual s h L f x v = 0) (x : G) :
    (L.map (fun b => bondFlux h f χ b x - bondFlux h f χ b (x - b))).sum = 0 := by
  have hb := bond_flux_balance s h L f χ x
  rw [hχ x, map_zero, hf x (χ x), sub_zero] at hb
  exact neg_eq_zero.mp hb.symm

theorem bondLaw_translate (s : V → V) (h : G → V → V) (L : List G) (χ : G → V) (a x : G) :
    bondLaw s h L (fun y => χ (y + a)) x = bondLaw s h L χ (x + a) := by
  unfold bondLaw
  have e : ∀ b, x + b + a = x + a + b := fun b => add_right_comm x b a
  simp only [e]

theorem displacement_flux_conserved (s : V → V) (h : G → V → V) (L : List G) (f : G → V →+ R) (χ : G → V)
    (hχ : ∀ x, bondLaw s h L χ x = 0) (hf : ∀ x v, bondDual s h L f x v = 0) (a x : G) :
    (L.map (fun b => bondFlux h f (fun y => χ (y + a)) b x -
      bondFlux h f (fun y => χ (y + a)) b (x - b))).sum = 0 :=
  bond_flux_conserved s h L f _ (fun y => by rw [bondLaw_translate]; exact hχ _) hf x

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

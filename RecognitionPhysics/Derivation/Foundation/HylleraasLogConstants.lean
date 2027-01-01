import RecognitionPhysics.Derivation.Foundation.HylleraasTrial

namespace RecognitionPhysics.Derivation.Foundation.HylleraasLogConstants

open HylleraasPolyList HPoly

noncomputable section

def Lr (y : ℝ) : ℝ := Real.log ((1 + y) / (1 - y))

def lam (m : ℕ) : ℝ := ∫ y in (0 : ℝ)..1, y ^ m * Lr y

def lpi : ℝ := ∫ y in (0 : ℝ)..1, Lr y / y

end

def harmQ (n : ℕ) : ℚ := ((List.range n).map fun i => (1 : ℚ) / (i + 1)).sum

def oddHarmQ (p : ℕ) : ℚ := ((List.range p).map fun j => (1 : ℚ) / (2 * j + 1)).sum

def lamR (m : ℕ) : ℚ :=
  if m % 2 = 1 then 2 / (m + 1) * oddHarmQ ((m + 1) / 2) else harmQ (m / 2) / (m + 1)

def lamL (m : ℕ) : ℚ := if m % 2 = 1 then 0 else 2 / (m + 1)

def polyQ (B C : ℕ) : ℚ :=
  ((List.range (B / 2)).map fun j => (2 : ℚ) / ((2 * j + 1) * (C + 2 * j + 1))).sum

def gamQ (A B C : ℕ) (κ : ℚ) : ℚ := (A + B + C - 1).factorial / κ ^ (A + B + C)

def momS1 (A B C : ℕ) (κ : ℚ) : ℚ × ℚ × ℚ :=
  if B % 2 = 1 then (0, 0, 0)
  else if C = 0 then (-(polyQ B C) * gamQ A B C κ, 0, gamQ A B C κ / 4)
  else ((lamR (C - 1) - polyQ B C) * gamQ A B C κ, lamL (C - 1) * gamQ A B C κ, 0)

def momSr (κ : ℚ) (p : HPoly) : ℚ := (p.map fun m => m.q * (momS1 m.A m.B m.C κ).1).sum

def momSl (κ : ℚ) (p : HPoly) : ℚ := (p.map fun m => m.q * (momS1 m.A m.B m.C κ).2.1).sum

def momSp (κ : ℚ) (p : HPoly) : ℚ := (p.map fun m => m.q * (momS1 m.A m.B m.C κ).2.2).sum

theorem lam0 : lamR 0 = 0 ∧ lamL 0 = 2 := by decide +kernel
theorem lam1 : lamR 1 = 1 ∧ lamL 1 = 0 := by decide +kernel
theorem lam2 : lamR 2 = 1/3 ∧ lamL 2 = 2/3 := by decide +kernel
theorem momS1_021 : momS1 0 2 1 1 = (-2, 4, 0) := by decide +kernel
theorem momS1_200 : momS1 2 0 0 1 = (0, 0, 1/4) := by decide +kernel

end RecognitionPhysics.Derivation.Foundation.HylleraasLogConstants

import RecognitionPhysics.Derivation.ConstantsOfNature.ReadoutBlocks
import Mathlib

namespace RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing

open ParameterObservables Real
open scoped Real ComplexConjugate
noncomputable section

/-- Five complex entries, with row labels e, μ and column labels 1, 2, 3. -/
structure Entries where
  e1 : ℂ
  e2 : ℂ
  e3 : ℂ
  mu1 : ℂ
  mu3 : ℂ

/-- The first four coordinates are squared moduli. The fifth is signed. -/
structure Reading where
  e3 : ℝ
  e2 : ℝ
  mu3 : ℝ
  mu1 : ℝ
  j : ℝ

def quartet (u : Entries) : ℂ := u.e3 * u.mu1 * conj (u.e1 * u.mu3)

def observe (u : Entries) : Reading :=
  ⟨Complex.normSq u.e3, Complex.normSq u.e2, Complex.normSq u.mu3,
    Complex.normSq u.mu1, (quartet u).im⟩

def rephase (u : Entries) (a b p q r : ℂ) : Entries :=
  ⟨a*u.e1*p, a*u.e2*q, a*u.e3*r, b*u.mu1*p, b*u.mu3*r⟩

theorem quartet_rephase (u : Entries) {a b p q r : ℂ}
    (ha : Complex.normSq a = 1) (hb : Complex.normSq b = 1)
    (hp : Complex.normSq p = 1) (hr : Complex.normSq r = 1) :
    quartet (rephase u a b p q r) = quartet u := by
  calc
    _ = quartet u * (a * conj a) * (b * conj b) * (p * conj p) * (r * conj r) := by
      simp only [quartet, rephase, map_mul]
      ring
    _ = _ := by simp only [Complex.mul_conj, ha, hb, hp, hr, Complex.ofReal_one, mul_one]

/-- All five readings are invariant under these row and column phases. -/
theorem observe_rephase (u : Entries) {a b p q r : ℂ}
    (ha : Complex.normSq a = 1) (hb : Complex.normSq b = 1)
    (hp : Complex.normSq p = 1) (hq : Complex.normSq q = 1)
    (hr : Complex.normSq r = 1) : observe (rephase u a b p q r) = observe u := by
  unfold observe
  rw [quartet_rephase u ha hb hp hr]
  simp only [rephase, Complex.normSq_mul, ha, hb, hp, hq, hr, one_mul, mul_one]

/-- A supplied angular convention. The public four real slots alone do not impose it. -/
def entries (x y z t : ℝ) : Entries :=
  ⟨↑(cos x * cos y), ↑(sin x * cos y),
    ↑(sin y) * (↑(cos t) - ↑(sin t) * Complex.I),
    -↑(sin x * cos z) - ↑(cos x * sin z * sin y) * (↑(cos t) + ↑(sin t) * Complex.I),
    ↑(sin z * cos y)⟩

end
end RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing

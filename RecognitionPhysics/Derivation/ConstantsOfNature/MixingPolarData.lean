import RecognitionPhysics.Derivation.ConstantsOfNature.MixingAngleInverse

namespace RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing

open ParameterObservables Real
open scoped Real ComplexConjugate
noncomputable section

def xOf (r : Reading) := angleOf (r.e2 / (1 - r.e3))

def yOf (r : Reading) := angleOf r.e3

def zOf (r : Reading) := angleOf (r.mu3 / (1 - r.e3))

def size (r : Reading) := strength (xOf r) (yOf r) (zOf r)

def residual (r : Reading) : ℂ :=
  ⟨(1 - r.e3) * (r.mu1 - center (xOf r) (yOf r) (zOf r)) / 2, r.j⟩

def anglesWith (r : Reading) (t : ℝ) := pack (xOf r) (yOf r) (zOf r) t

def reconstruct (r : Reading) := anglesWith r (residual r).arg

/-- Exactly the first three modulus tests away from the face e3 = 1. -/
def Bounds (r : Reading) : Prop :=
  0 ≤ r.e3 ∧ r.e3 < 1 ∧ r.e2 ∈ Set.Icc 0 (1 - r.e3) ∧
    r.mu3 ∈ Set.Icc 0 (1 - r.e3)

def Circle (r : Reading) : Prop := ‖residual r‖ = size r

def Regular (r : Reading) : Prop := Bounds r ∧ Circle r ∧ 0 < size r

def Edge (r : Reading) : Prop :=
  r.e3 = 1 ∧ r.e2 = 0 ∧ r.mu3 = 0 ∧ r.j = 0 ∧ r.mu1 ∈ Set.Icc 0 1

def Consistent (r : Reading) : Prop := (Bounds r ∧ Circle r) ∨ Edge r

theorem size_nonneg (r : Reading) : 0 ≤ size r :=
  strength_nonneg (angleOf_angle _) (angleOf_angle _) (angleOf_angle _)

theorem anglesWith_chart (r : Reading) {t : ℝ} (ht : Phase t) : Chart (anglesWith r t) :=
  ⟨angleOf_angle _, angleOf_angle _, angleOf_angle _, ht⟩

theorem normalized_range {p h : ℝ} (hh : 0 < h) (hp : p ∈ Set.Icc 0 h) :
    p / h ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg hp.1 hh.le, (div_le_one hh).mpr hp.2⟩

theorem angles_squared {r : Reading} (b : Bounds r) :
    sin (yOf r) ^ 2 = r.e3 ∧ cos (yOf r) ^ 2 = 1 - r.e3 ∧
    sin (xOf r) ^ 2 * cos (yOf r) ^ 2 = r.e2 ∧
    sin (zOf r) ^ 2 * cos (yOf r) ^ 2 = r.mu3 := by
  have u : 0 < 1 - r.e3 := sub_pos.mpr b.2.1
  have ey : sin (yOf r) ^ 2 = r.e3 := angleOf_square ⟨b.1,b.2.1.le⟩
  have ex : sin (xOf r) ^ 2 = r.e2 / (1 - r.e3) :=
    angleOf_square (normalized_range u b.2.2.1)
  have ez : sin (zOf r) ^ 2 = r.mu3 / (1 - r.e3) :=
    angleOf_square (normalized_range u b.2.2.2)
  rw [cos_square, ey, ex, ez, div_mul_cancel₀ _ u.ne', div_mul_cancel₀ _ u.ne']
  exact ⟨rfl,rfl,rfl,rfl⟩

end
end RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing

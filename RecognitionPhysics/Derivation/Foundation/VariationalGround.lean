import Mathlib

/-!
# Variational energy

The infimum is taken in the reals. On an empty admissible set
the convention gives zero. Physical uses require a nonempty domain.
-/

namespace RecognitionPhysics.Derivation.Foundation.VariationalGround

open scoped Pointwise

noncomputable section

structure EnergyProblem (S : Type*) where
  admissible : Set S
  energy : S → ℝ
  norm : S → ℝ
  norm_pos : ∀ φ ∈ admissible, 0 < norm φ

variable {S : Type*}

def rayleigh (P : EnergyProblem S) (φ : S) : ℝ := P.energy φ / P.norm φ

def quotients (P : EnergyProblem S) : Set ℝ := rayleigh P '' P.admissible

def groundEnergy (P : EnergyProblem S) : ℝ := sInf (quotients P)

def BoundedBelow (P : EnergyProblem S) : Prop := BddBelow (quotients P)

theorem ground_le (P : EnergyProblem S) (hb : BoundedBelow P) {φ : S} (hφ : φ ∈ P.admissible) :
    groundEnergy P ≤ rayleigh P φ :=
  csInf_le hb ⟨φ, hφ, rfl⟩

theorem le_ground (P : EnergyProblem S) (hne : P.admissible.Nonempty) {lo : ℝ}
    (h : ∀ φ ∈ P.admissible, lo ≤ rayleigh P φ) : lo ≤ groundEnergy P := by
  apply le_csInf (hne.image _)
  rintro _ ⟨φ, hφ, rfl⟩
  exact h φ hφ

theorem ground_in_interval (P : EnergyProblem S) {lo hi : ℝ} {φ : S} (hφ : φ ∈ P.admissible)
    (hlow : ∀ ψ ∈ P.admissible, lo ≤ rayleigh P ψ) (htrial : rayleigh P φ ≤ hi) :
    lo ≤ groundEnergy P ∧ groundEnergy P ≤ hi := by
  have hb : BoundedBelow P := ⟨lo, by rintro _ ⟨ψ, hψ, rfl⟩; exact hlow ψ hψ⟩
  exact ⟨le_ground P ⟨φ, hφ⟩ hlow, (ground_le P hb hφ).trans htrial⟩

theorem ground_scaling (P Q : EnergyProblem S) (τ : S → S)
    (hτ : Set.BijOn τ P.admissible Q.admissible) {k m : ℝ} (hk : 0 ≤ k) (hm : 0 < m)
    (hE : ∀ φ ∈ P.admissible, Q.energy (τ φ) = k * P.energy φ)
    (hN : ∀ φ ∈ P.admissible, Q.norm (τ φ) = m * P.norm φ) :
    groundEnergy Q = (k / m) * groundEnergy P := by
  have hset : quotients Q = (k / m) • quotients P := by
    ext y
    constructor
    · rintro ⟨ψ, hψ, rfl⟩
      obtain ⟨φ, hφ, rfl⟩ := hτ.surjOn hψ
      refine ⟨rayleigh P φ, ⟨φ, hφ, rfl⟩, ?_⟩
      have hn := P.norm_pos φ hφ
      simp only [rayleigh, smul_eq_mul, hE φ hφ, hN φ hφ]
      field_simp
    · intro hy
      obtain ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩ := Set.mem_smul_set.mp hy
      refine ⟨τ φ, hτ.mapsTo hφ, ?_⟩
      have hn := P.norm_pos φ hφ
      simp only [rayleigh, smul_eq_mul, hE φ hφ, hN φ hφ]
      field_simp
  unfold groundEnergy
  rw [hset, Real.sInf_smul_of_nonneg (div_nonneg hk hm.le), smul_eq_mul]

def toyProblem : EnergyProblem ℝ where
  admissible := Set.Ici 1
  energy := fun φ => φ
  norm := fun _ => 1
  norm_pos := fun _ _ => one_pos

theorem toy_ground : groundEnergy toyProblem = 1 := by
  unfold groundEnergy quotients rayleigh toyProblem
  simp only [div_one, Set.image_id']
  exact csInf_Ici

theorem outside_state_below_ground :
    (0 : ℝ) ∉ toyProblem.admissible ∧ rayleigh toyProblem 0 < groundEnergy toyProblem := by
  refine ⟨by simp [toyProblem], ?_⟩
  rw [toy_ground]
  simp [rayleigh, toyProblem]

theorem empty_ground_is_zero (P : EnergyProblem S) (h : P.admissible = ∅) :
    groundEnergy P = 0 := by
  unfold groundEnergy quotients
  rw [h, Set.image_empty, Real.sInf_empty]

end

end RecognitionPhysics.Derivation.Foundation.VariationalGround

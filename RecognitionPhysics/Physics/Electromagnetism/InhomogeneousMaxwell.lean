import RecognitionPhysics.Physics.Electromagnetism.ChargeCurrent

/-!
# Inhomogeneous Maxwell equations

Gauss's electric law and the three components of Ampère's law expand the
definition of the source. No independent matter current is assumed.
-/

namespace RecognitionPhysics.Physics.Electromagnetism.InhomogeneousMaxwell

open SpacetimeLattice
open ChargeCurrent

noncomputable section

/-- **Gauss's law for electricity (`∇·E = ρ`).** The time component of the field
divergence `d⋆F` is the divergence of the electric field. -/
theorem gauss_electric (A : STGaugeConfig) (s : STSite) :
    current A s Dir4.t
      = diff (fun u => Ex A u) s Dir4.x
        + diff (fun u => Ey A u) s Dir4.y
        + diff (fun u => Ez A u) s Dir4.z := by
  simp only [current, Ex, Ey, Ez, diff, fieldStrength]; ring

/-- **Ampère's law, x-component** `(∇×B − ∂_t E)_x = J_x`. -/
theorem ampere_x (A : STGaugeConfig) (s : STSite) :
    current A s Dir4.x
      = diff (fun u => Bz A u) s Dir4.y
        - diff (fun u => By A u) s Dir4.z
        - diff (fun u => Ex A u) s Dir4.t := by
  simp only [current, Bz, By, Ex, diff, fieldStrength]; ring

/-- **Ampère's law, y-component** `(∇×B − ∂_t E)_y = J_y`. -/
theorem ampere_y (A : STGaugeConfig) (s : STSite) :
    current A s Dir4.y
      = diff (fun u => Bx A u) s Dir4.z
        - diff (fun u => Bz A u) s Dir4.x
        - diff (fun u => Ey A u) s Dir4.t := by
  simp only [current, Bx, Bz, Ey, diff, fieldStrength]; ring

/-- **Ampère's law, z-component** `(∇×B − ∂_t E)_z = J_z`. -/
theorem ampere_z (A : STGaugeConfig) (s : STSite) :
    current A s Dir4.z
      = diff (fun u => By A u) s Dir4.x
        - diff (fun u => Bx A u) s Dir4.y
        - diff (fun u => Ez A u) s Dir4.t := by
  simp only [current, By, Bx, Ez, diff, fieldStrength]; ring

/-- A configuration is **source-free** when its field divergence vanishes
everywhere: no charge and no current. -/
def IsSourceFree (A : STGaugeConfig) : Prop :=
  ∀ (s : STSite) (ρ : Dir4), current A s ρ = 0

/-- The vacuum is source-free. -/
theorem trivial_isSourceFree : IsSourceFree trivialConfig := by
  intro s ρ
  simp only [current, diff, fieldStrength, trivialConfig]; ring

/-- The source obeys the continuity equation for every field. -/
theorem source_conserved (A : STGaugeConfig) (s : STSite) :
    (∑ ρ : Dir4, diff (fun u => current A u ρ) s ρ) = 0 :=
  current_conservation_sum A s

/-- Certificate bundling the inhomogeneous Maxwell equations. -/
structure InhomogeneousMaxwellCert where
  gauss_e : ∀ (A : STGaugeConfig) (s : STSite),
    current A s Dir4.t
      = diff (fun u => Ex A u) s Dir4.x + diff (fun u => Ey A u) s Dir4.y
        + diff (fun u => Ez A u) s Dir4.z
  ampere : ∀ (A : STGaugeConfig) (s : STSite),
    current A s Dir4.x
      = diff (fun u => Bz A u) s Dir4.y - diff (fun u => By A u) s Dir4.z
        - diff (fun u => Ex A u) s Dir4.t
  conserved : ∀ (A : STGaugeConfig) (s : STSite),
    (∑ ρ : Dir4, diff (fun u => current A u ρ) s ρ) = 0

def inhomogeneousMaxwellCert : InhomogeneousMaxwellCert where
  gauss_e := gauss_electric
  ampere := ampere_x
  conserved := source_conserved

end

end RecognitionPhysics.Physics.Electromagnetism.InhomogeneousMaxwell

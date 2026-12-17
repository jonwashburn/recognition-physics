import RecognitionPhysics.Physics.Electromagnetism.SpacetimeLattice

/-!
# Homogeneous Maxwell equations

The spatial and temporal faces give Gauss's magnetic law and Faraday's law.
Here `E_k = F_{tk}`, so the latter reads `Δ_t B = curl E`.
-/

namespace RecognitionPhysics.Physics.Electromagnetism.HomogeneousMaxwell

open SpacetimeLattice

noncomputable section

/-- **Gauss's law for magnetism (`∇·B = 0`).** The lattice divergence of the
magnetic field vanishes. This is the spatial 3-cell instance of `dF_zero`:
`Δ_x F_yz + Δ_y F_zx + Δ_z F_xy = 0`. No magnetic monopoles, derived as
plaquette cancellation. -/
theorem gauss_magnetic (A : STGaugeConfig) (s : STSite) :
    diff (fun u => Bx A u) s Dir4.x
      + diff (fun u => By A u) s Dir4.y
      + diff (fun u => Bz A u) s Dir4.z = 0 := by
  have h := dF_zero A s Dir4.x Dir4.y Dir4.z
  simp only [dF, diff, Bx, By, Bz, fieldStrength] at h ⊢
  linarith [h]

/-- **Faraday's law, z-component.** `∂_t B_z − (∂_x E_y − ∂_y E_x) = 0`: the
`(t, x, y)` temporal 3-cell instance of `dF_zero` after rewriting `F_yt = −E_y`,
`F_tx = E_x` via `fieldStrength_antisymm`. -/
theorem faraday_z (A : STGaugeConfig) (s : STSite) :
    diff (fun u => Bz A u) s Dir4.t
      - diff (fun u => Ey A u) s Dir4.x
      + diff (fun u => Ex A u) s Dir4.y = 0 := by
  have h := dF_zero A s Dir4.t Dir4.x Dir4.y
  simp only [dF, diff, Bz, Ey, Ex, fieldStrength] at h ⊢
  linarith [h]

/-- **Faraday's law, x-component.** The `(t, y, z)` temporal 3-cell instance of
`dF_zero`. -/
theorem faraday_x (A : STGaugeConfig) (s : STSite) :
    diff (fun u => Bx A u) s Dir4.t
      - diff (fun u => Ez A u) s Dir4.y
      + diff (fun u => Ey A u) s Dir4.z = 0 := by
  have h := dF_zero A s Dir4.t Dir4.y Dir4.z
  simp only [dF, diff, Bx, Ez, Ey, fieldStrength] at h ⊢
  linarith [h]

/-- **Faraday's law, y-component.** The `(t, z, x)` temporal 3-cell instance of
`dF_zero`. -/
theorem faraday_y (A : STGaugeConfig) (s : STSite) :
    diff (fun u => By A u) s Dir4.t
      - diff (fun u => Ex A u) s Dir4.z
      + diff (fun u => Ez A u) s Dir4.x = 0 := by
  have h := dF_zero A s Dir4.t Dir4.z Dir4.x
  simp only [dF, diff, By, Ex, Ez, fieldStrength] at h ⊢
  linarith [h]

/-- The homogeneous Maxwell certificate: the four kinematic field equations,
each a `dF = 0` instance, with no source and no dynamics. -/
structure HomogeneousMaxwellCert where
  gauss_m : ∀ (A : STGaugeConfig) (s : STSite),
    diff (fun u => Bx A u) s Dir4.x
      + diff (fun u => By A u) s Dir4.y
      + diff (fun u => Bz A u) s Dir4.z = 0
  faraday_x_eq : ∀ (A : STGaugeConfig) (s : STSite),
    diff (fun u => Bx A u) s Dir4.t
      - diff (fun u => Ez A u) s Dir4.y
      + diff (fun u => Ey A u) s Dir4.z = 0
  faraday_y_eq : ∀ (A : STGaugeConfig) (s : STSite),
    diff (fun u => By A u) s Dir4.t
      - diff (fun u => Ex A u) s Dir4.z
      + diff (fun u => Ez A u) s Dir4.x = 0
  faraday_z_eq : ∀ (A : STGaugeConfig) (s : STSite),
    diff (fun u => Bz A u) s Dir4.t
      - diff (fun u => Ey A u) s Dir4.x
      + diff (fun u => Ex A u) s Dir4.y = 0

/-- The homogeneous Maxwell certificate is inhabited by the four proved
equations. -/
def homogeneousMaxwellCert : HomogeneousMaxwellCert where
  gauss_m := gauss_magnetic
  faraday_x_eq := faraday_x
  faraday_y_eq := faraday_y
  faraday_z_eq := faraday_z

end

end RecognitionPhysics.Physics.Electromagnetism.HomogeneousMaxwell

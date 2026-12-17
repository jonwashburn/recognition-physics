import RecognitionPhysics.Physics.Electromagnetism.SpacetimeLattice

/-!
# Continuity of the lattice current

Define the source by the divergence of the antisymmetric field. Commuting
differences then give zero divergence of this source at every site.
-/

namespace RecognitionPhysics.Physics.Electromagnetism.ChargeCurrent

open SpacetimeLattice

noncomputable section

/-- The lattice 4-current `j^μ = Σ_ν Δ_ν F_{μν}` (the divergence of the field
strength, `d⋆F` with the Euclidean star). The `t`-component is the charge density
`ρ = ∇·E`; the spatial components are the Ampère current `∇×B − ∂_t E`. -/
def current (A : STGaugeConfig) (s : STSite) (μ : Dir4) : ℝ :=
  diff (fun u => fieldStrength A u μ Dir4.t) s Dir4.t
  + diff (fun u => fieldStrength A u μ Dir4.x) s Dir4.x
  + diff (fun u => fieldStrength A u μ Dir4.y) s Dir4.y
  + diff (fun u => fieldStrength A u μ Dir4.z) s Dir4.z

/-- The charge density `ρ = ∇·E = j^t`. -/
def chargeDensity (A : STGaugeConfig) (s : STSite) : ℝ := current A s Dir4.t

/-- **Charge density is the divergence of the electric field (Gauss's law).**
`ρ = j^t = Δ_x E_x + Δ_y E_y + Δ_z E_z` (the `Δ_t F_tt` term drops since
`F_tt = 0`). This is the definition of charge as electric flux source, not an
added postulate. -/
theorem chargeDensity_eq_divE (A : STGaugeConfig) (s : STSite) :
    chargeDensity A s
      = diff (fun u => Ex A u) s Dir4.x
        + diff (fun u => Ey A u) s Dir4.y
        + diff (fun u => Ez A u) s Dir4.z := by
  simp only [chargeDensity, current, diff, fieldStrength_self, Ex, Ey, Ez]
  ring

/-! ### Discrete-calculus helpers for the continuity proof -/

/-- The finite difference is additive. -/
private theorem diff_add (f g : STSite → ℝ) (s : STSite) (d : Dir4) :
    diff (fun u => f u + g u) s d = diff f s d + diff g s d := by
  simp only [diff]; ring

/-- The finite difference commutes with negation. -/
private theorem diff_neg (g : STSite → ℝ) (s : STSite) (d : Dir4) :
    diff (fun u => - g u) s d = - diff g s d := by
  simp only [diff]; ring

/-- **Second differences commute** (from `shift_comm`): `Δ_a Δ_b = Δ_b Δ_a`. -/
private theorem diff_comm (g : STSite → ℝ) (s : STSite) (a b : Dir4) :
    diff (fun u => diff g u b) s a = diff (fun u => diff g u a) s b := by
  simp only [diff]; rw [shift_comm s a b]; ring

/-- The transposed second difference of the field strength is the negative of the
original: `Δ_ν Δ_μ F_{νμ} = − Δ_μ Δ_ν F_{μν}`. This is where the antisymmetry of
`F` and the commuting of differences combine; it is the engine of continuity. -/
private theorem div2_antisym (A : STGaugeConfig) (s : STSite) (μ ν : Dir4) :
    diff (fun u => diff (fun w => fieldStrength A w ν μ) u μ) s ν
      = - diff (fun u => diff (fun w => fieldStrength A w μ ν) u ν) s μ := by
  rw [show (fun w => fieldStrength A w ν μ) = (fun w => -(fieldStrength A w μ ν)) from by
        funext w; exact fieldStrength_antisymm A w ν μ]
  rw [show (fun u => diff (fun w => -(fieldStrength A w μ ν)) u μ)
        = (fun u => - diff (fun w => fieldStrength A w μ ν) u μ) from by
        funext u; exact diff_neg (fun w => fieldStrength A w μ ν) u μ]
  rw [diff_neg]
  rw [diff_comm (fun w => fieldStrength A w μ ν) s ν μ]

/-- The diagonal second difference vanishes, since `F_{μμ} = 0`. -/
private theorem div2_diag (A : STGaugeConfig) (s : STSite) (μ : Dir4) :
    diff (fun u => diff (fun w => fieldStrength A w μ μ) u μ) s μ = 0 := by
  rw [show (fun w => fieldStrength A w μ μ) = (fun _ => (0 : ℝ)) from by
        funext w; exact fieldStrength_self A w μ]
  simp [diff]

/-- **Local charge conservation (continuity, `∂_μ j^μ = 0`).** The lattice
divergence of the 4-current vanishes identically, because the current is the
divergence of the antisymmetric field strength and second differences commute:
each off-diagonal `(μ,ν)` term cancels its transpose `(ν,μ)`, and the diagonal
terms vanish. This is the kinematic conservation law underlying electric charge
conservation. -/
theorem current_conservation (A : STGaugeConfig) (s : STSite) :
    diff (fun u => current A u Dir4.t) s Dir4.t
      + diff (fun u => current A u Dir4.x) s Dir4.x
      + diff (fun u => current A u Dir4.y) s Dir4.y
      + diff (fun u => current A u Dir4.z) s Dir4.z = 0 := by
  simp only [current, diff_add]
  linarith [div2_antisym A s Dir4.t Dir4.x, div2_antisym A s Dir4.t Dir4.y,
    div2_antisym A s Dir4.t Dir4.z, div2_antisym A s Dir4.x Dir4.y,
    div2_antisym A s Dir4.x Dir4.z, div2_antisym A s Dir4.y Dir4.z,
    div2_diag A s Dir4.t, div2_diag A s Dir4.x, div2_diag A s Dir4.y,
    div2_diag A s Dir4.z]

/-- Expansion of a sum over the four spacetime directions. -/
private theorem dir4_sum (g : Dir4 → ℝ) :
    (∑ μ : Dir4, g μ) = g Dir4.t + g Dir4.x + g Dir4.y + g Dir4.z := by
  rw [show (Finset.univ : Finset Dir4) = {Dir4.t, Dir4.x, Dir4.y, Dir4.z} from by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- Continuity as a sum over all four directions. -/
theorem current_conservation_sum (A : STGaugeConfig) (s : STSite) :
    (∑ μ : Dir4, diff (fun u => current A u μ) s μ) = 0 := by
  rw [dir4_sum (fun μ => diff (fun u => current A u μ) s μ)]
  exact current_conservation A s

/-- A lattice current is *conserved* when its discrete 4-divergence vanishes at
every site. This is the lattice form of `∂_μ j^μ = 0`. -/
def IsConserved (j : STGaugeConfig → STSite → Dir4 → ℝ) : Prop :=
  ∀ (A : STGaugeConfig) (s : STSite),
    (∑ μ : Dir4, diff (fun u => j A u μ) s μ) = 0

/-- The current satisfies the conservation predicate. -/
theorem em_current_is_conserved : IsConserved current :=
  fun A s => current_conservation_sum A s

end

end RecognitionPhysics.Physics.Electromagnetism.ChargeCurrent

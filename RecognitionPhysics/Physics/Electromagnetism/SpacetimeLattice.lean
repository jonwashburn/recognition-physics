import Mathlib

/-!
# Real link phases on the integer spacetime lattice

We use forward differences and the sign convention `E_k = F_{tk}`.
The cyclic difference of the field vanishes because translations commute.
-/

namespace RecognitionPhysics.Physics.Electromagnetism.SpacetimeLattice

noncomputable section

/-! ## §1 The ℤ⁴ carrier -/

/-- A spacetime site on the ℤ⁴ recognition lattice, coordinates `(t, x, y, z)`. -/
abbrev STSite := ℤ × ℤ × ℤ × ℤ

/-- The four spacetime lattice directions: one temporal `t`, three spatial
`x, y, z`. -/
inductive Dir4 : Type where
  | t : Dir4
  | x : Dir4
  | y : Dir4
  | z : Dir4
  deriving DecidableEq, Repr, Fintype

/-- Unit displacement in a given spacetime direction. -/
def Dir4.unitShift : Dir4 → STSite
  | .t => (1, 0, 0, 0)
  | .x => (0, 1, 0, 0)
  | .y => (0, 0, 1, 0)
  | .z => (0, 0, 0, 1)

/-- Shift a spacetime site by one lattice spacing in direction `d`. -/
def STSite.shift (s : STSite) (d : Dir4) : STSite :=
  let u := d.unitShift
  (s.1 + u.1, s.2.1 + u.2.1, s.2.2.1 + u.2.2.1, s.2.2.2 + u.2.2.2)

/-- There are exactly four spacetime directions: D = 3 + 1. -/
theorem dir4_count : Fintype.card Dir4 = 4 := by decide

/-- Lattice shifts commute on the cubic spacetime grid. This is the structural
fact behind every discrete `dF = 0` identity. -/
theorem shift_comm (s : STSite) (d₁ d₂ : Dir4) :
    (s.shift d₁).shift d₂ = (s.shift d₂).shift d₁ := by
  obtain ⟨t, x, y, z⟩ := s
  cases d₁ <;> cases d₂ <;>
    simp [STSite.shift, Dir4.unitShift, add_comm, add_left_comm]

/-! ## §2 The abelian connection and field strength -/

/-- A spacetime gauge configuration: a real link phase `A_μ(s)` on each directed
edge. This is the abelian (U(1)) recognition connection on the lattice. -/
def STGaugeConfig := STSite → Dir4 → ℝ

/-- The trivial (vacuum) configuration: all link phases zero. -/
def trivialConfig : STGaugeConfig := fun _ _ => 0

/-- The discrete field strength `F_μν(s)`: the oriented sum of link phases around
the elementary `μν` plaquette based at `s`. Equivalently `F_μν = Δ_μ A_ν − Δ_ν A_μ`,
the lattice 2-form `F = dA`. -/
def fieldStrength (A : STGaugeConfig) (s : STSite) (μ ν : Dir4) : ℝ :=
  A s μ + A (s.shift μ) ν - A s ν - A (s.shift ν) μ

/-- `F` is the discrete curl of `A`: `F_μν = Δ_μ A_ν − Δ_ν A_μ`. -/
theorem fieldStrength_eq_curl (A : STGaugeConfig) (s : STSite) (μ ν : Dir4) :
    fieldStrength A s μ ν =
      (A (s.shift μ) ν - A s ν) - (A (s.shift ν) μ - A s μ) := by
  unfold fieldStrength; ring

/-- `F` is antisymmetric in its plane indices. -/
theorem fieldStrength_antisymm (A : STGaugeConfig) (s : STSite) (μ ν : Dir4) :
    fieldStrength A s μ ν = - fieldStrength A s ν μ := by
  unfold fieldStrength; ring

/-- `F` vanishes on a degenerate plane. -/
theorem fieldStrength_self (A : STGaugeConfig) (s : STSite) (μ : Dir4) :
    fieldStrength A s μ μ = 0 := by
  unfold fieldStrength; ring

/-- The vacuum configuration has zero field strength everywhere. -/
theorem trivial_fieldStrength_zero (s : STSite) (μ ν : Dir4) :
    fieldStrength trivialConfig s μ ν = 0 := by
  unfold fieldStrength trivialConfig; ring

/-! ## §3 Gauge invariance -/

/-- A lattice gauge transformation by `g : STSite → ℝ` shifts each link:
`A_μ(s) → A_μ(s) + g(s+e_μ) − g(s)`. -/
def gaugeTransform (g : STSite → ℝ) (A : STGaugeConfig) : STGaugeConfig :=
  fun s d => A s d + g (s.shift d) - g s

/-- **Gauge invariance of the field strength.** `F_μν` is invariant under lattice
gauge transformations: every `g` value appears once with `+` and once with `−`
around the plaquette, and the two double-shifted terms agree by `shift_comm`. -/
theorem fieldStrength_gauge_invariant (A : STGaugeConfig) (g : STSite → ℝ)
    (s : STSite) (μ ν : Dir4) :
    fieldStrength (gaugeTransform g A) s μ ν = fieldStrength A s μ ν := by
  unfold fieldStrength gaugeTransform
  rw [shift_comm s μ ν]
  ring

/-! ## §4 Named electric and magnetic components

With `E_k = F_{t k}` and `B` the spatial plaquette `B_x = F_{yz}`, `B_y = F_{zx}`,
`B_z = F_{xy}`, the six field-strength planes split into the electric and magnetic
three-vectors. -/

/-- Electric field component `E_k(s) = F_{t k}(s)` (temporal plaquette). -/
def electricField (A : STGaugeConfig) (s : STSite) (k : Dir4) : ℝ :=
  fieldStrength A s Dir4.t k

/-- Magnetic field as the spatial plaquette `F_{ij}`. -/
def magneticField (A : STGaugeConfig) (s : STSite) (i j : Dir4) : ℝ :=
  fieldStrength A s i j

@[simp] def Ex (A : STGaugeConfig) (s : STSite) : ℝ := fieldStrength A s Dir4.t Dir4.x
@[simp] def Ey (A : STGaugeConfig) (s : STSite) : ℝ := fieldStrength A s Dir4.t Dir4.y
@[simp] def Ez (A : STGaugeConfig) (s : STSite) : ℝ := fieldStrength A s Dir4.t Dir4.z
@[simp] def Bx (A : STGaugeConfig) (s : STSite) : ℝ := fieldStrength A s Dir4.y Dir4.z
@[simp] def By (A : STGaugeConfig) (s : STSite) : ℝ := fieldStrength A s Dir4.z Dir4.x
@[simp] def Bz (A : STGaugeConfig) (s : STSite) : ℝ := fieldStrength A s Dir4.x Dir4.y

/-! ## §5 Discrete calculus operators -/

/-- Forward finite difference of a lattice scalar field in direction `d`:
`(Δ_d g)(s) = g(s+e_d) − g(s)`. -/
def diff (g : STSite → ℝ) (s : STSite) (d : Dir4) : ℝ :=
  g (s.shift d) - g s

/-- The discrete exterior derivative of `F` over the elementary 3-cell in
directions `μ, ν, ρ`: the cyclic finite-difference sum
`Δ_μ F_νρ + Δ_ν F_ρμ + Δ_ρ F_μν`. The Bianchi identity states that this sum vanishes. -/
def dF (A : STGaugeConfig) (s : STSite) (μ ν ρ : Dir4) : ℝ :=
  diff (fun u => fieldStrength A u ν ρ) s μ
  + diff (fun u => fieldStrength A u ρ μ) s ν
  + diff (fun u => fieldStrength A u μ ν) s ρ

/-- **Bianchi identity (discrete `dF = 0`).** For `F = dA` the cyclic
finite-difference 3-cell sum vanishes identically. Each second difference
`Δ_μ Δ_ν A_ρ` is cancelled by its transpose `Δ_ν Δ_μ A_ρ`, because lattice
shifts commute (`shift_comm`). This is the kinematic identity behind both
homogeneous Maxwell equations: it specialises to `∇·B = 0` on the spatial
3-cell and to Faraday's law on a temporal 3-cell. -/
theorem dF_zero (A : STGaugeConfig) (s : STSite) (μ ν ρ : Dir4) :
    dF A s μ ν ρ = 0 := by
  simp only [dF, diff, fieldStrength]
  rw [shift_comm s μ ν, shift_comm s ν ρ, shift_comm s ρ μ]
  ring

end

end RecognitionPhysics.Physics.Electromagnetism.SpacetimeLattice

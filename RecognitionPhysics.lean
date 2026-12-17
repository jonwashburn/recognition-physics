import RecognitionPhysics.Cost.Classification
import RecognitionPhysics.Cost.DAlembert
import RecognitionPhysics.Cost.FunctionalEquation
import RecognitionPhysics.Cost.Jcost
import RecognitionPhysics.Cost.Uniqueness
import RecognitionPhysics.Ethics.Core
import RecognitionPhysics.Forcing.EightTick
import RecognitionPhysics.Forcing.GoldenRatio
import RecognitionPhysics.Forcing.ThreeDimensions
import RecognitionPhysics.Forcing.ThreeDimensions.ArcComplement
import RecognitionPhysics.Forcing.ThreeDimensions.CircleHomology.Covering
import RecognitionPhysics.Forcing.ThreeDimensions.CircleHomology.FundamentalSimplex
import RecognitionPhysics.Forcing.ThreeDimensions.CircleHomology.H1Computation
import RecognitionPhysics.Forcing.ThreeDimensions.CircleHomology.Lifting
import RecognitionPhysics.Forcing.ThreeDimensions.CircleHomology.Main
import RecognitionPhysics.Forcing.ThreeDimensions.CircleHomology.Param
import RecognitionPhysics.Forcing.ThreeDimensions.CircleHomology.Target
import RecognitionPhysics.Forcing.ThreeDimensions.CircleHomology.Winding
import RecognitionPhysics.Forcing.ThreeDimensions.CircleHomology.WindingChain
import RecognitionPhysics.Forcing.ThreeDimensions.Detector
import RecognitionPhysics.Forcing.ThreeDimensions.HighDim
import RecognitionPhysics.Forcing.ThreeDimensions.LowDim
import RecognitionPhysics.Forcing.ThreeDimensions.SingularMayerVietoris
import RecognitionPhysics.Forcing.ThreeDimensions.SingularPair
import RecognitionPhysics.Forcing.ThreeDimensions.SingularPrism
import RecognitionPhysics.Forcing.ThreeDimensions.SingularSphere
import RecognitionPhysics.Forcing.ThreeDimensions.SingularSphereGeometry
import RecognitionPhysics.Forcing.ThreeDimensions.SingularSubdivision
import RecognitionPhysics.Forcing.ThreeDimensions.Uniqueness
import RecognitionPhysics.Forcing.ThreeDimensions.Unknot
import RecognitionPhysics.Physics.BornRule
import RecognitionPhysics.Physics.BornRuleForcing
import RecognitionPhysics.Physics.Electromagnetism.ChargeCurrent
import RecognitionPhysics.Physics.Electromagnetism.HomogeneousMaxwell
import RecognitionPhysics.Physics.Electromagnetism.InhomogeneousMaxwell
import RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC
import RecognitionPhysics.Physics.Electromagnetism.SpacetimeLattice
import RecognitionPhysics.Physics.FineStructure
import RecognitionPhysics.Physics.Gravity.Calculus4D
import RecognitionPhysics.Physics.Gravity.EinsteinHilbert
import RecognitionPhysics.Physics.Gravity.Geometry
import RecognitionPhysics.Physics.Gravity.MatrixCalculus
import RecognitionPhysics.Physics.Gravity.Palatini
import RecognitionPhysics.Physics.MassTable
import RecognitionPhysics.Physics.Motion
import RecognitionPhysics.Physics.Standalone
import RecognitionPhysics.Spectral.DFT8

/-!
# Recognition Physics

Machine-verified Lean 4 library covering:

* `RecognitionPhysics.Cost`: unique mismatch cost `J x = (x + 1/x)/2 - 1` from
  the composition law and unit log curvature.
* `RecognitionPhysics.Forcing.GoldenRatio`: unique self-similar scale
  `φ = (1 + √5)/2`.
* `RecognitionPhysics.Forcing.EightTick`: minimal 8-step Gray cycle on three
  bits.
* `RecognitionPhysics.Forcing.ThreeDimensions`: linking of embedded circles in
  the `D`-sphere occurs if and only if `D = 3`, including an unconditional
  singular-homology computation of `H₁(S¹; ℤ) ≅ ℤ`.
* `RecognitionPhysics.Spectral.DFT8`: pure 8-point discrete Fourier transform,
  unitarity, cyclic-shift diagonalization, and the 7-dimensional zero-sum
  subspace.
* `RecognitionPhysics.Physics`: discrete lattice electromagnetism (gauge
  invariance, Maxwell equations, current continuity), smooth-variation vacuum
  Einstein gravity from the Einstein-Hilbert action on `ℝ⁴`, law of motion
  symmetry and hop uniqueness, the Born rule with calibration-free ledger
  forcing, complete premise-independence countermodels, symmetric `Jcost`
  Gibbs bridge, and DFT-8 Parseval preservation, fine-structure constant
  numerical audit (v1.9.2), mass-table
  ratio algebra, and four standalone physics results (thermal `7/8` ratio,
  Standard Model `g_* = 106.75`, cosmological amplitude band, and geometric
  depth entropy).
* `RecognitionPhysics.Ethics.Core`: physical bond-ledger ethics (balance,
  reciprocity, geometric-mean repair, harm, and the distinction between
  nonworsening and authorship).

See `RecognitionPhysics.Audit` for the every-declaration axiom check across all
47 modules and every headline theorem.
-/

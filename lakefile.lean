import Lake
open Lake DSL

package recognitionPhysics where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git "https://github.com/leanprover-community/mathlib4.git"

/-- The Recognition Physics Lean 4 library: core forcing chain, 8-point wave
    algebra, fundamental physics modules, and physical bond-ledger ethics.
    Every module in `audit/manifest.json` is listed explicitly as a root. -/
@[default_target]
lean_lib RecognitionPhysics where
  roots := #[
    `RecognitionPhysics.Cost.Classification,
    `RecognitionPhysics.Cost.DAlembert,
    `RecognitionPhysics.Cost.FunctionalEquation,
    `RecognitionPhysics.Cost.Jcost,
    `RecognitionPhysics.Cost.Uniqueness,
    `RecognitionPhysics.Ethics.Core,
    `RecognitionPhysics.Forcing.EightTick,
    `RecognitionPhysics.Forcing.GoldenRatio,
    `RecognitionPhysics.Forcing.ThreeDimensions,
    `RecognitionPhysics.Forcing.ThreeDimensions.ArcComplement,
    `RecognitionPhysics.Forcing.ThreeDimensions.CircleHomology.Covering,
    `RecognitionPhysics.Forcing.ThreeDimensions.CircleHomology.FundamentalSimplex,
    `RecognitionPhysics.Forcing.ThreeDimensions.CircleHomology.H1Computation,
    `RecognitionPhysics.Forcing.ThreeDimensions.CircleHomology.Lifting,
    `RecognitionPhysics.Forcing.ThreeDimensions.CircleHomology.Main,
    `RecognitionPhysics.Forcing.ThreeDimensions.CircleHomology.Param,
    `RecognitionPhysics.Forcing.ThreeDimensions.CircleHomology.Target,
    `RecognitionPhysics.Forcing.ThreeDimensions.CircleHomology.Winding,
    `RecognitionPhysics.Forcing.ThreeDimensions.CircleHomology.WindingChain,
    `RecognitionPhysics.Forcing.ThreeDimensions.Detector,
    `RecognitionPhysics.Forcing.ThreeDimensions.HighDim,
    `RecognitionPhysics.Forcing.ThreeDimensions.LowDim,
    `RecognitionPhysics.Forcing.ThreeDimensions.SingularMayerVietoris,
    `RecognitionPhysics.Forcing.ThreeDimensions.SingularPair,
    `RecognitionPhysics.Forcing.ThreeDimensions.SingularPrism,
    `RecognitionPhysics.Forcing.ThreeDimensions.SingularSphere,
    `RecognitionPhysics.Forcing.ThreeDimensions.SingularSphereGeometry,
    `RecognitionPhysics.Forcing.ThreeDimensions.SingularSubdivision,
    `RecognitionPhysics.Forcing.ThreeDimensions.Uniqueness,
    `RecognitionPhysics.Forcing.ThreeDimensions.Unknot,
    `RecognitionPhysics.Physics.BornRule,
    `RecognitionPhysics.Physics.BornRuleForcing,
    `RecognitionPhysics.Physics.Electromagnetism.ChargeCurrent,
    `RecognitionPhysics.Physics.Electromagnetism.HomogeneousMaxwell,
    `RecognitionPhysics.Physics.Electromagnetism.InhomogeneousMaxwell,
    `RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC,
    `RecognitionPhysics.Physics.Electromagnetism.SpacetimeLattice,
    `RecognitionPhysics.Physics.FineStructure,
    `RecognitionPhysics.Physics.Gravity.Calculus4D,
    `RecognitionPhysics.Physics.Gravity.EinsteinHilbert,
    `RecognitionPhysics.Physics.Gravity.Geometry,
    `RecognitionPhysics.Physics.Gravity.MatrixCalculus,
    `RecognitionPhysics.Physics.Gravity.Palatini,
    `RecognitionPhysics.Physics.MassTable,
    `RecognitionPhysics.Physics.Motion,
    `RecognitionPhysics.Physics.Standalone,
    `RecognitionPhysics.Spectral.DFT8,
    `RecognitionPhysics,
    `RecognitionPhysics.Audit
  ]

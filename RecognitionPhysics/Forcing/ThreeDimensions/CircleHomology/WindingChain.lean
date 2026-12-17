import RecognitionPhysics.Forcing.ThreeDimensions.CircleHomology.Winding
import RecognitionPhysics.Forcing.ThreeDimensions.CircleHomology.Lifting
import RecognitionPhysics.Forcing.ThreeDimensions.CircleHomology.FundamentalSimplex
import RecognitionPhysics.Forcing.ThreeDimensions.CircleHomology.H1Computation
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Homotopy.Path
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The winding number on singular chains and the computation of `H₁(S¹; ℤ)`

This file lifts the winding of paths to singular simplices of
`TopCat.sphere 1` and uses it to compute the first singular homology of the
circle.

* `simplexDisplacement` assigns to every singular `1`-simplex the displacement
  of its lift through the covering map `t ↦ (cos t, sin t)`.
* `simplexDisplacement_boundary`: for every singular `2`-simplex the
  alternating sum of the displacements of its three faces is zero. Inside the
  simply connected standard `2`-simplex the walk along two edges is homotopic
  relative to its endpoints to the third edge, and displacement is additive
  and homotopy invariant.
* The winding number therefore descends to a map out of `H₁(S¹; ℤ)` that
  sends the class of the once-around simplex to `1`.
* Every singular `1`-cycle of winding number zero is a boundary
  (`zeroWindingCycles_bound_holds`), by an explicit prism construction on
  geodesic simplices.
* `circleH1ZIsoInt_holds`: `H₁(S¹; ℤ) ≅ ℤ`.
-/

namespace RecognitionPhysics
namespace Forcing
namespace ThreeDimensions
namespace CircleHomology
namespace CircleWindingChain

open CategoryTheory Opposite
open CircleParam CircleWinding
open scoped BigOperators Real unitInterval Topology

noncomputable section

/-- A singular `1`-simplex of `TopCat.sphere 1`, presented as a continuous map
from the standard topological `1`-simplex `Δ¹ = stdSimplex ℝ (Fin 2)`. -/
abbrev OneSimplex : Type := C(stdSimplex ℝ (Fin 2), SphereOne)

/-- A singular `2`-simplex of `TopCat.sphere 1`, presented as a continuous map
from the standard topological `2`-simplex `Δ² = stdSimplex ℝ (Fin 3)`. -/
abbrev TwoSimplex : Type := C(stdSimplex ℝ (Fin 3), SphereOne)

/-- The reparameterisation of the unit interval onto the standard `1`-simplex,
`t ↦ (1 - t, t)`.  It is the inverse of Mathlib's
`stdSimplexHomeomorphUnitInterval`. -/
def intervalToSimplex : C(I, stdSimplex ℝ (Fin 2)) :=
  ⟨stdSimplexHomeomorphUnitInterval.symm, stdSimplexHomeomorphUnitInterval.symm.continuous⟩

@[simp] theorem intervalToSimplex_apply (t : I) :
    intervalToSimplex t = stdSimplexHomeomorphUnitInterval.symm t := rfl

theorem intervalToSimplex_zero :
    intervalToSimplex 0 = stdSimplex.vertex (0 : Fin 2) := by
  have h0 : stdSimplexHomeomorphUnitInterval (stdSimplex.vertex (0 : Fin 2)) = 0 :=
    stdSimplexHomeomorphUnitInterval_zero
  simp only [intervalToSimplex_apply]
  rw [← h0, Homeomorph.symm_apply_apply]

theorem intervalToSimplex_one :
    intervalToSimplex 1 = stdSimplex.vertex (1 : Fin 2) := by
  have h1 : stdSimplexHomeomorphUnitInterval (stdSimplex.vertex (1 : Fin 2)) = 1 :=
    stdSimplexHomeomorphUnitInterval_one
  simp only [intervalToSimplex_apply]
  rw [← h1, Homeomorph.symm_apply_apply]

/-- A singular `1`-simplex, read as a path in the unit-interval parameterisation. -/
def oneSimplexPath (f : OneSimplex) : C(I, SphereOne) := f.comp intervalToSimplex

/-- A unit-interval path, read as a concrete singular `1`-simplex via the standard
homeomorphism `Δ¹ ≃ I`. -/
noncomputable def oneSimplexOfPath (γ : C(I, SphereOne)) : OneSimplex :=
  γ.comp ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩

/-- The unit-interval parameterisation and its inverse recover a concrete
singular `1`-simplex. -/
theorem oneSimplexOfPath_oneSimplexPath (f : OneSimplex) :
    oneSimplexOfPath (oneSimplexPath f) = f := by
  ext x
  unfold oneSimplexOfPath oneSimplexPath intervalToSimplex
  simp

/-- **The displacement of a singular `1`-simplex**: the lift-independent angular
travel `2π × (winding number)`, obtained from the path-level displacement. -/
def simplexDisplacement (f : OneSimplex) : ℝ := pathDisplacement (oneSimplexPath f)

/-- **The winding number of a singular `1`-simplex**, normalised by one full
turn. -/
def simplexWinding (f : OneSimplex) : ℝ := simplexDisplacement f / (2 * Real.pi)

/-- The topological face map `Δ¹ → Δ²` induced by the `i`-th coface
`δ i : ⦋1⦌ ⟶ ⦋2⦌`, realised as an affine map of standard simplices. -/
def faceMap (i : Fin 3) : C(stdSimplex ℝ (Fin 2), stdSimplex ℝ (Fin 3)) :=
  ⟨stdSimplex.map (ConcreteCategory.hom (SimplexCategory.δ i)),
    stdSimplex.continuous_map _⟩

@[simp] theorem faceMap_apply (i : Fin 3) (x : stdSimplex ℝ (Fin 2)) :
    faceMap i x = stdSimplex.map (ConcreteCategory.hom (SimplexCategory.δ i)) x := rfl

open CategoryTheory in
/-- On the base face `δ₂ : Δ¹ → Δ²`, the second barycentric coordinate is
preserved.  This is the coordinate identity needed by the cone parameter
`x₁ / (1 - x₂)`. -/
theorem faceMap_two_coord_one (x : stdSimplex ℝ (Fin 2)) :
    ((faceMap (2 : Fin 3) x : stdSimplex ℝ (Fin 3)) : Fin 3 → ℝ) 1 = x 1 := by
  rw [faceMap_apply]
  change FunOnFinite.linearMap ℝ ℝ
      ((ConcreteCategory.hom (SimplexCategory.δ (2 : Fin 3))) : Fin 2 → Fin 3) x 1 = x 1
  have hδ :
      ((ConcreteCategory.hom (SimplexCategory.δ (2 : Fin 3))) : Fin 2 → Fin 3) =
        (fun j : Fin 2 => (j.castSucc : Fin 3)) := by
    ext j
    fin_cases j <;> rfl
  rw [hδ, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_single (1 : Fin 2)
    (by
      intro b hb hbne
      fin_cases b <;> simp at hb hbne)
    (by
      intro hnot
      simp at hnot)

open CategoryTheory in
/-- On the base face `δ₂ : Δ¹ → Δ²`, the cone coordinate `x₂` is zero. -/
theorem faceMap_two_coord_two (x : stdSimplex ℝ (Fin 2)) :
    ((faceMap (2 : Fin 3) x : stdSimplex ℝ (Fin 3)) : Fin 3 → ℝ) 2 = 0 := by
  rw [faceMap_apply]
  change FunOnFinite.linearMap ℝ ℝ
      ((ConcreteCategory.hom (SimplexCategory.δ (2 : Fin 3))) : Fin 2 → Fin 3) x 2 = 0
  have hδ :
      ((ConcreteCategory.hom (SimplexCategory.δ (2 : Fin 3))) : Fin 2 → Fin 3) =
        (fun j : Fin 2 => (j.castSucc : Fin 3)) := by
    ext j
    fin_cases j <;> rfl
  rw [hδ, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero (by
    intro b hb
    fin_cases b <;> simp at hb)

open CategoryTheory in
/-- On the side face `δ₀ : Δ¹ → Δ²`, the coordinate `x₁` is the initial
`Δ¹` barycentric coordinate. -/
theorem faceMap_zero_coord_one (x : stdSimplex ℝ (Fin 2)) :
    ((faceMap (0 : Fin 3) x : stdSimplex ℝ (Fin 3)) : Fin 3 → ℝ) 1 = x 0 := by
  rw [faceMap_apply]
  change FunOnFinite.linearMap ℝ ℝ
      ((ConcreteCategory.hom (SimplexCategory.δ (0 : Fin 3))) : Fin 2 → Fin 3) x 1 = x 0
  have hδ :
      ((ConcreteCategory.hom (SimplexCategory.δ (0 : Fin 3))) : Fin 2 → Fin 3) =
        (fun j : Fin 2 => j.succ) := by
    ext j
    fin_cases j <;> rfl
  rw [hδ, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_single (0 : Fin 2)
    (by
      intro b hb hbne
      fin_cases b <;> simp at hb hbne)
    (by
      intro hnot
      simp at hnot)

open CategoryTheory in
/-- On the side face `δ₀ : Δ¹ → Δ²`, the coordinate `x₂` is the terminal
`Δ¹` barycentric coordinate. -/
theorem faceMap_zero_coord_two (x : stdSimplex ℝ (Fin 2)) :
    ((faceMap (0 : Fin 3) x : stdSimplex ℝ (Fin 3)) : Fin 3 → ℝ) 2 = x 1 := by
  rw [faceMap_apply]
  change FunOnFinite.linearMap ℝ ℝ
      ((ConcreteCategory.hom (SimplexCategory.δ (0 : Fin 3))) : Fin 2 → Fin 3) x 2 = x 1
  have hδ :
      ((ConcreteCategory.hom (SimplexCategory.δ (0 : Fin 3))) : Fin 2 → Fin 3) =
        (fun j : Fin 2 => j.succ) := by
    ext j
    fin_cases j <;> rfl
  rw [hδ, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_single (1 : Fin 2)
    (by
      intro b hb hbne
      fin_cases b <;> simp at hb hbne)
    (by
      intro hnot
      simp at hnot)

open CategoryTheory in
/-- On the side face `δ₁ : Δ¹ → Δ²`, the coordinate `x₁` is zero. -/
theorem faceMap_one_coord_one (x : stdSimplex ℝ (Fin 2)) :
    ((faceMap (1 : Fin 3) x : stdSimplex ℝ (Fin 3)) : Fin 3 → ℝ) 1 = 0 := by
  rw [faceMap_apply]
  change FunOnFinite.linearMap ℝ ℝ
      ((ConcreteCategory.hom (SimplexCategory.δ (1 : Fin 3))) : Fin 2 → Fin 3) x 1 = 0
  have hδ :
      ((ConcreteCategory.hom (SimplexCategory.δ (1 : Fin 3))) : Fin 2 → Fin 3) =
        (fun j : Fin 2 => if j = 0 then (0 : Fin 3) else 2) := by
    ext j
    fin_cases j <;> rfl
  rw [hδ, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero (by
    intro b hb
    fin_cases b <;> simp at hb)

open CategoryTheory in
/-- On the side face `δ₁ : Δ¹ → Δ²`, the coordinate `x₂` is the terminal
`Δ¹` barycentric coordinate. -/
theorem faceMap_one_coord_two (x : stdSimplex ℝ (Fin 2)) :
    ((faceMap (1 : Fin 3) x : stdSimplex ℝ (Fin 3)) : Fin 3 → ℝ) 2 = x 1 := by
  rw [faceMap_apply]
  change FunOnFinite.linearMap ℝ ℝ
      ((ConcreteCategory.hom (SimplexCategory.δ (1 : Fin 3))) : Fin 2 → Fin 3) x 2 = x 1
  have hδ :
      ((ConcreteCategory.hom (SimplexCategory.δ (1 : Fin 3))) : Fin 2 → Fin 3) =
        (fun j : Fin 2 => if j = 0 then (0 : Fin 3) else 2) := by
    ext j
    fin_cases j <;> rfl
  rw [hδ, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_single (1 : Fin 2)
    (by
      intro b hb hbne
      fin_cases b <;> simp at hb hbne)
    (by
      intro hnot
      simp at hnot)

/-- The `i`-th face of a singular `2`-simplex, as a singular `1`-simplex. -/
def face (F : TwoSimplex) (i : Fin 3) : OneSimplex := F.comp (faceMap i)

/-- The geometric edge of `Δ²` selected by the `i`-th face map, as a continuous
map from the unit interval. -/
def simplexEdge (i : Fin 3) : C(I, stdSimplex ℝ (Fin 3)) := (faceMap i).comp intervalToSimplex

@[simp] theorem simplexEdge_apply (i : Fin 3) (t : I) :
    simplexEdge i t = faceMap i (intervalToSimplex t) := rfl

/-- Vertex `k` of the standard `2`-simplex. -/
abbrev V (k : Fin 3) : stdSimplex ℝ (Fin 3) := stdSimplex.vertex k

theorem simplexEdge_zero (i : Fin 3) :
    simplexEdge i 0 = stdSimplex.vertex (ConcreteCategory.hom (SimplexCategory.δ i) 0) := by
  rw [simplexEdge_apply, intervalToSimplex_zero, faceMap_apply, stdSimplex.map_vertex]

theorem simplexEdge_one (i : Fin 3) :
    simplexEdge i 1 = stdSimplex.vertex (ConcreteCategory.hom (SimplexCategory.δ i) 1) := by
  rw [simplexEdge_apply, intervalToSimplex_one, faceMap_apply, stdSimplex.map_vertex]

/-- The edge `v₀ → v₁` of `Δ²`, realised by the face map `δ 2`. -/
def edge01 : Path (V 0) (V 1) where
  toContinuousMap := simplexEdge 2
  source' := by show simplexEdge 2 0 = V 0; rw [simplexEdge_zero]; congr 1
  target' := by show simplexEdge 2 1 = V 1; rw [simplexEdge_one]; congr 1

/-- The edge `v₁ → v₂` of `Δ²`, realised by the face map `δ 0`. -/
def edge12 : Path (V 1) (V 2) where
  toContinuousMap := simplexEdge 0
  source' := by show simplexEdge 0 0 = V 1; rw [simplexEdge_zero]; congr 1
  target' := by show simplexEdge 0 1 = V 2; rw [simplexEdge_one]; congr 1

/-- The edge `v₀ → v₂` of `Δ²`, realised by the face map `δ 1`. -/
def edge02 : Path (V 0) (V 2) where
  toContinuousMap := simplexEdge 1
  source' := by show simplexEdge 1 0 = V 0; rw [simplexEdge_zero]; congr 1
  target' := by show simplexEdge 1 1 = V 2; rw [simplexEdge_one]; congr 1

/-- Reading the face `δᵢF` in the unit-interval parameterisation is the same as
composing `F` with the geometric edge `simplexEdge i`. -/
theorem oneSimplexPath_face (F : TwoSimplex) (i : Fin 3) :
    oneSimplexPath (face F i) = F.comp (simplexEdge i) := by
  ext t; rfl

theorem simplexDisplacement_face (F : TwoSimplex) (i : Fin 3)
    {a b : stdSimplex ℝ (Fin 3)} (e : Path a b) (he : e.toContinuousMap = simplexEdge i) :
    simplexDisplacement (face F i) = pathDisplacement ((e.map F.continuous) : C(I, SphereOne)) := by
  rw [simplexDisplacement, oneSimplexPath_face]
  congr 1
  ext t
  show F (simplexEdge i t) = F (e t)
  rw [← he]; rfl

theorem simplexDisplacement_boundary (F : TwoSimplex) :
    simplexDisplacement (face F 0) - simplexDisplacement (face F 1)
      + simplexDisplacement (face F 2) = 0 := by
  haveI : SimplyConnectedSpace (stdSimplex ℝ (Fin 3)) :=
    CircleLifting.stdSimplex_simplyConnectedSpace 3
  -- The broken walk `v₀ → v₁ → v₂` and the direct edge `v₀ → v₂` are homotopic
  -- rel endpoints in the simply connected standard `2`-simplex.
  have hhom : (edge01.trans edge12).Homotopic edge02 :=
    SimplyConnectedSpace.paths_homotopic _ _
  -- Push the homotopy through `F`.
  have hmap := hhom.map F
  rw [Path.map_trans] at hmap
  -- Convert to a `HomotopicRel` between the corresponding maps `I → S¹`.
  have hrel : ((edge01.map F.continuous).trans (edge12.map F.continuous) : C(I, SphereOne)).HomotopicRel
      ((edge02.map F.continuous) : C(I, SphereOne)) {0, 1} := by
    obtain ⟨H⟩ := hmap
    exact ⟨H⟩
  -- Homotopy invariance + additivity of the displacement give the telescoping.
  have htel : pathDisplacement ((edge02.map F.continuous) : C(I, SphereOne))
      = pathDisplacement ((edge01.map F.continuous) : C(I, SphereOne))
        + pathDisplacement ((edge12.map F.continuous) : C(I, SphereOne)) := by
    rw [← pathDisplacement_homotopic hrel,
      pathDisplacement_trans (edge01.map F.continuous) (edge12.map F.continuous)]
  -- Identify each face displacement with the corresponding edge displacement.
  have h2 : simplexDisplacement (face F 2)
      = pathDisplacement ((edge01.map F.continuous) : C(I, SphereOne)) :=
    simplexDisplacement_face F 2 edge01 rfl
  have h0 : simplexDisplacement (face F 0)
      = pathDisplacement ((edge12.map F.continuous) : C(I, SphereOne)) :=
    simplexDisplacement_face F 0 edge12 rfl
  have h1 : simplexDisplacement (face F 1)
      = pathDisplacement ((edge02.map F.continuous) : C(I, SphereOne)) :=
    simplexDisplacement_face F 1 edge02 rfl
  rw [h0, h1, h2, htel]; ring

theorem simplexWinding_boundary (F : TwoSimplex) :
    simplexWinding (face F 0) - simplexWinding (face F 1) + simplexWinding (face F 2) = 0 := by
  simp only [simplexWinding]
  have hb := simplexDisplacement_boundary F
  linear_combination hb / (2 * Real.pi)

/-- The second barycentric coordinate of `intervalToSimplex t` is `t` itself.
This is the affine reparameterisation `t ↦ (1 - t, t)`. -/
theorem intervalToSimplex_coord_one (t : I) :
    ((intervalToSimplex t : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 = (t : ℝ) := rfl

noncomputable def coneBaseParam (x : stdSimplex ℝ (Fin 3)) : I :=
  if h : x 2 = (1 : ℝ) then 0 else
    ⟨x 1 / (1 - x 2), by
      have hx1nonneg : 0 ≤ x 1 := (mem_Icc_of_mem_stdSimplex x.2 1).1
      have hx2le : x 2 ≤ (1 : ℝ) := (mem_Icc_of_mem_stdSimplex x.2 2).2
      have hx2lt : x 2 < (1 : ℝ) := lt_of_le_of_ne hx2le h
      have hdenpos : 0 < 1 - x 2 := sub_pos.mpr hx2lt
      constructor
      · exact div_nonneg hx1nonneg (le_of_lt hdenpos)
      · rw [div_le_one hdenpos]
        have hsum : x 0 + x 1 + x 2 = (1 : ℝ) := by
          have hsum := stdSimplex.sum_eq_one x
          rw [Fin.sum_univ_three] at hsum
          exact hsum
        have hx0nonneg : 0 ≤ x 0 := (mem_Icc_of_mem_stdSimplex x.2 0).1
        linarith
    ⟩

/-- If `x₂ ≠ 1`, the cone base parameter is the expected normalized barycentric
coordinate `x₁ / (1 - x₂)`. -/
theorem coneBaseParam_coe_of_coord_two_ne_one (x : stdSimplex ℝ (Fin 3))
    (h : x 2 ≠ (1 : ℝ)) :
    (coneBaseParam x : ℝ) = x 1 / (1 - x 2) := by
  simp [coneBaseParam, h]

theorem continuousAt_coneBaseParam_coe_of_coord_two_ne_one
    (x : stdSimplex ℝ (Fin 3)) (h : x 2 ≠ (1 : ℝ)) :
    ContinuousAt (fun y : stdSimplex ℝ (Fin 3) => (coneBaseParam y : ℝ)) x := by
  let raw : stdSimplex ℝ (Fin 3) → ℝ := fun y => y 1 / (1 - y 2)
  have hc1 : ContinuousAt (fun y : stdSimplex ℝ (Fin 3) => y 1) x :=
    ((continuous_apply 1).comp continuous_subtype_val).continuousAt
  have hc2 : ContinuousAt (fun y : stdSimplex ℝ (Fin 3) => y 2) x :=
    ((continuous_apply 2).comp continuous_subtype_val).continuousAt
  have hraw : ContinuousAt raw x := by
    apply ContinuousAt.div
    · exact hc1
    · exact continuousAt_const.sub hc2
    · exact sub_ne_zero.mpr h.symm
  apply hraw.congr_of_eventuallyEq
  have hcoord_cont : Continuous (fun y : stdSimplex ℝ (Fin 3) => y 2) :=
    (continuous_apply 2).comp continuous_subtype_val
  filter_upwards [hcoord_cont.continuousAt.eventually (isOpen_ne.mem_nhds h)] with y hy
  unfold raw
  exact coneBaseParam_coe_of_coord_two_ne_one y hy

/-- Away from the apex, the cone base parameter is continuous as an
`I`-valued function, not merely after coercion to `ℝ`. -/
theorem continuousAt_coneBaseParam_of_coord_two_ne_one
    (x : stdSimplex ℝ (Fin 3)) (h : x 2 ≠ (1 : ℝ)) :
    ContinuousAt coneBaseParam x := by
  rw [ContinuousAt]
  rw [tendsto_subtype_rng]
  exact continuousAt_coneBaseParam_coe_of_coord_two_ne_one x h

/-- On the base face `δ₂`, the cone base parameter is exactly the original
`Δ¹` coordinate. -/
theorem coneBaseParam_faceMap_two_coe (x : stdSimplex ℝ (Fin 2)) :
    (coneBaseParam (faceMap (2 : Fin 3) x) : ℝ) = x 1 := by
  rw [coneBaseParam_coe_of_coord_two_ne_one]
  · rw [faceMap_two_coord_one, faceMap_two_coord_two]
    ring
  · rw [faceMap_two_coord_two]
    norm_num

theorem coneBaseParam_faceMap_zero_coe_of_not_apex (x : stdSimplex ℝ (Fin 2))
    (h : x 1 ≠ (1 : ℝ)) :
    (coneBaseParam (faceMap (0 : Fin 3) x) : ℝ) = 1 := by
  rw [coneBaseParam_coe_of_coord_two_ne_one]
  · rw [faceMap_zero_coord_one, faceMap_zero_coord_two]
    have hsum : x 0 + x 1 = (1 : ℝ) := by
      have hsum := stdSimplex.sum_eq_one x
      rw [Fin.sum_univ_two] at hsum
      exact hsum
    have hx0 : x 0 = 1 - x 1 := by linarith
    rw [hx0]
    exact div_self (sub_ne_zero.mpr h.symm)
  · rw [faceMap_zero_coord_two]
    exact h

/-- On the side face `δ₁`, away from the apex, the cone base parameter is `0`.
This is the initial-endpoint side of the lifted cone formula. -/
theorem coneBaseParam_faceMap_one_coe_of_not_apex (x : stdSimplex ℝ (Fin 2))
    (h : x 1 ≠ (1 : ℝ)) :
    (coneBaseParam (faceMap (1 : Fin 3) x) : ℝ) = 0 := by
  rw [coneBaseParam_coe_of_coord_two_ne_one]
  · rw [faceMap_one_coord_one]
    simp
  · rw [faceMap_one_coord_two]
    exact h

noncomputable def coneLiftAngle (γ : C(I, SphereOne)) (x : stdSimplex ℝ (Fin 3)) : ℝ :=
  (1 - x 2) * pathLift γ (coneBaseParam x) + x 2 * pathLift γ 0

/-- Shifted form of the lifted cone angle.  This isolates the vanishing factor
`1 - x₂` at the apex. -/
theorem coneLiftAngle_sub_start
    (γ : C(I, SphereOne)) (x : stdSimplex ℝ (Fin 3)) :
    coneLiftAngle γ x - pathLift γ 0 =
      (1 - x 2) * (pathLift γ (coneBaseParam x) - pathLift γ 0) := by
  unfold coneLiftAngle
  ring

/-- Uniform apex estimate for the lifted cone angle.  If the shifted lift is
bounded by `C`, then the distance from the cone angle to the apex angle is at
most `(1 - x₂) * C`.  Since `1 - x₂ → 0` at the apex, this is the squeeze
estimate that remains to be fed into the final continuity proof. -/
theorem norm_coneLiftAngle_sub_start_le
    (γ : C(I, SphereOne)) (C : ℝ)
    (hC : ∀ t : I, ‖pathLift γ t - pathLift γ 0‖ ≤ C)
    (x : stdSimplex ℝ (Fin 3)) :
    ‖coneLiftAngle γ x - pathLift γ 0‖ ≤ (1 - x 2) * C := by
  rw [coneLiftAngle_sub_start]
  have hnonneg : 0 ≤ 1 - x 2 := by
    have hx2le : x 2 ≤ (1 : ℝ) := (mem_Icc_of_mem_stdSimplex x.2 2).2
    linarith
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact mul_le_mul_of_nonneg_left (hC (coneBaseParam x)) hnonneg

/-- The lifted cone angle tends to the apex lift value at the cone apex.  This is
the analytic heart of the cone construction: compactness bounds the shifted lift,
and the barycentric factor `1 - x₂` squeezes the shifted term to zero. -/
theorem coneLiftAngle_tendsto_apex (γ : C(I, SphereOne)) :
    Filter.Tendsto (coneLiftAngle γ) (𝓝 (stdSimplex.vertex (2 : Fin 3))) (𝓝 (pathLift γ 0)) := by
  obtain ⟨C, hC⟩ := pathLift_shifted_exists_norm_bound γ
  have hbound : ∀ x : stdSimplex ℝ (Fin 3),
      ‖coneLiftAngle γ x - pathLift γ 0‖ ≤ (1 - x 2) * C :=
    norm_coneLiftAngle_sub_start_le γ C hC
  have hscale : Filter.Tendsto (fun x : stdSimplex ℝ (Fin 3) => (1 - x 2) * C)
      (𝓝 (stdSimplex.vertex (2 : Fin 3))) (𝓝 0) := by
    have hx2 : Filter.Tendsto (fun x : stdSimplex ℝ (Fin 3) => x 2)
        (𝓝 (stdSimplex.vertex (2 : Fin 3))) (𝓝 (1 : ℝ)) := by
      have hc : Continuous (fun x : stdSimplex ℝ (Fin 3) => x 2) :=
        (continuous_apply 2).comp continuous_subtype_val
      exact hc.tendsto (stdSimplex.vertex (2 : Fin 3))
    have hsub : Filter.Tendsto (fun x : stdSimplex ℝ (Fin 3) => 1 - x 2)
        (𝓝 (stdSimplex.vertex (2 : Fin 3))) (𝓝 (0 : ℝ)) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hx2
      simpa using h
    have hmul := hsub.mul (tendsto_const_nhds (x := C))
    simpa using hmul
  have hdiff : Filter.Tendsto (fun x : stdSimplex ℝ (Fin 3) => coneLiftAngle γ x - pathLift γ 0)
      (𝓝 (stdSimplex.vertex (2 : Fin 3))) (𝓝 0) := by
    exact squeeze_zero_norm hbound hscale
  have hnorm : Filter.Tendsto (fun x : stdSimplex ℝ (Fin 3) => ‖coneLiftAngle γ x - pathLift γ 0‖)
      (𝓝 (stdSimplex.vertex (2 : Fin 3))) (𝓝 0) := by
    simpa using hdiff.norm
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

/-- Away from the apex, the lifted cone angle is continuous by ordinary
coordinate arithmetic and continuity of the lifted path. -/
theorem continuousAt_coneLiftAngle_of_coord_two_ne_one
    (γ : C(I, SphereOne)) (x : stdSimplex ℝ (Fin 3)) (h : x 2 ≠ (1 : ℝ)) :
    ContinuousAt (coneLiftAngle γ) x := by
  unfold coneLiftAngle
  have hparam : ContinuousAt coneBaseParam x :=
    continuousAt_coneBaseParam_of_coord_two_ne_one x h
  have hpath :
      ContinuousAt (fun y : stdSimplex ℝ (Fin 3) => pathLift γ (coneBaseParam y)) x :=
    (pathLift γ).continuous.continuousAt.comp hparam
  have hc2 : ContinuousAt (fun y : stdSimplex ℝ (Fin 3) => y 2) x :=
    ((continuous_apply 2).comp continuous_subtype_val).continuousAt
  exact ((continuousAt_const.sub hc2).mul hpath).add (hc2.mul continuousAt_const)

def coneCirclePoint (γ : C(I, SphereOne)) (x : stdSimplex ℝ (Fin 3)) : SphereOne :=
  trigCirclePoint (coneLiftAngle γ x)

/-- The pointwise `S¹` cone tends to the basepoint at the apex. -/
theorem coneCirclePoint_tendsto_apex (γ : C(I, SphereOne)) :
    Filter.Tendsto (coneCirclePoint γ) (𝓝 (stdSimplex.vertex (2 : Fin 3))) (𝓝 (γ 0)) := by
  have htrig := continuous_trigCirclePoint.tendsto (pathLift γ 0)
  have ht := htrig.comp (coneLiftAngle_tendsto_apex γ)
  have h0 : trigCirclePoint (pathLift γ 0) = γ 0 := by
    exact congrFun (pathLift_lifts γ) 0
  rw [h0] at ht
  exact ht

theorem continuousAt_coneCirclePoint_apex (γ : C(I, SphereOne)) :
    ContinuousAt (coneCirclePoint γ) (stdSimplex.vertex (2 : Fin 3)) := by
  change Filter.Tendsto (coneCirclePoint γ) (𝓝 (stdSimplex.vertex (2 : Fin 3)))
    (𝓝 (coneCirclePoint γ (stdSimplex.vertex (2 : Fin 3))))
  have hapex : coneCirclePoint γ (stdSimplex.vertex (2 : Fin 3)) = γ 0 := by
    unfold coneCirclePoint coneLiftAngle
    change trigCirclePoint
        ((1 - (1 : ℝ)) * pathLift γ (coneBaseParam (stdSimplex.vertex (2 : Fin 3))) +
          (1 : ℝ) * pathLift γ 0) = γ 0
    simp
    exact congrFun (pathLift_lifts γ) 0
  rw [hapex]
  exact coneCirclePoint_tendsto_apex γ

/-- Away from the apex, `coneCirclePoint` is continuous by composing the
non-apex continuity of `coneLiftAngle` with the circle covering map. -/
theorem continuousAt_coneCirclePoint_of_coord_two_ne_one
    (γ : C(I, SphereOne)) (x : stdSimplex ℝ (Fin 3)) (h : x 2 ≠ (1 : ℝ)) :
    ContinuousAt (coneCirclePoint γ) x := by
  unfold coneCirclePoint
  exact continuous_trigCirclePoint.continuousAt.comp
    (continuousAt_coneLiftAngle_of_coord_two_ne_one γ x h)

/-- In `Δ²`, the condition `x₂ = 1` forces the point to be the apex vertex
`v₂`. -/
theorem stdSimplex_eq_vertex_two_of_coord_two_eq_one
    (x : stdSimplex ℝ (Fin 3)) (h : x 2 = (1 : ℝ)) :
    x = stdSimplex.vertex (2 : Fin 3) := by
  ext i
  fin_cases i
  · have hsum : x 0 + x 1 + x 2 = (1 : ℝ) := by
      have hsum := stdSimplex.sum_eq_one x
      rw [Fin.sum_univ_three] at hsum
      exact hsum
    have hx0nonneg : 0 ≤ x 0 := (mem_Icc_of_mem_stdSimplex x.2 0).1
    have hx1nonneg : 0 ≤ x 1 := (mem_Icc_of_mem_stdSimplex x.2 1).1
    have hx0 : x 0 = 0 := by linarith
    simpa using hx0
  · have hsum : x 0 + x 1 + x 2 = (1 : ℝ) := by
      have hsum := stdSimplex.sum_eq_one x
      rw [Fin.sum_univ_three] at hsum
      exact hsum
    have hx0nonneg : 0 ≤ x 0 := (mem_Icc_of_mem_stdSimplex x.2 0).1
    have hx1nonneg : 0 ≤ x 1 := (mem_Icc_of_mem_stdSimplex x.2 1).1
    have hx1 : x 1 = 0 := by linarith
    simpa using hx1
  · simpa using h

theorem continuous_coneCirclePoint (γ : C(I, SphereOne)) :
    Continuous (coneCirclePoint γ) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : x 2 = (1 : ℝ)
  · rw [stdSimplex_eq_vertex_two_of_coord_two_eq_one x h]
    exact continuousAt_coneCirclePoint_apex γ
  · exact continuousAt_coneCirclePoint_of_coord_two_ne_one γ x h

/-- Path-parametric base-face version: on `δ₂`, the lifted cone angle agrees with
the lifted path. -/
theorem coneLiftAngle_faceMap_two (γ : C(I, SphereOne))
    (x : stdSimplex ℝ (Fin 2)) :
    coneLiftAngle γ (faceMap (2 : Fin 3) x) =
      pathLift γ (stdSimplexHomeomorphUnitInterval x) := by
  unfold coneLiftAngle
  have h2 : ((faceMap (2 : Fin 3) x : stdSimplex ℝ (Fin 3)) : Fin 3 → ℝ) 2 = 0 :=
    faceMap_two_coord_two x
  have hp : coneBaseParam (faceMap (2 : Fin 3) x) = stdSimplexHomeomorphUnitInterval x := by
    ext
    exact coneBaseParam_faceMap_two_coe x
  rw [h2, hp]
  ring

theorem coneCirclePoint_faceMap_two (γ : C(I, SphereOne))
    (x : stdSimplex ℝ (Fin 2)) :
    coneCirclePoint γ (faceMap (2 : Fin 3) x) = oneSimplexOfPath γ x := by
  unfold coneCirclePoint oneSimplexOfPath
  rw [coneLiftAngle_faceMap_two]
  exact congrFun (pathLift_lifts γ) (stdSimplexHomeomorphUnitInterval x)

/-- Arbitrary-side-face version for `δ₁`: the lifted cone angle is constant on
the whole side face. -/
theorem coneLiftAngle_faceMap_one (γ : C(I, SphereOne))
    (x : stdSimplex ℝ (Fin 2)) :
    coneLiftAngle γ (faceMap (1 : Fin 3) x) = pathLift γ 0 := by
  unfold coneLiftAngle
  have h2 : ((faceMap (1 : Fin 3) x : stdSimplex ℝ (Fin 3)) : Fin 3 → ℝ) 2 = x 1 :=
    faceMap_one_coord_two x
  rw [h2]
  by_cases hx : x 1 = (1 : ℝ)
  · rw [hx]
    simp
  · have hparam : (coneBaseParam (faceMap (1 : Fin 3) x) : ℝ) = 0 :=
      coneBaseParam_faceMap_one_coe_of_not_apex x hx
    have hp : coneBaseParam (faceMap (1 : Fin 3) x) = (0 : I) := by
      ext
      exact hparam
    rw [hp]
    ring

/-- Arbitrary-side-face formula for `δ₀` without closing the edge.  This is the
terminal-return side of the cone: it linearly joins the terminal lift of the edge
back to its initial lift. -/
theorem coneLiftAngle_faceMap_zero
    (γ : C(I, SphereOne)) (x : stdSimplex ℝ (Fin 2)) :
    coneLiftAngle γ (faceMap (0 : Fin 3) x) =
      (1 - x 1) * pathLift γ 1 + x 1 * pathLift γ 0 := by
  unfold coneLiftAngle
  have h2 : ((faceMap (0 : Fin 3) x : stdSimplex ℝ (Fin 3)) : Fin 3 → ℝ) 2 = x 1 :=
    faceMap_zero_coord_two x
  rw [h2]
  by_cases hx : x 1 = (1 : ℝ)
  · rw [hx]
    simp
  · have hparam : (coneBaseParam (faceMap (0 : Fin 3) x) : ℝ) = 1 :=
      coneBaseParam_faceMap_zero_coe_of_not_apex x hx
    have hp : coneBaseParam (faceMap (0 : Fin 3) x) = (1 : I) := by
      ext
      exact hparam
    rw [hp]

/-- The concrete terminal-return side of the cone over a path. -/
noncomputable def coneTerminalSide (γ : C(I, SphereOne)) : OneSimplex where
  toFun x := trigCirclePoint ((1 - x 1) * pathLift γ 1 + x 1 * pathLift γ 0)
  continuous_toFun := by
    have hc1 : Continuous (fun x : stdSimplex ℝ (Fin 2) => x 1) :=
      (continuous_apply 1).comp continuous_subtype_val
    exact continuous_trigCirclePoint.comp
      (((continuous_const.sub hc1).mul continuous_const).add (hc1.mul continuous_const))

/-- The concrete constant singular edge at a point of the circle. -/
def constantOneSimplex (p : SphereOne) : OneSimplex :=
  ContinuousMap.const (stdSimplex ℝ (Fin 2)) p

theorem coneCirclePoint_faceMap_one (γ : C(I, SphereOne))
    (x : stdSimplex ℝ (Fin 2)) :
    coneCirclePoint γ (faceMap (1 : Fin 3) x) = γ 0 := by
  unfold coneCirclePoint
  rw [coneLiftAngle_faceMap_one]
  exact congrFun (pathLift_lifts γ) 0

theorem coneCirclePoint_faceMap_zero
    (γ : C(I, SphereOne)) (x : stdSimplex ℝ (Fin 2)) :
    coneCirclePoint γ (faceMap (0 : Fin 3) x) = coneTerminalSide γ x := by
  unfold coneCirclePoint coneTerminalSide
  rw [coneLiftAngle_faceMap_zero]
  rfl

def coneCircleMapOfContinuous (γ : C(I, SphereOne))
    (hcont : Continuous (coneCirclePoint γ)) : TwoSimplex where
  toFun := coneCirclePoint γ
  continuous_toFun := hcont

/-- Path-parametric base face of the cone. -/
theorem coneCircleMapOfContinuous_face_two_path (γ : C(I, SphereOne))
    (hcont : Continuous (coneCirclePoint γ)) :
    face (coneCircleMapOfContinuous γ hcont) (2 : Fin 3) = oneSimplexOfPath γ := by
  ext x
  change coneCirclePoint γ (faceMap (2 : Fin 3) x) = oneSimplexOfPath γ x
  exact coneCirclePoint_faceMap_two γ x

/-- The `δ₀` face of the cone is the terminal-return side.  This is the open-edge
face formula needed before side terms are cancelled in a multi-edge prism. -/
theorem coneCircleMapOfContinuous_face_zero (γ : C(I, SphereOne))
    (hcont : Continuous (coneCirclePoint γ)) :
    face (coneCircleMapOfContinuous γ hcont) (0 : Fin 3) = coneTerminalSide γ := by
  ext x
  exact coneCirclePoint_faceMap_zero γ x

/-- The `δ₁` face of the cone is the constant edge at the cone apex. -/
theorem coneCircleMapOfContinuous_face_one (γ : C(I, SphereOne))
    (hcont : Continuous (coneCirclePoint γ)) :
    face (coneCircleMapOfContinuous γ hcont) (1 : Fin 3) = constantOneSimplex (γ 0) := by
  ext x
  unfold constantOneSimplex
  exact coneCirclePoint_faceMap_one γ x

/-- The fundamental singular `1`-simplex of `CircleFundamentalSimplex`, read in the
unit-interval parameterisation, is exactly the fundamental once-around loop. -/
theorem oneSimplexPath_fundamental :
    oneSimplexPath CircleFundamentalSimplex.fundamentalCirclePathMap = fundamentalLoop := by
  ext t
  show trigCirclePoint (2 * Real.pi * ((intervalToSimplex t : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1)
      = trigCirclePoint (2 * Real.pi * (t : ℝ))
  rw [intervalToSimplex_coord_one]

/-- **The displacement of the fundamental singular `1`-simplex is one full turn.** -/
theorem simplexDisplacement_fundamental :
    simplexDisplacement CircleFundamentalSimplex.fundamentalCirclePathMap = 2 * Real.pi := by
  rw [simplexDisplacement, oneSimplexPath_fundamental, pathDisplacement_fundamentalLoop]

/-- **The winding invariant is a left inverse to the fundamental class.**  The
winding number of the once-around fundamental singular `1`-simplex is `1`. -/
theorem simplexWinding_fundamental :
    simplexWinding CircleFundamentalSimplex.fundamentalCirclePathMap = 1 := by
  rw [simplexWinding, simplexDisplacement_fundamental]
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  field_simp

theorem displacementSum_cyclic_intMul {k : ℕ} (f : Fin k → C(I, SphereOne))
    (hconn : ∀ i : Fin k, (f i) 1 = (f (finRotate k i)) 0) :
    ∃ m : ℤ, ∑ i, pathDisplacement (f i) = (m : ℝ) * (2 * Real.pi) := by
  have hjunc : ∀ i : Fin k, ∃ m : ℤ,
      pathLift (f i) 1 - pathLift (f (finRotate k i)) 0 = (m : ℝ) * (2 * Real.pi) := by
    intro i
    have h1 : trigCirclePoint (pathLift (f i) 1) = (f i) 1 :=
      congrFun (pathLift_lifts (f i)) 1
    have h0 : trigCirclePoint (pathLift (f (finRotate k i)) 0) = (f (finRotate k i)) 0 :=
      congrFun (pathLift_lifts (f (finRotate k i))) 0
    have hfib :
        trigCirclePoint (pathLift (f i) 1)
          = trigCirclePoint (pathLift (f (finRotate k i)) 0) := by
      rw [h1, h0]; exact hconn i
    obtain ⟨m, hm⟩ := (CircleLifting.trigCirclePoint_eq_iff _ _).1 hfib
    exact ⟨m, by rw [hm]; ring⟩
  choose m hm using hjunc
  refine ⟨∑ i, m i, ?_⟩
  calc
    ∑ i, pathDisplacement (f i)
        = ∑ i, (pathLift (f i) 1 - pathLift (f i) 0) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          exact pathDisplacement_self (f i)
    _ = (∑ i, pathLift (f i) 1) - ∑ i, pathLift (f i) 0 := by
          rw [Finset.sum_sub_distrib]
    _ = (∑ i, pathLift (f i) 1) - ∑ i, pathLift (f (finRotate k i)) 0 := by
          congr 1
          exact (Equiv.sum_comp (finRotate k) (fun i => pathLift (f i) 0)).symm
    _ = ∑ i, (pathLift (f i) 1 - pathLift (f (finRotate k i)) 0) := by
          rw [Finset.sum_sub_distrib]
    _ = ∑ i, ((m i : ℝ) * (2 * Real.pi)) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          exact hm i
    _ = (∑ i, m i : ℤ) * (2 * Real.pi) := by
          rw [← Finset.sum_mul]; push_cast; ring

/-- A singular `2`-simplex in the singular simplicial set of
`TopCat.sphere 1`. -/
abbrev SingularTwoSimplex : Type :=
  (TopCat.toSSet.obj (TopCat.sphere 1)).obj (op (SimplexCategory.mk 2))

/-- A singular `1`-simplex in the singular simplicial set of
`TopCat.sphere 1`. -/
abbrev SingularOneSimplex : Type :=
  (TopCat.toSSet.obj (TopCat.sphere 1)).obj (op (SimplexCategory.mk 1))

/-- A singular `0`-simplex in the singular simplicial set of
`TopCat.sphere 1`. -/
abbrev SingularZeroSimplex : Type :=
  (TopCat.toSSet.obj (TopCat.sphere 1)).obj (op (SimplexCategory.mk 0))

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The free module on the singular `0`-simplices of `TopCat.sphere 1`. -/
abbrev singularZeroChainFree : ModuleCat ℤ :=
  (ModuleCat.free ℤ).obj SingularZeroSimplex

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The raw singular chain group `C₀(S¹;ℤ)` maps to the explicit free module on
singular `0`-simplices by sending each coproduct summand to the corresponding
free generator. -/
noncomputable def singularZeroChainToFree :
    sphereOneSingularIntChainComplex.X 0 ⟶ singularZeroChainFree :=
  Sigma.desc (fun s : SingularZeroSimplex =>
    ModuleCat.ofHom
      (LinearMap.toSpanSingleton ℤ singularZeroChainFree (ModuleCat.freeMk s)))

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The free module on the singular `1`-simplices of `TopCat.sphere 1`. -/
abbrev singularOneChainFree : ModuleCat ℤ :=
  (ModuleCat.free ℤ).obj SingularOneSimplex

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The free module on the singular `2`-simplices of `TopCat.sphere 1`. -/
abbrev singularTwoChainFree : ModuleCat ℤ :=
  (ModuleCat.free ℤ).obj SingularTwoSimplex

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The raw singular chain group `C₁(S¹;ℤ)` maps to the explicit free module on
singular `1`-simplices by sending each coproduct summand to the corresponding
free generator. -/
noncomputable def singularOneChainToFree :
    sphereOneSingularIntChainComplex.X 1 ⟶ singularOneChainFree :=
  Sigma.desc (fun s : SingularOneSimplex =>
    ModuleCat.ofHom
      (LinearMap.toSpanSingleton ℤ singularOneChainFree (ModuleCat.freeMk s)))

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The explicit free module on singular `1`-simplices maps back to `C₁(S¹;ℤ)` by
sending each free generator to the matching coproduct summand generator. -/
noncomputable def singularOneChainFreeToChain :
    singularOneChainFree ⟶ sphereOneSingularIntChainComplex.X 1 :=
  ModuleCat.freeDesc (fun s : SingularOneSimplex =>
    ModuleCat.Hom.hom
      (Sigma.ι (fun _ : SingularOneSimplex => ModuleCat.of ℤ ℤ) s) 1)

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The explicit free module on singular `2`-simplices maps back to `C₂(S¹;ℤ)` by
sending each free generator to the matching coproduct summand generator. -/
noncomputable def singularTwoChainFreeToChain :
    singularTwoChainFree ⟶ sphereOneSingularIntChainComplex.X 2 :=
  ModuleCat.freeDesc (fun s : SingularTwoSimplex =>
    ModuleCat.Hom.hom
      (Sigma.ι (fun _ : SingularTwoSimplex => ModuleCat.of ℤ ℤ) s) 1)

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Mathlib's raw `C₂(S¹;ℤ)` chain group maps to the explicit free module on
singular `2`-simplices by sending each coproduct summand generator to the
corresponding free singleton.  This is the `C₂` analog of
`singularOneChainToFree` and `singularZeroChainToFree`. -/
noncomputable def singularTwoChainToFree :
    sphereOneSingularIntChainComplex.X 2 ⟶ singularTwoChainFree :=
  Sigma.desc (fun s : SingularTwoSimplex =>
    ModuleCat.ofHom
      (LinearMap.toSpanSingleton ℤ singularTwoChainFree (ModuleCat.freeMk s)))

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The explicit free-module boundary on singular `1`-simplices: each directed
edge maps to terminal `0`-face minus initial `0`-face. -/
noncomputable def singularOneBoundaryFree :
    singularOneChainFree ⟶ singularZeroChainFree :=
  ModuleCat.freeDesc (fun s : SingularOneSimplex =>
    ModuleCat.freeMk ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (0 : Fin 2) s) -
      ModuleCat.freeMk ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (1 : Fin 2) s))

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The explicit free-module boundary on singular `2`-simplices: the alternating
sum of its three singular `1`-faces. -/
noncomputable def singularTwoBoundaryFree :
    singularTwoChainFree ⟶ singularOneChainFree :=
  ModuleCat.freeDesc (fun s : SingularTwoSimplex =>
    ModuleCat.freeMk ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (0 : Fin 3) s) -
      ModuleCat.freeMk ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (1 : Fin 3) s) +
      ModuleCat.freeMk ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (2 : Fin 3) s))

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- On a singular generator summand, `singularOneChainToFree` is exactly the
corresponding free-module singleton map. -/
theorem singularOneChainToFree_ι (s : SingularOneSimplex) :
    Sigma.ι (fun _ : SingularOneSimplex => ModuleCat.of ℤ ℤ) s ≫ singularOneChainToFree =
      ModuleCat.ofHom
        (LinearMap.toSpanSingleton ℤ singularOneChainFree (ModuleCat.freeMk s)) := by
  rw [singularOneChainToFree, Sigma.ι_desc]

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- On a free generator, `singularOneChainFreeToChain` is the matching singular
chain coproduct generator. -/
theorem singularOneChainFreeToChain_freeMk (s : SingularOneSimplex) :
    ModuleCat.Hom.hom singularOneChainFreeToChain (ModuleCat.freeMk s) =
      ModuleCat.Hom.hom
        (Sigma.ι (fun _ : SingularOneSimplex => ModuleCat.of ℤ ℤ) s) 1 := by
  rw [singularOneChainFreeToChain, ModuleCat.freeDesc_apply]

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The explicit free boundary sends a free singular `1`-simplex generator to
terminal `0`-face minus initial `0`-face. -/
theorem singularOneBoundaryFree_freeMk (s : SingularOneSimplex) :
    ModuleCat.Hom.hom singularOneBoundaryFree (ModuleCat.freeMk s) =
      ModuleCat.freeMk ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (0 : Fin 2) s) -
        ModuleCat.freeMk ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (1 : Fin 2) s) := by
  rw [singularOneBoundaryFree, ModuleCat.freeDesc_apply]

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The explicit free boundary sends a free singular `2`-simplex generator to the
alternating sum of its three singular `1`-faces. -/
theorem singularTwoBoundaryFree_freeMk (s : SingularTwoSimplex) :
    ModuleCat.Hom.hom singularTwoBoundaryFree (ModuleCat.freeMk s) =
      ModuleCat.freeMk ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (0 : Fin 3) s) -
        ModuleCat.freeMk ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (1 : Fin 3) s) +
        ModuleCat.freeMk ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (2 : Fin 3) s) := by
  rw [singularTwoBoundaryFree, ModuleCat.freeDesc_apply]

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The constant singular `1`-simplex at a point of `S¹`. -/
noncomputable def constantSingularOneSimplex (p : SphereOne) : SingularOneSimplex :=
  (TopCat.toSSetObjEquiv (TopCat.sphere 1) (op (SimplexCategory.mk 1))).symm
    (ContinuousMap.const (stdSimplex ℝ (Fin 2)) p)

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The constant singular `2`-simplex at a point of `S¹`. -/
noncomputable def constantSingularTwoSimplex (p : SphereOne) : SingularTwoSimplex :=
  (TopCat.toSSetObjEquiv (TopCat.sphere 1) (op (SimplexCategory.mk 2))).symm
    (ContinuousMap.const (stdSimplex ℝ (Fin 3)) p)

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Every face of the constant singular `2`-simplex is the constant singular
`1`-simplex at the same point. -/
theorem constantSingularTwoSimplex_face (p : SphereOne) (i : Fin 3) :
    (TopCat.toSSet.obj (TopCat.sphere 1)).δ i (constantSingularTwoSimplex p) =
      constantSingularOneSimplex p := by
  apply (TopCat.toSSetObjEquiv (TopCat.sphere 1) (op (SimplexCategory.mk 1))).injective
  dsimp [constantSingularTwoSimplex, constantSingularOneSimplex,
    TopCat.toSSetObjEquiv, TopCat.toSSet,
    CategoryTheory.Presheaf.restrictedULiftYoneda,
    CategoryTheory.SimplicialObject.δ,
    CategoryTheory.ConcreteCategory.homEquiv,
    Homeomorph.continuousMapCongr, face, faceMap]
  ext x
  rfl

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The constant singular `1`-simplex bounds the constant singular `2`-simplex in
the explicit free chain complex.  This is the degenerate base case of the
null-homotopy prism construction. -/
theorem constantSingularOneSimplex_free_boundary (p : SphereOne) :
    ModuleCat.Hom.hom singularTwoBoundaryFree
      (ModuleCat.freeMk (constantSingularTwoSimplex p)) =
        ModuleCat.freeMk (constantSingularOneSimplex p) := by
  rw [singularTwoBoundaryFree_freeMk]
  rw [constantSingularTwoSimplex_face p 0,
    constantSingularTwoSimplex_face p 1,
    constantSingularTwoSimplex_face p 2]
  abel

/-- Terminal vertex of a directed singular edge, matching the positive boundary
term. -/
def edgeTerminal (e : SingularOneSimplex) : SingularZeroSimplex :=
  (TopCat.toSSet.obj (TopCat.sphere 1)).δ (0 : Fin 2) e

/-- Initial vertex of a directed singular edge, matching the negative boundary
term. -/
def edgeInitial (e : SingularOneSimplex) : SingularZeroSimplex :=
  (TopCat.toSSet.obj (TopCat.sphere 1)).δ (1 : Fin 2) e

/-- Incidence coefficient of a directed singular edge at a singular vertex:
`+1` at the terminal vertex, `-1` at the initial vertex, and the algebraic sum
when both endpoints coincide. -/
def incidenceCoeff [DecidableEq SingularZeroSimplex]
    (e : SingularOneSimplex) (v : SingularZeroSimplex) : ℤ :=
  (if edgeTerminal e = v then 1 else 0) - (if edgeInitial e = v then 1 else 0)

/-- Orientation for an occurrence of a singular edge in a directed walk.  Backward
orientation represents the negative of the raw singular edge. -/
inductive EdgeOrientation where
  | forward
  | backward
  deriving DecidableEq

/-- A singular edge together with a traversal orientation. -/
structure OrientedSingularEdge where
  edge : SingularOneSimplex
  orientation : EdgeOrientation

/-- Initial vertex of an oriented singular edge occurrence. -/
def OrientedSingularEdge.initial (o : OrientedSingularEdge) : SingularZeroSimplex :=
  match o.orientation with
  | .forward => edgeInitial o.edge
  | .backward => edgeTerminal o.edge

/-- Terminal vertex of an oriented singular edge occurrence. -/
def OrientedSingularEdge.terminal (o : OrientedSingularEdge) : SingularZeroSimplex :=
  match o.orientation with
  | .forward => edgeTerminal o.edge
  | .backward => edgeInitial o.edge

/-- Free edge-chain contribution of one oriented singular edge occurrence. -/
noncomputable def OrientedSingularEdge.chain (o : OrientedSingularEdge) :
    singularOneChainFree :=
  match o.orientation with
  | .forward => ModuleCat.freeMk o.edge
  | .backward => - ModuleCat.freeMk o.edge

/-- Coefficient of an edge in the explicit free `C₁` module. -/
def edgeCoeff (c : singularOneChainFree) (e : SingularOneSimplex) : ℤ :=
  c.toFun e

/-- Coefficient of a vertex in the explicit free `C₀` module. -/
def vertexCoeff (z : singularZeroChainFree) (v : SingularZeroSimplex) : ℤ :=
  z.toFun v

/-- Boundary coefficient at a vertex for a free edge-chain. -/
def vertexBoundaryCoeff (c : singularOneChainFree) (v : SingularZeroSimplex) : ℤ :=
  vertexCoeff (ModuleCat.Hom.hom singularOneBoundaryFree c) v

/-- Support of a free edge-chain. -/
def edgeSupport (c : singularOneChainFree) : Finset SingularOneSimplex :=
  c.support

/-- A free edge-chain has empty support exactly when it is zero. -/
theorem edgeSupport_eq_empty_iff (c : singularOneChainFree) :
    edgeSupport c = ∅ ↔ c = 0 := by
  unfold edgeSupport
  exact Finsupp.support_eq_empty

/-- Edge membership in support is nonzero coefficient. -/
theorem mem_edgeSupport_iff (c : singularOneChainFree) (e : SingularOneSimplex) :
    e ∈ edgeSupport c ↔ edgeCoeff c e ≠ 0 := by
  unfold edgeSupport edgeCoeff
  exact Finsupp.mem_support_iff

/-- If a finite integer sum is zero and one summand is positive, then some
summand is negative.  This is the finite algebra step behind the balanced-flow
"next edge" argument. -/
theorem exists_negative_of_sum_zero_of_positive
    {α : Type} [DecidableEq α] (s : Finset α) (f : α → ℤ)
    {a : α} (ha : a ∈ s) (hpos : 0 < f a)
    (hsum : ∑ x ∈ s, f x = 0) :
    ∃ b ∈ s, f b < 0 := by
  by_contra hnone
  push_neg at hnone
  have hnonneg : ∀ x ∈ s, 0 ≤ f x := by
    intro x hx
    exact hnone x hx
  have hle : f a ≤ ∑ x ∈ s, f x := by
    exact Finset.single_le_sum (fun x hx => hnonneg x hx) ha
  have hsum_pos : 0 < ∑ x ∈ s, f x := lt_of_lt_of_le hpos hle
  omega

/-- Choose the traversal orientation suggested by an integer coefficient:
positive coefficients are followed forward, negative coefficients backward. -/
def orientationOfCoeff (n : ℤ) : EdgeOrientation :=
  if 0 < n then .forward else .backward

/-- A supported edge of a flow, oriented according to the sign of its coefficient. -/
def orientedEdgeOfCoeff (c : singularOneChainFree) (e : SingularOneSimplex) :
    OrientedSingularEdge where
  edge := e
  orientation := orientationOfCoeff (edgeCoeff c e)

/-- Boundary coefficient of a single directed edge at a vertex.  It is `+1` at
the terminal endpoint, `-1` at the initial endpoint, and the algebraic sum if the
two endpoints coincide. -/
theorem vertexBoundaryCoeff_freeMk [DecidableEq SingularZeroSimplex]
    (e : SingularOneSimplex) (v : SingularZeroSimplex) :
    vertexBoundaryCoeff (ModuleCat.freeMk e) v =
      incidenceCoeff e v := by
  unfold vertexBoundaryCoeff vertexCoeff
  rw [singularOneBoundaryFree_freeMk]
  unfold incidenceCoeff edgeTerminal edgeInitial
  change ((ModuleCat.freeMk ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (0 : Fin 2) e) -
      ModuleCat.freeMk ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (1 : Fin 2) e) :
        SingularZeroSimplex →₀ ℤ) v) = _
  rw [Finsupp.sub_apply]
  by_cases ht : (TopCat.toSSet.obj (TopCat.sphere 1)).δ (0 : Fin 2) e = v
  · by_cases hi : (TopCat.toSSet.obj (TopCat.sphere 1)).δ (1 : Fin 2) e = v
    · simp [ModuleCat.freeMk, ht, hi]
    · simp [ModuleCat.freeMk, ht, hi]
  · by_cases hi : (TopCat.toSSet.obj (TopCat.sphere 1)).δ (1 : Fin 2) e = v
    · simp [ModuleCat.freeMk, ht, hi]
    · simp [ModuleCat.freeMk, ht, hi]

/-- The incidence-sum expression for the boundary coefficient of a finite free
edge-chain.  Proving `vertexBoundaryCoeff_eq_incidenceSum` below is the local
finite-support algebra needed for the support-decreasing graph proof. -/
def boundaryIncidenceSum [DecidableEq SingularZeroSimplex]
    (c : singularOneChainFree) (v : SingularZeroSimplex) : ℤ :=
  c.sum (fun e n => n * incidenceCoeff e v)

/-- Contribution of one raw edge coefficient to the boundary coefficient at a
vertex. -/
def edgeContribution [DecidableEq SingularZeroSimplex]
    (c : singularOneChainFree) (e : SingularOneSimplex) (v : SingularZeroSimplex) : ℤ :=
  edgeCoeff c e * incidenceCoeff e v

/-- A supported non-loop edge, read in its sign-selected orientation, contributes
positively to the boundary coefficient at its terminal vertex.  This is the local
positivity fact used to force a compensating outgoing edge in a balanced flow. -/
theorem edgeContribution_pos_at_oriented_terminal
    [DecidableEq SingularZeroSimplex]
    (c : singularOneChainFree) {e : SingularOneSimplex}
    (he : e ∈ edgeSupport c)
    (hnotloop : (orientedEdgeOfCoeff c e).initial ≠ (orientedEdgeOfCoeff c e).terminal) :
    0 < edgeContribution c e (orientedEdgeOfCoeff c e).terminal := by
  have hne : edgeCoeff c e ≠ 0 := (mem_edgeSupport_iff c e).mp he
  by_cases hp : 0 < edgeCoeff c e
  · have hinit_ne : edgeInitial e ≠ edgeTerminal e := by
      simpa [orientedEdgeOfCoeff, OrientedSingularEdge.initial, OrientedSingularEdge.terminal,
        orientationOfCoeff, hp] using hnotloop
    simp [edgeContribution, incidenceCoeff, orientedEdgeOfCoeff,
      OrientedSingularEdge.terminal, orientationOfCoeff, hp, hinit_ne]
  · have hneg : edgeCoeff c e < 0 := by omega
    have hterm_ne : edgeTerminal e ≠ edgeInitial e := by
      simpa [orientedEdgeOfCoeff, OrientedSingularEdge.initial, OrientedSingularEdge.terminal,
        orientationOfCoeff, hp] using hnotloop
    simp [edgeContribution, incidenceCoeff, orientedEdgeOfCoeff,
      OrientedSingularEdge.terminal, orientationOfCoeff, hp, hterm_ne]
    omega

/-- Incidence sum of a singleton edge coefficient. -/
theorem boundaryIncidenceSum_single [DecidableEq SingularZeroSimplex]
    (e : SingularOneSimplex) (n : ℤ) (v : SingularZeroSimplex) :
    boundaryIncidenceSum (Finsupp.single e n : singularOneChainFree) v =
      n * incidenceCoeff e v := by
  unfold boundaryIncidenceSum
  rw [Finsupp.sum_single_index]
  · ring_nf

/-- Incidence sum is additive in the edge-flow. -/
theorem boundaryIncidenceSum_add [DecidableEq SingularZeroSimplex]
    (f g : singularOneChainFree) (v : SingularZeroSimplex) :
    boundaryIncidenceSum (f + g) v =
      boundaryIncidenceSum f v + boundaryIncidenceSum g v := by
  unfold boundaryIncidenceSum
  rw [Finsupp.sum_add_index']
  · intro e
    ring_nf
  · intro e a b
    ring

/-- Incidence sum of the zero edge-flow. -/
theorem boundaryIncidenceSum_zero [DecidableEq SingularZeroSimplex]
    (v : SingularZeroSimplex) :
    boundaryIncidenceSum (0 : singularOneChainFree) v = 0 := by
  unfold boundaryIncidenceSum
  simp

/-- The incidence sum is the explicit finite sum over the edge support. -/
theorem boundaryIncidenceSum_eq_support_sum
    [DecidableEq SingularZeroSimplex] [DecidableEq SingularOneSimplex]
    (c : singularOneChainFree) (v : SingularZeroSimplex) :
    boundaryIncidenceSum c v =
      ∑ e ∈ edgeSupport c, edgeContribution c e v := by
  unfold boundaryIncidenceSum edgeContribution edgeSupport edgeCoeff
  rw [Finsupp.sum]
  rfl

def vertexBoundaryCoeff_eq_incidenceSum : Prop :=
  ∀ [DecidableEq SingularZeroSimplex] (c : singularOneChainFree) (v : SingularZeroSimplex),
    vertexBoundaryCoeff c v = boundaryIncidenceSum c v

/-- Boundary coefficient of any finite free edge-flow is the finite incidence sum
over its support. -/
theorem vertexBoundaryCoeff_eq_incidenceSum_holds :
    vertexBoundaryCoeff_eq_incidenceSum := by
  intro _ c v
  induction c using Finsupp.induction_linear with
  | zero =>
      rw [boundaryIncidenceSum_zero]
      unfold vertexBoundaryCoeff vertexCoeff
      change (0 : singularZeroChainFree).toFun v = 0
      rfl
  | add f g hf hg =>
      rw [boundaryIncidenceSum_add]
      have hadd : vertexBoundaryCoeff (f + g) v =
          vertexBoundaryCoeff f v + vertexBoundaryCoeff g v := by
        unfold vertexBoundaryCoeff vertexCoeff
        rw [map_add]
        rfl
      rw [hadd, hf, hg]
  | single e n =>
      rw [boundaryIncidenceSum_single]
      have hsingle : (Finsupp.single e n : singularOneChainFree) =
          n • ModuleCat.freeMk e := by
        rw [ModuleCat.freeMk]
        rw [Finsupp.smul_single]
        simp
      rw [hsingle]
      unfold vertexBoundaryCoeff vertexCoeff
      rw [map_zsmul]
      change (n • (ModuleCat.Hom.hom singularOneBoundaryFree (ModuleCat.freeMk e) :
          singularZeroChainFree)).toFun v =
        n * incidenceCoeff e v
      change n * ((ModuleCat.Hom.hom singularOneBoundaryFree (ModuleCat.freeMk e) :
          singularZeroChainFree).toFun v) =
        n * incidenceCoeff e v
      rw [show (ModuleCat.Hom.hom singularOneBoundaryFree (ModuleCat.freeMk e) :
            singularZeroChainFree).toFun v =
          vertexBoundaryCoeff (ModuleCat.freeMk e) v by rfl]
      rw [vertexBoundaryCoeff_freeMk]

/-- If the incidence-sum formula is proved, every free-boundary-zero flow has zero
incidence sum at each vertex. -/
theorem boundaryIncidenceSum_eq_zero_of_boundary_zero
    (hformula : vertexBoundaryCoeff_eq_incidenceSum)
    [DecidableEq SingularZeroSimplex]
    {c : singularOneChainFree}
    (hzero : ModuleCat.Hom.hom singularOneBoundaryFree c = 0)
    (v : SingularZeroSimplex) :
    boundaryIncidenceSum c v = 0 := by
  rw [← hformula c v]
  unfold vertexBoundaryCoeff vertexCoeff
  rw [hzero]
  rfl

/-- Every free-boundary-zero flow has zero incidence sum at each vertex. -/
theorem boundaryIncidenceSum_eq_zero_of_boundary_zero'
    [DecidableEq SingularZeroSimplex]
    {c : singularOneChainFree}
    (hzero : ModuleCat.Hom.hom singularOneBoundaryFree c = 0)
    (v : SingularZeroSimplex) :
    boundaryIncidenceSum c v = 0 :=
  boundaryIncidenceSum_eq_zero_of_boundary_zero
    vertexBoundaryCoeff_eq_incidenceSum_holds hzero v

/-- In a balanced flow, a positive contribution at a vertex forces some negative
contribution at the same vertex.  Applied to a sign-selected supported edge, this
is the algebraic core of the next-edge existence step. -/
theorem exists_negative_edgeContribution_at_oriented_terminal
    [DecidableEq SingularZeroSimplex] [DecidableEq SingularOneSimplex]
    {c : singularOneChainFree}
    (hzero : ModuleCat.Hom.hom singularOneBoundaryFree c = 0)
    {e : SingularOneSimplex}
    (he : e ∈ edgeSupport c)
    (hnotloop : (orientedEdgeOfCoeff c e).initial ≠ (orientedEdgeOfCoeff c e).terminal) :
    ∃ e' ∈ edgeSupport c,
      edgeContribution c e' (orientedEdgeOfCoeff c e).terminal < 0 := by
  let v := (orientedEdgeOfCoeff c e).terminal
  have hsum0 : boundaryIncidenceSum c v = 0 :=
    boundaryIncidenceSum_eq_zero_of_boundary_zero' hzero v
  have hsupport :
      boundaryIncidenceSum c v =
        ∑ x ∈ edgeSupport c, edgeContribution c x v :=
    boundaryIncidenceSum_eq_support_sum c v
  have hsum : ∑ x ∈ edgeSupport c, edgeContribution c x v = 0 := by
    rw [← hsupport, hsum0]
  have hpos : 0 < edgeContribution c e v :=
    edgeContribution_pos_at_oriented_terminal c he hnotloop
  exact exists_negative_of_sum_zero_of_positive
    (edgeSupport c) (fun x => edgeContribution c x v) he hpos hsum

/-- If an edge contributes negatively to the boundary coefficient at a vertex,
then the sign-selected orientation of that edge starts at that vertex. -/
theorem initial_eq_of_negative_edgeContribution
    [DecidableEq SingularZeroSimplex]
    (c : singularOneChainFree) (e : SingularOneSimplex) (v : SingularZeroSimplex)
    (hneg : edgeContribution c e v < 0) :
    (orientedEdgeOfCoeff c e).initial = v := by
  unfold edgeContribution incidenceCoeff at hneg
  unfold orientedEdgeOfCoeff OrientedSingularEdge.initial orientationOfCoeff
  by_cases hp : 0 < edgeCoeff c e
  · simp [hp]
    by_cases hi : edgeInitial e = v
    · exact hi
    · by_cases ht : edgeTerminal e = v
      · simp [ht, hi] at hneg
        omega
      · simp [ht, hi] at hneg
  · simp [hp]
    by_cases hz : edgeCoeff c e = 0
    · simp [hz] at hneg
    · have hnegcoeff : edgeCoeff c e < 0 := by omega
      by_cases ht : edgeTerminal e = v
      · exact ht
      · by_cases hi : edgeInitial e = v
        · simp [ht, hi] at hneg
          omega
        · simp [ht, hi] at hneg

/-- Local successor-edge theorem: in a balanced flow, a supported non-loop
oriented edge has a supported edge whose sign-selected orientation starts at its
terminal vertex. -/
theorem exists_next_orientedEdge_from_terminal
    [DecidableEq SingularZeroSimplex] [DecidableEq SingularOneSimplex]
    {c : singularOneChainFree}
    (hzero : ModuleCat.Hom.hom singularOneBoundaryFree c = 0)
    {e : SingularOneSimplex}
    (he : e ∈ edgeSupport c)
    (hnotloop : (orientedEdgeOfCoeff c e).initial ≠ (orientedEdgeOfCoeff c e).terminal) :
    ∃ e' ∈ edgeSupport c,
      (orientedEdgeOfCoeff c e').initial = (orientedEdgeOfCoeff c e).terminal := by
  obtain ⟨e', he', hneg⟩ :=
    exists_negative_edgeContribution_at_oriented_terminal hzero he hnotloop
  exact ⟨e', he', initial_eq_of_negative_edgeContribution
    c e' (orientedEdgeOfCoeff c e).terminal hneg⟩

/-- Boundary of one oriented singular edge occurrence: terminal vertex minus
initial vertex. -/
theorem OrientedSingularEdge.boundary_free (o : OrientedSingularEdge) :
    ModuleCat.Hom.hom singularOneBoundaryFree o.chain =
      ModuleCat.freeMk o.terminal - ModuleCat.freeMk o.initial := by
  cases o with
  | mk e ori =>
    cases ori
    · unfold OrientedSingularEdge.chain OrientedSingularEdge.terminal
        OrientedSingularEdge.initial
      rw [singularOneBoundaryFree_freeMk]
      rfl
    · unfold OrientedSingularEdge.chain OrientedSingularEdge.terminal
        OrientedSingularEdge.initial
      rw [map_neg, singularOneBoundaryFree_freeMk]
      unfold edgeInitial edgeTerminal
      abel_nf

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
noncomputable def singularOneChainFreeIso :
    sphereOneSingularIntChainComplex.X 1 ≅ singularOneChainFree where
  hom := singularOneChainToFree
  inv := singularOneChainFreeToChain
  hom_inv_id := by
    apply Sigma.hom_ext
    intro s
    apply ModuleCat.hom_ext
    apply DFunLike.ext
    intro n
    change ModuleCat.Hom.hom
        ((Sigma.ι (fun _ : SingularOneSimplex => ModuleCat.of ℤ ℤ) s ≫ singularOneChainToFree) ≫
          singularOneChainFreeToChain) n =
      ModuleCat.Hom.hom (Sigma.ι (fun _ : SingularOneSimplex => ModuleCat.of ℤ ℤ) s) n
    rw [singularOneChainToFree, Sigma.ι_desc]
    change ModuleCat.Hom.hom
        (ModuleCat.ofHom
            (LinearMap.toSpanSingleton ℤ singularOneChainFree (ModuleCat.freeMk s)) ≫
          singularOneChainFreeToChain) n =
      ModuleCat.Hom.hom (Sigma.ι (fun _ : SingularOneSimplex => ModuleCat.of ℤ ℤ) s) n
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.toSpanSingleton_apply]
    rw [map_zsmul]
    rw [singularOneChainFreeToChain, ModuleCat.freeDesc_apply]
    change n •
        (ModuleCat.Hom.hom (Sigma.ι (fun _ : SingularOneSimplex => ModuleCat.of ℤ ℤ) s) 1) =
      ModuleCat.Hom.hom (Sigma.ι (fun _ : SingularOneSimplex => ModuleCat.of ℤ ℤ) s) n
    rw [← map_zsmul]
    simp
  inv_hom_id := by
    apply ModuleCat.free_hom_ext
    intro s
    change ModuleCat.Hom.hom (singularOneChainFreeToChain ≫ singularOneChainToFree)
        (ModuleCat.freeMk s) =
      ModuleCat.Hom.hom (𝟙 singularOneChainFree) (ModuleCat.freeMk s)
    simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.coe_comp, Function.comp_apply]
    rw [singularOneChainFreeToChain, ModuleCat.freeDesc_apply]
    change ModuleCat.Hom.hom singularOneChainToFree
        (ModuleCat.Hom.hom
          (Sigma.ι (fun _ : SingularOneSimplex => ModuleCat.of ℤ ℤ) s) 1) =
      ModuleCat.freeMk s
    change ModuleCat.Hom.hom
        (Sigma.ι (fun _ : SingularOneSimplex => ModuleCat.of ℤ ℤ) s ≫ singularOneChainToFree) 1 =
      ModuleCat.freeMk s
    rw [singularOneChainToFree, Sigma.ι_desc]
    simp [LinearMap.toSpanSingleton_apply]

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
noncomputable def singularTwoChainFreeIso :
    sphereOneSingularIntChainComplex.X 2 ≅ singularTwoChainFree where
  hom := singularTwoChainToFree
  inv := singularTwoChainFreeToChain
  hom_inv_id := by
    apply Sigma.hom_ext
    intro s
    apply ModuleCat.hom_ext
    apply DFunLike.ext
    intro n
    change ModuleCat.Hom.hom
        ((Sigma.ι (fun _ : SingularTwoSimplex => ModuleCat.of ℤ ℤ) s ≫ singularTwoChainToFree) ≫
          singularTwoChainFreeToChain) n =
      ModuleCat.Hom.hom (Sigma.ι (fun _ : SingularTwoSimplex => ModuleCat.of ℤ ℤ) s) n
    rw [singularTwoChainToFree, Sigma.ι_desc]
    change ModuleCat.Hom.hom
        (ModuleCat.ofHom
            (LinearMap.toSpanSingleton ℤ singularTwoChainFree (ModuleCat.freeMk s)) ≫
          singularTwoChainFreeToChain) n =
      ModuleCat.Hom.hom (Sigma.ι (fun _ : SingularTwoSimplex => ModuleCat.of ℤ ℤ) s) n
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.toSpanSingleton_apply]
    rw [map_zsmul]
    rw [singularTwoChainFreeToChain, ModuleCat.freeDesc_apply]
    change n •
        (ModuleCat.Hom.hom (Sigma.ι (fun _ : SingularTwoSimplex => ModuleCat.of ℤ ℤ) s) 1) =
      ModuleCat.Hom.hom (Sigma.ι (fun _ : SingularTwoSimplex => ModuleCat.of ℤ ℤ) s) n
    rw [← map_zsmul]
    simp
  inv_hom_id := by
    apply ModuleCat.free_hom_ext
    intro s
    change ModuleCat.Hom.hom (singularTwoChainFreeToChain ≫ singularTwoChainToFree)
        (ModuleCat.freeMk s) =
      ModuleCat.Hom.hom (𝟙 singularTwoChainFree) (ModuleCat.freeMk s)
    simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.coe_comp, Function.comp_apply]
    rw [singularTwoChainFreeToChain, ModuleCat.freeDesc_apply]
    change ModuleCat.Hom.hom singularTwoChainToFree
        (ModuleCat.Hom.hom
          (Sigma.ι (fun _ : SingularTwoSimplex => ModuleCat.of ℤ ℤ) s) 1) =
      ModuleCat.freeMk s
    change ModuleCat.Hom.hom
        (Sigma.ι (fun _ : SingularTwoSimplex => ModuleCat.of ℤ ℤ) s ≫ singularTwoChainToFree) 1 =
      ModuleCat.freeMk s
    rw [singularTwoChainToFree, Sigma.ι_desc]
    simp [LinearMap.toSpanSingleton_apply]

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The explicit free module on singular `0`-simplices maps back to `C₀(S¹;ℤ)` by
sending each free generator to the matching coproduct summand generator.  This is
the `C₀` analog of `singularOneChainFreeToChain`. -/
noncomputable def singularZeroChainFreeToChain :
    singularZeroChainFree ⟶ sphereOneSingularIntChainComplex.X 0 :=
  ModuleCat.freeDesc (fun s : SingularZeroSimplex =>
    ModuleCat.Hom.hom
      (Sigma.ι (fun _ : SingularZeroSimplex => ModuleCat.of ℤ ℤ) s) 1)

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- `C₀(S¹;ℤ)` is the explicit free ℤ-module on singular `0`-simplices.
This is the `C₀` analog of `singularOneChainFreeIso`; in particular
`singularZeroChainToFree` is an isomorphism, hence injective, which is what lets a
boundary computed in the explicit free `C₀` module be transported back to the raw
chain group. -/
noncomputable def singularZeroChainFreeIso :
    sphereOneSingularIntChainComplex.X 0 ≅ singularZeroChainFree where
  hom := singularZeroChainToFree
  inv := singularZeroChainFreeToChain
  hom_inv_id := by
    apply Sigma.hom_ext
    intro s
    apply ModuleCat.hom_ext
    apply DFunLike.ext
    intro n
    change ModuleCat.Hom.hom
        ((Sigma.ι (fun _ : SingularZeroSimplex => ModuleCat.of ℤ ℤ) s ≫ singularZeroChainToFree) ≫
          singularZeroChainFreeToChain) n =
      ModuleCat.Hom.hom (Sigma.ι (fun _ : SingularZeroSimplex => ModuleCat.of ℤ ℤ) s) n
    rw [singularZeroChainToFree, Sigma.ι_desc]
    change ModuleCat.Hom.hom
        (ModuleCat.ofHom
            (LinearMap.toSpanSingleton ℤ singularZeroChainFree (ModuleCat.freeMk s)) ≫
          singularZeroChainFreeToChain) n =
      ModuleCat.Hom.hom (Sigma.ι (fun _ : SingularZeroSimplex => ModuleCat.of ℤ ℤ) s) n
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.toSpanSingleton_apply]
    rw [map_zsmul]
    rw [singularZeroChainFreeToChain, ModuleCat.freeDesc_apply]
    change n •
        (ModuleCat.Hom.hom (Sigma.ι (fun _ : SingularZeroSimplex => ModuleCat.of ℤ ℤ) s) 1) =
      ModuleCat.Hom.hom (Sigma.ι (fun _ : SingularZeroSimplex => ModuleCat.of ℤ ℤ) s) n
    rw [← map_zsmul]
    simp
  inv_hom_id := by
    apply ModuleCat.free_hom_ext
    intro s
    change ModuleCat.Hom.hom (singularZeroChainFreeToChain ≫ singularZeroChainToFree)
        (ModuleCat.freeMk s) =
      ModuleCat.Hom.hom (𝟙 singularZeroChainFree) (ModuleCat.freeMk s)
    simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.coe_comp, Function.comp_apply]
    rw [singularZeroChainFreeToChain, ModuleCat.freeDesc_apply]
    change ModuleCat.Hom.hom singularZeroChainToFree
        (ModuleCat.Hom.hom
          (Sigma.ι (fun _ : SingularZeroSimplex => ModuleCat.of ℤ ℤ) s) 1) =
      ModuleCat.freeMk s
    change ModuleCat.Hom.hom
        (Sigma.ι (fun _ : SingularZeroSimplex => ModuleCat.of ℤ ℤ) s ≫ singularZeroChainToFree) 1 =
      ModuleCat.freeMk s
    rw [singularZeroChainToFree, Sigma.ι_desc]
    simp [LinearMap.toSpanSingleton_apply]

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- `singularZeroChainToFree` is injective: it is the forward map of an
isomorphism. -/
theorem singularZeroChainToFree_injective :
    Function.Injective (ModuleCat.Hom.hom singularZeroChainToFree) := by
  haveI : IsIso singularZeroChainToFree := by
    change IsIso singularZeroChainFreeIso.hom
    infer_instance
  exact (ModuleCat.mono_iff_injective singularZeroChainToFree).mp inferInstance

theorem toSSetObjEquiv_delta (s : SingularTwoSimplex) (i : Fin 3) :
    TopCat.toSSetObjEquiv (TopCat.sphere 1) (op (SimplexCategory.mk 1))
        ((TopCat.toSSet.obj (TopCat.sphere 1)).δ i s)
      = face (TopCat.toSSetObjEquiv (TopCat.sphere 1) (op (SimplexCategory.mk 2)) s) i := by
  ext x
  dsimp [TopCat.toSSetObjEquiv, TopCat.toSSet,
    CategoryTheory.Presheaf.restrictedULiftYoneda,
    CategoryTheory.SimplicialObject.δ,
    CategoryTheory.ConcreteCategory.homEquiv,
    Homeomorph.continuousMapCongr, face, faceMap]
  rfl

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Turn a concrete continuous `1`-simplex `C(Δ¹,S¹)` into the corresponding
singular simplex in Mathlib's simplicial set. -/
noncomputable def singularOneSimplexOfMap (f : OneSimplex) : SingularOneSimplex :=
  (TopCat.toSSetObjEquiv (TopCat.sphere 1) (op (SimplexCategory.mk 1))).symm f

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Turn a concrete continuous `2`-simplex `C(Δ²,S¹)` into the corresponding
singular simplex in Mathlib's simplicial set. -/
noncomputable def singularTwoSimplexOfMap (F : TwoSimplex) : SingularTwoSimplex :=
  (TopCat.toSSetObjEquiv (TopCat.sphere 1) (op (SimplexCategory.mk 2))).symm F

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Transport a concrete face equation through `TopCat.toSSetObjEquiv`: the
simplicial `δᵢ` face of the singular simplex associated to `F : C(Δ²,S¹)` is
the singular simplex associated to the concrete face map `face F i`. -/
theorem singularTwoSimplexOfMap_delta (F : TwoSimplex) (i : Fin 3) :
    (TopCat.toSSet.obj (TopCat.sphere 1)).δ i (singularTwoSimplexOfMap F) =
      singularOneSimplexOfMap (face F i) := by
  apply (TopCat.toSSetObjEquiv (TopCat.sphere 1) (op (SimplexCategory.mk 1))).injective
  rw [toSSetObjEquiv_delta]
  unfold singularOneSimplexOfMap singularTwoSimplexOfMap
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem stdSimplexHomeomorphUnitInterval_coe (x : stdSimplex ℝ (Fin 2)) :
    ((stdSimplexHomeomorphUnitInterval x : I) : ℝ) = x 1 := by
  have h := intervalToSimplex_coord_one (stdSimplexHomeomorphUnitInterval x)
  unfold intervalToSimplex at h
  simp at h
  exact h.symm

/-- The second barycentric coordinate of a `2`-simplex, read as a unit-interval
parameter. -/
noncomputable def twoSimplexCoordOneParam (x : stdSimplex ℝ (Fin 3)) : I :=
  ⟨x 1, mem_Icc_of_mem_stdSimplex x.2 1⟩

theorem continuous_twoSimplexCoordOneParam :
    Continuous twoSimplexCoordOneParam := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_subtype_rng]
  exact ((continuous_apply 1).comp continuous_subtype_val).continuousAt

theorem twoSimplexCoordOneParam_face_two (x : stdSimplex ℝ (Fin 2)) :
    twoSimplexCoordOneParam (faceMap (2 : Fin 3) x) =
      stdSimplexHomeomorphUnitInterval x := by
  ext
  change ((faceMap (2 : Fin 3) x : stdSimplex ℝ (Fin 3)) : Fin 3 → ℝ) 1 =
    ((stdSimplexHomeomorphUnitInterval x : I) : ℝ)
  rw [faceMap_two_coord_one, stdSimplexHomeomorphUnitInterval_coe]

theorem twoSimplexCoordOneParam_face_one (x : stdSimplex ℝ (Fin 2)) :
    twoSimplexCoordOneParam (faceMap (1 : Fin 3) x) = 0 := by
  ext
  change ((faceMap (1 : Fin 3) x : stdSimplex ℝ (Fin 3)) : Fin 3 → ℝ) 1 = (0 : ℝ)
  exact faceMap_one_coord_one x

theorem twoSimplexCoordOneParam_face_zero (x : stdSimplex ℝ (Fin 2)) :
    twoSimplexCoordOneParam (faceMap (0 : Fin 3) x) =
      unitInterval.symm (stdSimplexHomeomorphUnitInterval x) := by
  ext
  change ((faceMap (0 : Fin 3) x : stdSimplex ℝ (Fin 3)) : Fin 3 → ℝ) 1 =
    1 - ((stdSimplexHomeomorphUnitInterval x : I) : ℝ)
  rw [stdSimplexHomeomorphUnitInterval_coe, faceMap_zero_coord_one]
  have hsum : x 0 + x 1 = (1 : ℝ) := by
    have hs := stdSimplex.sum_eq_one x
    rw [Fin.sum_univ_two] at hs
    exact hs
  linarith

/-- The triangular backtrack prism over a path `γ`.  It maps `x ∈ Δ²` to
`γ(x₁)`, so its three faces are the reversed path, the constant initial edge,
and the original path. -/
noncomputable def pathBacktrackMap (γ : C(I, SphereOne)) : TwoSimplex where
  toFun x := γ (twoSimplexCoordOneParam x)
  continuous_toFun := γ.continuous.comp continuous_twoSimplexCoordOneParam

theorem pathBacktrackMap_face_zero (γ : C(I, SphereOne)) :
    face (pathBacktrackMap γ) (0 : Fin 3) =
      oneSimplexOfPath (CircleWinding.reversePath γ) := by
  ext x
  exact congrArg γ (twoSimplexCoordOneParam_face_zero x)

theorem pathBacktrackMap_face_one (γ : C(I, SphereOne)) :
    face (pathBacktrackMap γ) (1 : Fin 3) = constantOneSimplex (γ 0) := by
  ext x
  exact congrArg γ (twoSimplexCoordOneParam_face_one x)

theorem pathBacktrackMap_face_two (γ : C(I, SphereOne)) :
    face (pathBacktrackMap γ) (2 : Fin 3) = oneSimplexOfPath γ := by
  ext x
  exact congrArg γ (twoSimplexCoordOneParam_face_two x)

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The singular `2`-simplex associated to the triangular backtrack prism over
a path. -/
noncomputable def pathBacktrackSingularTwoSimplex
    (γ : C(I, SphereOne)) : SingularTwoSimplex :=
  singularTwoSimplexOfMap (pathBacktrackMap γ)

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem singularOneSimplexOfMap_constantOneSimplex (p : SphereOne) :
    singularOneSimplexOfMap (constantOneSimplex p) = constantSingularOneSimplex p := by
  apply (TopCat.toSSetObjEquiv (TopCat.sphere 1) (op (SimplexCategory.mk 1))).injective
  unfold singularOneSimplexOfMap constantOneSimplex constantSingularOneSimplex
  rw [Equiv.apply_symm_apply]

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Boundary of the triangular backtrack prism: reverse path minus the constant
initial edge plus the original path. -/
theorem singularTwoBoundaryFree_freeMk_pathBacktrack
    (γ : C(I, SphereOne)) :
    ModuleCat.Hom.hom singularTwoBoundaryFree
      (ModuleCat.freeMk (pathBacktrackSingularTwoSimplex γ)) =
      ModuleCat.freeMk
        (singularOneSimplexOfMap (oneSimplexOfPath (CircleWinding.reversePath γ))) -
        ModuleCat.freeMk (constantSingularOneSimplex (γ 0)) +
          ModuleCat.freeMk (singularOneSimplexOfMap (oneSimplexOfPath γ)) := by
  unfold pathBacktrackSingularTwoSimplex
  rw [singularTwoBoundaryFree_freeMk]
  rw [singularTwoSimplexOfMap_delta, singularTwoSimplexOfMap_delta,
    singularTwoSimplexOfMap_delta]
  rw [pathBacktrackMap_face_zero, pathBacktrackMap_face_one,
    pathBacktrackMap_face_two]
  rw [singularOneSimplexOfMap_constantOneSimplex]

noncomputable def geodesicOneSimplex (a b : ℝ) : OneSimplex where
  toFun x := trigCirclePoint ((1 - x 1) * a + x 1 * b)
  continuous_toFun := by
    have hc1 : Continuous (fun x : stdSimplex ℝ (Fin 2) => x 1) :=
      (continuous_apply 1).comp continuous_subtype_val
    exact continuous_trigCirclePoint.comp
      (((continuous_const.sub hc1).mul continuous_const).add (hc1.mul continuous_const))

@[simp] theorem geodesicOneSimplex_apply (a b : ℝ) (x : stdSimplex ℝ (Fin 2)) :
    geodesicOneSimplex a b x = trigCirclePoint ((1 - x 1) * a + x 1 * b) := rfl

/-- The terminal-return side of the cone is exactly the geodesic from the
terminal lift value to the initial lift value. -/
theorem coneTerminalSide_eq_geodesic (γ : C(I, SphereOne)) :
    coneTerminalSide γ = geodesicOneSimplex (pathLift γ 1) (pathLift γ 0) := rfl

theorem geodesicOneSimplex_self (a : ℝ) :
    geodesicOneSimplex a a = constantOneSimplex (trigCirclePoint a) := by
  ext x
  simp only [geodesicOneSimplex_apply]
  rw [show (1 - x 1) * a + x 1 * a = a by ring]
  rfl

/-- Shift invariance of geodesics: translating both lift endpoints by an integer
number of full turns `2π` leaves the geodesic unchanged. -/
theorem geodesicOneSimplex_shift (a b : ℝ) (m : ℤ) :
    geodesicOneSimplex (a + (m : ℝ) * (2 * Real.pi)) (b + (m : ℝ) * (2 * Real.pi)) =
      geodesicOneSimplex a b := by
  ext x
  simp only [geodesicOneSimplex_apply]
  rw [show (1 - x 1) * (a + (m : ℝ) * (2 * Real.pi)) + x 1 * (b + (m : ℝ) * (2 * Real.pi))
        = ((1 - x 1) * a + x 1 * b) + (m : ℝ) * (2 * Real.pi) by ring]
  exact (CircleLifting.trigCirclePoint_eq_iff _ _).mpr ⟨m, rfl⟩

/-- A geodesic (lift-affine) singular `2`-simplex: `x ↦ trigCirclePoint` of the
affine combination of three lift values `p, q, r`.  Its three faces are the
geodesics on the three pairs of vertices. -/
noncomputable def linearTwoSimplexMap (p q r : ℝ) : TwoSimplex where
  toFun x := trigCirclePoint ((1 - x 1 - x 2) * p + x 1 * q + x 2 * r)
  continuous_toFun := by
    have hc1 : Continuous (fun x : stdSimplex ℝ (Fin 3) => x 1) :=
      (continuous_apply 1).comp continuous_subtype_val
    have hc2 : Continuous (fun x : stdSimplex ℝ (Fin 3) => x 2) :=
      (continuous_apply 2).comp continuous_subtype_val
    exact continuous_trigCirclePoint.comp
      (((((continuous_const.sub hc1).sub hc2).mul continuous_const).add
        (hc1.mul continuous_const)).add (hc2.mul continuous_const))

@[simp] theorem linearTwoSimplexMap_apply (p q r : ℝ) (x : stdSimplex ℝ (Fin 3)) :
    linearTwoSimplexMap p q r x =
      trigCirclePoint ((1 - x 1 - x 2) * p + x 1 * q + x 2 * r) := rfl

/-- The `δ₀` face of the lift-affine `2`-simplex is the geodesic from `q` to `r`. -/
theorem linearTwoSimplexMap_face_zero (p q r : ℝ) :
    face (linearTwoSimplexMap p q r) 0 = geodesicOneSimplex q r := by
  ext x
  simp only [face, ContinuousMap.comp_apply, linearTwoSimplexMap_apply,
    geodesicOneSimplex_apply]
  rw [faceMap_zero_coord_one, faceMap_zero_coord_two]
  have hsum : (x : Fin 2 → ℝ) 0 + (x : Fin 2 → ℝ) 1 = 1 := by
    have h := stdSimplex.sum_eq_one x
    rw [Fin.sum_univ_two] at h
    exact h
  congr 1
  have hx0 : (x : Fin 2 → ℝ) 0 = 1 - (x : Fin 2 → ℝ) 1 := by linarith
  rw [hx0]; ring

/-- The `δ₁` face of the lift-affine `2`-simplex is the geodesic from `p` to `r`. -/
theorem linearTwoSimplexMap_face_one (p q r : ℝ) :
    face (linearTwoSimplexMap p q r) 1 = geodesicOneSimplex p r := by
  ext x
  simp only [face, ContinuousMap.comp_apply, linearTwoSimplexMap_apply,
    geodesicOneSimplex_apply]
  rw [faceMap_one_coord_one, faceMap_one_coord_two]
  congr 1
  ring

/-- The `δ₂` face of the lift-affine `2`-simplex is the geodesic from `p` to `q`. -/
theorem linearTwoSimplexMap_face_two (p q r : ℝ) :
    face (linearTwoSimplexMap p q r) 2 = geodesicOneSimplex p q := by
  ext x
  simp only [face, ContinuousMap.comp_apply, linearTwoSimplexMap_apply,
    geodesicOneSimplex_apply]
  rw [faceMap_two_coord_one, faceMap_two_coord_two]
  congr 1
  ring

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The singular `2`-simplex carried by the lift-affine `2`-simplex. -/
noncomputable def linearSingularTwoSimplex (p q r : ℝ) : SingularTwoSimplex :=
  singularTwoSimplexOfMap (linearTwoSimplexMap p q r)

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- **Geodesic composition law.**  The free boundary of the lift-affine
`2`-simplex on `(p, q, r)` is `geo(q,r) − geo(p,r) + geo(p,q)`.  In particular
`geo(p,q) + geo(q,r)` is homologous to `geo(p,r)`: geodesics compose additively
in `H₁`. -/
theorem singularTwoBoundaryFree_freeMk_linearSingularTwoSimplex (p q r : ℝ) :
    ModuleCat.Hom.hom singularTwoBoundaryFree
      (ModuleCat.freeMk (linearSingularTwoSimplex p q r)) =
      ModuleCat.freeMk (singularOneSimplexOfMap (geodesicOneSimplex q r)) -
        ModuleCat.freeMk (singularOneSimplexOfMap (geodesicOneSimplex p r)) +
        ModuleCat.freeMk (singularOneSimplexOfMap (geodesicOneSimplex p q)) := by
  unfold linearSingularTwoSimplex
  rw [singularTwoBoundaryFree_freeMk]
  rw [singularTwoSimplexOfMap_delta, singularTwoSimplexOfMap_delta,
    singularTwoSimplexOfMap_delta]
  rw [linearTwoSimplexMap_face_zero, linearTwoSimplexMap_face_one,
    linearTwoSimplexMap_face_two]

/-- The geodesic from `0` to `2π` is the fundamental once-around simplex map. -/
theorem geodesicOneSimplex_zero_twoPi :
    geodesicOneSimplex 0 (2 * Real.pi) =
      CircleFundamentalSimplex.fundamentalCirclePathMap := by
  ext x
  simp only [geodesicOneSimplex_apply]
  rw [show (1 - x 1) * 0 + x 1 * (2 * Real.pi) = 2 * Real.pi * x 1 by ring]
  rfl

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The singular simplex of the geodesic `0 → 2π` is the fundamental singular
`1`-simplex. -/
theorem singularOneSimplexOfMap_geodesic_zero_twoPi :
    singularOneSimplexOfMap (geodesicOneSimplex 0 (2 * Real.pi)) =
      CircleFundamentalSimplex.fundamentalSphereOneSingularOneSimplex := by
  rw [geodesicOneSimplex_zero_twoPi]
  rfl

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The singular `2`-simplex obtained by coning an arbitrary unit-interval path to
its initial point. -/
noncomputable def coneSingularTwoSimplexOfPath (γ : C(I, SphereOne)) : SingularTwoSimplex :=
  singularTwoSimplexOfMap
    (coneCircleMapOfContinuous γ (continuous_coneCirclePoint γ))

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Path-parametric cone boundary shell.  This is the primitive finite-prism brick:
the boundary of the cone over a path is terminal-return side minus constant apex
side plus the path as a concrete singular edge. -/
theorem singularTwoBoundaryFree_freeMk_coneSingularTwoSimplexOfPath
    (γ : C(I, SphereOne)) :
    ModuleCat.Hom.hom singularTwoBoundaryFree
      (ModuleCat.freeMk (coneSingularTwoSimplexOfPath γ)) =
      ModuleCat.freeMk (singularOneSimplexOfMap (coneTerminalSide γ)) -
        ModuleCat.freeMk (singularOneSimplexOfMap (constantOneSimplex (γ 0))) +
          ModuleCat.freeMk (singularOneSimplexOfMap (oneSimplexOfPath γ)) := by
  unfold coneSingularTwoSimplexOfPath
  rw [singularTwoBoundaryFree_freeMk]
  rw [singularTwoSimplexOfMap_delta, singularTwoSimplexOfMap_delta,
    singularTwoSimplexOfMap_delta]
  rw [coneCircleMapOfContinuous_face_zero, coneCircleMapOfContinuous_face_one,
    coneCircleMapOfContinuous_face_two_path]

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Sum of cone `2`-simplices over a finite family of paths. -/
noncomputable def coneSingularTwoChainOfPathFamily {k : ℕ}
    (γ : Fin k → C(I, SphereOne)) : singularTwoChainFree :=
  ∑ i, ModuleCat.freeMk (coneSingularTwoSimplexOfPath (γ i))

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem singularTwoBoundaryFree_coneSingularTwoChainOfPathFamily {k : ℕ}
    (γ : Fin k → C(I, SphereOne)) :
    ModuleCat.Hom.hom singularTwoBoundaryFree (coneSingularTwoChainOfPathFamily γ) =
      (∑ i, ModuleCat.freeMk (singularOneSimplexOfMap (coneTerminalSide (γ i)))) -
        (∑ i, ModuleCat.freeMk (singularOneSimplexOfMap (constantOneSimplex ((γ i) 0)))) +
          (∑ i, ModuleCat.freeMk (singularOneSimplexOfMap (oneSimplexOfPath (γ i)))) := by
  unfold coneSingularTwoChainOfPathFamily
  rw [map_sum]
  rw [Finset.sum_congr rfl
    (fun i _ => singularTwoBoundaryFree_freeMk_coneSingularTwoSimplexOfPath (γ i))]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- **The winding number of an singular `1`-simplex** of `TopCat.sphere 1`,
defined directly on the singular simplicial set. -/
def singularWinding (s : SingularOneSimplex) : ℝ :=
  simplexWinding (TopCat.toSSetObjEquiv (TopCat.sphere 1) (op (SimplexCategory.mk 1)) s)

theorem singularWinding_boundary (s : SingularTwoSimplex) :
    singularWinding ((TopCat.toSSet.obj (TopCat.sphere 1)).δ 0 s)
      - singularWinding ((TopCat.toSSet.obj (TopCat.sphere 1)).δ 1 s)
      + singularWinding ((TopCat.toSSet.obj (TopCat.sphere 1)).δ 2 s) = 0 := by
  simp only [singularWinding, toSSetObjEquiv_delta]
  exact simplexWinding_boundary _

/-- The `δ₀` face of an singular `1`-simplex is its terminal endpoint,
after transport through `TopCat.toSSetObjEquiv`. -/
theorem singularOneSimplex_delta_zero_endpoint (s : SingularOneSimplex) :
    (TopCat.toSSetObjEquiv (TopCat.sphere 1) (op (SimplexCategory.mk 0))
        ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (0 : Fin 2) s))
        (stdSimplex.vertex (0 : Fin 1))
      = (TopCat.toSSetObjEquiv (TopCat.sphere 1) (op (SimplexCategory.mk 1)) s)
          (stdSimplex.vertex (1 : Fin 2)) := by
  dsimp [TopCat.toSSetObjEquiv, TopCat.toSSet,
    CategoryTheory.Presheaf.restrictedULiftYoneda,
    CategoryTheory.SimplicialObject.δ,
    CategoryTheory.ConcreteCategory.homEquiv,
    Homeomorph.continuousMapCongr]
  congr 1
  change Homeomorph.ulift.symm
      (stdSimplex.map (ConcreteCategory.hom (SimplexCategory.δ (0 : Fin 2)))
        (stdSimplex.vertex (0 : Fin 1))) =
    Homeomorph.ulift.symm (stdSimplex.vertex (1 : Fin 2))
  rw [stdSimplex.map_vertex]
  rfl

/-- The `δ₁` face of an singular `1`-simplex is its initial endpoint,
after transport through `TopCat.toSSetObjEquiv`. -/
theorem singularOneSimplex_delta_one_endpoint (s : SingularOneSimplex) :
    (TopCat.toSSetObjEquiv (TopCat.sphere 1) (op (SimplexCategory.mk 0))
        ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (1 : Fin 2) s))
        (stdSimplex.vertex (0 : Fin 1))
      = (TopCat.toSSetObjEquiv (TopCat.sphere 1) (op (SimplexCategory.mk 1)) s)
          (stdSimplex.vertex (0 : Fin 2)) := by
  dsimp [TopCat.toSSetObjEquiv, TopCat.toSSet,
    CategoryTheory.Presheaf.restrictedULiftYoneda,
    CategoryTheory.SimplicialObject.δ,
    CategoryTheory.ConcreteCategory.homEquiv,
    Homeomorph.continuousMapCongr]
  congr 1
  change Homeomorph.ulift.symm
      (stdSimplex.map (ConcreteCategory.hom (SimplexCategory.δ (1 : Fin 2)))
        (stdSimplex.vertex (0 : Fin 1))) =
    Homeomorph.ulift.symm (stdSimplex.vertex (0 : Fin 2))
  rw [stdSimplex.map_vertex]
  rfl

/-- The actual `S¹`-point carried by a singular `0`-simplex, obtained by
transporting it through `TopCat.toSSetObjEquiv` and evaluating at the unique
vertex of `Δ⁰`. -/
def vertexPoint (v : SingularZeroSimplex) : SphereOne :=
  (TopCat.toSSetObjEquiv (TopCat.sphere 1) (op (SimplexCategory.mk 0)) v)
    (stdSimplex.vertex (0 : Fin 1))

def singularEdgePath (s : SingularOneSimplex) : C(I, SphereOne) :=
  oneSimplexPath (TopCat.toSSetObjEquiv (TopCat.sphere 1) (op (SimplexCategory.mk 1)) s)

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Reading a singular edge as a unit-interval path and then back as a concrete
singular `1`-simplex returns the original singular generator. -/
theorem singularOneSimplexOfMap_oneSimplexOfPath_singularEdgePath
    (s : SingularOneSimplex) :
    singularOneSimplexOfMap (oneSimplexOfPath (singularEdgePath s)) = s := by
  apply (TopCat.toSSetObjEquiv (TopCat.sphere 1) (op (SimplexCategory.mk 1))).injective
  unfold singularOneSimplexOfMap singularEdgePath
  rw [Equiv.apply_symm_apply, oneSimplexOfPath_oneSimplexPath]

/-- The initial point of a singular edge's path is the `S¹`-point of its initial
`0`-face. -/
theorem singularEdgePath_zero (s : SingularOneSimplex) :
    singularEdgePath s 0 = vertexPoint (edgeInitial s) := by
  unfold singularEdgePath vertexPoint edgeInitial oneSimplexPath
  rw [ContinuousMap.comp_apply, intervalToSimplex_zero]
  exact (singularOneSimplex_delta_one_endpoint s).symm

/-- The terminal point of a singular edge's path is the `S¹`-point of its terminal
`0`-face. -/
theorem singularEdgePath_one (s : SingularOneSimplex) :
    singularEdgePath s 1 = vertexPoint (edgeTerminal s) := by
  unfold singularEdgePath vertexPoint edgeTerminal oneSimplexPath
  rw [ContinuousMap.comp_apply, intervalToSimplex_one]
  exact (singularOneSimplex_delta_zero_endpoint s).symm

/-- The winding of a singular edge is the displacement of its path, normalized by
one full turn. -/
theorem singularWinding_eq_pathDisplacement (s : SingularOneSimplex) :
    singularWinding s = pathDisplacement (singularEdgePath s) / (2 * Real.pi) := by
  unfold singularWinding simplexWinding simplexDisplacement singularEdgePath
  rfl

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- A singular `1`-simplex with equal endpoints is a cycle at the chain level.
This is the generator-level boundary-zero statement in the singular chain
complex. -/
theorem singularOneSimplexChain_boundary_zero_of_faces_eq (s : SingularOneSimplex)
    (hfaces :
      (TopCat.toSSet.obj (TopCat.sphere 1)).δ (0 : Fin 2) s =
        (TopCat.toSSet.obj (TopCat.sphere 1)).δ (1 : Fin 2) s) :
    (Sigma.ι (fun _ : SingularOneSimplex => ModuleCat.of ℤ ℤ) s)
      ≫ sphereOneSingularIntChainComplex.d 1 0 = 0 := by
  dsimp [sphereOneSingularIntChainComplex,
    AlgebraicTopology.singularChainComplexFunctor,
    AlgebraicTopology.SSet.singularChainComplexFunctor,
    AlgebraicTopology.alternatingFaceMapComplex,
    sigmaConst]
  rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq]
  dsimp [AlgebraicTopology.AlternatingFaceMapComplex.objD]
  simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one,
    neg_zsmul, one_zsmul, Preadditive.comp_add, Preadditive.comp_neg]
  simp only [CategoryTheory.SimplicialObject.δ]
  dsimp [sigmaConst]
  simp only [Sigma.ι_comp_map', Category.id_comp]
  change Sigma.ι (fun x => ModuleCat.of ℤ ℤ)
        ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (0 : Fin 2) s) +
      -Sigma.ι (fun x => ModuleCat.of ℤ ℤ)
          ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (1 : Fin 2) s) =
    0
  rw [hfaces]
  simp

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem singularOneSimplexChain_boundary_free (s : SingularOneSimplex) :
    Sigma.ι (fun _ : SingularOneSimplex => ModuleCat.of ℤ ℤ) s ≫
        sphereOneSingularIntChainComplex.d 1 0 ≫ singularZeroChainToFree =
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ singularZeroChainFree
        (ModuleCat.freeMk ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (0 : Fin 2) s) -
          ModuleCat.freeMk ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (1 : Fin 2) s))) := by
  dsimp [sphereOneSingularIntChainComplex,
    AlgebraicTopology.singularChainComplexFunctor,
    AlgebraicTopology.SSet.singularChainComplexFunctor,
    AlgebraicTopology.alternatingFaceMapComplex,
    sigmaConst]
  rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq]
  dsimp [AlgebraicTopology.AlternatingFaceMapComplex.objD]
  simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one,
    neg_zsmul, one_zsmul, Preadditive.comp_add, Preadditive.comp_neg,
    Preadditive.add_comp, Preadditive.neg_comp]
  simp only [CategoryTheory.SimplicialObject.δ]
  dsimp [sigmaConst]
  simp only [Sigma.ι_comp_map'_assoc, Category.id_comp]
  rw [singularZeroChainToFree]
  rw [Sigma.ι_desc, Sigma.ι_desc]
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  simp only [ModuleCat.hom_add, ModuleCat.hom_neg, ModuleCat.hom_ofHom,
    LinearMap.add_apply, LinearMap.neg_apply, LinearMap.toSpanSingleton_apply]
  simp [sub_eq_add_neg]

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The Mathlib singular boundary, transported from explicit free `C₁` to
explicit free `C₀`, is the free boundary `terminal - initial`. -/
theorem singularOneChainFreeToChain_boundary_free :
    singularOneChainFreeToChain ≫ sphereOneSingularIntChainComplex.d 1 0 ≫
        singularZeroChainToFree =
      singularOneBoundaryFree := by
  apply ModuleCat.free_hom_ext
  intro s
  change ModuleCat.Hom.hom
      (singularOneChainFreeToChain ≫ sphereOneSingularIntChainComplex.d 1 0 ≫
        singularZeroChainToFree) (ModuleCat.freeMk s) =
    ModuleCat.Hom.hom singularOneBoundaryFree (ModuleCat.freeMk s)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
  rw [singularOneChainFreeToChain_freeMk]
  change ModuleCat.Hom.hom
      (Sigma.ι (fun _ : SingularOneSimplex => ModuleCat.of ℤ ℤ) s ≫
        sphereOneSingularIntChainComplex.d 1 0 ≫ singularZeroChainToFree) 1 =
    ModuleCat.Hom.hom singularOneBoundaryFree (ModuleCat.freeMk s)
  rw [singularOneSimplexChain_boundary_free]
  rw [singularOneBoundaryFree_freeMk]
  simp [LinearMap.toSpanSingleton_apply]

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Transporting Mathlib's raw boundary along the explicit free `C₁` isomorphism
gives the explicit free boundary. -/
theorem singularOneChainToFree_boundary_free :
    singularOneChainToFree ≫ singularOneBoundaryFree =
      sphereOneSingularIntChainComplex.d 1 0 ≫ singularZeroChainToFree := by
  haveI : IsIso singularOneChainFreeToChain := by
    change IsIso singularOneChainFreeIso.inv
    infer_instance
  rw [← cancel_epi singularOneChainFreeToChain]
  calc
    singularOneChainFreeToChain ≫ singularOneChainToFree ≫ singularOneBoundaryFree
        = singularOneBoundaryFree := by
          exact singularOneChainFreeIso.inv_hom_id_assoc singularOneBoundaryFree
    _ = singularOneChainFreeToChain ≫ sphereOneSingularIntChainComplex.d 1 0 ≫
          singularZeroChainToFree := singularOneChainFreeToChain_boundary_free.symm

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
noncomputable def closedSingularOneCycle (s : SingularOneSimplex)
    (hfaces :
      (TopCat.toSSet.obj (TopCat.sphere 1)).δ (0 : Fin 2) s =
        (TopCat.toSSet.obj (TopCat.sphere 1)).δ (1 : Fin 2) s) :
    ModuleCat.of ℤ ℤ ⟶ sphereOneSingularIntChainComplex.cycles 1 :=
  sphereOneSingularIntChainComplex.liftCycles
    (Sigma.ι (fun _ : SingularOneSimplex => ModuleCat.of ℤ ℤ) s) 0 (by simp)
    (singularOneSimplexChain_boundary_zero_of_faces_eq s hfaces)

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- **The winding chain map** `W : C₁(S¹;ℤ) → ℝ`.  On the free generator indexed
by a singular `1`-simplex `s` it is `n ↦ n · (winding number of s)`. -/
noncomputable def windingChainMap :
    sphereOneSingularIntChainComplex.X 1 ⟶ ModuleCat.of ℤ ℝ :=
  Limits.Sigma.desc (fun s : SingularOneSimplex =>
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℝ (singularWinding s)))

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The winding chain map evaluates each generator to its winding number. -/
theorem windingChainMap_ι (s : SingularOneSimplex) :
    Sigma.ι (fun _ : SingularOneSimplex => ModuleCat.of ℤ ℤ) s ≫ windingChainMap
      = ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℝ (singularWinding s)) :=
  Sigma.ι_desc _ s

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Raw boundary of a singular `2`-simplex generator in `C₁(S¹;ℤ)`: the
alternating sum of its three singular `1`-faces.  The explicit prism construction
for zero-winding cycles will use this equality before applying any invariant. -/
theorem singularTwoSimplex_boundary_ι (s : SingularTwoSimplex) :
    (Sigma.ι (fun _ : SingularTwoSimplex => ModuleCat.of ℤ ℤ) s)
      ≫ sphereOneSingularIntChainComplex.d 2 1 =
        Sigma.ι (fun _ : SingularOneSimplex => ModuleCat.of ℤ ℤ)
          ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (0 : Fin 3) s) -
        Sigma.ι (fun _ : SingularOneSimplex => ModuleCat.of ℤ ℤ)
          ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (1 : Fin 3) s) +
        Sigma.ι (fun _ : SingularOneSimplex => ModuleCat.of ℤ ℤ)
          ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (2 : Fin 3) s) := by
  dsimp [sphereOneSingularIntChainComplex,
    AlgebraicTopology.singularChainComplexFunctor,
    AlgebraicTopology.SSet.singularChainComplexFunctor,
    AlgebraicTopology.alternatingFaceMapComplex, sigmaConst]
  rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq]
  dsimp [AlgebraicTopology.AlternatingFaceMapComplex.objD]
  simp only [Fin.sum_univ_three, Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one,
    Fin.val_two, neg_one_sq, neg_zsmul]
  simp only [CategoryTheory.SimplicialObject.δ]
  dsimp [sigmaConst]
  simp only [Preadditive.comp_add, Preadditive.comp_neg, Sigma.ι_comp_map', Category.id_comp]
  abel_nf

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Element-level form of `singularTwoSimplex_boundary_ι`, applied to the unit
generator of the singular `2`-simplex summand. -/
theorem singularTwoSimplex_boundary_apply (s : SingularTwoSimplex) :
    ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.d 2 1)
      (ModuleCat.Hom.hom
        (Sigma.ι (fun _ : SingularTwoSimplex => ModuleCat.of ℤ ℤ) s) 1) =
        ModuleCat.Hom.hom
          (Sigma.ι (fun _ : SingularOneSimplex => ModuleCat.of ℤ ℤ)
            ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (0 : Fin 3) s)) 1 -
        ModuleCat.Hom.hom
          (Sigma.ι (fun _ : SingularOneSimplex => ModuleCat.of ℤ ℤ)
            ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (1 : Fin 3) s)) 1 +
        ModuleCat.Hom.hom
          (Sigma.ι (fun _ : SingularOneSimplex => ModuleCat.of ℤ ℤ)
            ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (2 : Fin 3) s)) 1 := by
  have h := congrArg (fun f =>
      ModuleCat.Hom.hom f (1 : ModuleCat.of ℤ ℤ))
    (singularTwoSimplex_boundary_ι s)
  simpa only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
    ModuleCat.hom_add, ModuleCat.hom_sub, ModuleCat.hom_neg,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply] using h

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Mathlib's singular `C₂ → C₁` boundary, transported from explicit free `C₂`
to explicit free `C₁`, is exactly the free alternating-face boundary. -/
theorem singularTwoChainFreeToChain_boundary_free :
    singularTwoChainFreeToChain ≫ sphereOneSingularIntChainComplex.d 2 1 ≫
        singularOneChainToFree =
      singularTwoBoundaryFree := by
  apply ModuleCat.free_hom_ext
  intro s
  change ModuleCat.Hom.hom
      (singularTwoChainFreeToChain ≫ sphereOneSingularIntChainComplex.d 2 1 ≫
        singularOneChainToFree) (ModuleCat.freeMk s) =
      ModuleCat.Hom.hom singularTwoBoundaryFree (ModuleCat.freeMk s)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
  rw [singularTwoChainFreeToChain, ModuleCat.freeDesc_apply]
  rw [singularTwoSimplex_boundary_apply]
  rw [singularTwoBoundaryFree_freeMk]
  rw [map_add, map_sub]
  change ModuleCat.Hom.hom
      (Sigma.ι (fun _ : SingularOneSimplex => ModuleCat.of ℤ ℤ)
        ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (0 : Fin 3) s) ≫
          singularOneChainToFree) 1 -
      ModuleCat.Hom.hom
        (Sigma.ι (fun _ : SingularOneSimplex => ModuleCat.of ℤ ℤ)
          ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (1 : Fin 3) s) ≫
            singularOneChainToFree) 1 +
      ModuleCat.Hom.hom
        (Sigma.ι (fun _ : SingularOneSimplex => ModuleCat.of ℤ ℤ)
          ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (2 : Fin 3) s) ≫
            singularOneChainToFree) 1 =
    ModuleCat.freeMk ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (0 : Fin 3) s) -
      ModuleCat.freeMk ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (1 : Fin 3) s) +
      ModuleCat.freeMk ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (2 : Fin 3) s)
  rw [singularOneChainToFree_ι, singularOneChainToFree_ι, singularOneChainToFree_ι]
  simp [LinearMap.toSpanSingleton_apply]

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- If an explicit free `C₂` chain has a given free `C₁` boundary, then its raw
image in Mathlib's chain complex has the corresponding raw `C₁` boundary. -/
theorem rawBoundary_eq_of_singularTwoBoundaryFree_eq
    (B : singularTwoChainFree) (u : singularOneChainFree)
    (hB : ModuleCat.Hom.hom singularTwoBoundaryFree B = u) :
    ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.d 2 1)
      (ModuleCat.Hom.hom singularTwoChainFreeToChain B) =
        ModuleCat.Hom.hom singularOneChainFreeToChain u := by
  have hinj_toFree : Function.Injective (ModuleCat.Hom.hom singularOneChainToFree) := by
    haveI : IsIso singularOneChainToFree := by
      change IsIso singularOneChainFreeIso.hom
      infer_instance
    haveI : Mono singularOneChainToFree := inferInstance
    exact (ModuleCat.mono_iff_injective singularOneChainToFree).mp inferInstance
  apply hinj_toFree
  have hcomp := congrArg (fun f => ModuleCat.Hom.hom f B)
    singularTwoChainFreeToChain_boundary_free
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hcomp
  rw [hB] at hcomp
  have hround :
      ModuleCat.Hom.hom singularOneChainToFree
        (ModuleCat.Hom.hom singularOneChainFreeToChain u) = u := by
    have hid := congrArg (fun f => ModuleCat.Hom.hom f u)
      singularOneChainFreeIso.inv_hom_id
    simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.id_coe, id_eq] at hid
    exact hid
  rw [hround]
  exact hcomp

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem singularTwoBoundaryFree_eq_of_rawBoundary_eq
    (b : sphereOneSingularIntChainComplex.X 2) (u : singularOneChainFree)
    (hb : ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.d 2 1) b =
      ModuleCat.Hom.hom singularOneChainFreeToChain u) :
    ModuleCat.Hom.hom singularTwoBoundaryFree
      (ModuleCat.Hom.hom singularTwoChainToFree b) = u := by
  have hcomp := congrArg (fun f =>
      ModuleCat.Hom.hom f (ModuleCat.Hom.hom singularTwoChainToFree b))
    singularTwoChainFreeToChain_boundary_free
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hcomp
  have htwo :
      ModuleCat.Hom.hom singularTwoChainFreeToChain
        (ModuleCat.Hom.hom singularTwoChainToFree b) = b := by
    have hid := congrArg (fun f => ModuleCat.Hom.hom f b)
      singularTwoChainFreeIso.hom_inv_id
    simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.id_coe, id_eq] at hid
    exact hid
  rw [htwo, hb] at hcomp
  have hround :
      ModuleCat.Hom.hom singularOneChainToFree
        (ModuleCat.Hom.hom singularOneChainFreeToChain u) = u := by
    have hid := congrArg (fun f => ModuleCat.Hom.hom f u)
      singularOneChainFreeIso.inv_hom_id
    simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.id_coe, id_eq] at hid
    exact hid
  rw [hround] at hcomp
  exact hcomp.symm

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The winding chain map annihilates the boundary of every singular `2`-simplex
generator.  This is the per-generator form of `∂₂ ≫ W = 0`. -/
theorem windingChainMap_boundary_generator (s : SingularTwoSimplex) :
    (Sigma.ι (fun _ : SingularTwoSimplex => ModuleCat.of ℤ ℤ) s)
      ≫ sphereOneSingularIntChainComplex.d 2 1 ≫ windingChainMap = 0 := by
  dsimp [sphereOneSingularIntChainComplex,
    AlgebraicTopology.singularChainComplexFunctor,
    AlgebraicTopology.SSet.singularChainComplexFunctor,
    AlgebraicTopology.alternatingFaceMapComplex, sigmaConst]
  rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq]
  dsimp [AlgebraicTopology.AlternatingFaceMapComplex.objD]
  simp only [Fin.sum_univ_three, Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one,
    Fin.val_two, neg_one_sq, neg_zsmul, Preadditive.comp_add, Preadditive.comp_neg,
    Preadditive.add_comp, Preadditive.neg_comp]
  simp only [CategoryTheory.SimplicialObject.δ]
  dsimp [sigmaConst]
  simp only [Sigma.ι_comp_map'_assoc, Category.id_comp]
  rw [windingChainMap_ι, windingChainMap_ι, windingChainMap_ι]
  have hb := singularWinding_boundary s
  simp only [CategoryTheory.SimplicialObject.δ] at hb
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  simp only [ModuleCat.hom_add, ModuleCat.hom_neg, ModuleCat.hom_ofHom, ModuleCat.hom_zero,
    LinearMap.add_apply, LinearMap.neg_apply, LinearMap.zero_apply,
    LinearMap.toSpanSingleton_apply, one_smul]
  linarith [hb]

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- **The winding chain map descends to homology.**  It annihilates the entire
degree-`2` boundary `∂₂`, hence factors through `H₁(S¹;ℤ)`. -/
theorem windingChainMap_boundary :
    sphereOneSingularIntChainComplex.d 2 1 ≫ windingChainMap = 0 := by
  apply Limits.Sigma.hom_ext
  intro s
  simp only [Limits.comp_zero]
  exact windingChainMap_boundary_generator s

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The winding number of the fundamental singular `1`-simplex is `1`. -/
theorem singularWinding_fundamentalSimplex :
    singularWinding CircleFundamentalSimplex.fundamentalSphereOneSingularOneSimplex = 1 := by
  rw [singularWinding,
    show TopCat.toSSetObjEquiv (TopCat.sphere 1) (op (SimplexCategory.mk 1))
          CircleFundamentalSimplex.fundamentalSphereOneSingularOneSimplex
        = CircleFundamentalSimplex.fundamentalCirclePathMap from
      (TopCat.toSSetObjEquiv (TopCat.sphere 1) (op (SimplexCategory.mk 1))).apply_symm_apply _]
  exact simplexWinding_fundamental

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- **The winding chain map sends the fundamental cycle to `1`.**  Together with
`windingChainMap_boundary` this exhibits the integer comparison map
`ℤ → H₁(S¹;ℤ)` as split-injective: `[fundamental]` has infinite order. -/
theorem windingChainMap_fundamental :
    CircleH1Computation.fundamentalSphereOneSingularOneChain ≫ windingChainMap
      = ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℝ 1) := by
  rw [CircleH1Computation.fundamentalSphereOneSingularOneChain, windingChainMap_ι,
    singularWinding_fundamentalSimplex]

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- **The winding number descends to homology** `H₁(S¹;ℤ) → ℝ`.  Because the
winding chain map annihilates `∂₂` (`windingChainMap_boundary`), it factors
through the degree-`1` opcycles and hence through `H₁`. -/
noncomputable def windingHomologyMap :
    sphereOneSingularIntChainComplex.homology 1 ⟶ ModuleCat.of ℤ ℝ :=
  sphereOneSingularIntChainComplex.homologyι 1
    ≫ sphereOneSingularIntChainComplex.descOpcycles windingChainMap 2 (by simp)
        windingChainMap_boundary

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The fundamental singular `1`-chain, lifted to the cycle object using its
zero-boundary proof. -/
noncomputable def fundamentalCycle :
    ModuleCat.of ℤ ℤ ⟶ sphereOneSingularIntChainComplex.cycles 1 :=
  sphereOneSingularIntChainComplex.liftCycles
      CircleH1Computation.fundamentalSphereOneSingularOneChain 0 (by simp)
      CircleH1Computation.fundamentalSphereOneSingularOneChain_boundary_zero

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
noncomputable def fundamentalHomologyClass :
    ModuleCat.of ℤ ℤ ⟶ sphereOneSingularIntChainComplex.homology 1 :=
  fundamentalCycle ≫ sphereOneSingularIntChainComplex.homologyπ 1

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- **The winding homomorphism is a retraction of the comparison map.**  The
composite `ℤ → H₁(S¹;ℤ) → ℝ` is the standard inclusion `n ↦ n·1`.  This is the
homology-level form of "the winding number is inverse to the fundamental loop
class": it pins `[fundamental]` to the real number `1`. -/
theorem fundamentalHomologyClass_comp_windingHomologyMap :
    fundamentalHomologyClass ≫ windingHomologyMap
      = ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℝ 1) := by
  rw [fundamentalHomologyClass, fundamentalCycle, windingHomologyMap, Category.assoc,
    HomologicalComplex.homology_π_ι_assoc, HomologicalComplex.p_descOpcycles,
    HomologicalComplex.liftCycles_i_assoc]
  exact windingChainMap_fundamental

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem fundamentalHomologyClass_mono : Mono fundamentalHomologyClass := by
  have hmono : Mono (fundamentalHomologyClass ≫ windingHomologyMap) := by
    rw [fundamentalHomologyClass_comp_windingHomologyMap, ModuleCat.mono_iff_injective]
    intro a b hab
    have hcast : (a : ℝ) = (b : ℝ) := by
      simpa [LinearMap.toSpanSingleton_apply, zsmul_eq_mul] using hab
    exact_mod_cast hcast
  exact mono_of_mono fundamentalHomologyClass windingHomologyMap

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
def fundamentalHomologyClass_surjective : Prop :=
  Function.Surjective (ModuleCat.Hom.hom fundamentalHomologyClass)

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- If the fundamental class generates first homology, then the comparison
`ℤ → H₁(S¹;ℤ)` is an isomorphism in `ModuleCat`.  The proof is purely categorical:
generation gives `Epi`; winding gives `Mono`; modules are balanced, so mono+epi is
an isomorphism. -/
noncomputable def fundamentalHomologyClassIso_of_surjective
    (hsurj : fundamentalHomologyClass_surjective) :
    ModuleCat.of ℤ ℤ ≅ sphereOneSingularIntChainComplex.homology 1 := by
  haveI : Mono fundamentalHomologyClass := fundamentalHomologyClass_mono
  haveI : Epi fundamentalHomologyClass :=
    (ModuleCat.epi_iff_surjective fundamentalHomologyClass).mpr hsurj
  haveI : IsIso fundamentalHomologyClass := isIso_of_mono_of_epi fundamentalHomologyClass
  exact asIso fundamentalHomologyClass

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem circleH1ZIsoInt_of_fundamentalHomologyClass_surjective
    (hsurj : fundamentalHomologyClass_surjective) :
    CircleH1Target.circleH1ZIsoInt :=
  ⟨(fundamentalHomologyClassIso_of_surjective hsurj).symm⟩

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
def fundamentalCycleClass_generates : Prop :=
  ∀ z : sphereOneSingularIntChainComplex.cycles 1,
    ∃ n : ModuleCat.of ℤ ℤ,
      ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.homologyπ 1) z =
        ModuleCat.Hom.hom fundamentalHomologyClass n

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Cycle-representative generation implies surjectivity of the fundamental
homology class map.  Mathlib's `homologyπ` is an epimorphism, so every homology
class has a cycle representative; the generation statement then identifies that
representative's class with an integer multiple of the fundamental class. -/
theorem fundamentalHomologyClass_surjective_of_cycleClass_generates
    (hgen : fundamentalCycleClass_generates) :
    fundamentalHomologyClass_surjective := by
  intro y
  have hπsurj :
      Function.Surjective
        (ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.homologyπ 1)) :=
    (ModuleCat.epi_iff_surjective (sphereOneSingularIntChainComplex.homologyπ 1)).mp inferInstance
  obtain ⟨z, hz⟩ := hπsurj y
  obtain ⟨n, hn⟩ := hgen z
  exact ⟨n, by rw [← hz, hn]⟩

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem circleH1ZIsoInt_of_fundamentalCycleClass_generates
    (hgen : fundamentalCycleClass_generates) :
    CircleH1Target.circleH1ZIsoInt :=
  circleH1ZIsoInt_of_fundamentalHomologyClass_surjective
    (fundamentalHomologyClass_surjective_of_cycleClass_generates hgen)

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
def fundamentalCycle_boundary_generates : Prop :=
  ∀ z : sphereOneSingularIntChainComplex.cycles 1,
    ∃ (n : ModuleCat.of ℤ ℤ) (b : sphereOneSingularIntChainComplex.X 2),
      z =
        ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.toCycles 2 1) b +
          ModuleCat.Hom.hom fundamentalCycle n

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- A concrete boundary decomposition of every cycle implies cycle-class
generation.  The `toCycles 2 1` term dies under `homologyπ`, so the homology class
of the cycle is exactly the class of the corresponding integer multiple of the
fundamental cycle. -/
theorem fundamentalCycleClass_generates_of_boundary_generates
    (hgen : fundamentalCycle_boundary_generates) :
    fundamentalCycleClass_generates := by
  intro z
  obtain ⟨n, b, hz⟩ := hgen z
  refine ⟨n, ?_⟩
  rw [hz, map_add]
  change ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.toCycles 2 1 ≫
      sphereOneSingularIntChainComplex.homologyπ 1) b +
    ModuleCat.Hom.hom (fundamentalCycle ≫ sphereOneSingularIntChainComplex.homologyπ 1) n =
      ModuleCat.Hom.hom fundamentalHomologyClass n
  rw [sphereOneSingularIntChainComplex.toCycles_comp_homologyπ]
  simp [fundamentalHomologyClass]

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem circleH1ZIsoInt_of_fundamentalCycle_boundary_generates
    (hgen : fundamentalCycle_boundary_generates) :
    CircleH1Target.circleH1ZIsoInt :=
  circleH1ZIsoInt_of_fundamentalCycleClass_generates
    (fundamentalCycleClass_generates_of_boundary_generates hgen)

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Winding of a degree-`1` cycle, computed by including it into `C₁(S¹;ℤ)` and
applying the winding chain map. -/
noncomputable def cycleWinding
    (z : sphereOneSingularIntChainComplex.cycles 1) : ℝ :=
  ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.iCycles 1 ≫ windingChainMap) z

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The lifted fundamental cycle has winding equal to its integer coefficient. -/
theorem cycleWinding_fundamentalCycle (n : ModuleCat.of ℤ ℤ) :
    cycleWinding (ModuleCat.Hom.hom fundamentalCycle n) = (n : ℝ) := by
  unfold cycleWinding
  change ModuleCat.Hom.hom
      (fundamentalCycle ≫ sphereOneSingularIntChainComplex.iCycles 1 ≫ windingChainMap) n =
    (n : ℝ)
  rw [fundamentalCycle, HomologicalComplex.liftCycles_i_assoc]
  rw [windingChainMap_fundamental]
  simp [LinearMap.toSpanSingleton_apply]

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
def cycleWinding_integral : Prop :=
  ∀ z : sphereOneSingularIntChainComplex.cycles 1,
    ∃ n : ModuleCat.of ℤ ℤ, cycleWinding z = (n : ℝ)

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
structure DirectedCycleFreeTerm where
  cycle : sphereOneSingularIntChainComplex.cycles 1
  chain : singularOneChainFree
  chain_eq :
    ModuleCat.Hom.hom singularOneChainToFree
      (ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.iCycles 1) cycle) = chain
  winding_integral : ∃ n : ModuleCat.of ℤ ℤ, cycleWinding cycle = (n : ℝ)

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The raw `C₁ → C₀` boundary of the chain represented by a free edge-chain
vanishes whenever the explicit free boundary of that edge-chain vanishes.  This
transports a free-`C₀` boundary computation back to the raw chain group using the
injectivity of `singularZeroChainToFree`. -/
theorem d_singularOneChainFreeToChain_eq_zero_of_freeBoundary_zero
    (cFree : singularOneChainFree)
    (hb : ModuleCat.Hom.hom singularOneBoundaryFree cFree = 0) :
    ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.d 1 0)
      (ModuleCat.Hom.hom singularOneChainFreeToChain cFree) = 0 := by
  apply singularZeroChainToFree_injective
  rw [map_zero]
  have hcomp := congrArg (fun f => ModuleCat.Hom.hom f cFree)
    singularOneChainFreeToChain_boundary_free
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hcomp
  rw [hb] at hcomp
  exact hcomp

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Transporting a free edge-chain into the raw chain group and back recovers it:
`singularOneChainToFree ∘ singularOneChainFreeToChain = id`. -/
theorem singularOneChainToFree_freeToChain (c : singularOneChainFree) :
    ModuleCat.Hom.hom singularOneChainToFree
      (ModuleCat.Hom.hom singularOneChainFreeToChain c) = c := by
  have hid := congrArg (fun f => ModuleCat.Hom.hom f c) singularOneChainFreeIso.inv_hom_id
  simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.id_coe, id_eq] at hid
  exact hid

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The winding chain map evaluated on the raw chain of one free generator is the
winding of that singular `1`-simplex. -/
theorem windingChainMap_singularOneChainFreeToChain_freeMk (s : SingularOneSimplex) :
    ModuleCat.Hom.hom windingChainMap
      (ModuleCat.Hom.hom singularOneChainFreeToChain (ModuleCat.freeMk s)) =
      singularWinding s := by
  rw [singularOneChainFreeToChain_freeMk]
  change ModuleCat.Hom.hom
      (Sigma.ι (fun _ : SingularOneSimplex => ModuleCat.of ℤ ℤ) s ≫ windingChainMap) 1 =
    singularWinding s
  rw [windingChainMap_ι]
  simp [LinearMap.toSpanSingleton_apply]

/-- Winding contribution of an oriented edge occurrence: the underlying singular
winding, negated for backward traversal. -/
noncomputable def orientedWinding (o : OrientedSingularEdge) : ℝ :=
  match o.orientation with
  | .forward => singularWinding o.edge
  | .backward => - singularWinding o.edge

/-- The path traced by an oriented edge occurrence (reversed for backward). -/
noncomputable def orientedEdgePath (o : OrientedSingularEdge) : C(I, SphereOne) :=
  match o.orientation with
  | .forward => singularEdgePath o.edge
  | .backward => CircleWinding.reversePath (singularEdgePath o.edge)

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Forward oriented edges need no path-base correction: the path-parametric base
edge is definitionally the original signed free generator after the standard
`Δ¹ ≃ I` round trip. -/
theorem OrientedSingularEdge.pathBase_eq_chain_of_forward
    (o : OrientedSingularEdge) (h : o.orientation = EdgeOrientation.forward) :
    ModuleCat.freeMk
      (singularOneSimplexOfMap (oneSimplexOfPath (orientedEdgePath o))) =
        o.chain := by
  rcases o with ⟨e, ori⟩
  cases ori
  · simp only [orientedEdgePath, OrientedSingularEdge.chain]
    rw [singularOneSimplexOfMap_oneSimplexOfPath_singularEdgePath]
  · simp at h

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
noncomputable def OrientedSingularEdge.pathBaseCorrectionBoundary
    (o : OrientedSingularEdge) : singularOneChainFree :=
  ModuleCat.freeMk (singularOneSimplexOfMap (oneSimplexOfPath (orientedEdgePath o))) -
    o.chain

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Forward oriented edges have zero local path-base residual. -/
theorem OrientedSingularEdge.pathBaseCorrectionBoundary_eq_zero_of_forward
    (o : OrientedSingularEdge) (h : o.orientation = EdgeOrientation.forward) :
    o.pathBaseCorrectionBoundary = 0 := by
  unfold OrientedSingularEdge.pathBaseCorrectionBoundary
  rw [o.pathBase_eq_chain_of_forward h]
  abel

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Backward oriented edges have a concrete path-base correction: the triangular
backtrack prism over the edge path, plus the constant `2`-simplex that cancels the
middle constant face. -/
theorem OrientedSingularEdge.pathBaseCorrectionBoundary_bounds_of_backward
    (o : OrientedSingularEdge) (h : o.orientation = EdgeOrientation.backward) :
    ∃ K : singularTwoChainFree,
      ModuleCat.Hom.hom singularTwoBoundaryFree K = o.pathBaseCorrectionBoundary := by
  rcases o with ⟨e, ori⟩
  cases ori
  · simp at h
  · refine ⟨ModuleCat.freeMk (pathBacktrackSingularTwoSimplex (singularEdgePath e)) +
        ModuleCat.freeMk (constantSingularTwoSimplex ((singularEdgePath e) 0)), ?_⟩
    rw [map_add, singularTwoBoundaryFree_freeMk_pathBacktrack,
      constantSingularOneSimplex_free_boundary]
    unfold OrientedSingularEdge.pathBaseCorrectionBoundary orientedEdgePath
      OrientedSingularEdge.chain
    rw [singularOneSimplexOfMap_oneSimplexOfPath_singularEdgePath]
    simp
    abel

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Every oriented singular edge has a local path-base correction.  The forward
case is zero; the backward case is the backtrack prism. -/
theorem OrientedSingularEdge.pathBaseCorrectionBoundary_bounds
    (o : OrientedSingularEdge) :
    ∃ K : singularTwoChainFree,
      ModuleCat.Hom.hom singularTwoBoundaryFree K = o.pathBaseCorrectionBoundary := by
  cases h : o.orientation with
  | forward =>
      refine ⟨0, ?_⟩
      rw [map_zero, o.pathBaseCorrectionBoundary_eq_zero_of_forward h]
  | backward =>
      exact o.pathBaseCorrectionBoundary_bounds_of_backward h

/-- Initial point of an oriented edge's path is the `S¹`-point of its oriented
initial vertex. -/
theorem orientedEdgePath_zero (o : OrientedSingularEdge) :
    orientedEdgePath o 0 = vertexPoint o.initial := by
  rcases o with ⟨e, ori⟩
  cases ori
  · simp only [orientedEdgePath, OrientedSingularEdge.initial]
    rw [singularEdgePath_zero]
  · simp only [orientedEdgePath, OrientedSingularEdge.initial,
      CircleWinding.reversePath_apply, unitInterval.symm_zero]
    rw [singularEdgePath_one]

/-- Terminal point of an oriented edge's path is the `S¹`-point of its oriented
terminal vertex. -/
theorem orientedEdgePath_one (o : OrientedSingularEdge) :
    orientedEdgePath o 1 = vertexPoint o.terminal := by
  rcases o with ⟨e, ori⟩
  cases ori
  · simp only [orientedEdgePath, OrientedSingularEdge.terminal]
    rw [singularEdgePath_one]
  · simp only [orientedEdgePath, OrientedSingularEdge.terminal,
      CircleWinding.reversePath_apply, unitInterval.symm_one]
    rw [singularEdgePath_zero]

/-- The oriented winding is the displacement of the oriented path, normalised by
one full turn. -/
theorem orientedWinding_eq_pathDisplacement (o : OrientedSingularEdge) :
    orientedWinding o = pathDisplacement (orientedEdgePath o) / (2 * Real.pi) := by
  rcases o with ⟨e, ori⟩
  cases ori
  · simp only [orientedWinding, orientedEdgePath]
    exact singularWinding_eq_pathDisplacement e
  · simp only [orientedWinding, orientedEdgePath]
    rw [CircleWinding.pathDisplacement_reverse, neg_div]
    rw [← singularWinding_eq_pathDisplacement]

/-- **Closed-walk winding integrality (oriented form).**  A cyclically connected
family of oriented edge occurrences (oriented terminal of `o i` equals oriented
initial of `o (finRotate k i)`) has integer total oriented winding. -/
theorem orientedWindingSum_cyclic_integral {k : ℕ} (o : Fin k → OrientedSingularEdge)
    (hconn : ∀ i : Fin k, (o i).terminal = (o (finRotate k i)).initial) :
    ∃ n : ℤ, ∑ i, orientedWinding (o i) = (n : ℝ) := by
  have hpathconn : ∀ i : Fin k,
      (orientedEdgePath (o i)) 1 = (orientedEdgePath (o (finRotate k i))) 0 := by
    intro i
    rw [orientedEdgePath_one, orientedEdgePath_zero]
    exact congrArg vertexPoint (hconn i)
  obtain ⟨m, hm⟩ :=
    displacementSum_cyclic_intMul (fun i => orientedEdgePath (o i)) hpathconn
  refine ⟨m, ?_⟩
  have hsum :
      ∑ i, orientedWinding (o i)
        = (∑ i, pathDisplacement (orientedEdgePath (o i))) / (2 * Real.pi) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact orientedWinding_eq_pathDisplacement (o i)
  rw [hsum, hm]
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  rw [mul_div_assoc, div_self hpi, mul_one]

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- **Cyclic free-boundary vanishing (oriented form).**  The free edge-chain of a
cyclically connected oriented walk is a cycle: its explicit free boundary
vanishes (oriented telescoping of `terminal − initial`). -/
theorem cyclicOrientedFamily_freeBoundary_zero {k : ℕ} (o : Fin k → OrientedSingularEdge)
    (hconn : ∀ i : Fin k, (o i).terminal = (o (finRotate k i)).initial) :
    ModuleCat.Hom.hom singularOneBoundaryFree (∑ i, (o i).chain) = 0 := by
  rw [map_sum]
  rw [Finset.sum_congr rfl (fun i _ => (o i).boundary_free), Finset.sum_sub_distrib]
  have hreindex :
      (∑ i, ModuleCat.freeMk (o i).initial : singularZeroChainFree)
        = ∑ i, ModuleCat.freeMk (o i).terminal := by
    rw [← Equiv.sum_comp (finRotate k)
      (fun j => (ModuleCat.freeMk (o j).initial : singularZeroChainFree))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact congrArg ModuleCat.freeMk (hconn i).symm
  rw [hreindex, sub_self]

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The winding chain map on the raw chain of one oriented edge occurrence is its
oriented winding. -/
theorem windingChainMap_freeToChain_orientedChain (o : OrientedSingularEdge) :
    ModuleCat.Hom.hom windingChainMap
      (ModuleCat.Hom.hom singularOneChainFreeToChain o.chain) = orientedWinding o := by
  rcases o with ⟨e, ori⟩
  cases ori
  · simp only [orientedWinding, OrientedSingularEdge.chain]
    exact windingChainMap_singularOneChainFreeToChain_freeMk e
  · simp only [orientedWinding, OrientedSingularEdge.chain]
    rw [map_neg, map_neg, windingChainMap_singularOneChainFreeToChain_freeMk]

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The winding chain map on the raw chain of an oriented walk is its total
oriented winding. -/
theorem windingChainMap_freeToChain_orientedChain_sum {k : ℕ}
    (o : Fin k → OrientedSingularEdge) :
    ModuleCat.Hom.hom windingChainMap
      (ModuleCat.Hom.hom singularOneChainFreeToChain (∑ i, (o i).chain)) =
      ∑ i, orientedWinding (o i) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact windingChainMap_freeToChain_orientedChain (o i)

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
noncomputable def directedCycleFreeTerm_of_orientedCyclicFamily {k : ℕ}
    (o : Fin k → OrientedSingularEdge)
    (hconn : ∀ i : Fin k, (o i).terminal = (o (finRotate k i)).initial) :
    DirectedCycleFreeTerm := by
  have hb : ModuleCat.Hom.hom singularOneBoundaryFree (∑ i, (o i).chain) = 0 :=
    cyclicOrientedFamily_freeBoundary_zero o hconn
  have hd : ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.d 1 0)
      (ModuleCat.Hom.hom singularOneChainFreeToChain (∑ i, (o i).chain)) = 0 :=
    d_singularOneChainFreeToChain_eq_zero_of_freeBoundary_zero _ hb
  let φfree : ModuleCat.of ℤ ℤ ⟶ singularOneChainFree :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ singularOneChainFree (∑ i, (o i).chain))
  let ψ : ModuleCat.of ℤ ℤ ⟶ sphereOneSingularIntChainComplex.X 1 :=
    φfree ≫ singularOneChainFreeToChain
  have hψ1 : ModuleCat.Hom.hom ψ 1 =
      ModuleCat.Hom.hom singularOneChainFreeToChain (∑ i, (o i).chain) := by
    simp only [ψ, φfree, ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
      ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul]
  have htofree : singularZeroChainToFree ≫ singularZeroChainFreeToChain
      = 𝟙 (sphereOneSingularIntChainComplex.X 0) := singularZeroChainFreeIso.hom_inv_id
  have hglue : singularOneChainFreeToChain ≫ sphereOneSingularIntChainComplex.d 1 0
      = singularOneBoundaryFree ≫ singularZeroChainFreeToChain := by
    have h : (singularOneChainFreeToChain ≫ sphereOneSingularIntChainComplex.d 1 0 ≫
        singularZeroChainToFree) ≫ singularZeroChainFreeToChain
        = singularOneBoundaryFree ≫ singularZeroChainFreeToChain := by
      rw [singularOneChainFreeToChain_boundary_free]
    rw [Category.assoc, Category.assoc, htofree, Category.comp_id] at h
    exact h
  have hφb : φfree ≫ singularOneBoundaryFree = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    simp only [φfree, ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
      ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul, ModuleCat.hom_zero,
      LinearMap.zero_apply]
    exact hb
  have hψ : ψ ≫ sphereOneSingularIntChainComplex.d 1 0 = 0 := by
    calc ψ ≫ sphereOneSingularIntChainComplex.d 1 0
        = φfree ≫ singularOneChainFreeToChain ≫ sphereOneSingularIntChainComplex.d 1 0 := by
          simp only [ψ, Category.assoc]
      _ = φfree ≫ singularOneBoundaryFree ≫ singularZeroChainFreeToChain := by rw [hglue]
      _ = (φfree ≫ singularOneBoundaryFree) ≫ singularZeroChainFreeToChain := by
          rw [Category.assoc]
      _ = 0 := by rw [hφb, Limits.zero_comp]
  let cycMap : ModuleCat.of ℤ ℤ ⟶ sphereOneSingularIntChainComplex.cycles 1 :=
    sphereOneSingularIntChainComplex.liftCycles ψ 0 (by simp) hψ
  have hiC : ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.iCycles 1)
      (ModuleCat.Hom.hom cycMap 1) =
      ModuleCat.Hom.hom singularOneChainFreeToChain (∑ i, (o i).chain) := by
    change ModuleCat.Hom.hom (cycMap ≫ sphereOneSingularIntChainComplex.iCycles 1) 1 = _
    rw [HomologicalComplex.liftCycles_i]
    exact hψ1
  refine
    { cycle := ModuleCat.Hom.hom cycMap 1
      chain := ∑ i, (o i).chain
      chain_eq := ?_
      winding_integral := ?_ }
  · rw [hiC, singularOneChainToFree_freeToChain]
  · obtain ⟨n, hn⟩ := orientedWindingSum_cyclic_integral o hconn
    refine ⟨n, ?_⟩
    unfold cycleWinding
    change ModuleCat.Hom.hom windingChainMap
        (ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.iCycles 1)
          (ModuleCat.Hom.hom cycMap 1)) = (n : ℝ)
    rw [hiC, windingChainMap_freeToChain_orientedChain_sum]
    exact hn

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The cycle-object sum represented by a finite list of directed cycle pieces. -/
noncomputable def directedCycleFreeTermListCycle :
    List DirectedCycleFreeTerm → sphereOneSingularIntChainComplex.cycles 1
  | [] => 0
  | t :: ts => t.cycle + directedCycleFreeTermListCycle ts

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The explicit free-chain sum represented by a finite list of directed cycle
pieces. -/
noncomputable def directedCycleFreeTermListChain :
    List DirectedCycleFreeTerm → singularOneChainFree
  | [] => 0
  | t :: ts => t.chain + directedCycleFreeTermListChain ts

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The free-chain image of the cycle-object list is the corresponding explicit
free-chain list. -/
theorem directedCycleFreeTermList_chain_eq :
    ∀ ts : List DirectedCycleFreeTerm,
      ModuleCat.Hom.hom singularOneChainToFree
        (ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.iCycles 1)
          (directedCycleFreeTermListCycle ts)) =
        directedCycleFreeTermListChain ts
  | [] => by
      unfold directedCycleFreeTermListCycle directedCycleFreeTermListChain
      simp
  | t :: ts => by
      unfold directedCycleFreeTermListCycle directedCycleFreeTermListChain
      rw [map_add, map_add, t.chain_eq, directedCycleFreeTermList_chain_eq ts]

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- A finite list of directed cycle pieces has integer winding. -/
theorem directedCycleFreeTermList_winding_integral :
    ∀ ts : List DirectedCycleFreeTerm,
      ∃ n : ModuleCat.of ℤ ℤ, cycleWinding (directedCycleFreeTermListCycle ts) = (n : ℝ)
  | [] => by
      refine ⟨0, ?_⟩
      unfold directedCycleFreeTermListCycle cycleWinding
      simp
  | t :: ts => by
      obtain ⟨n₁, hn₁⟩ := t.winding_integral
      obtain ⟨n₂, hn₂⟩ := directedCycleFreeTermList_winding_integral ts
      refine ⟨n₁ + n₂, ?_⟩
      unfold directedCycleFreeTermListCycle
      unfold cycleWinding at hn₁ hn₂ ⊢
      rw [map_add, hn₁, hn₂]
      simp

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Including a packaged directed-cycle term back into raw `C₁` recovers the raw
chain obtained from its explicit free-chain representative. -/
theorem DirectedCycleFreeTerm.iCycles_eq_freeToChain (t : DirectedCycleFreeTerm) :
    ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.iCycles 1) t.cycle =
      ModuleCat.Hom.hom singularOneChainFreeToChain t.chain := by
  have hinj_toFree : Function.Injective (ModuleCat.Hom.hom singularOneChainToFree) := by
    haveI : IsIso singularOneChainToFree := by
      change IsIso singularOneChainFreeIso.hom
      infer_instance
    haveI : Mono singularOneChainToFree := inferInstance
    exact (ModuleCat.mono_iff_injective singularOneChainToFree).mp inferInstance
  apply hinj_toFree
  rw [t.chain_eq, singularOneChainToFree_freeToChain]

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The winding of a packaged directed-cycle term can be computed from its
explicit free-chain representative. -/
theorem DirectedCycleFreeTerm.cycleWinding_eq_freeChain (t : DirectedCycleFreeTerm) :
    cycleWinding t.cycle =
      ModuleCat.Hom.hom windingChainMap
        (ModuleCat.Hom.hom singularOneChainFreeToChain t.chain) := by
  unfold cycleWinding
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
  rw [t.iCycles_eq_freeToChain]

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
def freeBoundaryKernel_decomposesIntoDirectedCycles : Prop :=
  ∀ c : singularOneChainFree,
    ModuleCat.Hom.hom singularOneBoundaryFree c = 0 →
      ∃ ts : List DirectedCycleFreeTerm, c = directedCycleFreeTermListChain ts

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The general directed-cycle kernel decomposition theorem implies integer
winding for all singular `1`-cycles. -/
theorem cycleWinding_integral_of_freeBoundaryKernel_decomposesIntoDirectedCycles
    (hker : freeBoundaryKernel_decomposesIntoDirectedCycles) :
    cycleWinding_integral := by
  intro z
  let c : singularOneChainFree :=
    ModuleCat.Hom.hom singularOneChainToFree
      (ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.iCycles 1) z)
  have hc0 : ModuleCat.Hom.hom singularOneBoundaryFree c = 0 := by
    unfold c
    change ModuleCat.Hom.hom
        (sphereOneSingularIntChainComplex.iCycles 1 ≫ singularOneChainToFree ≫
          singularOneBoundaryFree) z = 0
    rw [singularOneChainToFree_boundary_free]
    rw [← Category.assoc, HomologicalComplex.iCycles_d]
    simp
  obtain ⟨ts, hts⟩ := hker c hc0
  have hcycle : z = directedCycleFreeTermListCycle ts := by
    have hinj_toFree : Function.Injective (ModuleCat.Hom.hom singularOneChainToFree) := by
      haveI : IsIso singularOneChainToFree := by
        change IsIso singularOneChainFreeIso.hom
        infer_instance
      haveI : Mono singularOneChainToFree := inferInstance
      exact (ModuleCat.mono_iff_injective singularOneChainToFree).mp inferInstance
    have hinj_iCycles :
        Function.Injective
          (ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.iCycles 1)) :=
      (ModuleCat.mono_iff_injective (sphereOneSingularIntChainComplex.iCycles 1)).mp inferInstance
    apply hinj_iCycles
    apply hinj_toFree
    unfold c at hts
    rw [hts, directedCycleFreeTermList_chain_eq ts]
  obtain ⟨n, hn⟩ := directedCycleFreeTermList_winding_integral ts
  refine ⟨n, ?_⟩
  rw [hcycle, hn]

/-- ℓ¹ size of a free edge-chain: the sum of the absolute values of its
coefficients. -/
noncomputable def chainL1 (c : singularOneChainFree) : ℕ :=
  ∑ e ∈ edgeSupport c, (edgeCoeff c e).natAbs

/-- The coefficient of a difference of free edge-chains is the difference of the
coefficients. -/
theorem edgeCoeff_sub (c d : singularOneChainFree) (e : SingularOneSimplex) :
    edgeCoeff (c - d) e = edgeCoeff c e - edgeCoeff d e := by
  show (c - d).toFun e = c.toFun e - d.toFun e
  exact Finsupp.sub_apply c d e

/-- The free-chain contribution of one sign-selected oriented edge is the single
generator with coefficient `+1` (forward) or `-1` (backward). -/
theorem orientedEdgeOfCoeff_chain_eq_single
    (c : singularOneChainFree) (e : SingularOneSimplex) :
    (orientedEdgeOfCoeff c e).chain =
      Finsupp.single e (if 0 < edgeCoeff c e then (1 : ℤ) else -1) := by
  by_cases hp : 0 < edgeCoeff c e
  · have horient : orientedEdgeOfCoeff c e = { edge := e, orientation := .forward } := by
      simp only [orientedEdgeOfCoeff, orientationOfCoeff, if_pos hp]
    rw [horient]
    show ModuleCat.freeMk e = _
    rw [if_pos hp, ModuleCat.freeMk]
  · have horient : orientedEdgeOfCoeff c e = { edge := e, orientation := .backward } := by
      simp only [orientedEdgeOfCoeff, orientationOfCoeff, if_neg hp]
    rw [horient]
    show -ModuleCat.freeMk e = _
    rw [if_neg hp, ModuleCat.freeMk, Finsupp.single_neg]

/-- The unit coefficient chosen by an edge's sign has absolute value one. -/
theorem natAbs_sign_unit (a : ℤ) : (if 0 < a then (1 : ℤ) else -1).natAbs = 1 := by
  by_cases hp : 0 < a
  · rw [if_pos hp]; decide
  · rw [if_neg hp]; decide

/-- Subtracting the sign-unit from a nonzero integer drops its absolute value by
exactly one.  This is the per-edge ℓ¹ decrease of one directed-cycle peel. -/
theorem natAbs_sub_sign_unit (a : ℤ) (ha : a ≠ 0) :
    a.natAbs = (a - (if 0 < a then (1 : ℤ) else -1)).natAbs + 1 := by
  by_cases hp : 0 < a
  · rw [if_pos hp]; omega
  · rw [if_neg hp]
    have hneg : a < 0 := by omega
    omega

/-- The sign-unit chosen by an edge's coefficient is never zero. -/
theorem sign_unit_ne_zero (a : ℤ) : (if 0 < a then (1 : ℤ) else -1) ≠ 0 := by
  by_cases hp : 0 < a <;> simp [hp]

/-- Coefficient of a single generator: the value at the chosen point, zero
elsewhere. -/
theorem edgeCoeff_single [DecidableEq SingularOneSimplex]
    (a : SingularOneSimplex) (b : ℤ) (e : SingularOneSimplex) :
    edgeCoeff (Finsupp.single a b) e = if a = e then b else 0 := by
  show (Finsupp.single a b).toFun e = _
  rw [← Finsupp.single_apply]
  rfl

/-- Coefficient of a finite sum of free edge-chains distributes over the sum. -/
theorem edgeCoeff_sum {k : ℕ} (f : Fin k → singularOneChainFree) (e : SingularOneSimplex) :
    edgeCoeff (∑ i, f i) e = ∑ i, edgeCoeff (f i) e := by
  show (Finsupp.applyAddHom e) (∑ i, f i) = ∑ i, (Finsupp.applyAddHom e) (f i)
  exact map_sum (Finsupp.applyAddHom e) f Finset.univ

/-- A sum of `if`-selected values over an injective family collapses to the
selected value when the test point lies in the image, and to zero otherwise. -/
theorem sum_ite_image_of_injective [DecidableEq SingularOneSimplex] {k : ℕ}
    (g : Fin k → SingularOneSimplex) (hg : Function.Injective g)
    (F : SingularOneSimplex → ℤ) (e : SingularOneSimplex) :
    (∑ i : Fin k, (if g i = e then F (g i) else 0)) =
      if e ∈ Finset.image g Finset.univ then F e else 0 := by
  by_cases he : e ∈ Finset.image g Finset.univ
  · rw [if_pos he]
    obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp he
    rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀)
      (fun j _ hj => by
        have hne : g j ≠ e := fun h => hj (hg (h.trans hi₀.symm))
        rw [if_neg hne])]
    rw [if_pos hi₀, hi₀]
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    intro i _
    have hne : g i ≠ e := fun h => he (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
    rw [if_neg hne]

/-- The free edge-chain of an oriented closed walk through an injective family of
supported edges. -/
noncomputable def orientedCyclicChain {k : ℕ}
    (c : singularOneChainFree) (g : Fin k → SingularOneSimplex) : singularOneChainFree :=
  ∑ i, (orientedEdgeOfCoeff c (g i)).chain

/-- Pointwise coefficient of an oriented closed walk: on the walk it is the
sign-unit of the underlying flow, and off the walk it is zero. -/
theorem edgeCoeff_orientedCyclicChain [DecidableEq SingularOneSimplex] {k : ℕ}
    (c : singularOneChainFree) (g : Fin k → SingularOneSimplex)
    (hg : Function.Injective g) (e : SingularOneSimplex) :
    edgeCoeff (orientedCyclicChain c g) e =
      if e ∈ Finset.image g Finset.univ then
        (if 0 < edgeCoeff c e then (1 : ℤ) else -1) else 0 := by
  unfold orientedCyclicChain
  rw [edgeCoeff_sum]
  have hterm : ∀ i : Fin k, edgeCoeff ((orientedEdgeOfCoeff c (g i)).chain) e
      = if g i = e then (if 0 < edgeCoeff c (g i) then (1 : ℤ) else -1) else 0 := by
    intro i
    rw [orientedEdgeOfCoeff_chain_eq_single, edgeCoeff_single]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [sum_ite_image_of_injective g hg (fun x => if 0 < edgeCoeff c x then (1 : ℤ) else -1) e]

/-- The support of an oriented closed walk is exactly the image of its edge
family. -/
theorem edgeSupport_orientedCyclicChain [DecidableEq SingularOneSimplex] {k : ℕ}
    (c : singularOneChainFree) (g : Fin k → SingularOneSimplex)
    (hg : Function.Injective g) :
    edgeSupport (orientedCyclicChain c g) = Finset.image g Finset.univ := by
  ext e
  rw [mem_edgeSupport_iff, edgeCoeff_orientedCyclicChain c g hg e]
  by_cases he : e ∈ Finset.image g Finset.univ
  · rw [if_pos he]
    simp only [iff_true, he]
    exact sign_unit_ne_zero _
  · rw [if_neg he]
    simp [he]

/-- The ℓ¹ size of an oriented closed walk through an injective family of `k`
edges is exactly `k`. -/
theorem chainL1_orientedCyclicChain [DecidableEq SingularOneSimplex] {k : ℕ}
    (c : singularOneChainFree) (g : Fin k → SingularOneSimplex)
    (hg : Function.Injective g) :
    chainL1 (orientedCyclicChain c g) = k := by
  unfold chainL1
  rw [edgeSupport_orientedCyclicChain c g hg]
  have hone : ∀ e ∈ Finset.image g Finset.univ,
      (edgeCoeff (orientedCyclicChain c g) e).natAbs = 1 := by
    intro e he
    rw [edgeCoeff_orientedCyclicChain c g hg e, if_pos he]
    exact natAbs_sign_unit _
  rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_image_of_injective Finset.univ hg, Finset.card_univ, Fintype.card_fin]

/-- **The ℓ¹ decrease of one directed-cycle peel.**  Subtracting an oriented
closed walk through `k` distinct supported edges from a balanced flow lowers the
ℓ¹ size by exactly `k`: every edge on the walk loses one unit of magnitude (its
sign is aligned with the flow, so the magnitudes subtract), and all other
coefficients are unchanged. -/
theorem chainL1_sub_orientedCyclic [DecidableEq SingularOneSimplex] {k : ℕ}
    (c : singularOneChainFree) (g : Fin k → SingularOneSimplex)
    (hg : Function.Injective g) (hmem : ∀ i, g i ∈ edgeSupport c) :
    chainL1 (c - orientedCyclicChain c g) + k = chainL1 c := by
  set P := orientedCyclicChain c g with hP
  have himg_sub : Finset.image g Finset.univ ⊆ edgeSupport c :=
    Finset.image_subset_iff.mpr (fun i _ => hmem i)
  -- pointwise additivity of natAbs on the support of `c`
  have hpt : ∀ e ∈ edgeSupport c,
      (edgeCoeff c e).natAbs
        = (edgeCoeff (c - P) e).natAbs + (edgeCoeff P e).natAbs := by
    intro e he
    have hce : edgeCoeff c e ≠ 0 := (mem_edgeSupport_iff c e).mp he
    rw [edgeCoeff_sub]
    rw [hP, edgeCoeff_orientedCyclicChain c g hg e]
    by_cases himg : e ∈ Finset.image g Finset.univ
    · rw [if_pos himg, natAbs_sign_unit]
      exact natAbs_sub_sign_unit (edgeCoeff c e) hce
    · rw [if_neg himg]
      simp
  -- supports of `c - P` and `P` are contained in the support of `c`
  have hPsupp : edgeSupport P ⊆ edgeSupport c := by
    rw [hP, edgeSupport_orientedCyclicChain c g hg]; exact himg_sub
  have hCPsupp : edgeSupport (c - P) ⊆ edgeSupport c := by
    intro e he
    by_contra hnotc
    have hc0 : edgeCoeff c e = 0 :=
      Classical.not_not.mp (mt (mem_edgeSupport_iff c e).mpr hnotc)
    have hP0 : edgeCoeff P e = 0 := by
      have : e ∉ edgeSupport P := fun hmem' => hnotc (hPsupp hmem')
      exact Classical.not_not.mp (mt (mem_edgeSupport_iff P e).mpr this)
    have : edgeCoeff (c - P) e = 0 := by rw [edgeCoeff_sub, hc0, hP0, sub_zero]
    exact (mem_edgeSupport_iff (c - P) e).mp he this
  -- extend the two residual/walk sums from their own supports to `edgeSupport c`
  have hsum_cP : ∑ e ∈ edgeSupport c, (edgeCoeff (c - P) e).natAbs = chainL1 (c - P) := by
    unfold chainL1
    refine (Finset.sum_subset hCPsupp (fun x _ hx => ?_)).symm
    have hx0 : edgeCoeff (c - P) x = 0 :=
      Classical.not_not.mp (mt (mem_edgeSupport_iff (c - P) x).mpr hx)
    rw [hx0]; rfl
  have hsum_P : ∑ e ∈ edgeSupport c, (edgeCoeff P e).natAbs = chainL1 P := by
    unfold chainL1
    refine (Finset.sum_subset hPsupp (fun x _ hx => ?_)).symm
    have hx0 : edgeCoeff P x = 0 :=
      Classical.not_not.mp (mt (mem_edgeSupport_iff P x).mpr hx)
    rw [hx0]; rfl
  have hP_k : chainL1 P = k := by rw [hP]; exact chainL1_orientedCyclicChain c g hg
  calc chainL1 (c - P) + k
      = chainL1 (c - P) + chainL1 P := by rw [hP_k]
    _ = (∑ e ∈ edgeSupport c, (edgeCoeff (c - P) e).natAbs)
          + (∑ e ∈ edgeSupport c, (edgeCoeff P e).natAbs) := by rw [hsum_cP, hsum_P]
    _ = ∑ e ∈ edgeSupport c,
          ((edgeCoeff (c - P) e).natAbs + (edgeCoeff P e).natAbs) := by
        rw [Finset.sum_add_distrib]
    _ = ∑ e ∈ edgeSupport c, (edgeCoeff c e).natAbs := (Finset.sum_congr rfl hpt).symm
    _ = chainL1 c := rfl

open Function in
/-- **Oriented closed walk extraction.**  Every nonzero balanced free edge-flow
admits an oriented closed walk: a positive number `k` of distinct supported
edges `g : Fin k → SingularOneSimplex` whose sign-selected orientations connect
terminal-to-initial cyclically. -/
theorem exists_orientedCyclicFamily_of_balanced_nonzero
    [DecidableEq SingularZeroSimplex] [DecidableEq SingularOneSimplex]
    (c : singularOneChainFree)
    (hzero : ModuleCat.Hom.hom singularOneBoundaryFree c = 0)
    (hne : c ≠ 0) :
    ∃ (k : ℕ) (g : Fin k → SingularOneSimplex),
      0 < k ∧ Function.Injective g ∧ (∀ i, g i ∈ edgeSupport c) ∧
        (∀ i, (orientedEdgeOfCoeff c (g i)).terminal
          = (orientedEdgeOfCoeff c (g (finRotate k i))).initial) := by
  by_cases hloopex : ∃ e ∈ edgeSupport c,
      (orientedEdgeOfCoeff c e).initial = (orientedEdgeOfCoeff c e).terminal
  · obtain ⟨e, he, hloop⟩ := hloopex
    refine ⟨1, fun _ => e, Nat.one_pos, ?_, ?_, ?_⟩
    · intro a b _; exact Subsingleton.elim a b
    · intro _; exact he
    · intro _; exact hloop.symm
  · push_neg at hloopex
    have hsupp_ne : (edgeSupport c).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h; exact hne ((edgeSupport_eq_empty_iff c).mp h)
    obtain ⟨e₀, he₀⟩ := hsupp_ne
    haveI : Fintype {x // x ∈ edgeSupport c} := FinsetCoe.fintype _
    let y₀ : {x // x ∈ edgeSupport c} := ⟨e₀, he₀⟩
    let nextSupp : {x // x ∈ edgeSupport c} → {x // x ∈ edgeSupport c} := fun s =>
      ⟨(exists_next_orientedEdge_from_terminal hzero s.2 (hloopex s.1 s.2)).choose,
       (exists_next_orientedEdge_from_terminal hzero s.2 (hloopex s.1 s.2)).choose_spec.1⟩
    have nextSupp_spec : ∀ s : {x // x ∈ edgeSupport c},
        (orientedEdgeOfCoeff c (nextSupp s).val).initial
          = (orientedEdgeOfCoeff c s.val).terminal := fun s =>
      (exists_next_orientedEdge_from_terminal hzero s.2 (hloopex s.1 s.2)).choose_spec.2
    -- a periodic point exists by pigeonhole on the finite support
    have hper : (Function.periodicPts nextSupp).Nonempty := by
      obtain ⟨i, j, hij, hijeq⟩ :=
        Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => nextSupp^[n] y₀)
      rcases Nat.lt_or_ge i j with hlt | hge
      · refine ⟨nextSupp^[i] y₀, Function.mk_mem_periodicPts (Nat.sub_pos_of_lt hlt) ?_⟩
        show nextSupp^[j - i] (nextSupp^[i] y₀) = nextSupp^[i] y₀
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
        exact hijeq.symm
      · have hlt : j < i := lt_of_le_of_ne hge hij.symm
        refine ⟨nextSupp^[j] y₀, Function.mk_mem_periodicPts (Nat.sub_pos_of_lt hlt) ?_⟩
        show nextSupp^[i - j] (nextSupp^[j] y₀) = nextSupp^[j] y₀
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
        exact hijeq
    obtain ⟨y, hy⟩ := hper
    have hp_pos : 0 < Function.minimalPeriod nextSupp y :=
      Function.minimalPeriod_pos_of_mem_periodicPts hy
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp_pos.ne'
    have hp_iter : nextSupp^[m + 1] y = y := by
      have h := Function.iterate_minimalPeriod (f := nextSupp) (x := y)
      rwa [hm] at h
    have hinjOn : Set.InjOn (fun n => nextSupp^[n] y) (Set.Iio (m + 1)) := by
      have h := Function.iterate_injOn_Iio_minimalPeriod (f := nextSupp) (x := y)
      rwa [hm] at h
    refine ⟨m + 1, fun i => (nextSupp^[i.val] y).val, Nat.succ_pos m, ?_, ?_, ?_⟩
    · intro i j hgij
      apply Fin.ext
      exact hinjOn (Set.mem_Iio.mpr i.isLt) (Set.mem_Iio.mpr j.isLt) (Subtype.ext hgij)
    · intro i; exact (nextSupp^[i.val] y).property
    · intro i
      have hrot : nextSupp^[(finRotate (m + 1) i).val] y = nextSupp (nextSupp^[i.val] y) := by
        rw [finRotate_succ_apply, Fin.val_add_one]
        split
        · rename_i hlast
          have hival : i.val = m := by rw [hlast]; simp
          rw [hival, Function.iterate_zero_apply]
          have hsucc : nextSupp (nextSupp^[m] y) = nextSupp^[m + 1] y :=
            (Function.iterate_succ_apply' nextSupp m y).symm
          rw [hsucc, hp_iter]
        · rw [Function.iterate_succ_apply']
      show (orientedEdgeOfCoeff c (nextSupp^[i.val] y).val).terminal
        = (orientedEdgeOfCoeff c (nextSupp^[(finRotate (m + 1) i).val] y).val).initial
      rw [hrot]
      exact (nextSupp_spec (nextSupp^[i.val] y)).symm

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem directedCycleExtraction
    [DecidableEq SingularZeroSimplex] [DecidableEq SingularOneSimplex]
    (c : singularOneChainFree)
    (hcbd : ModuleCat.Hom.hom singularOneBoundaryFree c = 0)
    (hne : c ≠ 0) :
    ∃ (t : DirectedCycleFreeTerm) (r : singularOneChainFree),
      c = t.chain + r ∧
        ModuleCat.Hom.hom singularOneBoundaryFree r = 0 ∧
          chainL1 r < chainL1 c := by
  obtain ⟨k, g, hk, hg_inj, hg_mem, hconn⟩ :=
    exists_orientedCyclicFamily_of_balanced_nonzero c hcbd hne
  let o : Fin k → OrientedSingularEdge := fun i => orientedEdgeOfCoeff c (g i)
  have hconn' : ∀ i, (o i).terminal = (o (finRotate k i)).initial := hconn
  let t := directedCycleFreeTerm_of_orientedCyclicFamily o hconn'
  have ht_chain : t.chain = orientedCyclicChain c g := rfl
  have hbd_t : ModuleCat.Hom.hom singularOneBoundaryFree t.chain = 0 := by
    rw [ht_chain]; unfold orientedCyclicChain
    exact cyclicOrientedFamily_freeBoundary_zero o hconn'
  refine ⟨t, c - t.chain, ?_, ?_, ?_⟩
  · abel
  · rw [map_sub, hcbd, hbd_t, sub_zero]
  · have hkey := chainL1_sub_orientedCyclic c g hg_inj hg_mem
    rw [ht_chain]
    omega

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem freeBoundaryKernel_decomposesIntoDirectedCycles_holds
    [DecidableEq SingularZeroSimplex] [DecidableEq SingularOneSimplex] :
    freeBoundaryKernel_decomposesIntoDirectedCycles := by
  intro c hc
  suffices H : ∀ n, ∀ c : singularOneChainFree, chainL1 c = n →
      ModuleCat.Hom.hom singularOneBoundaryFree c = 0 →
        ∃ ts : List DirectedCycleFreeTerm, c = directedCycleFreeTermListChain ts by
    exact H (chainL1 c) c rfl hc
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c hcL1 hcbd
    by_cases hzero : c = 0
    · exact ⟨[], by rw [hzero]; rfl⟩
    · obtain ⟨t, r, hdecomp, hrbd, hrlt⟩ := directedCycleExtraction c hcbd hzero
      rw [hcL1] at hrlt
      obtain ⟨ts, hts⟩ := ih (chainL1 r) hrlt r rfl hrbd
      refine ⟨t :: ts, ?_⟩
      show c = t.chain + directedCycleFreeTermListChain ts
      rw [hdecomp, hts]

/-- A concrete oriented cyclic family: a finite sign-oriented closed walk in the
singular `1`-simplices. -/
structure OrientedCyclicFamilyTerm where
  k : ℕ
  o : Fin k → OrientedSingularEdge
  hconn : ∀ i : Fin k, (o i).terminal = (o (finRotate k i)).initial

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Package an oriented cyclic family as a directed-cycle term. -/
noncomputable def OrientedCyclicFamilyTerm.toDirectedCycleFreeTerm
    (T : OrientedCyclicFamilyTerm) : DirectedCycleFreeTerm :=
  directedCycleFreeTerm_of_orientedCyclicFamily T.o T.hconn

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Including a concrete oriented cyclic family into raw `C₁` is exactly the raw
chain of its oriented edges. -/
theorem OrientedCyclicFamilyTerm.iCycles_eq_orientedChain
    (T : OrientedCyclicFamilyTerm) :
    ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.iCycles 1)
      T.toDirectedCycleFreeTerm.cycle =
        ModuleCat.Hom.hom singularOneChainFreeToChain (∑ i, (T.o i).chain) := by
  rw [DirectedCycleFreeTerm.iCycles_eq_freeToChain]
  rfl

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The winding of a concrete oriented cyclic family is the sum of the oriented
winding contributions of its edges. -/
theorem OrientedCyclicFamilyTerm.cycleWinding_eq_sum
    (T : OrientedCyclicFamilyTerm) :
    cycleWinding T.toDirectedCycleFreeTerm.cycle =
      ∑ i, orientedWinding (T.o i) := by
  rw [DirectedCycleFreeTerm.cycleWinding_eq_freeChain]
  change ModuleCat.Hom.hom windingChainMap
      (ModuleCat.Hom.hom singularOneChainFreeToChain (∑ i, (T.o i).chain)) =
    ∑ i, orientedWinding (T.o i)
  exact windingChainMap_freeToChain_orientedChain_sum T.o

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Sum of path-cones over the oriented edge paths of a concrete cyclic family. -/
noncomputable def OrientedCyclicFamilyTerm.pathConeChain
    (T : OrientedCyclicFamilyTerm) : singularTwoChainFree :=
  coneSingularTwoChainOfPathFamily (fun i : Fin T.k => orientedEdgePath (T.o i))

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem OrientedCyclicFamilyTerm.pathConeChain_boundary
    (T : OrientedCyclicFamilyTerm) :
    ModuleCat.Hom.hom singularTwoBoundaryFree T.pathConeChain =
      (∑ i, ModuleCat.freeMk
          (singularOneSimplexOfMap (coneTerminalSide (orientedEdgePath (T.o i))))) -
        (∑ i, ModuleCat.freeMk
          (singularOneSimplexOfMap (constantOneSimplex ((orientedEdgePath (T.o i)) 0)))) +
          (∑ i, ModuleCat.freeMk
            (singularOneSimplexOfMap (oneSimplexOfPath (orientedEdgePath (T.o i))))) := by
  unfold OrientedCyclicFamilyTerm.pathConeChain
  exact singularTwoBoundaryFree_coneSingularTwoChainOfPathFamily
    (fun i : Fin T.k => orientedEdgePath (T.o i))

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- In a cyclic oriented family, the sum of constant apex edges at each oriented
initial point is the same as the sum at each oriented terminal point.  This is the
index-shift skeleton for cancelling side chains in the multi-edge cone prism. -/
theorem OrientedCyclicFamilyTerm.constantApexSide_reindex_terminal
    (T : OrientedCyclicFamilyTerm) :
    (∑ i, ModuleCat.freeMk
        (singularOneSimplexOfMap (constantOneSimplex ((orientedEdgePath (T.o i)) 0))) :
        singularOneChainFree) =
      ∑ i, ModuleCat.freeMk
        (singularOneSimplexOfMap (constantOneSimplex ((orientedEdgePath (T.o i)) 1))) := by
  rw [← Equiv.sum_comp (finRotate T.k)
    (fun j => (ModuleCat.freeMk
      (singularOneSimplexOfMap (constantOneSimplex ((orientedEdgePath (T.o j)) 0))) :
        singularOneChainFree))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  apply congrArg ModuleCat.freeMk
  apply congrArg singularOneSimplexOfMap
  apply congrArg constantOneSimplex
  rw [orientedEdgePath_zero, orientedEdgePath_one]
  exact congrArg vertexPoint (T.hconn i).symm

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem OrientedCyclicFamilyTerm.zeroWinding_residual
    (T : OrientedCyclicFamilyTerm) :
    ∃ n : ModuleCat.of ℤ ℤ,
      (∑ i, orientedWinding (T.o i)) = (n : ℝ) ∧
        cycleWinding
          (T.toDirectedCycleFreeTerm.cycle - ModuleCat.Hom.hom fundamentalCycle n) = 0 := by
  obtain ⟨n, hn⟩ := T.toDirectedCycleFreeTerm.winding_integral
  refine ⟨n, ?_, ?_⟩
  · rw [← T.cycleWinding_eq_sum, hn]
  · unfold cycleWinding at hn ⊢
    rw [map_sub]
    change ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.iCycles 1 ≫ windingChainMap)
        T.toDirectedCycleFreeTerm.cycle -
      cycleWinding (ModuleCat.Hom.hom fundamentalCycle n) = 0
    rw [hn, cycleWinding_fundamentalCycle]
    ring

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Chain represented by a list of concrete oriented cyclic families. -/
noncomputable def orientedCyclicFamilyTermListChain
    (ts : List OrientedCyclicFamilyTerm) : singularOneChainFree :=
  directedCycleFreeTermListChain (ts.map OrientedCyclicFamilyTerm.toDirectedCycleFreeTerm)

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Cycle represented by a list of concrete oriented cyclic families. -/
noncomputable def orientedCyclicFamilyTermListCycle
    (ts : List OrientedCyclicFamilyTerm) :
    sphereOneSingularIntChainComplex.cycles 1 :=
  directedCycleFreeTermListCycle (ts.map OrientedCyclicFamilyTerm.toDirectedCycleFreeTerm)

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- One-step extraction retaining the actual oriented cyclic family data. -/
theorem orientedCyclicFamilyExtraction
    [DecidableEq SingularZeroSimplex] [DecidableEq SingularOneSimplex]
    (c : singularOneChainFree)
    (hcbd : ModuleCat.Hom.hom singularOneBoundaryFree c = 0)
    (hne : c ≠ 0) :
    ∃ (T : OrientedCyclicFamilyTerm) (r : singularOneChainFree),
      c = T.toDirectedCycleFreeTerm.chain + r ∧
        ModuleCat.Hom.hom singularOneBoundaryFree r = 0 ∧
          chainL1 r < chainL1 c := by
  obtain ⟨k, g, hk, hg_inj, hg_mem, hconn⟩ :=
    exists_orientedCyclicFamily_of_balanced_nonzero c hcbd hne
  let o : Fin k → OrientedSingularEdge := fun i => orientedEdgeOfCoeff c (g i)
  have hconn' : ∀ i, (o i).terminal = (o (finRotate k i)).initial := hconn
  let T : OrientedCyclicFamilyTerm := { k := k, o := o, hconn := hconn' }
  have hT_chain : T.toDirectedCycleFreeTerm.chain = orientedCyclicChain c g := rfl
  have hbd_T : ModuleCat.Hom.hom singularOneBoundaryFree T.toDirectedCycleFreeTerm.chain = 0 := by
    rw [hT_chain]; unfold orientedCyclicChain
    exact cyclicOrientedFamily_freeBoundary_zero o hconn'
  refine ⟨T, c - T.toDirectedCycleFreeTerm.chain, ?_, ?_, ?_⟩
  · abel
  · rw [map_sub, hcbd, hbd_T, sub_zero]
  · have hkey := chainL1_sub_orientedCyclic c g hg_inj hg_mem
    rw [hT_chain]
    omega

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Every balanced free edge-chain decomposes into concrete oriented cyclic
families. -/
theorem freeBoundaryKernel_decomposesIntoOrientedCyclicFamilies_holds
    [DecidableEq SingularZeroSimplex] [DecidableEq SingularOneSimplex] :
    ∀ c : singularOneChainFree,
      ModuleCat.Hom.hom singularOneBoundaryFree c = 0 →
        ∃ ts : List OrientedCyclicFamilyTerm, c = orientedCyclicFamilyTermListChain ts := by
  intro c hc
  suffices H : ∀ n, ∀ c : singularOneChainFree, chainL1 c = n →
      ModuleCat.Hom.hom singularOneBoundaryFree c = 0 →
        ∃ ts : List OrientedCyclicFamilyTerm, c = orientedCyclicFamilyTermListChain ts by
    exact H (chainL1 c) c rfl hc
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c hcL1 hcbd
    by_cases hzero : c = 0
    · exact ⟨[], by rw [hzero]; rfl⟩
    · obtain ⟨T, r, hdecomp, hrbd, hrlt⟩ := orientedCyclicFamilyExtraction c hcbd hzero
      rw [hcL1] at hrlt
      obtain ⟨ts, hts⟩ := ih (chainL1 r) hrlt r rfl hrbd
      refine ⟨T :: ts, ?_⟩
      show c = T.toDirectedCycleFreeTerm.chain + orientedCyclicFamilyTermListChain ts
      rw [hdecomp, hts]

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
def orientedCyclicFamilies_boundary_generate : Prop :=
  ∀ T : OrientedCyclicFamilyTerm,
    ∃ (n : ModuleCat.of ℤ ℤ) (b : sphereOneSingularIntChainComplex.X 2),
      T.toDirectedCycleFreeTerm.cycle =
        ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.toCycles 2 1) b +
          ModuleCat.Hom.hom fundamentalCycle n

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
def orientedCyclicFamilies_rawPrism_generate : Prop :=
  ∀ T : OrientedCyclicFamilyTerm,
    ∃ (n : ModuleCat.of ℤ ℤ) (b : sphereOneSingularIntChainComplex.X 2),
      ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.d 2 1) b =
        ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.iCycles 1)
          T.toDirectedCycleFreeTerm.cycle -
          ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.iCycles 1)
            (ModuleCat.Hom.hom fundamentalCycle n)

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
def orientedCyclicFamilies_explicitRawPrism_generate : Prop :=
  ∀ T : OrientedCyclicFamilyTerm,
    ∃ (n : ModuleCat.of ℤ ℤ) (b : sphereOneSingularIntChainComplex.X 2),
      ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.d 2 1) b =
        ModuleCat.Hom.hom singularOneChainFreeToChain (∑ i, (T.o i).chain) -
          ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.iCycles 1)
            (ModuleCat.Hom.hom fundamentalCycle n)

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
def orientedCyclicFamilies_freePrism_generate : Prop :=
  ∀ T : OrientedCyclicFamilyTerm,
    ∃ (n : ModuleCat.of ℤ ℤ) (B : singularTwoChainFree),
      ModuleCat.Hom.hom singularTwoBoundaryFree B =
        (∑ i, (T.o i).chain) -
          ModuleCat.Hom.hom singularOneChainToFree
            (ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.iCycles 1)
              (ModuleCat.Hom.hom fundamentalCycle n))

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Free-coordinate image of an integer multiple of the fundamental cycle. -/
noncomputable def fundamentalCycleFreeChain (n : ModuleCat.of ℤ ℤ) : singularOneChainFree :=
  ModuleCat.Hom.hom singularOneChainToFree
    (ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.iCycles 1)
      (ModuleCat.Hom.hom fundamentalCycle n))

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
noncomputable def OrientedCyclicFamilyTerm.desiredFreePrismBoundary
    (T : OrientedCyclicFamilyTerm) (n : ModuleCat.of ℤ ℤ) : singularOneChainFree :=
  (∑ i, (T.o i).chain) - fundamentalCycleFreeChain n

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Sum of the terminal-return sides in the path-cone boundary for an oriented
cyclic family. -/
noncomputable def OrientedCyclicFamilyTerm.terminalReturnSideChain
    (T : OrientedCyclicFamilyTerm) : singularOneChainFree :=
  ∑ i, ModuleCat.freeMk
    (singularOneSimplexOfMap (coneTerminalSide (orientedEdgePath (T.o i))))

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Sum of the initial constant-apex sides in the path-cone boundary for an
oriented cyclic family. -/
noncomputable def OrientedCyclicFamilyTerm.constantApexInitialSideChain
    (T : OrientedCyclicFamilyTerm) : singularOneChainFree :=
  ∑ i, ModuleCat.freeMk
    (singularOneSimplexOfMap (constantOneSimplex ((orientedEdgePath (T.o i)) 0)))

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Sum of the terminal constant-apex sides in the path-cone boundary for an
oriented cyclic family. -/
noncomputable def OrientedCyclicFamilyTerm.constantApexTerminalSideChain
    (T : OrientedCyclicFamilyTerm) : singularOneChainFree :=
  ∑ i, ModuleCat.freeMk
    (singularOneSimplexOfMap (constantOneSimplex ((orientedEdgePath (T.o i)) 1)))

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The cyclic connection reindexes the initial constant-apex side sum as the
terminal constant-apex side sum. -/
theorem OrientedCyclicFamilyTerm.constantApexInitialSideChain_eq_terminal
    (T : OrientedCyclicFamilyTerm) :
    T.constantApexInitialSideChain = T.constantApexTerminalSideChain := by
  unfold OrientedCyclicFamilyTerm.constantApexInitialSideChain
    OrientedCyclicFamilyTerm.constantApexTerminalSideChain
  exact T.constantApexSide_reindex_terminal

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Sum of the path-parametric base edges appearing in the path-cone boundary. -/
noncomputable def OrientedCyclicFamilyTerm.pathBaseEdgeChain
    (T : OrientedCyclicFamilyTerm) : singularOneChainFree :=
  ∑ i, ModuleCat.freeMk
    (singularOneSimplexOfMap (oneSimplexOfPath (orientedEdgePath (T.o i))))

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The signed free edge-chain of the oriented cyclic family. -/
noncomputable def OrientedCyclicFamilyTerm.orientedEdgeChain
    (T : OrientedCyclicFamilyTerm) : singularOneChainFree :=
  ∑ i, (T.o i).chain

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The free `C₁` residual between the currently constructed path-cone boundary
and the desired free-prism boundary.  Filling this residual is exactly what turns
the finite path-cone skeleton into the final `freePrism` witness. -/
noncomputable def OrientedCyclicFamilyTerm.pathConeResidualBoundary
    (T : OrientedCyclicFamilyTerm) (n : ModuleCat.of ℤ ℤ) : singularOneChainFree :=
  ModuleCat.Hom.hom singularTwoBoundaryFree T.pathConeChain -
    T.desiredFreePrismBoundary n

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem OrientedCyclicFamilyTerm.pathConeResidualBoundary_eq_explicit
    (T : OrientedCyclicFamilyTerm) (n : ModuleCat.of ℤ ℤ) :
    T.pathConeResidualBoundary n =
      T.terminalReturnSideChain - T.constantApexInitialSideChain +
        T.pathBaseEdgeChain - (T.orientedEdgeChain - fundamentalCycleFreeChain n) := by
  unfold OrientedCyclicFamilyTerm.pathConeResidualBoundary
    OrientedCyclicFamilyTerm.desiredFreePrismBoundary
    OrientedCyclicFamilyTerm.terminalReturnSideChain
    OrientedCyclicFamilyTerm.constantApexInitialSideChain
    OrientedCyclicFamilyTerm.pathBaseEdgeChain
    OrientedCyclicFamilyTerm.orientedEdgeChain
  rw [T.pathConeChain_boundary]

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Terminal-side form of the residual.  After cyclic reindexing, the residual
splits into the terminal-return side correction and the path-edge-to-oriented-edge
correction. -/
theorem OrientedCyclicFamilyTerm.pathConeResidualBoundary_eq_terminalSide
    (T : OrientedCyclicFamilyTerm) (n : ModuleCat.of ℤ ℤ) :
    T.pathConeResidualBoundary n =
      T.terminalReturnSideChain - T.constantApexTerminalSideChain +
        T.pathBaseEdgeChain - (T.orientedEdgeChain - fundamentalCycleFreeChain n) := by
  rw [T.pathConeResidualBoundary_eq_explicit]
  rw [T.constantApexInitialSideChain_eq_terminal]

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The terminal-side boundary expression left after the path-base correction has
been removed. -/
noncomputable def OrientedCyclicFamilyTerm.terminalSideCorrectionBoundary
    (T : OrientedCyclicFamilyTerm) (n : ModuleCat.of ℤ ℤ) : singularOneChainFree :=
  T.terminalReturnSideChain - T.constantApexTerminalSideChain +
    fundamentalCycleFreeChain n

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
def orientedCyclicFamilies_pathConeCorrection_generate : Prop :=
  ∀ T : OrientedCyclicFamilyTerm,
    ∃ (n : ModuleCat.of ℤ ℤ) (K : singularTwoChainFree),
      ModuleCat.Hom.hom singularTwoBoundaryFree K =
        T.pathConeResidualBoundary n

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
def orientedCyclicFamilies_terminalSideCorrection_generate : Prop :=
  ∀ T : OrientedCyclicFamilyTerm,
    ∃ (n : ModuleCat.of ℤ ℤ) (Ks : singularTwoChainFree),
      ModuleCat.Hom.hom singularTwoBoundaryFree Ks =
        T.terminalSideCorrectionBoundary n

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
def orientedCyclicFamilies_pathBaseCorrection_generate : Prop :=
  ∀ T : OrientedCyclicFamilyTerm,
    ∃ Kp : singularTwoChainFree,
      ModuleCat.Hom.hom singularTwoBoundaryFree Kp =
        T.pathBaseEdgeChain - T.orientedEdgeChain

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The family path-base residual is the sum of the local oriented-edge residuals. -/
theorem OrientedCyclicFamilyTerm.pathBaseCorrectionBoundary_sum
    (T : OrientedCyclicFamilyTerm) :
    T.pathBaseEdgeChain - T.orientedEdgeChain =
      ∑ i, (T.o i).pathBaseCorrectionBoundary := by
  unfold OrientedCyclicFamilyTerm.pathBaseEdgeChain
    OrientedCyclicFamilyTerm.orientedEdgeChain
    OrientedSingularEdge.pathBaseCorrectionBoundary
  rw [Finset.sum_sub_distrib]

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem orientedCyclicFamilies_pathBaseCorrection_generate_of_localEdges
    (hlocal : ∀ o : OrientedSingularEdge,
      ∃ K : singularTwoChainFree,
        ModuleCat.Hom.hom singularTwoBoundaryFree K =
          o.pathBaseCorrectionBoundary) :
    orientedCyclicFamilies_pathBaseCorrection_generate := by
  intro T
  choose K hK using hlocal
  refine ⟨∑ i, K (T.o i), ?_⟩
  rw [map_sum]
  rw [Finset.sum_congr rfl (fun i _ => hK (T.o i))]
  exact T.pathBaseCorrectionBoundary_sum.symm

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem orientedCyclicFamilies_pathBaseCorrection_generate_holds :
    orientedCyclicFamilies_pathBaseCorrection_generate :=
  orientedCyclicFamilies_pathBaseCorrection_generate_of_localEdges
    OrientedSingularEdge.pathBaseCorrectionBoundary_bounds

/-! ### Geodesic free-chain calculus for the terminal-side correction

The terminal-return sides are geodesics, so the terminal-side correction lives
entirely in the geodesic free-chain calculus.  We need three facts, each an
explicit boundary identity: the composition law, the `2π`-shift winding step,
and the identification of the fundamental free chain with `n` copies of the
geodesic `0 → 2π`. -/

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Free `C₁` generator of a geodesic (lift-linear) singular edge. -/
noncomputable def geodesicFreeChain (a b : ℝ) : singularOneChainFree :=
  ModuleCat.freeMk (singularOneSimplexOfMap (geodesicOneSimplex a b))

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Composition law in free `C₁`: the boundary of the lift-affine `2`-simplex on
`(p, q, r)` is `geo(q,r) − geo(p,r) + geo(p,q)`. -/
theorem singularTwoBoundaryFree_geodesicFreeChain (p q r : ℝ) :
    ModuleCat.Hom.hom singularTwoBoundaryFree
      (ModuleCat.freeMk (linearSingularTwoSimplex p q r)) =
      geodesicFreeChain q r - geodesicFreeChain p r + geodesicFreeChain p q :=
  singularTwoBoundaryFree_freeMk_linearSingularTwoSimplex p q r

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- A `2π·ℤ` shift of both lift endpoints leaves the geodesic free chain
unchanged. -/
theorem geodesicFreeChain_shift (a b : ℝ) (m : ℤ) :
    geodesicFreeChain (a + (m : ℝ) * (2 * Real.pi)) (b + (m : ℝ) * (2 * Real.pi)) =
      geodesicFreeChain a b := by
  unfold geodesicFreeChain
  rw [geodesicOneSimplex_shift]

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- A degenerate geodesic (equal endpoints) bounds a constant `2`-simplex. -/
theorem geodesicFreeChain_self_bounds (a : ℝ) :
    ModuleCat.Hom.hom singularTwoBoundaryFree
        (ModuleCat.freeMk (constantSingularTwoSimplex (trigCirclePoint a))) =
      geodesicFreeChain a a := by
  unfold geodesicFreeChain
  rw [geodesicOneSimplex_self, singularOneSimplexOfMap_constantOneSimplex]
  exact constantSingularOneSimplex_free_boundary (trigCirclePoint a)

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- The geodesic `0 → 2π` free chain is the fundamental free generator. -/
theorem geodesicFreeChain_zero_twoPi_eq_fundamental :
    geodesicFreeChain 0 (2 * Real.pi) =
      ModuleCat.freeMk CircleFundamentalSimplex.fundamentalSphereOneSingularOneSimplex := by
  unfold geodesicFreeChain
  rw [singularOneSimplexOfMap_geodesic_zero_twoPi]

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- **Fundamental free chain identification.**  The free-coordinate image of `n`
times the fundamental cycle is `n` copies of the geodesic `0 → 2π`. -/
theorem fundamentalCycleFreeChain_eq_zsmul (n : ModuleCat.of ℤ ℤ) :
    fundamentalCycleFreeChain n = (n : ℤ) • geodesicFreeChain 0 (2 * Real.pi) := by
  rw [geodesicFreeChain_zero_twoPi_eq_fundamental]
  unfold fundamentalCycleFreeChain
  have hcomp : fundamentalCycle ≫ sphereOneSingularIntChainComplex.iCycles 1 =
      CircleH1Computation.fundamentalSphereOneSingularOneChain := by
    rw [fundamentalCycle, HomologicalComplex.liftCycles_i]
  have hiC : ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.iCycles 1)
        (ModuleCat.Hom.hom fundamentalCycle n) =
      ModuleCat.Hom.hom CircleH1Computation.fundamentalSphereOneSingularOneChain n := by
    have h := congrArg (fun f => ModuleCat.Hom.hom f n) hcomp
    simpa only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] using h
  have hcomp2 : CircleH1Computation.fundamentalSphereOneSingularOneChain ≫ singularOneChainToFree =
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ singularOneChainFree
        (ModuleCat.freeMk CircleFundamentalSimplex.fundamentalSphereOneSingularOneSimplex)) :=
    singularOneChainToFree_ι CircleFundamentalSimplex.fundamentalSphereOneSingularOneSimplex
  have hfinal := congrArg (fun f => ModuleCat.Hom.hom f n) hcomp2
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.toSpanSingleton_apply] at hfinal
  rw [hiC]
  exact hfinal

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- One-turn geodesic boundary: `∂(linear 0 2π (z+2π)) = geo(0,z) − geo(0,z+2π)
+ geo(0,2π)`, using shift invariance to fold the `(2π, z+2π)` side onto
`(0, z)`. -/
theorem singularTwoBoundaryFree_linear_step (z : ℝ) :
    ModuleCat.Hom.hom singularTwoBoundaryFree
        (ModuleCat.freeMk (linearSingularTwoSimplex 0 (2 * Real.pi) (z + 2 * Real.pi))) =
      geodesicFreeChain 0 z - geodesicFreeChain 0 (z + 2 * Real.pi)
        + geodesicFreeChain 0 (2 * Real.pi) := by
  rw [singularTwoBoundaryFree_geodesicFreeChain]
  have hshift : geodesicFreeChain (2 * Real.pi) (z + 2 * Real.pi) = geodesicFreeChain 0 z := by
    have h := geodesicFreeChain_shift 0 z 1
    simpa using h
  rw [hshift]

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- **Geodesic winding step.**  Shifting the terminal lift endpoint by `m` full
turns adds `m` fundamental loops to the geodesic, modulo an explicit
`2`-boundary. -/
theorem geodesicFreeChain_step (y : ℝ) (m : ℤ) :
    ∃ K : singularTwoChainFree,
      ModuleCat.Hom.hom singularTwoBoundaryFree K =
        geodesicFreeChain 0 (y + (m : ℝ) * (2 * Real.pi)) - geodesicFreeChain 0 y
          - (m : ℤ) • geodesicFreeChain 0 (2 * Real.pi) := by
  induction m using Int.induction_on with
  | zero =>
    refine ⟨0, ?_⟩
    simp
  | succ i ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨K - ModuleCat.freeMk
        (linearSingularTwoSimplex 0 (2 * Real.pi) (y + (i : ℝ) * (2 * Real.pi) + 2 * Real.pi)), ?_⟩
    rw [map_sub, hK, singularTwoBoundaryFree_linear_step (y + (i : ℝ) * (2 * Real.pi))]
    push_cast
    rw [show y + (i : ℝ) * (2 * Real.pi) + 2 * Real.pi = y + ((i : ℝ) + 1) * (2 * Real.pi) by ring,
      add_smul, one_smul]
    abel
  | pred i ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨K + ModuleCat.freeMk
        (linearSingularTwoSimplex 0 (2 * Real.pi)
          (y + (-(i : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi)), ?_⟩
    rw [map_add, hK, singularTwoBoundaryFree_linear_step (y + (-(i : ℝ) - 1) * (2 * Real.pi))]
    push_cast
    rw [show y + (-(i : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi
          = y + (-(i : ℝ)) * (2 * Real.pi) by ring]
    rw [show (-(i : ℤ) - 1) = (-(i : ℤ)) + (-1) by ring, add_smul, neg_one_smul]
    abel

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem orientedCyclicFamilies_terminalSideCorrection_generate_holds :
    orientedCyclicFamilies_terminalSideCorrection_generate := by
  classical
  intro T
  -- Lift-level connectivity: terminal lift of edge `i` agrees with initial lift
  -- of edge `σ i` modulo a full turn.
  have hex : ∀ i : Fin T.k, ∃ m : ℤ,
      pathLift (orientedEdgePath (T.o i)) 1
        = pathLift (orientedEdgePath (T.o (finRotate T.k i))) 0 + (m : ℝ) * (2 * Real.pi) := by
    intro i
    have h1 : trigCirclePoint (pathLift (orientedEdgePath (T.o i)) 1)
        = (orientedEdgePath (T.o i)) 1 :=
      congrFun (pathLift_lifts (orientedEdgePath (T.o i))) 1
    have h0 : trigCirclePoint (pathLift (orientedEdgePath (T.o (finRotate T.k i))) 0)
        = (orientedEdgePath (T.o (finRotate T.k i))) 0 :=
      congrFun (pathLift_lifts (orientedEdgePath (T.o (finRotate T.k i)))) 0
    have hfib : trigCirclePoint (pathLift (orientedEdgePath (T.o i)) 1)
        = trigCirclePoint (pathLift (orientedEdgePath (T.o (finRotate T.k i))) 0) := by
      rw [h1, h0, orientedEdgePath_one, orientedEdgePath_zero]
      exact congrArg vertexPoint (T.hconn i)
    exact (CircleLifting.trigCirclePoint_eq_iff _ _).1 hfib
  choose m hm using hex
  -- One winding-step chain per edge, from `geodesicFreeChain_step`.
  have hstep : ∀ i : Fin T.k, ∃ K : singularTwoChainFree,
      ModuleCat.Hom.hom singularTwoBoundaryFree K =
        geodesicFreeChain 0
            (pathLift (orientedEdgePath (T.o (finRotate T.k i))) 0 + (m i : ℝ) * (2 * Real.pi))
          - geodesicFreeChain 0 (pathLift (orientedEdgePath (T.o (finRotate T.k i))) 0)
          - (m i : ℤ) • geodesicFreeChain 0 (2 * Real.pi) := fun i =>
    geodesicFreeChain_step (pathLift (orientedEdgePath (T.o (finRotate T.k i))) 0) (m i)
  choose Kstep hKstep using hstep
  refine ⟨(∑ i, m i : ℤ),
      (∑ i, ModuleCat.freeMk (linearSingularTwoSimplex 0
          (pathLift (orientedEdgePath (T.o i)) 1) (pathLift (orientedEdgePath (T.o i)) 0)))
        - (∑ i, Kstep i)
        - (∑ i, ModuleCat.freeMk (constantSingularTwoSimplex
            (trigCirclePoint (pathLift (orientedEdgePath (T.o i)) 1)))), ?_⟩
  have hret : T.terminalReturnSideChain
      = ∑ i, geodesicFreeChain (pathLift (orientedEdgePath (T.o i)) 1)
          (pathLift (orientedEdgePath (T.o i)) 0) := by
    unfold OrientedCyclicFamilyTerm.terminalReturnSideChain
    refine Finset.sum_congr rfl (fun i _ => ?_)
    unfold geodesicFreeChain
    rw [coneTerminalSide_eq_geodesic]
  have hcon : T.constantApexTerminalSideChain
      = ∑ i, geodesicFreeChain (pathLift (orientedEdgePath (T.o i)) 1)
          (pathLift (orientedEdgePath (T.o i)) 1) := by
    unfold OrientedCyclicFamilyTerm.constantApexTerminalSideChain
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hlift1 : trigCirclePoint (pathLift (orientedEdgePath (T.o i)) 1)
        = (orientedEdgePath (T.o i)) 1 :=
      congrFun (pathLift_lifts (orientedEdgePath (T.o i))) 1
    unfold geodesicFreeChain
    rw [geodesicOneSimplex_self, hlift1]
  -- Index reindex along the cyclic rotation and the scalar-sum identity.
  have hreindex :
      (∑ i, geodesicFreeChain 0 (pathLift (orientedEdgePath (T.o (finRotate T.k i))) 0))
        = ∑ i, geodesicFreeChain 0 (pathLift (orientedEdgePath (T.o i)) 0) :=
    Equiv.sum_comp (finRotate T.k)
      (fun j => geodesicFreeChain 0 (pathLift (orientedEdgePath (T.o j)) 0))
  -- Per-edge boundary evaluations.
  have hL1 : (∑ i, ModuleCat.Hom.hom singularTwoBoundaryFree
        (ModuleCat.freeMk (linearSingularTwoSimplex 0
          (pathLift (orientedEdgePath (T.o i)) 1) (pathLift (orientedEdgePath (T.o i)) 0))))
      = ∑ i, (geodesicFreeChain (pathLift (orientedEdgePath (T.o i)) 1)
            (pathLift (orientedEdgePath (T.o i)) 0)
          - geodesicFreeChain 0 (pathLift (orientedEdgePath (T.o i)) 0)
          + geodesicFreeChain 0 (pathLift (orientedEdgePath (T.o i)) 1)) :=
    Finset.sum_congr rfl (fun i _ =>
      singularTwoBoundaryFree_geodesicFreeChain 0 (pathLift (orientedEdgePath (T.o i)) 1)
        (pathLift (orientedEdgePath (T.o i)) 0))
  have hL2 : (∑ i, ModuleCat.Hom.hom singularTwoBoundaryFree (Kstep i))
      = ∑ i, (geodesicFreeChain 0 (pathLift (orientedEdgePath (T.o i)) 1)
          - geodesicFreeChain 0 (pathLift (orientedEdgePath (T.o (finRotate T.k i))) 0)
          - (m i : ℤ) • geodesicFreeChain 0 (2 * Real.pi)) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hKstep i, ← hm i]
  have hL3 : (∑ i, ModuleCat.Hom.hom singularTwoBoundaryFree
        (ModuleCat.freeMk (constantSingularTwoSimplex
          (trigCirclePoint (pathLift (orientedEdgePath (T.o i)) 1)))))
      = ∑ i, geodesicFreeChain (pathLift (orientedEdgePath (T.o i)) 1)
          (pathLift (orientedEdgePath (T.o i)) 1) :=
    Finset.sum_congr rfl (fun i _ =>
      geodesicFreeChain_self_bounds (pathLift (orientedEdgePath (T.o i)) 1))
  -- Assemble.
  unfold OrientedCyclicFamilyTerm.terminalSideCorrectionBoundary
  rw [hret, hcon, fundamentalCycleFreeChain_eq_zsmul]
  rw [map_sub, map_sub, map_sum, map_sum, map_sum, hL1, hL2, hL3]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hreindex, ← Finset.sum_smul]
  abel

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem orientedCyclicFamilies_pathConeCorrection_generate_of_splitCorrections
    (hside : orientedCyclicFamilies_terminalSideCorrection_generate)
    (hpath : orientedCyclicFamilies_pathBaseCorrection_generate) :
    orientedCyclicFamilies_pathConeCorrection_generate := by
  intro T
  obtain ⟨n, Ks, hKs⟩ := hside T
  obtain ⟨Kp, hKp⟩ := hpath T
  refine ⟨n, Ks + Kp, ?_⟩
  rw [map_add, hKs, hKp, T.pathConeResidualBoundary_eq_terminalSide]
  unfold OrientedCyclicFamilyTerm.terminalSideCorrectionBoundary
  abel_nf

theorem orientedCyclicFamilies_freePrism_generate_of_pathConeCorrection
    (hcorr : orientedCyclicFamilies_pathConeCorrection_generate) :
    orientedCyclicFamilies_freePrism_generate := by
  intro T
  obtain ⟨n, K, hK⟩ := hcorr T
  refine ⟨n, T.pathConeChain - K, ?_⟩
  rw [map_sub, hK]
  unfold OrientedCyclicFamilyTerm.pathConeResidualBoundary
    OrientedCyclicFamilyTerm.desiredFreePrismBoundary fundamentalCycleFreeChain
  abel

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem orientedCyclicFamilies_freePrism_generate_of_splitCorrections
    (hside : orientedCyclicFamilies_terminalSideCorrection_generate)
    (hpath : orientedCyclicFamilies_pathBaseCorrection_generate) :
    orientedCyclicFamilies_freePrism_generate :=
  orientedCyclicFamilies_freePrism_generate_of_pathConeCorrection
    (orientedCyclicFamilies_pathConeCorrection_generate_of_splitCorrections hside hpath)

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem orientedCyclicFamilies_explicitRawPrism_generate_of_freePrism
    (hfree : orientedCyclicFamilies_freePrism_generate) :
    orientedCyclicFamilies_explicitRawPrism_generate := by
  intro T
  obtain ⟨n, B, hB⟩ := hfree T
  refine ⟨n, ModuleCat.Hom.hom singularTwoChainFreeToChain B, ?_⟩
  have hraw := rawBoundary_eq_of_singularTwoBoundaryFree_eq B
    ((∑ i, (T.o i).chain) -
      ModuleCat.Hom.hom singularOneChainToFree
        (ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.iCycles 1)
          (ModuleCat.Hom.hom fundamentalCycle n))) hB
  have hround :
      ModuleCat.Hom.hom singularOneChainFreeToChain
        (ModuleCat.Hom.hom singularOneChainToFree
          (ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.iCycles 1)
            (ModuleCat.Hom.hom fundamentalCycle n))) =
        ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.iCycles 1)
          (ModuleCat.Hom.hom fundamentalCycle n) := by
    have hid := congrArg
      (fun f => ModuleCat.Hom.hom f
        (ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.iCycles 1)
          (ModuleCat.Hom.hom fundamentalCycle n)))
      singularOneChainFreeIso.hom_inv_id
    simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.id_coe, id_eq] at hid
    exact hid
  rw [map_sub, hround] at hraw
  exact hraw

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem orientedCyclicFamilies_freePrism_generate_of_explicitRawPrism
    (hexplicit : orientedCyclicFamilies_explicitRawPrism_generate) :
    orientedCyclicFamilies_freePrism_generate := by
  intro T
  obtain ⟨n, b, hb⟩ := hexplicit T
  let u : singularOneChainFree :=
    (∑ i, (T.o i).chain) -
      ModuleCat.Hom.hom singularOneChainToFree
        (ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.iCycles 1)
          (ModuleCat.Hom.hom fundamentalCycle n))
  refine ⟨n, ModuleCat.Hom.hom singularTwoChainToFree b, ?_⟩
  apply singularTwoBoundaryFree_eq_of_rawBoundary_eq b u
  unfold u
  rw [hb, map_sub]
  have hround :
      ModuleCat.Hom.hom singularOneChainFreeToChain
        (ModuleCat.Hom.hom singularOneChainToFree
          (ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.iCycles 1)
            (ModuleCat.Hom.hom fundamentalCycle n))) =
        ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.iCycles 1)
          (ModuleCat.Hom.hom fundamentalCycle n) := by
    have hid := congrArg
      (fun f => ModuleCat.Hom.hom f
        (ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.iCycles 1)
          (ModuleCat.Hom.hom fundamentalCycle n)))
      singularOneChainFreeIso.hom_inv_id
    simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.id_coe, id_eq] at hid
    exact hid
  rw [hround]

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem orientedCyclicFamilies_rawPrism_generate_of_explicit
    (hexplicit : orientedCyclicFamilies_explicitRawPrism_generate) :
    orientedCyclicFamilies_rawPrism_generate := by
  intro T
  obtain ⟨n, b, hb⟩ := hexplicit T
  refine ⟨n, b, ?_⟩
  rw [T.iCycles_eq_orientedChain]
  exact hb

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem orientedCyclicFamilies_boundary_generate_of_rawPrism
    (hraw : orientedCyclicFamilies_rawPrism_generate) :
    orientedCyclicFamilies_boundary_generate := by
  intro T
  obtain ⟨n, b, hb⟩ := hraw T
  refine ⟨n, b, ?_⟩
  have hinj_iCycles :
      Function.Injective
        (ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.iCycles 1)) :=
    (ModuleCat.mono_iff_injective (sphereOneSingularIntChainComplex.iCycles 1)).mp inferInstance
  apply hinj_iCycles
  rw [map_add]
  change ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.iCycles 1)
      T.toDirectedCycleFreeTerm.cycle =
    ModuleCat.Hom.hom
      (sphereOneSingularIntChainComplex.toCycles 2 1 ≫
        sphereOneSingularIntChainComplex.iCycles 1) b +
      ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.iCycles 1)
        (ModuleCat.Hom.hom fundamentalCycle n)
  rw [HomologicalComplex.toCycles_i]
  rw [hb]
  abel

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Cycle-object generation gives the packaged raw-chain prism equality by
including the cycle equality into `C₁`. -/
theorem orientedCyclicFamilies_rawPrism_generate_of_boundary_generate
    (hterm : orientedCyclicFamilies_boundary_generate) :
    orientedCyclicFamilies_rawPrism_generate := by
  intro T
  obtain ⟨n, b, hT⟩ := hterm T
  refine ⟨n, b, ?_⟩
  rw [hT, map_add]
  change ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.d 2 1) b =
    ModuleCat.Hom.hom
      (sphereOneSingularIntChainComplex.toCycles 2 1 ≫
        sphereOneSingularIntChainComplex.iCycles 1) b +
      ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.iCycles 1)
        (ModuleCat.Hom.hom fundamentalCycle n) -
      ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.iCycles 1)
        (ModuleCat.Hom.hom fundamentalCycle n)
  rw [HomologicalComplex.toCycles_i]
  abel

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Cycle-object generation gives the fully explicit raw-chain prism equality. -/
theorem orientedCyclicFamilies_explicitRawPrism_generate_of_boundary_generate
    (hterm : orientedCyclicFamilies_boundary_generate) :
    orientedCyclicFamilies_explicitRawPrism_generate := by
  intro T
  obtain ⟨n, b, hb⟩ :=
    orientedCyclicFamilies_rawPrism_generate_of_boundary_generate hterm T
  refine ⟨n, b, ?_⟩
  rw [← T.iCycles_eq_orientedChain]
  exact hb

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- If each concrete oriented cyclic family is generated by the fundamental
cycle modulo a boundary, then every finite list of such families is. -/
theorem orientedCyclicFamilyTermList_boundary_generates
    (hterm : orientedCyclicFamilies_boundary_generate) :
    ∀ ts : List OrientedCyclicFamilyTerm,
      ∃ (n : ModuleCat.of ℤ ℤ) (b : sphereOneSingularIntChainComplex.X 2),
        orientedCyclicFamilyTermListCycle ts =
          ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.toCycles 2 1) b +
            ModuleCat.Hom.hom fundamentalCycle n
  | [] => by
      refine ⟨0, 0, ?_⟩
      unfold orientedCyclicFamilyTermListCycle directedCycleFreeTermListCycle
      simp
  | T :: ts => by
      obtain ⟨n₁, b₁, hT⟩ := hterm T
      obtain ⟨n₂, b₂, hts⟩ := orientedCyclicFamilyTermList_boundary_generates hterm ts
      refine ⟨n₁ + n₂, b₁ + b₂, ?_⟩
      change T.toDirectedCycleFreeTerm.cycle + orientedCyclicFamilyTermListCycle ts =
        ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.toCycles 2 1) (b₁ + b₂) +
          ModuleCat.Hom.hom fundamentalCycle (n₁ + n₂)
      rw [hT, hts, map_add, map_add]
      abel

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Filling each concrete oriented cyclic family proves the global chain-level
generation theorem. -/
theorem fundamentalCycle_boundary_generates_of_orientedCyclicFamilies
    [DecidableEq SingularZeroSimplex] [DecidableEq SingularOneSimplex]
    (hterm : orientedCyclicFamilies_boundary_generate) :
    fundamentalCycle_boundary_generates := by
  intro z
  let c : singularOneChainFree :=
    ModuleCat.Hom.hom singularOneChainToFree
      (ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.iCycles 1) z)
  have hc0 : ModuleCat.Hom.hom singularOneBoundaryFree c = 0 := by
    unfold c
    change ModuleCat.Hom.hom
        (sphereOneSingularIntChainComplex.iCycles 1 ≫ singularOneChainToFree ≫
          singularOneBoundaryFree) z = 0
    rw [singularOneChainToFree_boundary_free]
    rw [← Category.assoc, HomologicalComplex.iCycles_d]
    simp
  obtain ⟨ts, hts⟩ := freeBoundaryKernel_decomposesIntoOrientedCyclicFamilies_holds c hc0
  have hcycle : z = orientedCyclicFamilyTermListCycle ts := by
    have hinj_toFree : Function.Injective (ModuleCat.Hom.hom singularOneChainToFree) := by
      haveI : IsIso singularOneChainToFree := by
        change IsIso singularOneChainFreeIso.hom
        infer_instance
      haveI : Mono singularOneChainToFree := inferInstance
      exact (ModuleCat.mono_iff_injective singularOneChainToFree).mp inferInstance
    have hinj_iCycles :
        Function.Injective
          (ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.iCycles 1)) :=
      (ModuleCat.mono_iff_injective (sphereOneSingularIntChainComplex.iCycles 1)).mp inferInstance
    apply hinj_iCycles
    apply hinj_toFree
    unfold c at hts
    rw [hts]
    unfold orientedCyclicFamilyTermListChain orientedCyclicFamilyTermListCycle
    rw [directedCycleFreeTermList_chain_eq]
  obtain ⟨n, b, hlist⟩ := orientedCyclicFamilyTermList_boundary_generates hterm ts
  refine ⟨n, b, ?_⟩
  rw [hcycle, hlist]

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
def zeroWindingCycles_bound : Prop :=
  ∀ z : sphereOneSingularIntChainComplex.cycles 1,
    cycleWinding z = 0 →
      ∃ b : sphereOneSingularIntChainComplex.X 2,
        z = ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.toCycles 2 1) b

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Local oriented-family consumer for zero-winding filling: subtract the integer
total winding multiple of the fundamental cycle, fill the zero-winding residual,
and recover the requested boundary-plus-fundamental decomposition. -/
theorem OrientedCyclicFamilyTerm.boundary_generate_of_zeroWindingCycles_bound
    (T : OrientedCyclicFamilyTerm) (hzero : zeroWindingCycles_bound) :
    ∃ (n : ModuleCat.of ℤ ℤ) (b : sphereOneSingularIntChainComplex.X 2),
      T.toDirectedCycleFreeTerm.cycle =
        ModuleCat.Hom.hom (sphereOneSingularIntChainComplex.toCycles 2 1) b +
          ModuleCat.Hom.hom fundamentalCycle n := by
  obtain ⟨n, _hn, hreszero⟩ := T.zeroWinding_residual
  obtain ⟨b, hb⟩ :=
    hzero (T.toDirectedCycleFreeTerm.cycle - ModuleCat.Hom.hom fundamentalCycle n) hreszero
  refine ⟨n, b, ?_⟩
  rw [← hb]
  abel

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem zeroWindingCycles_bound_of_fundamentalCycle_boundary_generates
    (hgen : fundamentalCycle_boundary_generates) :
    zeroWindingCycles_bound := by
  intro z hz0
  obtain ⟨n, b, hz⟩ := hgen z
  have hboundary_winding :
      ModuleCat.Hom.hom
        (sphereOneSingularIntChainComplex.toCycles 2 1 ≫
          sphereOneSingularIntChainComplex.iCycles 1 ≫ windingChainMap) b = 0 := by
    rw [HomologicalComplex.toCycles_i_assoc, windingChainMap_boundary]
    simp
  have hwind_n : cycleWinding z = (n : ℝ) := by
    rw [hz]
    unfold cycleWinding
    rw [map_add]
    change ModuleCat.Hom.hom
        (sphereOneSingularIntChainComplex.toCycles 2 1 ≫
          sphereOneSingularIntChainComplex.iCycles 1 ≫ windingChainMap) b +
        cycleWinding (ModuleCat.Hom.hom fundamentalCycle n) = (n : ℝ)
    rw [hboundary_winding, cycleWinding_fundamentalCycle]
    simp
  have hn_real : (n : ℝ) = 0 := by
    rw [← hwind_n]
    exact hz0
  have hn : n = 0 := by
    exact_mod_cast hn_real
  refine ⟨b, ?_⟩
  rw [hz, hn]
  simp

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem zeroWindingCycles_bound_of_orientedCyclicFamilies
    [DecidableEq SingularZeroSimplex] [DecidableEq SingularOneSimplex]
    (hterm : orientedCyclicFamilies_boundary_generate) :
    zeroWindingCycles_bound :=
  zeroWindingCycles_bound_of_fundamentalCycle_boundary_generates
    (fundamentalCycle_boundary_generates_of_orientedCyclicFamilies hterm)

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem zeroWindingCycles_bound_of_rawPrism
    [DecidableEq SingularZeroSimplex] [DecidableEq SingularOneSimplex]
    (hraw : orientedCyclicFamilies_rawPrism_generate) :
    zeroWindingCycles_bound :=
  zeroWindingCycles_bound_of_orientedCyclicFamilies
    (orientedCyclicFamilies_boundary_generate_of_rawPrism hraw)

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem zeroWindingCycles_bound_of_explicitRawPrism
    [DecidableEq SingularZeroSimplex] [DecidableEq SingularOneSimplex]
    (hexplicit : orientedCyclicFamilies_explicitRawPrism_generate) :
    zeroWindingCycles_bound :=
  zeroWindingCycles_bound_of_rawPrism
    (orientedCyclicFamilies_rawPrism_generate_of_explicit hexplicit)

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
/-- Integer-valued winding together with filling of zero-winding cycles gives the
fully concrete boundary-generation statement.  For a cycle `z`, choose the
integer `n` equal to its winding, subtract `n` times the fundamental cycle, and
fill the resulting zero-winding cycle. -/
theorem fundamentalCycle_boundary_generates_of_integral_winding_of_zeroWinding_bounds
    (hint : cycleWinding_integral) (hzero : zeroWindingCycles_bound) :
    fundamentalCycle_boundary_generates := by
  intro z
  obtain ⟨n, hn⟩ := hint z
  let r : sphereOneSingularIntChainComplex.cycles 1 :=
    z - ModuleCat.Hom.hom fundamentalCycle n
  have hrw : cycleWinding r = 0 := by
    unfold r
    unfold cycleWinding at hn ⊢
    rw [map_sub]
    have hfund : ModuleCat.Hom.hom
        (sphereOneSingularIntChainComplex.iCycles 1 ≫ windingChainMap)
        (ModuleCat.Hom.hom fundamentalCycle n) = (n : ℝ) := by
      change ModuleCat.Hom.hom
          (fundamentalCycle ≫ sphereOneSingularIntChainComplex.iCycles 1 ≫ windingChainMap) n =
        (n : ℝ)
      rw [fundamentalCycle, HomologicalComplex.liftCycles_i_assoc]
      rw [windingChainMap_fundamental]
      simp [LinearMap.toSpanSingleton_apply]
    rw [hfund, hn]
    abel
  obtain ⟨b, hb⟩ := hzero r hrw
  refine ⟨n, b, ?_⟩
  unfold r at hb
  rw [← hb]
  abel

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem orientedCyclicFamilies_boundary_generate_of_zeroWindingCycles_bound
    (hzero : zeroWindingCycles_bound) :
    orientedCyclicFamilies_boundary_generate := by
  intro T
  exact T.boundary_generate_of_zeroWindingCycles_bound hzero

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem orientedCyclicFamilies_explicitRawPrism_generate_of_zeroWindingCycles_bound
    (hzero : zeroWindingCycles_bound) :
    orientedCyclicFamilies_explicitRawPrism_generate :=
  orientedCyclicFamilies_explicitRawPrism_generate_of_boundary_generate
    (orientedCyclicFamilies_boundary_generate_of_zeroWindingCycles_bound hzero)

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem orientedCyclicFamilies_explicitRawPrism_generate_iff_zeroWindingCycles_bound
    [DecidableEq SingularZeroSimplex] [DecidableEq SingularOneSimplex] :
    orientedCyclicFamilies_explicitRawPrism_generate ↔ zeroWindingCycles_bound := by
  constructor
  · intro hexplicit
    exact zeroWindingCycles_bound_of_explicitRawPrism hexplicit
  · exact orientedCyclicFamilies_explicitRawPrism_generate_of_zeroWindingCycles_bound

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem orientedCyclicFamilies_freePrism_generate_iff_zeroWindingCycles_bound
    [DecidableEq SingularZeroSimplex] [DecidableEq SingularOneSimplex] :
    orientedCyclicFamilies_freePrism_generate ↔ zeroWindingCycles_bound := by
  constructor
  · intro hfree
    exact
      (orientedCyclicFamilies_explicitRawPrism_generate_iff_zeroWindingCycles_bound).mp
        (orientedCyclicFamilies_explicitRawPrism_generate_of_freePrism hfree)
  · intro hzero
    exact orientedCyclicFamilies_freePrism_generate_of_explicitRawPrism
      (orientedCyclicFamilies_explicitRawPrism_generate_of_zeroWindingCycles_bound hzero)

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem circleH1ZIsoInt_of_integral_winding_of_zeroWinding_bounds
    (hint : cycleWinding_integral) (hzero : zeroWindingCycles_bound) :
    CircleH1Target.circleH1ZIsoInt :=
  circleH1ZIsoInt_of_fundamentalCycle_boundary_generates
    (fundamentalCycle_boundary_generates_of_integral_winding_of_zeroWinding_bounds
      hint hzero)

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem cycleWinding_integral_unconditional : cycleWinding_integral := by
  classical
  exact cycleWinding_integral_of_freeBoundaryKernel_decomposesIntoDirectedCycles
    freeBoundaryKernel_decomposesIntoDirectedCycles_holds

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem circleH1ZIsoInt_of_zeroWinding_bounds
    (hzero : zeroWindingCycles_bound) :
    CircleH1Target.circleH1ZIsoInt :=
  circleH1ZIsoInt_of_integral_winding_of_zeroWinding_bounds
    cycleWinding_integral_unconditional hzero

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem orientedCyclicFamilies_freePrism_generate_holds :
    orientedCyclicFamilies_freePrism_generate :=
  orientedCyclicFamilies_freePrism_generate_of_splitCorrections
    orientedCyclicFamilies_terminalSideCorrection_generate_holds
    orientedCyclicFamilies_pathBaseCorrection_generate_holds

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem zeroWindingCycles_bound_holds : zeroWindingCycles_bound := by
  classical
  exact (orientedCyclicFamilies_freePrism_generate_iff_zeroWindingCycles_bound).mp
    orientedCyclicFamilies_freePrism_generate_holds

open CategoryTheory.Limits AlgebraicTopology CircleH1Computation in
theorem circleH1ZIsoInt_holds : CircleH1Target.circleH1ZIsoInt :=
  circleH1ZIsoInt_of_zeroWinding_bounds zeroWindingCycles_bound_holds

end

end CircleWindingChain
end CircleHomology
end ThreeDimensions
end Forcing
end RecognitionPhysics

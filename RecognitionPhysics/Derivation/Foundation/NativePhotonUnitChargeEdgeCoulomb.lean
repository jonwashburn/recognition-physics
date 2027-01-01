import RecognitionPhysics.Derivation.Foundation.NativePhotonGreenIntegrability

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonUnitChargeEdgeCoulomb

open MeasureTheory
open NativePhotonDispersion NativePhotonMomentumMeasure NativePhotonFreeField
open NativePhotonTransverseSector NativePhotonUnitEdgeProfile NativePhotonGreenIntegrability
open scoped BigOperators ENNReal InnerProductSpace
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def neighbor (x : LatticeSite) (a : Fin 3) : LatticeSite := x + Pi.single a (1 : ℤ)

def pointCharge (x : LatticeSite) : Charge := Finsupp.single x (1 : ℝ)

def phase (x : LatticeSite) (k : Momentum) : ℂ :=
  Complex.exp (Complex.I * (∑ b : Fin 3, (x b : ℝ) * k b : ℝ))

theorem phase_norm (x : LatticeSite) (k : Momentum) : ‖phase x k‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem neighbor_dot (x : LatticeSite) (a : Fin 3) (k : Momentum) :
    (∑ b : Fin 3, (neighbor x a b : ℝ) * k b) =
      (∑ b : Fin 3, (x b : ℝ) * k b) + k a := by
  simp only [neighbor, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
  congr 1
  simp [Pi.single_apply]

theorem phase_neighbor (x : LatticeSite) (a : Fin 3) (k : Momentum) :
    phase (neighbor x a) k = phase x k * Complex.exp (Complex.I * (k a : ℂ)) := by
  unfold phase
  rw [neighbor_dot, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem chargeFourier_edge (x : LatticeSite) (a : Fin 3) (k : Momentum) :
    chargeFourier (pointCharge x - pointCharge (neighbor x a)) k =
      phase x k * cubicRow 1 0 a (fun _ : Fin 1 => k) := by
  rw [chargeFourier_sub]
  simp only [pointCharge, chargeFourier_unitPoint]
  change phase x k - phase (neighbor x a) k = _
  rw [phase_neighbor]
  unfold cubicRow
  ring

theorem chargeFourier_edge_norm_sq (x : LatticeSite) (a : Fin 3) (k : OneMomentum) :
    ‖chargeFourier (pointCharge x - pointCharge (neighbor x a)) (k 0)‖ ^ 2 =
      ‖cubicRow 1 0 a k‖ ^ 2 := by
  rw [chargeFourier_edge, norm_mul, phase_norm, one_mul] <;> rfl

theorem sector_longitudinal_integral (a : Fin 3) :
    (∫ k : OneMomentum, ‖cubicRow 1 0 a k‖ ^ 2 /
      latticeSymbol (k 0) ∂sectorMeasure 1) = 1 / 3 := by
  have h := NativePhotonUnitEdgeProfile.oneMomentum_preserves.integral_comp'
    (fun k : Momentum => ‖cubicRow 1 0 a (fun _ : Fin 1 => k)‖ ^ 2 / latticeSymbol k)
  change (∫ k : OneMomentum, ‖cubicRow 1 0 a k‖ ^ 2 /
      latticeSymbol (k 0) ∂sectorMeasure 1) = _ at h
  rw [h, unitEdge_longitudinal_integral]

theorem edge_selfEnergy {aE : ℝ} (ha : 0 ≤ aE) (x : LatticeSite) (a : Fin 3) :
    selfEnergy ha (pointCharge x - pointCharge (neighbor x a)) = aE / 6 := by
  rw [selfEnergy_integral]
  simp_rw [chargeFourier_edge_norm_sq, mul_assoc, ← div_eq_mul_inv]
  rw [integral_const_mul, sector_longitudinal_integral]
  ring

theorem longitudinalCoefficient_neighbor {aE : ℝ} (ha : 0 ≤ aE)
    (x : LatticeSite) (a : Fin 3) :
    longitudinalCoefficient ha (pointCharge x) (pointCharge (neighbor x a)) = aE / 6 := by
  rw [longitudinalCoefficient_eq_difference, edge_selfEnergy]

theorem neighboring_selfEnergies {aE : ℝ} (ha : 0 ≤ aE) (x : LatticeSite) (a : Fin 3) :
    selfEnergy ha (pointCharge x) = (aE / 2) * greenSelf ∧
      selfEnergy ha (pointCharge (neighbor x a)) = (aE / 2) * greenSelf ∧
      0 ≤ selfEnergy ha (pointCharge x) ∧
      0 ≤ selfEnergy ha (pointCharge (neighbor x a)) :=
  ⟨selfEnergy_unitPoint ha x, selfEnergy_unitPoint ha (neighbor x a),
    selfEnergy_nonneg ha _, selfEnergy_nonneg ha _⟩

theorem crossEnergy_neighbor {aE : ℝ} (ha : 0 ≤ aE) (x : LatticeSite) (a : Fin 3) :
    crossEnergy ha (pointCharge x) (pointCharge (neighbor x a)) =
      (aE / 2) * greenSelf - aE / 12 := by
  have h := longitudinalCoefficient_neighbor ha x a
  unfold longitudinalCoefficient at h
  rw [(neighboring_selfEnergies ha x a).1, (neighboring_selfEnergies ha x a).2.1] at h
  linarith

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonUnitChargeEdgeCoulomb

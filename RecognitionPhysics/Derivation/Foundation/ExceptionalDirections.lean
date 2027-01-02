import RecognitionPhysics.Derivation.Foundation.PolarAndAxial

namespace RecognitionPhysics.Derivation.Foundation.SpatialLinks

open Matrix SpatialRotationBracket SpatialCrossProductWitness
open scoped Matrix
noncomputable section

/-- Coordinatewise multiplication in one dimension. -/
def productOne : DirectionBracket 1 := LinearMap.mul ℝ (Direction 1)

theorem proper_one (B : DirectionBracket 1) : Proper B := by
  intro R hR u v
  have e : R = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    have h := hR.2
    rw [det_fin_one] at h
    exact h.trans (one_apply_eq 0).symm
  rw [e, one_mulVec, one_mulVec, one_mulVec]

theorem product_one_signal : productOne 1 1 ≠ 0 := by
  change (1 : Direction 1) * 1 ≠ 0
  simp

theorem proper_exists (D : ℕ) :
    (∃ B : DirectionBracket D, Proper B ∧ Signal B) ↔ D = 1 ∨ D = 3 := by
  constructor
  · rintro ⟨B,p,hs⟩
    exact dimension_cases (proper_turns p) hs
  · rintro (rfl | rfl)
    · exact ⟨productOne, proper_one _, 1, 1, product_one_signal⟩
    · exact ⟨directionBracket, cross_proper, directionBracket_nonzero⟩

theorem half_turns_exist (D : ℕ) :
    (∃ B : DirectionBracket D, Turns B ∧ Signal B) ↔ D = 1 ∨ D = 3 := by
  constructor
  · rintro ⟨B,h,hs⟩
    exact dimension_cases h hs
  · intro h
    obtain ⟨B,p,s⟩ := (proper_exists D).mpr h
    exact ⟨B, proper_turns p, s⟩

/-- A concrete alternating response on the plane when symmetry is dropped. -/
def plane : DirectionBracket 2 where
  toFun u :=
    { toFun := fun v => u 0 • v - v 0 • u
      map_add' := by
        intro v w
        simp only [Pi.add_apply, smul_add, add_smul]
        abel
      map_smul' := by
        intro c v
        simp only [Pi.smul_apply, RingHom.id_apply, smul_sub, smul_eq_mul,
          smul_smul, mul_comm] }
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
      smul_add, add_smul]
    abel
  map_smul' := by
    intro c u
    apply LinearMap.ext
    intro v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      RingHom.id_apply, smul_sub, smul_eq_mul, smul_smul, mul_comm]

theorem plane_counterexample :
    (∀ u, plane u u = 0) ∧ Signal plane ∧ ¬ Turns plane := by
  have h : Signal plane := by
    refine ⟨![1,0],![0,1],?_⟩
    intro hz
    have he := congrFun hz 1
    norm_num [plane] at he
  refine ⟨fun u => sub_self _, h, ?_⟩
  intro t
  have := turns_force_three (le_refl _) t h
  omega

end
end RecognitionPhysics.Derivation.Foundation.SpatialLinks

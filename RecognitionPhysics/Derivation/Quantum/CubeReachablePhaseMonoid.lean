import RecognitionPhysics.Derivation.Quantum.CubeExactTangentLie

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.CubeReachablePhaseMonoid
open NormedSpace CubeExactTangentLie
variable {D : Type*} [CStarAlgebra D]

def phaseClosure (G : Submonoid D) : Submonoid D where
  carrier := {U | ∃ c : unitary ℂ, ∃ V ∈ G, (c : ℂ) • V = U}
  one_mem' := ⟨1, 1, G.one_mem, by simp⟩
  mul_mem' := by
    rintro U W ⟨c, V, hV, rfl⟩ ⟨d, Z, hZ, rfl⟩
    refine ⟨c * d, V * Z, G.mul_mem hV hZ, ?_⟩
    simp only [Submonoid.coe_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
    exact congrArg (fun z : ℂ => z • (V * Z)) (mul_comm (c : ℂ) (d : ℂ))

theorem le_phaseClosure (G : Submonoid D) : G ≤ phaseClosure G := by
  intro U hU
  exact ⟨1, U, hU, by simp⟩

theorem phaseClosure_unitary (G : Submonoid D)
    (hunit : ∀ U ∈ G, U ∈ unitary D) :
    ∀ U ∈ phaseClosure G, U ∈ unitary D := by
  rintro U ⟨c, V, hV, rfl⟩
  exact Unitary.smul_mem c (hunit V hV)

theorem phaseClosure_star (G : Submonoid D)
    (hstar : ∀ U ∈ G, star U ∈ G) :
    ∀ U ∈ phaseClosure G, star U ∈ phaseClosure G := by
  rintro U ⟨c, V, hV, rfl⟩
  refine ⟨star c, star V, hstar V hV, ?_⟩
  exact (star_smul (c : ℂ) V).symm

theorem tangent_mono {G H : Submonoid D} (h : G ≤ H) : tangent G ≤ tangent H := by
  rintro X ⟨γ, h0, hG, hd⟩
  exact ⟨γ, h0, fun t => h (hG t), hd⟩

theorem central_tangent (G : Submonoid D) :
    Complex.I • (1 : D) ∈ tangent (phaseClosure G) := by
  let γ : ℝ → D := fun t => exp ℝ (t • Complex.I) • (1 : D)
  have hI : Complex.I ∈ skewAdjoint ℂ := skewAdjoint.mem_iff.mpr (by simp)
  refine ⟨γ, by simp [γ], ?_, ?_⟩
  · intro t
    exact ⟨⟨exp ℝ (t • Complex.I),
      exp_mem_unitary_of_mem_skewAdjoint ℝ (skewAdjoint.smul_mem t hI)⟩,
      1, G.one_mem, rfl⟩
  · simpa [γ] using
      (hasStrictDerivAt_exp_smul_const Complex.I (0 : ℝ)).smul_const (1 : D)

end RecognitionPhysics.Derivation.Quantum.CubeReachablePhaseMonoid

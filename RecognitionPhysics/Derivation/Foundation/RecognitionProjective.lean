import RecognitionPhysics.Derivation.Foundation.SpectralOperator

open scoped BigOperators

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace RecognitionProjective

open ComplexStructureForcing
open RecognitionHamiltonian
open RecognitionPhysics.Spectral

noncomputable section

def complementModes (S : StructuredSector) : Finset (Fin 8) :=
  Finset.univ.filter fun k => k ∉ S.keepModes

def quadraticDefect (S : StructuredSector) (f : Signal8) : ℝ :=
  Finset.sum (complementModes S) fun k => Complex.normSq (dft_coefficients f k)

lemma dft_coefficients_finset_sum {α : Type*} [DecidableEq α]
    (s : Finset α) (g : α → Signal8) (k : Fin 8) :
    dft_coefficients (Finset.sum s g) k = Finset.sum s (fun a => dft_coefficients (g a) k) := by
  refine Finset.induction_on s ?_ ?_
  · unfold dft_coefficients
    simp
  · intro a s ha hs
    simp [Finset.sum_insert, ha, dft_coefficients_add, hs]

lemma sectorProject_sum_modes (S : StructuredSector) (f : Signal8) :
    sectorProject S f = Finset.sum S.keepModes (fun k => dft_coefficients f k • dft8_mode k) := by
  ext t
  simp [sectorProject_apply, dft8_mode, Pi.smul_apply]

lemma spectralOperator_sum_modes (weights : Fin 8 → ℂ) (f : Signal8) :
    spectralOperator weights f =
      Finset.univ.sum (fun k : Fin 8 => (weights k * dft_coefficients f k) • dft8_mode k) := by
  ext t
  simp [spectralOperator_apply, dft8_mode, Pi.smul_apply]

lemma dft_coefficients_sectorProject (S : StructuredSector) (f : Signal8) (k : Fin 8) :
    dft_coefficients (sectorProject S f) k =
      if k ∈ S.keepModes then dft_coefficients f k else 0 := by
  rw [sectorProject_sum_modes, dft_coefficients_finset_sum]
  by_cases hk : k ∈ S.keepModes
  · rw [if_pos hk, Finset.sum_eq_single k]
    · simp [dft_coefficients_smul, dft_coefficients_mode]
    · intro j hj hne
      have hkj : k ≠ j := by exact fun h => hne h.symm
      simp [dft_coefficients_smul, dft_coefficients_mode, hkj]
    · intro hnot
      exact absurd hk hnot
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro j hj
    have hj_ne : j ≠ k := by
      intro hEq
      apply hk
      simpa [hEq] using hj
    have hkj : k ≠ j := by exact fun h => hj_ne h.symm
    simp [dft_coefficients_smul, dft_coefficients_mode, hkj]

lemma dft_coefficients_spectralOperator (weights : Fin 8 → ℂ) (f : Signal8) (k : Fin 8) :
    dft_coefficients (spectralOperator weights f) k = weights k * dft_coefficients f k := by
  rw [spectralOperator_sum_modes, dft_coefficients_finset_sum]
  rw [Finset.sum_eq_single k]
  · simp [dft_coefficients_smul, dft_coefficients_mode]
  · intro j hj hne
    have hkj : k ≠ j := by exact fun h => hne h.symm
    simp [dft_coefficients_smul, dft_coefficients_mode, hkj]
  · intro hnot
    exact absurd (Finset.mem_univ k) hnot

theorem quadraticDefect_sectorProject_zero (S : StructuredSector) (f : Signal8) :
    quadraticDefect S (sectorProject S f) = 0 := by
  unfold quadraticDefect complementModes
  apply Finset.sum_eq_zero
  intro k hk
  have hk_not : k ∉ S.keepModes := (Finset.mem_filter.mp hk).2
  rw [dft_coefficients_sectorProject, if_neg hk_not]
  simp

theorem quadraticDefect_recognitionUpdate_zero (S : StructuredSector) (f : Signal8) :
    quadraticDefect S (recognitionUpdate S f) = 0 := by
  simpa [recognitionUpdate_apply] using quadraticDefect_sectorProject_zero S (cyclic_shift f)

def UnitModulusWeights (weights : Fin 8 → ℂ) : Prop :=
  ∀ k : Fin 8, Complex.normSq (weights k) = 1

theorem quadraticDefect_spectralOperator (S : StructuredSector) (weights : Fin 8 → ℂ)
    (hweights : UnitModulusWeights weights) (f : Signal8) :
    quadraticDefect S (spectralOperator weights f) = quadraticDefect S f := by
  unfold quadraticDefect
  apply Finset.sum_congr rfl
  intro k hk
  rw [dft_coefficients_spectralOperator, Complex.normSq_mul, hweights k, one_mul]

lemma quarterTurnBeatWeight_unitModulus : UnitModulusWeights quarterTurnBeatWeight := by
  intro k
  by_cases hk : k ∈ quarterTurnModes
  · rw [quarterTurnBeatWeight, if_pos hk, Complex.normSq_eq_norm_sq, norm_pow, omega8_abs]
    simp
  · simp [quarterTurnBeatWeight, hk]

theorem quadraticDefect_quarterTurnBeat (S : StructuredSector) (f : Signal8) :
    quadraticDefect S (quarterTurnBeat f) = quadraticDefect S f :=
  quadraticDefect_spectralOperator S quarterTurnBeatWeight quarterTurnBeatWeight_unitModulus f

theorem quadraticDefect_no_strict_descent (S : StructuredSector) (f : Signal8) :
    ¬ quadraticDefect S (quarterTurnBeat f) < quadraticDefect S f := by
  rw [quadraticDefect_quarterTurnBeat]
  exact lt_irrefl _

theorem propagation_commit_split (S : StructuredSector) (f : Signal8) :
    quadraticDefect S (quarterTurnBeat f) = quadraticDefect S f ∧
    quadraticDefect S (recognitionUpdate S f) = 0 := by
  exact ⟨quadraticDefect_quarterTurnBeat S f, quadraticDefect_recognitionUpdate_zero S f⟩

lemma inner8_smul_left (a : ℂ) (f g : Signal8) :
    inner8 (a • f) g = star a * inner8 f g := by
  unfold inner8
  calc
    Finset.univ.sum (fun x : Fin 8 => starRingEnd ℂ ((a • f) x) * g x)
        = Finset.univ.sum (fun x : Fin 8 => star a * (starRingEnd ℂ (f x) * g x)) := by
            apply Finset.sum_congr rfl
            intro x hx
            simp [Pi.smul_apply]
            ring
    _ = star a * Finset.univ.sum (fun x : Fin 8 => starRingEnd ℂ (f x) * g x) := by
          rw [← Finset.mul_sum]

lemma inner8_smul_right (a : ℂ) (f g : Signal8) :
    inner8 f (a • g) = a * inner8 f g := by
  unfold inner8
  calc
    Finset.univ.sum (fun x : Fin 8 => starRingEnd ℂ (f x) * ((a • g) x))
        = Finset.univ.sum (fun x : Fin 8 => a * (starRingEnd ℂ (f x) * g x)) := by
            apply Finset.sum_congr rfl
            intro x hx
            simp [Pi.smul_apply]
            ring
    _ = a * Finset.univ.sum (fun x : Fin 8 => starRingEnd ℂ (f x) * g x) := by
          rw [← Finset.mul_sum]

lemma inner8_cyclic_shift (f g : Signal8) :
    inner8 (cyclic_shift f) (cyclic_shift g) = inner8 f g := by
  unfold inner8 cyclic_shift
  rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
  simp
  ring

def rankOneDefectVec (u v : Signal8) : ℝ :=
  1 - Complex.normSq (inner8 u v)

theorem rankOneDefectVec_phase_left (z : ℂ) (hz : Complex.normSq z = 1) (u v : Signal8) :
    rankOneDefectVec (z • u) v = rankOneDefectVec u v := by
  unfold rankOneDefectVec
  have hstar : Complex.normSq (star z) = 1 := by simpa using hz
  rw [inner8_smul_left, Complex.normSq_mul, hstar, one_mul]

theorem rankOneDefectVec_phase_right (z : ℂ) (hz : Complex.normSq z = 1) (u v : Signal8) :
    rankOneDefectVec u (z • v) = rankOneDefectVec u v := by
  unfold rankOneDefectVec
  rw [inner8_smul_right, Complex.normSq_mul, hz, one_mul]

structure QuarterTurnRay where
  state : Signal8
  mem_core : state ∈ quarterTurnCore
  norm_one : inner8 state state = 1

def transitionProbability (φ ψ : QuarterTurnRay) : ℝ :=
  Complex.normSq (inner8 φ.state ψ.state)

def rankOneDefect (φ ψ : QuarterTurnRay) : ℝ :=
  1 - transitionProbability φ ψ

theorem rankOneDefect_self (φ : QuarterTurnRay) : rankOneDefect φ φ = 0 := by
  unfold rankOneDefect transitionProbability
  rw [φ.norm_one]
  simp

def QuarterTurnRay.timeStep (φ : QuarterTurnRay) : QuarterTurnRay where
  state := cyclic_shift φ.state
  mem_core := shift_mem_quarterTurnCore φ.mem_core
  norm_one := by rw [inner8_cyclic_shift, φ.norm_one]

theorem rankOneDefect_timeStep (φ ψ : QuarterTurnRay) :
    rankOneDefect φ.timeStep ψ.timeStep = rankOneDefect φ ψ := by
  unfold rankOneDefect transitionProbability QuarterTurnRay.timeStep
  simp [inner8_cyclic_shift]

def quarterTurnTimeTranslation (φ : QuarterTurnRay) : QuarterTurnRay where
  state := quarterTurnBeat φ.state
  mem_core := by
    rw [quarterTurnBeat_eq_shift_on_quarterTurnCore φ.mem_core]
    exact shift_mem_quarterTurnCore φ.mem_core
  norm_one := by
    rw [quarterTurnBeat_eq_shift_on_quarterTurnCore φ.mem_core]
    exact by rw [inner8_cyclic_shift, φ.norm_one]

theorem quarterTurnTimeTranslation_eq_timeStep (φ : QuarterTurnRay) :
    quarterTurnTimeTranslation φ = φ.timeStep := by
  cases φ with
  | mk state mem_core norm_one =>
      simp [quarterTurnTimeTranslation, QuarterTurnRay.timeStep,
        quarterTurnBeat_eq_shift_on_quarterTurnCore mem_core]

theorem quarterTurnTimeTranslation_preserves_inner (φ ψ : QuarterTurnRay) :
    inner8 (quarterTurnTimeTranslation φ).state (quarterTurnTimeTranslation ψ).state =
      inner8 φ.state ψ.state := by
  rw [quarterTurnTimeTranslation_eq_timeStep, quarterTurnTimeTranslation_eq_timeStep]
  exact inner8_cyclic_shift _ _

theorem rankOneDefect_quarterTurnTimeTranslation (φ ψ : QuarterTurnRay) :
    rankOneDefect (quarterTurnTimeTranslation φ) (quarterTurnTimeTranslation ψ) =
      rankOneDefect φ ψ := by
  rw [quarterTurnTimeTranslation_eq_timeStep, quarterTurnTimeTranslation_eq_timeStep]
  exact rankOneDefect_timeStep φ ψ

theorem quarterTurnTimeTranslation_preserves_transitionProbability (φ ψ : QuarterTurnRay) :
    transitionProbability (quarterTurnTimeTranslation φ) (quarterTurnTimeTranslation ψ) =
      transitionProbability φ ψ := by
  unfold transitionProbability
  rw [quarterTurnTimeTranslation_preserves_inner]

structure CoreUnitary where
  toLinearEquiv : Signal8 ≃ₗ[ℂ] Signal8
  maps_core : ∀ {f : Signal8}, f ∈ quarterTurnCore → toLinearEquiv f ∈ quarterTurnCore
  preserves_inner : ∀ f g, inner8 (toLinearEquiv f) (toLinearEquiv g) = inner8 f g

structure CoreAntiunitary where
  toLinearEquiv : Signal8 ≃ₛₗ[starRingEnd ℂ] Signal8
  maps_core : ∀ {f : Signal8}, f ∈ quarterTurnCore → toLinearEquiv f ∈ quarterTurnCore
  preserves_inner : ∀ f g, inner8 (toLinearEquiv f) (toLinearEquiv g) = star (inner8 f g)

structure CoreUnitaryIso where
  toLinearIsometryEquiv : Signal8 ≃ₗᵢ[ℂ] Signal8
  maps_core : ∀ {f : Signal8}, f ∈ quarterTurnCore → toLinearIsometryEquiv f ∈ quarterTurnCore
  preserves_inner8 : ∀ f g, inner8 (toLinearIsometryEquiv f) (toLinearIsometryEquiv g) = inner8 f g

structure CoreAntiunitaryIso where
  toLinearIsometryEquiv : Signal8 ≃ₗᵢ⋆[ℂ] Signal8
  maps_core : ∀ {f : Signal8}, f ∈ quarterTurnCore → toLinearIsometryEquiv f ∈ quarterTurnCore
  preserves_inner8 : ∀ f g, inner8 (toLinearIsometryEquiv f) (toLinearIsometryEquiv g) = star (inner8 f g)

def CoreUnitary.mapRay (U : CoreUnitary) (φ : QuarterTurnRay) : QuarterTurnRay where
  state := U.toLinearEquiv φ.state
  mem_core := U.maps_core φ.mem_core
  norm_one := by rw [U.preserves_inner, φ.norm_one]

def CoreAntiunitary.mapRay (A : CoreAntiunitary) (φ : QuarterTurnRay) : QuarterTurnRay where
  state := A.toLinearEquiv φ.state
  mem_core := A.maps_core φ.mem_core
  norm_one := by
    rw [A.preserves_inner, φ.norm_one]
    simp

def CoreUnitaryIso.mapRay (U : CoreUnitaryIso) (φ : QuarterTurnRay) : QuarterTurnRay where
  state := U.toLinearIsometryEquiv φ.state
  mem_core := U.maps_core φ.mem_core
  norm_one := by rw [U.preserves_inner8, φ.norm_one]

def CoreAntiunitaryIso.mapRay (A : CoreAntiunitaryIso) (φ : QuarterTurnRay) : QuarterTurnRay where
  state := A.toLinearIsometryEquiv φ.state
  mem_core := A.maps_core φ.mem_core
  norm_one := by
    rw [A.preserves_inner8, φ.norm_one]
    simp

def RayDefectPreserving (F : QuarterTurnRay → QuarterTurnRay) : Prop :=
  ∀ φ ψ : QuarterTurnRay, rankOneDefect (F φ) (F ψ) = rankOneDefect φ ψ

def RayTransitionProbabilityPreserving (F : QuarterTurnRay → QuarterTurnRay) : Prop :=
  ∀ φ ψ : QuarterTurnRay, transitionProbability (F φ) (F ψ) = transitionProbability φ ψ

theorem rayTransitionProbabilityPreserving_iff_rayDefectPreserving
    (F : QuarterTurnRay → QuarterTurnRay) :
    RayTransitionProbabilityPreserving F ↔ RayDefectPreserving F := by
  constructor
  · intro h φ ψ
    unfold rankOneDefect
    rw [h φ ψ]
  · intro h φ ψ
    have hdef := h φ ψ
    unfold rankOneDefect at hdef
    linarith

theorem CoreUnitary.rankOneDefect_map (U : CoreUnitary) :
    RayDefectPreserving U.mapRay := by
  intro φ ψ
  unfold rankOneDefect transitionProbability
  change 1 - Complex.normSq (inner8 (U.toLinearEquiv φ.state) (U.toLinearEquiv ψ.state)) =
    1 - Complex.normSq (inner8 φ.state ψ.state)
  rw [U.preserves_inner]

theorem CoreUnitary.transitionProbability_map (U : CoreUnitary) :
    RayTransitionProbabilityPreserving U.mapRay := by
  intro φ ψ
  unfold transitionProbability
  change Complex.normSq (inner8 (U.toLinearEquiv φ.state) (U.toLinearEquiv ψ.state)) =
    Complex.normSq (inner8 φ.state ψ.state)
  rw [U.preserves_inner]

theorem CoreAntiunitary.rankOneDefect_map (A : CoreAntiunitary) :
    RayDefectPreserving A.mapRay := by
  intro φ ψ
  unfold rankOneDefect transitionProbability
  change 1 - Complex.normSq (inner8 (A.toLinearEquiv φ.state) (A.toLinearEquiv ψ.state)) =
    1 - Complex.normSq (inner8 φ.state ψ.state)
  rw [A.preserves_inner]
  have hconj : Complex.normSq (star (inner8 φ.state ψ.state)) =
      Complex.normSq (inner8 φ.state ψ.state) := by
    exact Complex.normSq_conj (inner8 φ.state ψ.state)
  rw [hconj]

theorem CoreAntiunitary.transitionProbability_map (A : CoreAntiunitary) :
    RayTransitionProbabilityPreserving A.mapRay := by
  intro φ ψ
  unfold transitionProbability
  change Complex.normSq (inner8 (A.toLinearEquiv φ.state) (A.toLinearEquiv ψ.state)) =
    Complex.normSq (inner8 φ.state ψ.state)
  rw [A.preserves_inner]
  exact Complex.normSq_conj (inner8 φ.state ψ.state)

theorem CoreUnitaryIso.rankOneDefect_map (U : CoreUnitaryIso) :
    RayDefectPreserving U.mapRay := by
  intro φ ψ
  unfold rankOneDefect transitionProbability
  change 1 - Complex.normSq (inner8 (U.toLinearIsometryEquiv φ.state)
    (U.toLinearIsometryEquiv ψ.state)) =
    1 - Complex.normSq (inner8 φ.state ψ.state)
  rw [U.preserves_inner8]

theorem CoreAntiunitaryIso.rankOneDefect_map (A : CoreAntiunitaryIso) :
    RayDefectPreserving A.mapRay := by
  intro φ ψ
  unfold rankOneDefect transitionProbability
  change 1 - Complex.normSq (inner8 (A.toLinearIsometryEquiv φ.state)
    (A.toLinearIsometryEquiv ψ.state)) =
    1 - Complex.normSq (inner8 φ.state ψ.state)
  rw [A.preserves_inner8]
  have hconj : Complex.normSq (star (inner8 φ.state ψ.state)) =
      Complex.normSq (inner8 φ.state ψ.state) := by
    exact Complex.normSq_conj (inner8 φ.state ψ.state)
  rw [hconj]

def ImplementedByUnitary (F : QuarterTurnRay → QuarterTurnRay) : Prop :=
  ∃ U : CoreUnitary, ∀ φ : QuarterTurnRay, F φ = U.mapRay φ

def ImplementedByAntiunitary (F : QuarterTurnRay → QuarterTurnRay) : Prop :=
  ∃ A : CoreAntiunitary, ∀ φ : QuarterTurnRay, F φ = A.mapRay φ

def ImplementedByLinearIsometry (F : QuarterTurnRay → QuarterTurnRay) : Prop :=
  ∃ U : CoreUnitaryIso, ∀ φ : QuarterTurnRay, F φ = U.mapRay φ

def ImplementedBySemilinearIsometry (F : QuarterTurnRay → QuarterTurnRay) : Prop :=
  ∃ A : CoreAntiunitaryIso, ∀ φ : QuarterTurnRay, F φ = A.mapRay φ

theorem wignerClosure {F : QuarterTurnRay → QuarterTurnRay} :
    ImplementedByUnitary F ∨ ImplementedByAntiunitary F →
    RayDefectPreserving F := by
  intro hF
  rcases hF with ⟨U, hU⟩ | ⟨A, hA⟩
  · intro φ ψ
    rw [hU φ, hU ψ]
    exact CoreUnitary.rankOneDefect_map U φ ψ
  · intro φ ψ
    rw [hA φ, hA ψ]
    exact CoreAntiunitary.rankOneDefect_map A φ ψ

theorem wignerTransitionClosure {F : QuarterTurnRay → QuarterTurnRay} :
    ImplementedByUnitary F ∨ ImplementedByAntiunitary F →
    RayTransitionProbabilityPreserving F := by
  intro hF
  exact (rayTransitionProbabilityPreserving_iff_rayDefectPreserving F).2 (wignerClosure hF)

theorem wignerClosure_mathlib {F : QuarterTurnRay → QuarterTurnRay} :
    ImplementedByLinearIsometry F ∨ ImplementedBySemilinearIsometry F →
    RayDefectPreserving F := by
  intro hF
  rcases hF with ⟨U, hU⟩ | ⟨A, hA⟩
  · intro φ ψ
    rw [hU φ, hU ψ]
    exact CoreUnitaryIso.rankOneDefect_map U φ ψ
  · intro φ ψ
    rw [hA φ, hA ψ]
    exact CoreAntiunitaryIso.rankOneDefect_map A φ ψ

def cyclic_shift_back (f : Signal8) : Signal8 :=
  fun t => f ⟨(t.val + 7) % 8, Nat.mod_lt _ (by norm_num)⟩

theorem cyclic_shift_back_shift (f : Signal8) :
    cyclic_shift_back (cyclic_shift f) = f := by
  ext t
  simp only [cyclic_shift_back, cyclic_shift]
  congr 1
  apply Fin.ext
  fin_cases t <;> decide

theorem cyclic_shift_shift_back (f : Signal8) :
    cyclic_shift (cyclic_shift_back f) = f := by
  ext t
  simp only [cyclic_shift_back, cyclic_shift]
  congr 1
  apply Fin.ext
  fin_cases t <;> decide

def shiftBackLinear : Signal8 →ₗ[ℂ] Signal8 where
  toFun := cyclic_shift_back
  map_add' := by intro f g; ext t; simp [cyclic_shift_back]
  map_smul' := by intro a f; ext t; simp [cyclic_shift_back]

def shiftLinearEquiv : Signal8 ≃ₗ[ℂ] Signal8 :=
  LinearEquiv.ofLinear shiftLinear shiftBackLinear
    (by apply LinearMap.ext; intro f; exact cyclic_shift_shift_back f)
    (by apply LinearMap.ext; intro f; exact cyclic_shift_back_shift f)

def shiftCoreUnitary : CoreUnitary where
  toLinearEquiv := shiftLinearEquiv
  maps_core := fun hf => shift_mem_quarterTurnCore hf
  preserves_inner := fun f g => inner8_cyclic_shift f g

theorem quarterTurnTimeTranslation_implemented :
    ImplementedByUnitary quarterTurnTimeTranslation := by
  refine ⟨shiftCoreUnitary, ?_⟩
  intro φ
  rw [quarterTurnTimeTranslation_eq_timeStep]
  rfl

theorem quarterTurnTimeTranslation_wignerClosure :
    RayDefectPreserving quarterTurnTimeTranslation :=
  wignerClosure (Or.inl quarterTurnTimeTranslation_implemented)

end

end RecognitionProjective
end Foundation
end RecognitionPhysics.Derivation

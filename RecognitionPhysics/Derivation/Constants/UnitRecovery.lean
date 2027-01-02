import RecognitionPhysics.Derivation.Constants.ParameterIdentifiability
import RecognitionPhysics.Derivation.Constants.UnitCalibration

namespace RecognitionPhysics.Derivation.Constants.UnitRecovery

noncomputable section

open UnitTable UnitEquivalence UnitSign UnitCalibration ParameterContrast ParameterIdentifiability
open Dimensions RSNativeUnits CalibrationIdentification CalibrationInvariants

variable {I B : Type} [Fintype B]

def convert (D : I → B → ℤ) (x : I → ℝ) (u : Positive B) : I → ℝ :=
  fun i => x i * monomial (D i) u

def noUnits (S : Type) (_ : S) (_ : Fin 0) : ℤ := 0

omit [Fintype B] in
theorem exp_logs (u : Positive B) : positiveExp (logs u) = u := by
  funext k
  apply Subtype.ext
  exact Real.exp_log (u k).property

theorem convert_eq (D : I → B → ℤ) (x : I → ℝ) (p q : B → ℝ) :
    convert D x (positiveExp p) = convert D x (positiveExp q) ↔
      Equivalent (noUnits (Support x))
        (model (ones _) (restricted D x) p) (model (ones _) (restricted D x) q) := by
  have he (t : B → ℝ) (i : Support x) :
      (model (ones _) (restricted D x) t i).val = monomial (D i) (positiveExp t) := by
    simp [model_value, ones, restricted]
  constructor
  · intro h
    refine ⟨ones _, fun i => ?_⟩
    rw [he, he, show monomial (noUnits _ i) (ones _) = 1 by simp [monomial]]
    rw [mul_one]
    exact mul_left_cancel₀ i.property (congrFun h i.val).symm
  · rintro ⟨u, h⟩
    funext i
    by_cases hi : x i = 0
    · simp [convert, hi]
    · have hh := h ⟨i, hi⟩
      rw [he, he, show monomial (noUnits _ _) u = 1 by simp [monomial], mul_one] at hh
      exact congrArg (x i * ·) hh.symm

variable [Fintype I]

/-- A certificate uses only rows whose values are nonzero. -/
def Isolates (D : I → B → ℤ) (x : I → ℝ) (k : B) : Prop :=
  ∃ z, Extracts (noUnits (Support x)) (restricted D x) k z

omit [Fintype B] in
theorem isolates_iff (D : I → B → ℤ) (x : I → ℝ) (k : B) :
    Isolates D x k ↔ ∃ z, charge (restricted D x) z k ≠ 0 ∧
      ∀ l, l ≠ k → charge (restricted D x) z l = 0 := by
  simp [Isolates, Extracts, UnitTable.Balanced]

theorem conversion_injective (D : I → B → ℤ) (x : I → ℝ) :
    Function.Injective (convert D x) ↔ ∀ k, Isolates D x k := by
  unfold Isolates
  rw [← jointly_iff (ones _) (noUnits _) (restricted D x)]
  constructor
  · intro h p q he
    have eq := congrArg logs (h ((convert_eq D x p q).2 he))
    simpa [logs_exp] using eq
  · intro h u v he
    have hh : convert D x (positiveExp (logs u)) = convert D x (positiveExp (logs v)) := by
      simpa only [exp_logs] using he
    simpa only [exp_logs] using congrArg positiveExp (h _ _ ((convert_eq D x _ _).1 hh))

theorem movable_unit {D : I → B → ℤ} {x : I → ℝ} {k : B} (hk : ¬ Isolates D x k)
    (u : Positive B) (a : ℝ) (ha : 0 < a) :
    ∃ v, (v k).val = a ∧ convert D x u = convert D x v := by
  unfold Isolates at hk
  obtain ⟨q, hq, he⟩ := ambiguity (ones _) hk (logs u) (Real.log a)
  refine ⟨positiveExp q, by simp [positiveExp, hq, Real.exp_log ha], ?_⟩
  simpa only [exp_logs] using (convert_eq D x _ _).2 he

/-- Exactly when does a table of converted readings determine the public calibration? -/
theorem calibration_injective (d : I → Dimension) (x : I → ℝ) :
    Function.Injective (fun a : ExternalCalibration => fun i => x i * factor (d i) a) ↔
      ∀ k, Isolates (fixed ∘ d) x k := by
  rw [← conversion_injective]
  let a := calibrated 1 1 one_pos one_pos
  have hrel : Function.Injective (relative a) := by
    intro b c h
    exact calibration_ext
      (by simpa [relative, a, calibrated] using congrArg Subtype.val (congrFun h 0))
      (by simpa [relative, a, calibrated] using congrArg Subtype.val (congrFun h 1))
  have eq (b c : ExternalCalibration) :
      (fun i => x i * factor (d i) b) = (fun i => x i * factor (d i) c) ↔
        convert (fixed ∘ d) x (relative a b) = convert (fixed ∘ d) x (relative a c) := by
    rw [funext_iff, funext_iff]
    refine Iff.of_eq (forall_congr (fun i => propext ?_))
    change x i * factor (d i) b = x i * factor (d i) c ↔ _
    rw [factor_ratio (d i) a b, factor_ratio (d i) a c]
    simp only [convert, Function.comp_apply, mul_left_comm (x i) (factor (d i) a)]
    exact ⟨mul_left_cancel₀ (factor_pos (d i) a).ne.symm, congrArg (factor (d i) a * ·)⟩
  constructor
  · intro h u v he
    obtain ⟨b, rfl⟩ := relative_surjective a u
    obtain ⟨c, rfl⟩ := relative_surjective a v
    exact congrArg (relative a) (h ((eq _ _).2 he))
  · exact fun h b c he => hrel (h ((eq b c).1 he))

end

end RecognitionPhysics.Derivation.Constants.UnitRecovery

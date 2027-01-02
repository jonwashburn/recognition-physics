import RecognitionPhysics.Derivation.Quantum.BornTrace

namespace RecognitionPhysics.Derivation.Quantum.SharpUpdate

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open SharpDephasing SharpRate Matrix
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]

/-- The branch has zero weight on the uniform density of this subspace.
For the zero projection this condition is vacuous. -/
def Silent (K : A → Matrix I I ℂ) (P : Matrix I I ℂ) : Prop :=
  (krausReport K (projectorState P)).trace.re = 0

/-- Ignoring the label leaves every compatible input density unchanged. -/
def Undisturbed (P : Matrix I I ℂ) (K : A → Matrix I I ℂ) (L : B → Matrix I I ℂ) : Prop :=
  ∀ ρ, IsDensity ρ → P * ρ = ρ * P → krausReport K ρ + krausReport L ρ = ρ

/-- The unnormalized selective map, including its linear extension. -/
def Corner (K : A → Matrix I I ℂ) (P : Matrix I I ℂ) : Prop :=
  ∀ X, krausReport K X = P * X * P

variable {P : Matrix I I ℂ} {K : A → Matrix I I ℂ} {L : B → Matrix I I ℂ}

theorem Silent.annihilates (h : Silent K P) (hP : P.IsHermitian) (hp : P * P = P)
    (a : A) : K a * P = 0 := by
  classical
  by_cases hz : P = 0
  · simp [hz]
  have ht := projection_trace_ne_zero hP hp hz
  have hpos := krausReport_posSemidef K (projectorState_posSemidef hP hp)
  have hr : (krausReport K (projectorState P)).trace = 0 :=
    Complex.ext h (by simpa using (Complex.nonneg_iff.mp hpos.trace_nonneg).2.symm)
  rw [projectorState, krausReport_smul, trace_smul, smul_eq_mul] at hr
  have h₀ := (mul_eq_zero.mp hr).resolve_left (inv_ne_zero ht)
  have he (i : A) : ((K i * P)ᴴ)ᴴ * (K i * P)ᴴ = K i * P * (K i)ᴴ := by
    rw [conjTranspose_conjTranspose, conjTranspose_mul, hP.eq,
      ← Matrix.mul_assoc, Matrix.mul_assoc (K i) P P, hp]
  have hsum : ∑ i, energy ((K i * P)ᴴ) = 0 := by
    simp only [energy, he, ← Complex.re_sum, ← trace_sum]
    exact congrArg Complex.re h₀
  have ha := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => energy_nonneg ((K i * P)ᴴ))).mp hsum a (Finset.mem_univ _)
  simpa using congrArg Matrix.conjTranspose ((energy_zero_iff _).mp ha)


private theorem normalize {Y : Matrix I I ℂ} (hy : Y.PosSemidef) (ht : Y.trace ≠ 0) :
    IsDensity (Y.trace⁻¹ • Y) :=
  ⟨hy.smul (inv_nonneg.mpr hy.trace_nonneg), by rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ ht]⟩

/-- The compatibility condition only quantifies over densities. It fixes the entire
matrix algebra supported on the indicated subspace. -/
theorem Undisturbed.fixes (h : Undisturbed P K L) (hP : P.IsHermitian) (hp : P * P = P)
    (X : Matrix I I ℂ) :
    krausReport K (P * X * P) + krausReport L (P * X * P) = P * X * P := by
  classical
  have hx : X ∈ Submodule.span ℂ {x : Matrix I I ℂ | 0 ≤ x} := by
    rw [CStarAlgebra.span_nonneg]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    let Y := P * x * P
    have hy : Y.PosSemidef := by
      simpa only [hP.eq] using (Matrix.nonneg_iff_posSemidef.mp hx).mul_mul_conjTranspose_same P
    change krausReport K Y + krausReport L Y = Y
    by_cases ht : Y.trace = 0
    · simp [hy.trace_eq_zero_iff.mp ht, krausReport]
    have hc : P * Y = Y * P := by
      unfold Y
      rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc P, hp, Matrix.mul_assoc _ P P, hp]
    have hu := h _ (normalize hy ht) (by rw [Matrix.mul_smul, Matrix.smul_mul, hc])
    rw [krausReport_smul, krausReport_smul, ← smul_add] at hu
    simpa only [smul_inv_smul₀ ht] using congrArg (Y.trace • ·) hu
  | zero => simp [krausReport]
  | add x y _ _ hx hy =>
    simp only [Matrix.mul_add, Matrix.add_mul, krausReport, Finset.sum_add_distrib] at *
    rw [add_add_add_comm, hx, hy]
  | smul c x _ hx =>
    rw [Matrix.mul_smul, Matrix.smul_mul, krausReport_smul, krausReport_smul,
      ← smul_add, hx]


variable [DecidableEq I]

theorem Undisturbed.corner (h : Undisturbed P K L) (hP : P.IsHermitian) (hp : P * P = P)
    (hk : Silent K (1 - P)) (hl : Silent L P) : Corner K P := by
  intro X
  have hs (a : A) : K a * P = K a := by
    have he := hk.annihilates (isHermitian_one.sub hP) (complement_square hp) a
    rw [Matrix.mul_sub, Matrix.mul_one] at he
    exact (sub_eq_zero.mp he).symm
  have hx : krausReport K (P * X * P) = krausReport K X := by
    apply Finset.sum_congr rfl
    intro a _
    have ha : P * (K a)ᴴ = (K a)ᴴ := by
      simpa only [conjTranspose_mul, hP.eq] using congrArg Matrix.conjTranspose (hs a)
    rw [← Matrix.mul_assoc (K a), ← Matrix.mul_assoc (K a), hs, Matrix.mul_assoc _ P, ha]
  have hy : krausReport L (P * X * P) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    rw [← Matrix.mul_assoc (L a), ← Matrix.mul_assoc (L a), hl.annihilates hP hp,
      Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  simpa only [hx, hy, add_zero] using h.fixes hP hp X

/-- Two zero calibrations and preservation of every compatible input characterize
both selective maps. No channel normalization or general Born formula is assumed. -/
theorem update_iff (hP : P.IsHermitian) (hp : P * P = P)
    (hk : Silent K (1 - P)) (hl : Silent L P) :
    Undisturbed P K L ↔ Corner K P ∧ Corner L (1 - P) := by
  constructor
  · intro h
    have h' : Undisturbed (1 - P) L K := by
      intro ρ hρ hc
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one] at hc
      rw [add_comm, h ρ hρ (sub_right_inj.mp hc)]
    exact ⟨h.corner hP hp hk hl, h'.corner (isHermitian_one.sub hP)
      (complement_square hp) (by rwa [sub_sub_cancel]) hk⟩
  · rintro ⟨hu,hv⟩ ρ _ hc
    have hd : (1 - P) * ρ = ρ * (1 - P) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hc]
    rw [hu, hv, hc, Matrix.mul_assoc, hp, hd, Matrix.mul_assoc, complement_square hp,
      ← Matrix.mul_add, add_comm P, sub_add_cancel, Matrix.mul_one]


/-- Branch equality extends to arbitrary finite reference dimensions and to
all states, including those correlated with the system. -/
theorem Corner.reference (h : Corner K P) (hP : P.IsHermitian) (d : ℕ) :
    Corner (referenceKraus K d) (P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  classical
  intro X
  let J : Unit → Matrix I I ℂ := fun _ => P
  have he (Y : Matrix I I ℂ) : krausReport K Y = krausReport J Y := by
    rw [h]
    simp [krausReport, J, hP.eq]
  have hX : krausReport (referenceKraus K d) X = krausReport (referenceKraus J d) X := by
    ext ⟨i,r⟩ ⟨j,s⟩
    have hs := (reference_slice K d X r s).trans ((he _).trans (reference_slice J d X r s).symm)
    exact congrArg (fun M : Matrix I I ℂ => M i j) hs
  rw [hX]
  simp [krausReport, referenceKraus, J, hP.eq, conjTranspose_kronecker]

omit [DecidableEq I] in
theorem Corner.weight (h : Corner K P) (hp : P * P = P) (ρ : Matrix I I ℂ) :
    (krausReport K ρ).trace = (P * ρ).trace := by
  rw [h, trace_mul_cycle, hp]


/-- The full effect follows from the selective map. This extends the
two calibration readings to arbitrary inputs. -/
theorem Corner.effect (h : Corner K P) (hp : P * P = P) : ∑ a, (K a)ᴴ * K a = P := by
  have hw (X : Matrix I I ℂ) : ((∑ a, (K a)ᴴ * K a) * X).trace = (P * X).trace := by
    rw [← h.weight hp, Matrix.sum_mul, krausReport, trace_sum, trace_sum]
    exact Finset.sum_congr rfl fun a _ => (trace_mul_cycle _ _ _).symm
  ext i j
  simpa [trace_mul_single] using hw (single j i 1)

/-- The combined operation is automatically trace preserving. -/
theorem trace_preserving (h : Corner K P) (h' : Corner L (1 - P)) (hp : P * P = P) :
    KrausTracePreserving (Sum.elim K L) := by
  rw [KrausTracePreserving, Fintype.sum_sum_type]
  change (∑ a, (K a)ᴴ * K a) + (∑ b, (L b)ᴴ * L b) = 1
  rw [h.effect hp, h'.effect (complement_square hp), add_comm, sub_add_cancel]

/-- For a nonzero outcome the normalized branch is a density in the selected
subspace. It gives the same outcome with certainty on immediate repetition. -/
theorem Corner.conditional (h : Corner K P) (hp : P * P = P)
    {ρ : Matrix I I ℂ} (hρ : IsDensity ρ) (ht : (P * ρ).trace ≠ 0) :
    let σ := (P * ρ).trace⁻¹ • krausReport K ρ
    IsDensity σ ∧ P * σ = σ ∧ (krausReport K σ).trace = 1 := by
  intro σ
  have hs : IsDensity σ := by
    unfold σ
    rw [← h.weight hp]
    exact normalize (krausReport_posSemidef K hρ.1) (by rwa [h.weight hp])
  have hfix : P * σ = σ := by
    unfold σ
    rw [Matrix.mul_smul, h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hp]
  exact ⟨hs,hfix,by rw [h.weight hp, hfix, hs.2]⟩


/-- The branch weight agrees with the reading derived in BornTrace, after
any finite trace-preserving preparation channel. -/
theorem Corner.read_eq_weight {M R T : Type} [Fintype M] [DecidableEq M]
    [Fintype R] [Fintype T] (h : Corner K P) (hP : P.IsHermitian) (hp : P * P = P)
    {J : T → Matrix I M ℂ} {ρ : Matrix M M ℂ} {C : Matrix M R ℂ}
    {read : (T × I × R → ℂ) → ℝ} (law : BornBridge.ReadLaw read)
    (hj : KrausTracePreserving J) (hρ : IsDensity ρ) (hc : C * Cᴴ = ρ) :
    read (BornBridge.amplitudes J C P) = (krausReport K (krausReport J ρ)).trace.re := by
  have hf : IsBinaryEffect P :=
    ⟨projection_posSemidef hP hp,
      projection_posSemidef (isHermitian_one.sub hP) (complement_square hp)⟩
  rw [BornBridge.read_eq_effect law hj hρ hf hc (by rw [hP.eq, hp]), h.weight hp]
  rfl

/-- Necessity and sufficiency, with calibration itself on the left.
Rank zero and full rank use only one nonvacuous calibration. -/
theorem characterization (hP : P.IsHermitian) (hp : P * P = P) :
    Silent K (1 - P) ∧ Silent L P ∧ Undisturbed P K L ↔
      Corner K P ∧ Corner L (1 - P) := by
  constructor
  · rintro ⟨hk,hl,hu⟩
    exact (update_iff hP hp hk hl).mp hu
  · rintro ⟨h,h'⟩
    have hk : Silent K (1 - P) := by
      simp [Silent, h.weight hp, projectorState, Matrix.mul_sub, hp]
    have hl : Silent L P := by
      simp [Silent, h'.weight (complement_square hp), projectorState,
        Matrix.sub_mul, hp]
    exact ⟨hk,hl,(update_iff hP hp hk hl).mpr ⟨h,h'⟩⟩


/-- A sharp trace law with the output supported in the selected subspace.
These properties imply outcome repeatability, even if the state changes. -/
def Repeatable (K : A → Matrix I I ℂ) (P : Matrix I I ℂ) : Prop :=
  ∀ X, (krausReport K X).trace = (P * X).trace ∧ P * krausReport K X = krausReport K X

omit [DecidableEq I] in
theorem Repeatable.again (h : Repeatable K P) (X : Matrix I I ℂ) :
    (krausReport K (krausReport K X)).trace = (krausReport K X).trace := by
  rw [(h _).1, (h _).2]

omit [DecidableEq I] in
private theorem repeatable_one {U : Matrix I I ℂ} (he : Uᴴ * U = P) (hu : P * U = U) :
    Repeatable (fun _ : Unit => U) P := by
  intro X
  simp only [krausReport, Fintype.sum_unique]
  constructor
  · rw [trace_mul_cycle, he]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu]

namespace Example

abbrev M := Matrix (Fin 3) (Fin 3) ℂ

def plane : M := !![1,0,0; 0,1,0; 0,0,0]

def flip : M := !![0,1,0; 1,0,0; 0,0,0]

def first : M := single 0 0 1

def yes : Unit → M := fun _ => flip

def no : Unit → M := fun _ => 1 - plane

theorem plane_hermitian : plane.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [plane]

theorem plane_square : plane * plane = plane := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [plane, Matrix.mul_apply, Fin.sum_univ_succ]

theorem flip_effect : flipᴴ * flip = plane := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [plane, flip, Matrix.mul_apply, Fin.sum_univ_succ]

theorem flip_supported : plane * flip = flip := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [plane, flip, Matrix.mul_apply, Fin.sum_univ_succ]


theorem first_density : IsDensity first := by
  have he : first * firstᴴ = first := by simp [first]
  exact ⟨he ▸ posSemidef_self_mul_conjTranspose first, by simp [first]⟩

theorem first_supported : plane * first = first := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [plane, first, single, Matrix.mul_apply, Fin.sum_univ_succ]

theorem first_changed : krausReport yes first + krausReport no first ≠ first := by
  intro h
  have h₀ := congrArg (fun X : M => X 0 0) h
  simp only [krausReport, yes, no, Fintype.sum_unique, Matrix.add_apply, Matrix.mul_apply,
    Fin.sum_univ_succ, Matrix.conjTranspose_apply] at h₀
  have hz : (0 : Fin 3) ≠ 2 := by decide
  norm_num [first, flip, plane, Matrix.one_apply, single, hz] at h₀

/-- The first two coordinates share an outcome. Exchanging them preserves
every outcome weight and repetition test while changing a compatible pure state. -/
theorem repeatability_insufficient :
    KrausTracePreserving (Sum.elim yes no) ∧
    Repeatable yes plane ∧ Repeatable no (1 - plane) ∧
    Silent yes (1 - plane) ∧ Silent no plane ∧ ¬Undisturbed plane yes no ∧
    ¬(Corner yes plane ∧ Corner no (1 - plane)) := by
  have he : (1 - plane)ᴴ * (1 - plane) = 1 - plane := by
    rw [(isHermitian_one.sub plane_hermitian).eq, complement_square plane_square]
  have hy : Repeatable yes plane := repeatable_one flip_effect flip_supported
  have hn : Repeatable no (1 - plane) := repeatable_one he (complement_square plane_square)
  have hu : ¬Undisturbed plane yes no := by
    intro h
    have hs : first * plane = first := by
      simpa only [conjTranspose_mul, plane_hermitian.eq, first_density.1.isHermitian.eq]
        using congrArg Matrix.conjTranspose first_supported
    exact first_changed (h first first_density (first_supported.trans hs.symm))
  refine ⟨?_,hy,hn,?_,?_,hu,fun hc => hu
    (((characterization plane_hermitian plane_square).mpr hc).2.2)⟩
  · simp only [KrausTracePreserving, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_unique, yes, no, flip_effect, he]
    rw [add_comm, sub_add_cancel]
  · rw [Silent, (hy _).1]
    simp [projectorState, Matrix.mul_sub, plane_square]
  · rw [Silent, (hn _).1]
    simp [projectorState, Matrix.sub_mul, plane_square]

end Example

end

end RecognitionPhysics.Derivation.Quantum.SharpUpdate

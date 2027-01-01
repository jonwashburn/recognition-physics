import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import RecognitionPhysics.Derivation.Quantum.HilbertTowerExtension

/-!
# Combining finite histories

The data specify how a finite history is extended. The construction
uses the compatibility of these maps to compare different levels.
-/

namespace RecognitionPhysics.Derivation.Quantum.HistoryInductiveLimit

noncomputable section

open scoped InnerProductSpace

section OneStep

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F]
  [CompleteSpace E] [CompleteSpace F]

def backward (V : E →ₗᵢ[ℂ] F) : F →L[ℂ] E := V.toContinuousLinearMap.adjoint

@[simp] theorem backward_forward (V : E →ₗᵢ[ℂ] F) (x : E) :
    backward V (V x) = x := by
  have h := V.toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp V.norm_map
  exact congrArg (fun T : E →L[ℂ] E => T x) h

abbrev Defect (V : E →ₗᵢ[ℂ] F) := (LinearMap.range V.toLinearMap)ᗮ

def defect (V : E →ₗᵢ[ℂ] F) : F →ₗ[ℂ] Defect V where
  toFun x := ⟨x - V (backward V x), by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨y, rfl⟩
    change inner ℂ (V y) (x - V (backward V x)) = 0
    rw [inner_sub_right, V.inner_map_map]
    exact sub_eq_zero.mpr (V.toContinuousLinearMap.adjoint_inner_right y x).symm⟩
  map_add' x y := by
    apply Subtype.ext
    simp only [map_add, Submodule.coe_add]
    abel
  map_smul' c x := by
    apply Subtype.ext
    simp only [map_smul, Submodule.coe_smul_of_tower, smul_sub, RingHom.id_apply]

@[simp] theorem defect_forward (V : E →ₗᵢ[ℂ] F) (x : E) :
    defect V (V x) = 0 := by
  apply Subtype.ext
  change V x - V (backward V (V x)) = 0
  rw [backward_forward, sub_self]

theorem backward_defect (V : E →ₗᵢ[ℂ] F) (d : Defect V) :
    backward V d = 0 := by
  apply ext_inner_left ℂ
  intro y
  rw [inner_zero_right, backward, ContinuousLinearMap.adjoint_inner_right]
  exact d.property (V y) (LinearMap.mem_range_self V.toLinearMap y)

@[simp] theorem defect_of_defect (V : E →ₗᵢ[ℂ] F) (d : Defect V) :
    defect V d = d := by
  apply Subtype.ext
  change (d : F) - V (backward V d) = d
  rw [backward_defect, map_zero, sub_zero]

theorem norm_decomposition (V : E →ₗᵢ[ℂ] F) (x : F) :
    ‖x‖ ^ 2 = ‖backward V x‖ ^ 2 + ‖defect V x‖ ^ 2 := by
  have horth : inner ℂ (V (backward V x)) (defect V x : F) = 0 :=
    (defect V x).property _ (LinearMap.mem_range_self V.toLinearMap _)
  have hsum : V (backward V x) + (defect V x : F) = x := by
    change V (backward V x) + (x - V (backward V x)) = x
    abel
  simpa only [hsum, V.norm_map, Submodule.norm_coe, pow_two] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth

end OneStep

section Tower

variable (H : ℕ → Type*) [∀ n, NormedAddCommGroup (H n)]
  [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)]
  (V : ∀ n, H n →ₗᵢ[ℂ] H (n + 1))

def Innovation : ℕ → Type _
  | 0 => H 0
  | n + 1 => Defect (V n)

instance innovationNormed (n : ℕ) : NormedAddCommGroup (Innovation H V n) := by
  cases n <;> dsimp [Innovation] <;> infer_instance

instance innovationInner (n : ℕ) : InnerProductSpace ℂ (Innovation H V n) := by
  cases n <;> dsimp [Innovation] <;> infer_instance

instance innovationComplete (n : ℕ) : CompleteSpace (Innovation H V n) := by
  cases n <;> dsimp [Innovation] <;> infer_instance

abbrev Carrier := lp (Innovation H V) 2

def single (n : ℕ) : Innovation H V n →ₗᵢ[ℂ] Carrier H V where
  toLinearMap := lp.lsingle 2 n
  norm_map' := lp.norm_single (by norm_num) n

@[simp] theorem single_apply (n : ℕ) (x : Innovation H V n) :
    single H V n x = lp.single 2 n x := rfl

structure StageEmbedding (n : ℕ) where
  toIsometry : H n →ₗᵢ[ℂ] Carrier H V
  above : ∀ x k, n < k → toIsometry x k = 0

def initialEmbedding : StageEmbedding H V 0 where
  toIsometry := single H V 0
  above x k hk := by
    change lp.single (E := Innovation H V) 2 0 x k = 0
    exact lp.single_apply_ne (E := Innovation H V) 2 0 x (Nat.ne_of_gt hk)

def nextEmbedding (n : ℕ) (e : StageEmbedding H V n) :
    StageEmbedding H V (n + 1) where
  toIsometry :=
    { toLinearMap := e.toIsometry.toLinearMap.comp (backward (V n)).toLinearMap +
        (single H V (n + 1)).toLinearMap.comp (defect (V n))
      norm_map' := by
        intro x
        change ‖e.toIsometry (backward (V n) x) +
          single H V (n + 1) (defect (V n) x)‖ = ‖x‖
        have ho : inner ℂ (e.toIsometry (backward (V n) x))
            (single H V (n + 1) (defect (V n) x)) = 0 := by
          rw [single_apply, lp.inner_single_right, e.above _ _ (by omega)]
          exact inner_zero_left _
        have hs := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
        rw [e.toIsometry.norm_map, (single H V (n + 1)).norm_map] at hs
        have hd := norm_decomposition (V n) x
        nlinarith [norm_nonneg (e.toIsometry (backward (V n) x) +
          single H V (n + 1) (defect (V n) x)), norm_nonneg x] }
  above x k hk := by
    change e.toIsometry (backward (V n) x) k +
      lp.single (E := Innovation H V) 2 (n + 1) (defect (V n) x) k = 0
    rw [e.above _ _ (by omega),
      lp.single_apply_ne 2 (n + 1) _ (Nat.ne_of_gt hk), add_zero]

def stageEmbedding : (n : ℕ) → StageEmbedding H V n
  | 0 => initialEmbedding H V
  | n + 1 => nextEmbedding H V n (stageEmbedding n)

def stage (n : ℕ) : H n →ₗᵢ[ℂ] Carrier H V :=
  (stageEmbedding H V n).toIsometry

@[simp] theorem stage_zero (x : H 0) : stage H V 0 x = single H V 0 x := rfl

theorem stage_succ (n : ℕ) (x : H (n + 1)) :
    stage H V (n + 1) x = stage H V n (backward (V n) x) +
      single H V (n + 1) (defect (V n) x) := rfl

@[simp] theorem stage_compatible (n : ℕ) (x : H n) :
    stage H V (n + 1) (V n x) = stage H V n x := by
  rw [stage_succ, backward_forward, defect_forward, map_zero, add_zero]

@[simp] theorem stage_defect (n : ℕ) (d : Defect (V n)) :
    stage H V (n + 1) d = single H V (n + 1) d := by
  rw [stage_succ, backward_defect, defect_of_defect, map_zero, zero_add]

theorem stage_above (n : ℕ) (x : H n) (k : ℕ) (h : n < k) :
    stage H V n x k = 0 := (stageEmbedding H V n).above x k h

theorem stage_range_monotone :
    Monotone (fun n => LinearMap.range (stage H V n).toLinearMap) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  obtain ⟨y, rfl⟩ := hx
  exact ⟨V n y, stage_compatible H V n y⟩

theorem single_mem_stage (n : ℕ) (x : Innovation H V n) :
    lp.single 2 n x ∈ LinearMap.range (stage H V n).toLinearMap := by
  cases n with
  | zero => exact ⟨x, rfl⟩
  | succ n => exact ⟨(show Defect (V n) from x).val, stage_defect H V n x⟩

theorem stage_dense : DenseRange (fun z : Σ n, H n => stage H V z.1 z.2) := by
  intro x
  refine mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top x)
    (Filter.Eventually.of_forall ?_)
  intro s
  have hs : (∑ k ∈ s, lp.single 2 k (x k)) ∈
      LinearMap.range (stage H V (s.sup id)).toLinearMap := by
    apply Submodule.sum_mem
    intro k hk
    exact stage_range_monotone H V (Finset.le_sup (f := id) hk) (single_mem_stage H V k (x k))
  obtain ⟨y, hy⟩ := hs
  exact ⟨⟨s.sup id, y⟩, hy⟩

def advance {n m : ℕ} (h : n ≤ m) : H n →ₗᵢ[ℂ] H m :=
  Nat.leRecOn (C := fun k => H n →ₗᵢ[ℂ] H k) h
    (fun {k} f => (V k).comp f) LinearIsometry.id

@[simp] theorem advance_self (n : ℕ) :
    advance H V (Nat.le_refl n) = LinearIsometry.id := by
  exact Nat.leRecOn_self _

theorem advance_succ {n m : ℕ} (h : n ≤ m) :
    advance H V (Nat.le_trans h (Nat.le_succ m)) = (V m).comp (advance H V h) := by
  exact Nat.leRecOn_succ h _

theorem advance_trans {n m k : ℕ} (h : n ≤ m) (h' : m ≤ k) :
    advance H V (Nat.le_trans h h') = (advance H V h').comp (advance H V h) := by
  induction h' with
  | refl => rw [advance_self, LinearIsometry.id_comp]
  | @step k h' ih =>
    rw [advance_succ H V (Nat.le_trans h h'), advance_succ H V h', ih,
      LinearIsometry.comp_assoc]

instance advanceDirectedSystem :
    DirectedSystem H (fun n m h => (advance H V h : H n →ₗᵢ[ℂ] H m).toLinearMap) where
  map_self := by
    intro n x
    change advance H V _ x = x
    rw [advance_self]
    rfl
  map_map := by
    intro n m k h h' x
    exact (congrArg (fun A : H _ →ₗᵢ[ℂ] H _ => A x) (advance_trans H V h h')).symm

theorem advance_cocone {Q : Type*} (g : ∀ n, H n → Q)
    (hg : ∀ n x, g (n + 1) (V n x) = g n x)
    {n m : ℕ} (h : n ≤ m) (x : H n) : g m (advance H V h x) = g n x := by
  induction h with
  | refl => rw [advance_self]; rfl
  | @step m h ih =>
    rw [advance_succ H V h]
    exact (hg m _).trans ih

theorem stage_advance {n m : ℕ} (h : n ≤ m) (x : H n) :
    stage H V m (advance H V h x) = stage H V n x :=
  advance_cocone H V (fun n => stage H V n) (stage_compatible H V) h x

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

theorem isometricExtension (j : ∀ n, H n →ₗᵢ[ℂ] L)
    (hj : ∀ n x, j (n + 1) (V n x) = j n x) :
    ∃! U : Carrier H V →ₗᵢ[ℂ] L, ∀ n x, U (stage H V n x) = j n x := by
  obtain ⟨T, hT, _, huniq⟩ := HilbertTowerExtension.boundedExtension
    (fun n m h => (advance H V h : H n →ₗᵢ[ℂ] H m).toLinearMap)
    (stage H V) (fun _ _ h x => stage_advance H V h x) (stage_dense H V)
    (fun n => (j n).toContinuousLinearMap)
    (fun _ _ h x => advance_cocone H V (fun n => j n) hj h x)
    1 zero_le_one (fun n x => by change ‖j n x‖ ≤ 1 * ‖x‖; rw [(j n).norm_map, one_mul])
  have hnorm : ∀ x, ‖T x‖ = ‖x‖ := by
    intro x
    refine (stage_dense H V).induction_on (p := fun y => ‖T y‖ = ‖y‖)
      x (isClosed_eq T.continuous.norm continuous_norm) ?_
    rintro ⟨n, y⟩
    rw [hT]
    change ‖j n y‖ = ‖stage H V n y‖
    rw [(j n).norm_map, (stage H V n).norm_map]
  let U : Carrier H V →ₗᵢ[ℂ] L := { T.toLinearMap with norm_map' := hnorm }
  refine ⟨U, hT, ?_⟩
  intro W hW
  have he := huniq W.toContinuousLinearMap hW
  ext x
  exact congrArg (fun A : Carrier H V →L[ℂ] L => A x) he

theorem uniqueMinimalRealization (j : ∀ n, H n →ₗᵢ[ℂ] L)
    (hj : ∀ n x, j (n + 1) (V n x) = j n x)
    (hd : DenseRange (fun z : Σ n, H n => j z.1 z.2)) :
    ∃! U : Carrier H V ≃ₗᵢ[ℂ] L, ∀ n x, U (stage H V n x) = j n x := by
  obtain ⟨U, hU, huniq⟩ := isometricExtension H V j hj
  have hclosed : IsClosed (Set.range U) :=
    U.isometry.isUniformInducing.isComplete_range.isClosed
  have hsurj : Function.Surjective U := by
    intro y
    apply hclosed.closure_subset
    apply hd.mono _ y
    rintro _ ⟨⟨n, x⟩, rfl⟩
    exact ⟨stage H V n x, hU n x⟩
  refine ⟨LinearIsometryEquiv.ofSurjective U hsurj, hU, ?_⟩
  intro W hW
  have he := huniq W.toLinearIsometry hW
  ext x
  exact congrArg (fun A : Carrier H V →ₗᵢ[ℂ] L => A x) he

end Tower

end
end RecognitionPhysics.Derivation.Quantum.HistoryInductiveLimit

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic

noncomputable section

namespace RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement

open scoped BigOperators

def blockScale (r : ℕ) : ℂ := (Real.sqrt (r : ℝ) : ℂ)⁻¹

def blockRefine (r : ℕ) (f : ℤ → ℂ) : ℤ → ℂ :=
  fun k => blockScale r * f (k / (r : ℤ))

theorem blockScale_normSq (r : ℕ) : Complex.normSq (blockScale r) = (r : ℝ)⁻¹ := by
  rw [blockScale, Complex.normSq_inv, Complex.normSq_ofReal, ← pow_two,
    Real.sq_sqrt (Nat.cast_nonneg r)]

theorem blockScale_mul (s r : ℕ) : blockScale s * blockScale r = blockScale (s * r) := by
  simp [blockScale, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg s), mul_comm]

theorem blockRefine_comp (s r : ℕ) (f : ℤ → ℂ) :
    blockRefine s (blockRefine r f) = blockRefine (s * r) f := by
  funext k
  simp only [blockRefine, ← mul_assoc, blockScale_mul, Nat.cast_mul,
    Int.ediv_ediv_of_nonneg (Int.natCast_nonneg s)]

def blockBand (r : ℕ) [NeZero r] (S : Finset ℤ) : Finset ℤ :=
  (S.product (Finset.univ : Finset (Fin r))).map (Int.divModEquiv r).symm.toEmbedding

theorem blockRefine_at_pair (r : ℕ) [NeZero r] (f : ℤ → ℂ) (p : ℤ × Fin r) :
    blockRefine r f ((Int.divModEquiv r).symm p) = blockScale r * f p.1 := by
  have h := congrArg Prod.fst ((Int.divModEquiv r).apply_symm_apply p)
  change ((Int.divModEquiv r).symm p) / (r : ℤ) = p.1 at h
  simp only [blockRefine, h]

theorem mem_blockBand (r : ℕ) [NeZero r] (S : Finset ℤ) (k : ℤ) :
    k ∈ blockBand r S ↔ k / (r : ℤ) ∈ S := by
  simp [blockBand, Finset.mem_map_equiv, Int.divModEquiv]

def SupportedOn (S : Finset ℤ) (f : ℤ → ℂ) : Prop := ∀ k, k ∉ S → f k = 0

theorem blockRefine_supported (r : ℕ) [NeZero r] (S : Finset ℤ) (f : ℤ → ℂ)
    (hf : SupportedOn S f) : SupportedOn (blockBand r S) (blockRefine r f) := by
  intro k hk
  have hq : k / (r : ℤ) ∉ S := by simpa only [mem_blockBand] using hk
  simp only [blockRefine, hf _ hq, mul_zero]

theorem blockScale_ne_zero (r : ℕ) [NeZero r] : blockScale r ≠ 0 := by
  have hr : (0 : ℝ) < r := by exact_mod_cast (NeZero.pos r)
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.2 hr))

theorem blockRefine_injective (r : ℕ) [NeZero r] : Function.Injective (blockRefine r) := by
  intro f g h
  funext q
  have hq := congrFun h ((Int.divModEquiv r).symm (q, 0))
  rw [blockRefine_at_pair, blockRefine_at_pair] at hq
  exact mul_left_cancel₀ (blockScale_ne_zero r) hq

def squaredNormOn (S : Finset ℤ) (f : ℤ → ℂ) : ℝ := ∑ k ∈ S, Complex.normSq (f k)

theorem blockRefine_isometry (r : ℕ) [NeZero r] (S : Finset ℤ) (f : ℤ → ℂ) :
    squaredNormOn (blockBand r S) (blockRefine r f) = squaredNormOn S f := by
  unfold squaredNormOn blockBand
  rw [Finset.sum_map]
  simp only [Equiv.toEmbedding_apply, blockRefine_at_pair, Finset.product_eq_sprod]
  rw [Finset.sum_product S (Finset.univ : Finset (Fin r))
    (fun p : ℤ × Fin r => Complex.normSq (blockScale r * f p.1))]
  apply Finset.sum_congr rfl
  intro q _
  simp only [Complex.normSq_mul, blockScale_normSq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne r)), one_mul]

def blockRefineLinear (r : ℕ) : (ℤ → ℂ) →ₗ[ℂ] (ℤ → ℂ) where
  toFun := blockRefine r
  map_add' f g := by funext k; simp [blockRefine, mul_add]
  map_smul' c f := by funext k; simp [blockRefine, mul_left_comm]

theorem blockBand_Ico (r : ℕ) [NeZero r] (a b : ℤ) :
    blockBand r (Finset.Ico a b) = Finset.Ico (a * r) (b * r) := by
  have hr : (0 : ℤ) < r := by exact_mod_cast (NeZero.pos r)
  ext k
  simp only [mem_blockBand, Finset.mem_Ico,
    Int.le_ediv_iff_mul_le hr, Int.ediv_lt_iff_lt_mul hr]

def intShift (a : ℤ) (f : ℤ → ℂ) : ℤ → ℂ := fun k => f (k - a)

theorem blockRefine_shift (r : ℕ) [NeZero r] (a : ℤ) (f : ℤ → ℂ) :
    intShift (a * (r : ℤ)) (blockRefine r f) = blockRefine r (intShift a f) := by
  have hr : (r : ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne r)
  funext k
  simp only [intShift, blockRefine, Int.sub_mul_ediv_right k a hr]

def centerRep {N : ℕ} (k : ZMod N) : ℤ := -(-k).valMinAbs

theorem cast_centerRep {N : ℕ} (k : ZMod N) : (centerRep k : ZMod N) = k := by
  simp [centerRep, ZMod.coe_valMinAbs]

theorem centerRep_bounds {N : ℕ} [NeZero N] (k : ZMod N) :
    -(N : ℤ) ≤ 2 * centerRep k ∧ 2 * centerRep k < (N : ℤ) := by
  have h := ZMod.valMinAbs_mem_Ioc (-k)
  change -(N : ℤ) < (-k).valMinAbs * 2 ∧ (-k).valMinAbs * 2 ≤ (N : ℤ) at h
  dsimp [centerRep]
  omega

theorem centerRep_intCast {N : ℕ} [NeZero N] (k : ℤ)
    (hk : -(N : ℤ) ≤ 2 * k ∧ 2 * k < (N : ℤ)) : centerRep (k : ZMod N) = k := by
  have h : (-(k : ZMod N)).valMinAbs = -k := by
    apply (ZMod.valMinAbs_spec _ _).2
    constructor
    · simp
    · change -(N : ℤ) < (-k) * 2 ∧ (-k) * 2 ≤ (N : ℤ)
      omega
  simp only [centerRep, h, neg_neg]

def centerLift (N : ℕ) (f : ZMod N → ℂ) : ℤ → ℂ := fun k =>
  if -(N : ℤ) ≤ 2 * k ∧ 2 * k < (N : ℤ) then f (k : ZMod N) else 0

def centerRestrict (N : ℕ) (g : ℤ → ℂ) : ZMod N → ℂ := fun k => g (centerRep k)

theorem centerRestrict_centerLift (N : ℕ) [NeZero N] (f : ZMod N → ℂ) :
    centerRestrict N (centerLift N f) = f := by
  funext k
  simp only [centerRestrict, centerLift, if_pos (centerRep_bounds k), cast_centerRep]

theorem centerLift_centerRestrict (N : ℕ) [NeZero N] (g : ℤ → ℂ)
    (hg : ∀ k, ¬ (-(N : ℤ) ≤ 2 * k ∧ 2 * k < (N : ℤ)) → g k = 0) :
    centerLift N (centerRestrict N g) = g := by
  funext k
  dsimp [centerLift, centerRestrict]
  split_ifs with hk
  · rw [centerRep_intCast k hk]
  · exact (hg k hk).symm

def finiteRefine (N r : ℕ) (f : ZMod N → ℂ) : ZMod (r * r * N) → ℂ :=
  centerRestrict (r * r * N) (blockRefine r (centerLift N f))

def centerEmbedding (N : ℕ) : ZMod N ↪ ℤ where
  toFun := centerRep
  inj' := by
    intro x y h
    have hh := congrArg (fun k : ℤ => (k : ZMod N)) h
    simpa only [cast_centerRep] using hh

def centerBand (N : ℕ) [NeZero N] : Finset ℤ :=
  Finset.univ.map (centerEmbedding N)

theorem mem_centerBand (N : ℕ) [NeZero N] (k : ℤ) :
    k ∈ centerBand N ↔ -(N : ℤ) ≤ 2 * k ∧ 2 * k < (N : ℤ) := by
  rw [centerBand, Finset.mem_map]
  constructor
  · rintro ⟨x, _, hx⟩
    rw [← hx]
    exact centerRep_bounds x
  · intro hk
    exact ⟨(k : ZMod N), Finset.mem_univ _, centerRep_intCast k hk⟩

theorem centerLift_supported (N : ℕ) [NeZero N] (f : ZMod N → ℂ) :
    SupportedOn (centerBand N) (centerLift N f) := by
  intro k hk
  simp only [mem_centerBand] at hk
  simp only [centerLift, if_neg hk]

theorem centerLift_isometry (N : ℕ) [NeZero N] (f : ZMod N → ℂ) :
    squaredNormOn (centerBand N) (centerLift N f) =
      ∑ k : ZMod N, Complex.normSq (f k) := by
  unfold squaredNormOn centerBand
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro k _
  change Complex.normSq (centerLift N f (centerRep k)) = _
  simp only [centerLift, if_pos (centerRep_bounds k), cast_centerRep]

theorem blockBand_centerBand_subset (N r : ℕ) [NeZero N] [NeZero r] :
    blockBand r (centerBand N) ⊆ centerBand (r * r * N) := by
  intro k hk
  rw [mem_blockBand, mem_centerBand] at hk
  rw [mem_centerBand]
  have hn : (1 : ℤ) ≤ N := by exact_mod_cast (NeZero.pos N)
  have hr : (1 : ℤ) ≤ r := by exact_mod_cast (NeZero.pos r)
  have hr0 : (0 : ℤ) < r := by omega
  have ht0 := Int.emod_nonneg k (ne_of_gt hr0)
  have htr := Int.emod_lt_of_pos k hr0
  have hdecomp := Int.mul_ediv_add_emod k (r : ℤ)
  have hlo := mul_nonneg (show (0 : ℤ) ≤ r by omega) (show 0 ≤ 2 * (k / (r : ℤ)) + N by omega)
  have hhi := mul_nonneg (show (0 : ℤ) ≤ r by omega) (show 0 ≤ N - 1 - 2 * (k / (r : ℤ)) by omega)
  have hrn : (1 : ℤ) ≤ (r : ℤ) * N := by nlinarith
  have hwide := mul_nonneg (show (0 : ℤ) ≤ r - 1 by omega)
    (show 0 ≤ (r : ℤ) * N - 1 by omega)
  push_cast
  constructor <;> nlinarith

theorem centerLift_finiteRefine (N r : ℕ) [NeZero N] [NeZero r] (f : ZMod N → ℂ) :
    centerLift (r * r * N) (finiteRefine N r f) = blockRefine r (centerLift N f) := by
  apply centerLift_centerRestrict
  intro k hk
  apply blockRefine_supported r (centerBand N) (centerLift N f) (centerLift_supported N f) k
  intro hmem
  exact hk ((mem_centerBand _ k).mp (blockBand_centerBand_subset N r hmem))

theorem finiteRefine_isometry (N r : ℕ) [NeZero N] [NeZero r] (f : ZMod N → ℂ) :
    (∑ k : ZMod (r * r * N), Complex.normSq (finiteRefine N r f k)) =
      ∑ k : ZMod N, Complex.normSq (f k) := by
  rw [← centerLift_isometry, centerLift_finiteRefine]
  rw [← centerLift_isometry N f, ← blockRefine_isometry r (centerBand N) (centerLift N f)]
  unfold squaredNormOn
  symm
  apply Finset.sum_subset (blockBand_centerBand_subset N r)
  intro k _ hk
  rw [blockRefine_supported r (centerBand N) (centerLift N f) (centerLift_supported N f) k hk]
  simp

theorem finiteRefine_comp_lift (N r s : ℕ) [NeZero N] [NeZero r] [NeZero s]
    (f : ZMod N → ℂ) :
    centerLift (s * s * (r * r * N)) (finiteRefine (r * r * N) s (finiteRefine N r f)) =
      centerLift ((s * r) * (s * r) * N) (finiteRefine N (s * r) f) := by
  rw [centerLift_finiteRefine, centerLift_finiteRefine, centerLift_finiteRefine,
    blockRefine_comp]

end RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement

import RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalProductDensity
import RecognitionPhysics.Derivation.Foundation.NativePhotonCanonicalRelation
import RecognitionPhysics.Derivation.Foundation.NativePhotonCreationCommutation
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.LinearMap

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonCreatorProductGram

open NativePhotonPhysicalField NativePhotonPhysicalProductDensity
open NativePhotonCreation NativePhotonCanonicalRelation
open scoped BigOperators InnerProductSpace

noncomputable section

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance

def eraseFactor {α : Type*} {n : ℕ} (g : Fin (n + 1) → α)
    (j : Fin (n + 1)) : Fin n → α := fun k => g (j.succAbove k)

@[simp] theorem eraseFactor_zero {α : Type*} {n : ℕ}
    (g : Fin (n + 1) → α) : eraseFactor g 0 = fun k => g k.succ := rfl

theorem creatorProduct_erase_succ (n : ℕ) (g : Fin (n + 2) → Sector 1)
    (j : Fin (n + 1)) :
    creatorProduct (n + 1) (eraseFactor g j.succ) =
      createSector n (g 0)
        (creatorProduct n (eraseFactor (fun k => g k.succ) j)) := by
  simp only [creatorProduct, eraseFactor, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ]
  rfl

theorem annihilate_creatorProduct (n : ℕ) (h : Sector 1)
    (g : Fin (n + 1) → Sector 1) :
    annihilateSector n h (creatorProduct (n + 1) g) =
      ∑ j : Fin (n + 1), inner ℂ h (g j) •
        creatorProduct n (eraseFactor g j) := by
  induction n with
  | zero =>
      change annihilateSector 0 h
        (createSector 0 (g 0) NativePhotonPhysicalVacuum.vacuumSector) =
        ∑ j : Fin 1, inner ℂ h (g j) • NativePhotonPhysicalVacuum.vacuumSector
      rw [annihilate_create_zero, Fin.sum_univ_one]
  | succ n ih =>
      change annihilateSector (n + 1) h
        (createSector (n + 1) (g 0)
          (creatorProduct (n + 1) (fun k => g k.succ))) = _
      rw [annihilate_create_succ, ih, map_sum]
      simp only [map_smul]
      conv_rhs => rw [Fin.sum_univ_succ]
      rw [eraseFactor_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [creatorProduct_erase_succ]

theorem creatorProduct_inner_zero (g h : Fin 0 → Sector 1) :
    inner ℂ (creatorProduct 0 g) (creatorProduct 0 h) = 1 := by
  change inner ℂ NativePhotonPhysicalVacuum.vacuumSector
    NativePhotonPhysicalVacuum.vacuumSector = 1
  rw [inner_self_eq_norm_sq_to_K, NativePhotonPhysicalVacuum.vacuumSector_norm]
  norm_num

theorem creatorProduct_inner_succ (n : ℕ) (g h : Fin (n + 1) → Sector 1) :
    inner ℂ (creatorProduct (n + 1) g) (creatorProduct (n + 1) h) =
      ∑ j : Fin (n + 1), inner ℂ (g 0) (h j) *
        inner ℂ (creatorProduct n (fun i => g i.succ))
          (creatorProduct n (eraseFactor h j)) := by
  change inner ℂ
    (createSector n (g 0) (creatorProduct n (fun i => g i.succ)))
    (creatorProduct (n + 1) h) = _
  rw [annihilateSector_adjoint, annihilate_creatorProduct, inner_sum]
  simp only [inner_smul_right]

theorem permanent_succ_column_zero {R : Type*} [CommSemiring R]
    {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    M.permanent = ∑ j : Fin (n + 1),
      M j 0 * (M.submatrix j.succAbove Fin.succ).permanent := by
  classical
  calc
    M.permanent = ∑ j : Fin (n + 1), ∑ σ : Equiv.Perm (Fin n),
        M j 0 * ∏ i : Fin n, M (Equiv.swap 0 j (σ i).succ) i.succ := by
      rw [Matrix.permanent, Finset.univ_perm_fin_succ,
        ← Finset.univ_product_univ]
      simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product,
        Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
        Equiv.Perm.decomposeFin_symm_apply_succ]
    _ = ∑ j : Fin (n + 1), M j 0 *
        (∑ σ : Equiv.Perm (Fin n),
          ∏ i : Fin n, M (Equiv.swap 0 j (σ i).succ) i.succ) := by
      simp only [Finset.mul_sum]
    _ = ∑ j : Fin (n + 1),
        M j 0 * (M.submatrix j.succAbove Fin.succ).permanent := by
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Matrix.permanent, Matrix.submatrix_apply,
          Fin.succAbove_zero, Equiv.swap_self, Equiv.refl_apply]
      · calc
          (∑ σ : Equiv.Perm (Fin n),
              ∏ i : Fin n, M (Equiv.swap 0 j.succ (σ i).succ) i.succ) =
              ((M.submatrix j.succ.succAbove Fin.succ).submatrix
                j.cycleRange id).permanent := by
            simp only [Matrix.permanent, Matrix.submatrix_apply,
              id_eq, Fin.succAbove_cycleRange]
          _ = (M.submatrix j.succ.succAbove Fin.succ).permanent :=
            Matrix.permanent_permute_cols j.cycleRange _

def productGram (n : ℕ) (g h : Fin n → Sector 1) :
    Matrix (Fin n) (Fin n) ℂ := fun j i => inner ℂ (g i) (h j)

theorem creatorProduct_inner_eq_permanent (n : ℕ) (g h : Fin n → Sector 1) :
    inner ℂ (creatorProduct n g) (creatorProduct n h) =
      (productGram n g h).permanent := by
  induction n with
  | zero =>
      rw [creatorProduct_inner_zero, Matrix.permanent_isEmpty]
  | succ n ih =>
      rw [creatorProduct_inner_succ, permanent_succ_column_zero]
      apply Finset.sum_congr rfl
      intro j _
      simpa only [productGram, Matrix.submatrix_apply, eraseFactor] using
        congrArg (fun z : ℂ => inner ℂ (g 0) (h j) * z)
          (ih (fun i => g i.succ) (eraseFactor h j))

section Modes

variable {ι : Type*} [DecidableEq ι]

def modeProduct {n : ℕ} (v : ι → Sector 1) (a : Fin n → ι) : Sector n :=
  creatorProduct n (fun i => v (a i))

def occupationCount {n : ℕ} (a : Fin n → ι) (k : ι) : ℕ :=
  Fintype.card {i : Fin n // a i = k}

private theorem matching_indicator {n : ℕ} (a b : Fin n → ι)
    (σ : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, if a i = b (σ i) then (1 : ℂ) else 0) =
      if b ∘ σ = a then (1 : ℂ) else 0 := by
  classical
  by_cases hs : b ∘ σ = a
  · have hi (i : Fin n) : a i = b (σ i) := (congrFun hs i).symm
    simp only [hi, if_true, Finset.prod_const_one]
    rw [if_pos hs]
  · have he : ∃ i, a i ≠ b (σ i) := by
      by_contra h
      push_neg at h
      exact hs (funext fun i => (h i).symm)
    obtain ⟨i, hi⟩ := he
    rw [if_neg hs]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem modeProduct_inner_eq_card {n : ℕ} (v : ι → Sector 1)
    (hv : Orthonormal ℂ v) (a b : Fin n → ι) :
    inner ℂ (modeProduct v a) (modeProduct v b) =
      (Fintype.card {σ : Equiv.Perm (Fin n) // b ∘ σ = a} : ℂ) := by
  classical
  rw [modeProduct, modeProduct, creatorProduct_inner_eq_permanent]
  simp only [Matrix.permanent, productGram]
  simp_rw [orthonormal_iff_ite.mp hv, matching_indicator]
  rw [Fintype.card_subtype]
  simp only [Finset.sum_boole]

theorem occupationCount_eq_of_perm {n : ℕ} (a b : Fin n → ι)
    (σ : Equiv.Perm (Fin n)) (hs : b ∘ σ = a) (k : ι) :
    occupationCount a k = occupationCount b k := by
  apply Fintype.card_congr
  exact
    { toFun := fun x => ⟨σ x.1, (congrFun hs x.1).trans x.2⟩
      invFun := fun y => ⟨σ.symm y.1, by
        calc
          a (σ.symm y.1) = b (σ (σ.symm y.1)) := (congrFun hs _).symm
          _ = b y.1 := by rw [σ.apply_symm_apply]
          _ = k := y.2⟩
      left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (σ.apply_symm_apply y.1) }

theorem modeProduct_inner_eq_zero_of_count_ne {n : ℕ}
    (v : ι → Sector 1) (hv : Orthonormal ℂ v) (a b : Fin n → ι)
    (k : ι) (hk : occupationCount a k ≠ occupationCount b k) :
    inner ℂ (modeProduct v a) (modeProduct v b) = 0 := by
  classical
  letI : IsEmpty {σ : Equiv.Perm (Fin n) // b ∘ σ = a} :=
    ⟨fun σ => hk (occupationCount_eq_of_perm a b σ.1 σ.2 k)⟩
  rw [modeProduct_inner_eq_card v hv]
  simp

variable [Fintype ι]

def occupationFactorial {n : ℕ} (a : Fin n → ι) : ℕ :=
  ∏ k : ι, (occupationCount a k).factorial

theorem occupationFactorial_pos {n : ℕ} (a : Fin n → ι) :
    0 < occupationFactorial a := by
  exact Finset.prod_pos fun k _ => Nat.factorial_pos _

theorem modeProduct_inner_self {n : ℕ} (v : ι → Sector 1)
    (hv : Orthonormal ℂ v) (a : Fin n → ι) :
    inner ℂ (modeProduct v a) (modeProduct v a) = (occupationFactorial a : ℂ) := by
  rw [modeProduct_inner_eq_card v hv, DomMulAct.stabilizer_card]
  rfl

theorem modeProduct_norm_sq {n : ℕ} (v : ι → Sector 1)
    (hv : Orthonormal ℂ v) (a : Fin n → ι) :
    ‖modeProduct v a‖ ^ 2 = (occupationFactorial a : ℝ) := by
  have h := congrArg Complex.re (modeProduct_inner_self v hv a)
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re, Complex.natCast_re] using h

theorem modeProduct_norm {n : ℕ} (v : ι → Sector 1)
    (hv : Orthonormal ℂ v) (a : Fin n → ι) :
    ‖modeProduct v a‖ = Real.sqrt (occupationFactorial a : ℝ) := by
  calc
    ‖modeProduct v a‖ = Real.sqrt (‖modeProduct v a‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (occupationFactorial a : ℝ) := by rw [modeProduct_norm_sq v hv]

def normalizedModeProduct {n : ℕ} (v : ι → Sector 1) (a : Fin n → ι) : Sector n :=
  ((‖modeProduct v a‖⁻¹ : ℝ) : ℂ) • modeProduct v a

theorem normalizedModeProduct_eq_factorial {n : ℕ} (v : ι → Sector 1)
    (hv : Orthonormal ℂ v) (a : Fin n → ι) :
    normalizedModeProduct v a =
      (((Real.sqrt (occupationFactorial a : ℝ))⁻¹ : ℝ) : ℂ) • modeProduct v a := by
  rw [normalizedModeProduct, modeProduct_norm v hv]

theorem normalizedModeProduct_norm {n : ℕ} (v : ι → Sector 1)
    (hv : Orthonormal ℂ v) (a : Fin n → ι) : ‖normalizedModeProduct v a‖ = 1 := by
  have hp : (0 : ℝ) < occupationFactorial a := by
    exact_mod_cast occupationFactorial_pos a
  have hn : ‖modeProduct v a‖ ≠ 0 := by
    have hs := modeProduct_norm_sq v hv a
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at hs
    linarith
  rw [normalizedModeProduct, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ hn]

theorem normalizedModeProduct_inner_eq_zero_of_count_ne {n : ℕ}
    (v : ι → Sector 1) (hv : Orthonormal ℂ v) (a b : Fin n → ι)
    (k : ι) (hk : occupationCount a k ≠ occupationCount b k) :
    inner ℂ (normalizedModeProduct v a) (normalizedModeProduct v b) = 0 := by
  rw [normalizedModeProduct, normalizedModeProduct, inner_smul_left,
    inner_smul_right, modeProduct_inner_eq_zero_of_count_ne v hv a b k hk,
    mul_zero, mul_zero]

theorem normalizedModeProducts_orthonormal {κ : Type*} {n : ℕ}
    (v : ι → Sector 1) (hv : Orthonormal ℂ v) (labels : κ → Fin n → ι)
    (hinj : Function.Injective (fun x => occupationCount (labels x))) :
    Orthonormal ℂ (fun x => normalizedModeProduct v (labels x)) := by
  classical
  constructor
  · intro x
    exact normalizedModeProduct_norm v hv (labels x)
  · intro x y hxy
    have hn : occupationCount (labels x) ≠ occupationCount (labels y) :=
      fun h => hxy (hinj h)
    have he : ∃ k, occupationCount (labels x) k ≠ occupationCount (labels y) k := by
      by_contra h
      push_neg at h
      exact hn (funext h)
    obtain ⟨k, hk⟩ := he
    exact normalizedModeProduct_inner_eq_zero_of_count_ne v hv _ _ k hk

def finiteModeLinear {κ : Type*} [Fintype κ] {n : ℕ}
    (v : ι → Sector 1) (labels : κ → Fin n → ι) :
    EuclideanSpace ℂ κ →ₗ[ℂ] Sector n where
  toFun c := ∑ x : κ, c x • normalizedModeProduct v (labels x)
  map_add' c d := by
    simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c d := by
    simp only [PiLp.smul_apply, smul_smul, Finset.smul_sum, smul_eq_mul, RingHom.id_apply]

def finiteModeEmbedding {κ : Type*} [Fintype κ] {n : ℕ}
    (v : ι → Sector 1) (hv : Orthonormal ℂ v) (labels : κ → Fin n → ι)
    (hinj : Function.Injective (fun x => occupationCount (labels x))) :
    EuclideanSpace ℂ κ →ₗᵢ[ℂ] Sector n :=
  (finiteModeLinear v labels).isometryOfInner (by
    classical
    intro c d
    have h := (normalizedModeProducts_orthonormal v hv labels hinj).inner_sum
      (fun x => c x) (fun x => d x) Finset.univ
    simpa only [finiteModeLinear, PiLp.inner_apply,
      RCLike.inner_apply'] using h)

@[simp] theorem finiteModeEmbedding_apply {κ : Type*} [Fintype κ] {n : ℕ}
    (v : ι → Sector 1) (hv : Orthonormal ℂ v) (labels : κ → Fin n → ι)
    (hinj : Function.Injective (fun x => occupationCount (labels x)))
    (c : EuclideanSpace ℂ κ) :
    finiteModeEmbedding v hv labels hinj c =
      ∑ x : κ, c x • normalizedModeProduct v (labels x) := rfl

theorem finiteModeEmbedding_norm {κ : Type*} [Fintype κ] {n : ℕ}
    (v : ι → Sector 1) (hv : Orthonormal ℂ v) (labels : κ → Fin n → ι)
    (hinj : Function.Injective (fun x => occupationCount (labels x)))
    (c : EuclideanSpace ℂ κ) :
    ‖finiteModeEmbedding v hv labels hinj c‖ = ‖c‖ :=
  (finiteModeEmbedding v hv labels hinj).norm_map c

end Modes
end
end RecognitionPhysics.Derivation.Foundation.NativePhotonCreatorProductGram

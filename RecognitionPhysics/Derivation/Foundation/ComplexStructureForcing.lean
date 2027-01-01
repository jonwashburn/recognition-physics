import Mathlib
import RecognitionPhysics.Derivation.Constants
import RecognitionPhysics.Derivation.Cost
import RecognitionPhysics.Derivation.Foundation.EightTick
import RecognitionPhysics.Spectral.DFT8

/-!
# Shifts and their Fourier modes

On eight complex coordinates, cyclic translation has an explicit
Fourier basis. The proofs relate the positive-phase convention here
to the negative-phase matrix in RecognitionPhysics.Spectral.DFT8.
Complex scalars and the eight-coordinate carrier are given.
-/

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace ComplexStructureForcing

open Complex EightTick

noncomputable section

abbrev Signal8 := Fin 8 → ℂ

def nextIdx (k : Fin 8) : Fin 8 :=
  ⟨(k.val + 1) % 8, Nat.mod_lt _ (by norm_num)⟩

def shift (f : Signal8) : Signal8 :=
  fun k => f (nextIdx k)

def shiftIter : ℕ → Signal8 → Signal8
  | 0 => id
  | n + 1 => shift ∘ shiftIter n

private lemma nextIdx_8 (k : Fin 8) :
    nextIdx (nextIdx (nextIdx (nextIdx
      (nextIdx (nextIdx (nextIdx (nextIdx k))))))) = k := by
  fin_cases k <;> decide

theorem shift_period_8 (f : Signal8) : shiftIter 8 f = f := by
  funext k
  simp only [shiftIter, Function.comp_apply, shift]
  exact congrArg f (nextIdx_8 k)

def ζ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / 8)

theorem ζ_primitive : IsPrimitiveRoot ζ 8 :=
  Complex.isPrimitiveRoot_exp 8 (by norm_num)

theorem ζ_pow_8 : ζ ^ 8 = 1 := ζ_primitive.pow_eq_one

def dftBasis (k : Fin 8) : Signal8 :=
  fun j => ζ ^ (k.val * j.val)

def eigenvalue (k : Fin 8) : ℂ := ζ ^ k.val

theorem eigenvalue_eq_phaseExp (k : Fin 8) :
    eigenvalue k = phaseExp k := by
  simp only [eigenvalue, ζ, phaseExp, EightTick.phase]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem ζ_sq_eq_I : ζ ^ 2 = Complex.I := by
  simp only [ζ]
  rw [← Complex.exp_nat_mul]
  have h : (2 : ℕ) * (2 * ↑Real.pi * Complex.I / 8 : ℂ) =
           ↑Real.pi / 2 * Complex.I := by push_cast; ring
  rw [h, Complex.exp_mul_I]
  simp

theorem eigenvalue_2_is_I :
    eigenvalue ⟨2, by norm_num⟩ = Complex.I := by
  simp only [eigenvalue]
  exact ζ_sq_eq_I

theorem ζ_pow6_eq_neg_I : ζ ^ 6 = -Complex.I := by
  have h2 : ζ ^ 2 = Complex.I := ζ_sq_eq_I
  calc ζ ^ 6 = (ζ ^ 2) ^ 3 := by ring
    _ = Complex.I ^ 3 := by rw [h2]
    _ = Complex.I ^ 2 * Complex.I := by ring
    _ = -1 * Complex.I := by rw [Complex.I_sq]
    _ = -Complex.I := by ring

theorem eigenvalue_6_is_neg_I :
    eigenvalue ⟨6, by norm_num⟩ = -Complex.I := by
  simp only [eigenvalue]
  exact ζ_pow6_eq_neg_I

theorem no_real_root_x2_plus_1 (x : ℝ) : 0 < x ^ 2 + 1 := by
  linarith [sq_nonneg x]

theorem x2_plus_1_no_real_root : ∀ x : ℝ, x ^ 2 + 1 ≠ 0 :=
  fun x => ne_of_gt (no_real_root_x2_plus_1 x)

theorem x2_plus_1_divides_x8_minus_1 (x : ℂ) (hx : x ^ 2 + 1 = 0) :
    x ^ 8 = 1 := by
  have h : x ^ 2 = -1 := add_eq_zero_iff_eq_neg.mp hx
  calc x ^ 8 = (x ^ 2) ^ 4 := by ring
    _ = (-1 : ℂ) ^ 4 := by rw [h]
    _ = 1 := by norm_num

theorem complexification_forced :
    (∃ k : Fin 8, eigenvalue k = Complex.I) ∧
    (∀ x : ℝ, x ^ 2 + 1 ≠ 0) := by
  exact ⟨⟨⟨2, by norm_num⟩, eigenvalue_2_is_I⟩, x2_plus_1_no_real_root⟩

def inner8 (f g : Signal8) : ℂ :=
  ∑ k : Fin 8, starRingEnd ℂ (f k) * g k

theorem inner8_conj_symm (f g : Signal8) :
    starRingEnd ℂ (inner8 f g) = inner8 g f := by
  simp only [inner8, map_sum, map_mul]
  congr 1; ext k
  simp only [starRingEnd_apply, star_star]
  ring

def dft8 (f : Signal8) : Signal8 :=
  fun k => (↑(1 / Real.sqrt 8) : ℂ) *
    ∑ j : Fin 8, f j * starRingEnd ℂ (ζ ^ (k.val * j.val))

def idft8 (g : Signal8) : Signal8 :=
  fun j => (↑(1 / Real.sqrt 8) : ℂ) *
    ∑ k : Fin 8, g k * ζ ^ (k.val * j.val)

private theorem star_ζ_eq_omega8 :
    starRingEnd ℂ ζ = RecognitionPhysics.Spectral.omega8 := by
  have harg :
      starRingEnd ℂ (2 * ↑Real.pi * Complex.I / 8 : ℂ) = -Complex.I * Real.pi / 4 := by
    apply Complex.ext <;> simp [Complex.star_def, div_eq_mul_inv] <;> ring
  calc
    starRingEnd ℂ ζ
        = Complex.exp (starRingEnd ℂ (2 * ↑Real.pi * Complex.I / 8 : ℂ)) := by
            unfold ζ
            rw [← Complex.exp_conj]
    _ = Complex.exp (-Complex.I * Real.pi / 4) := by rw [harg]
    _ = RecognitionPhysics.Spectral.omega8 := by rfl

private theorem star_ζ_pow_eq_omega8_pow (n : ℕ) :
    starRingEnd ℂ (ζ ^ n) = RecognitionPhysics.Spectral.omega8 ^ n := by
  rw [map_pow, star_ζ_eq_omega8]

private theorem dft8_eq_mulVec (f : Signal8) :
    dft8 f = Matrix.mulVec RecognitionPhysics.Spectral.dft8_matrix f := by
  funext k
  change (↑(1 / Real.sqrt 8) : ℂ) * ∑ j : Fin 8, f j * starRingEnd ℂ (ζ ^ (k.val * j.val)) =
    ∑ j : Fin 8, RecognitionPhysics.Spectral.dft8_entry k j * f j
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [star_ζ_pow_eq_omega8_pow]
  unfold RecognitionPhysics.Spectral.dft8_entry
  have hsqrt8_ne : (((Real.sqrt 8 : ℝ) : ℂ)) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  rw [div_eq_mul_inv]
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    (mul_comm (f j) (RecognitionPhysics.Spectral.omega8 ^ (k.val * j.val) / Real.sqrt 8))

theorem dft8_preserves_inner (f g : Signal8) :
    inner8 (dft8 f) (dft8 g) = inner8 f g := by
  rw [dft8_eq_mulVec, dft8_eq_mulVec]
  change dotProduct (star (Matrix.mulVec RecognitionPhysics.Spectral.dft8_matrix f))
      (Matrix.mulVec RecognitionPhysics.Spectral.dft8_matrix g) =
    dotProduct (star f) g
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    RecognitionPhysics.Spectral.dft8_unitary, Matrix.vecMul_one]

theorem dft8_preserves_norm (f : Signal8) :
    inner8 (dft8 f) (dft8 f) = inner8 f f :=
  dft8_preserves_inner f f

noncomputable def JcostC (z : ℂ) : ℝ :=
  Cost.Jcost ‖z‖

theorem jcost_phase_invariant (z : ℂ) (θ : ℝ) :
    JcostC z = JcostC (z * Complex.exp (↑θ * Complex.I)) := by
  simp only [JcostC]
  congr 1
  rw [norm_mul]
  have : ‖Complex.exp (↑θ * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [this, mul_one]

theorem jcost_modulus_only (r : ℝ) (hr : 0 < r) (θ : ℝ) :
    Cost.Jcost r = Cost.Jcost ‖(↑r : ℂ) * Complex.exp (↑θ * Complex.I)‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  congr 1
  simp [Complex.norm_real, abs_of_pos hr]

noncomputable def netSkew (f : Signal8) : ℝ :=
  ∑ k : Fin 8, Real.log ‖f k‖

noncomputable def totalModeCost (f : Signal8) : ℝ :=
  ∑ k : Fin 8, Cost.Jcost ‖f k‖

theorem mode_cost_phase_invariant (f : Signal8) (phases : Fin 8 → ℝ) :
    totalModeCost f =
    totalModeCost (fun k => f k * Complex.exp (↑(phases k) * Complex.I)) := by
  simp only [totalModeCost]
  congr 1; ext k; congr 1
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

structure EvolutionOp where
  evolve : Signal8 → Signal8

structure UnitaryEvolution extends EvolutionOp where
  preserves_inner : ∀ f g, inner8 (evolve f) (evolve g) = inner8 f g
  cost_nonincreasing : ∀ f, totalModeCost (evolve f) ≤ totalModeCost f

structure ComplexStructureCertificate where
  periodicity : ∀ f : Signal8, shiftIter 8 f = f
  has_imaginary_eigenvalue : eigenvalue ⟨2, by norm_num⟩ = Complex.I
  imaginary_not_real : ∀ x : ℝ, x ^ 2 + 1 ≠ 0
  dft_unitary : ∀ f g : Signal8, inner8 (dft8 f) (dft8 g) = inner8 f g
  cost_phase_invariant : ∀ (f : Signal8) (phases : Fin 8 → ℝ),
    totalModeCost f =
    totalModeCost (fun k => f k * Complex.exp (↑(phases k) * Complex.I))

theorem complex_structure_certificate : ComplexStructureCertificate :=
  { periodicity := shift_period_8
    has_imaginary_eigenvalue := eigenvalue_2_is_I
    imaginary_not_real := x2_plus_1_no_real_root
    dft_unitary := dft8_preserves_inner
    cost_phase_invariant := mode_cost_phase_invariant }

theorem cost_phase_duality (t : ℝ) :
    Real.cosh t - 1 = Cost.Jcost (Real.exp t) := by
  rw [Cost.Jcost_exp_cosh]

theorem hamiltonian_emergence (ε : ℝ) (hε : |ε| ≤ 1/2) :
    ∃ c : ℝ, Cost.Jcost (1 + ε) = ε ^ 2 / 2 + c * ε ^ 3 ∧ |c| ≤ 2 :=
  Cost.Jcost_one_plus_eps_quadratic ε hε

abbrev RealSignal8 := Fin 8 → ℝ

def realShift (f : RealSignal8) : RealSignal8 :=
  fun k => f (nextIdx k)

theorem realShift_iterate_8 (f : RealSignal8) :
    (fun g => realShift g)^[8] f = f := by
  funext k
  change realShift (realShift (realShift (realShift
    (realShift (realShift (realShift (realShift f))))))) k = f k
  simp only [realShift]
  exact congrArg f (nextIdx_8 k)

theorem realShift_isometry (f : RealSignal8) :
    (∑ k : Fin 8, (realShift f k) ^ 2) = ∑ k : Fin 8, (f k) ^ 2 := by
  simp [Fin.sum_univ_eight, realShift, nextIdx]
  ring

def realShiftLinear : Module.End ℝ RealSignal8 where
  toFun := realShift
  map_add' f g := by
    funext k
    simp [realShift]
  map_smul' c f := by
    funext k
    simp [realShift]

private lemma realShift_eigen_step (lam : ℝ) (v : RealSignal8)
    (h : realShift v = lam • v) (k : Fin 8) :
    v (nextIdx k) = lam * v k := by
  have hk := congrFun h k
  simpa [realShift, Pi.smul_apply, smul_eq_mul] using hk

private lemma realShift_eigen_step_eight (lam : ℝ) (v : RealSignal8)
    (h : realShift v = lam • v) (k : Fin 8) :
    v (nextIdx (nextIdx (nextIdx (nextIdx
      (nextIdx (nextIdx (nextIdx (nextIdx k)))))))) = lam ^ 8 * v k := by
  have hstep := realShift_eigen_step lam v h
  simp only [hstep]
  ring

theorem realShift_eigenvalue_sq_one (lam : ℝ) (v : RealSignal8)
    (hv : v ≠ 0) (h : realShift v = lam • v) :
    lam ^ 2 = 1 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra hnone
    have hz : ∀ k, ¬ v k ≠ 0 := not_exists.mp hnone
    apply hv
    funext k
    exact not_not.mp (hz k)
  have hcycle :
      v (nextIdx (nextIdx (nextIdx (nextIdx
        (nextIdx (nextIdx (nextIdx (nextIdx k)))))))) = v k := by
    exact congrArg v (nextIdx_8 k)
  have heig := realShift_eigen_step_eight lam v h k
  have hlam8_mul : lam ^ 8 * v k = 1 * v k := by
    rw [← heig, hcycle, one_mul]
  have hlam8 : lam ^ 8 = 1 := mul_right_cancel₀ hk hlam8_mul
  have hprod : (lam ^ 2 - 1) * (lam ^ 2 + 1) * (lam ^ 4 + 1) = 0 := by
    calc
      (lam ^ 2 - 1) * (lam ^ 2 + 1) * (lam ^ 4 + 1)
          = lam ^ 8 - 1 := by ring
      _ = 0 := by rw [hlam8, sub_self]
  have hplus2 : lam ^ 2 + 1 ≠ 0 := by
    nlinarith [sq_nonneg lam]
  have hplus4 : lam ^ 4 + 1 ≠ 0 := by
    nlinarith [sq_nonneg (lam ^ 2)]
  have hminus : lam ^ 2 - 1 = 0 := by
    rcases mul_eq_zero.mp hprod with hleft | hright
    · exact (mul_eq_zero.mp hleft).resolve_right hplus2
    · exact False.elim (hplus4 hright)
  exact sub_eq_zero.mp hminus

theorem realShift_eigenvector_two_periodic (lam : ℝ) (v : RealSignal8)
    (hv : v ≠ 0) (h : realShift v = lam • v) :
    ∀ k, v (nextIdx (nextIdx k)) = v k := by
  intro k
  have hstep := realShift_eigen_step lam v h
  have hsq := realShift_eigenvalue_sq_one lam v hv h
  calc
    v (nextIdx (nextIdx k)) = lam * v (nextIdx k) := hstep (nextIdx k)
    _ = lam * (lam * v k) := by rw [hstep k]
    _ = lam ^ 2 * v k := by ring
    _ = v k := by rw [hsq]; ring

theorem no_real_tick_eigenbasis :
    ¬ (∃ (b : Module.Basis (Fin 8) ℝ RealSignal8) (mu : Fin 8 → ℝ),
        ∀ k, realShift (b k) = mu k • b k) := by
  classical
  rintro ⟨b, mu, hb⟩
  let W : Submodule ℝ RealSignal8 :=
    { carrier := {v | v (2 : Fin 8) = v 0}
      zero_mem' := rfl
      add_mem' := by
        intro x y hx hy
        have hx' : x (2 : Fin 8) = x 0 := hx
        have hy' : y (2 : Fin 8) = y 0 := hy
        show x (2 : Fin 8) + y (2 : Fin 8) = x 0 + y 0
        rw [hx', hy']
      smul_mem' := by
        intro c x hx
        have hx' : x (2 : Fin 8) = x 0 := hx
        show c • x (2 : Fin 8) = c • x 0
        rw [hx'] }
  have hbW : Set.range (fun k => b k) ⊆ W := by
    rintro v ⟨k, rfl⟩
    have hper := realShift_eigenvector_two_periodic (mu k) (b k) (b.ne_zero k) (hb k) 0
    simpa [W, nextIdx] using hper
  have hspan_le : Submodule.span ℝ (Set.range fun k => b k) ≤ W :=
    Submodule.span_le.mpr hbW
  have htop_le : (⊤ : Submodule ℝ RealSignal8) ≤ W := by
    simpa [Module.Basis.span_eq] using hspan_le
  have hWtop : W = ⊤ := le_antisymm le_top htop_le
  let e0 : RealSignal8 := Pi.single (0 : Fin 8) (1 : ℝ)
  have he0_mem : e0 ∈ W := by
    rw [hWtop]
    trivial
  have he0_not_mem : e0 ∉ W := by
    intro he
    have h20 : (2 : Fin 8) ≠ 0 := by decide
    simpa [W, e0, h20] using he
  exact he0_not_mem he0_mem

def shiftLinear : Module.End ℂ Signal8 where
  toFun := shift
  map_add' f g := by
    funext k
    simp [shift]
  map_smul' c f := by
    funext k
    simp [shift]

private lemma ζ_pow_mod_8 (n : ℕ) : ζ ^ (n % 8) = ζ ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 8]
  rw [pow_add, pow_mul, ζ_pow_8, one_pow, one_mul]

private lemma ζ_pow_eq_of_mod_eq {m n : ℕ} (h : m % 8 = n % 8) :
    ζ ^ m = ζ ^ n := by
  rw [← ζ_pow_mod_8 m, ← ζ_pow_mod_8 n, h]

theorem dftBasis_is_tick_eigenvector (k : Fin 8) :
    shift (dftBasis k) = eigenvalue k • dftBasis k := by
  funext j
  simp only [shift, dftBasis, eigenvalue, nextIdx, Pi.smul_apply, smul_eq_mul]
  have hzk : (ζ ^ k.val) ^ 8 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, ζ_pow_8, one_pow]
  calc
    ζ ^ (k.val * ((j.val + 1) % 8))
        = (ζ ^ k.val) ^ ((j.val + 1) % 8) := by rw [← pow_mul]
    _ = (ζ ^ k.val) ^ ((j.val + 1) % 8 + 8 * ((j.val + 1) / 8)) := by
      rw [pow_add, pow_mul, hzk, one_pow, mul_one]
    _ = (ζ ^ k.val) ^ (j.val + 1) := by rw [Nat.mod_add_div]
    _ = ζ ^ (k.val * (j.val + 1)) := by rw [← pow_mul]
    _ = ζ ^ (k.val * j.val + k.val) := by rw [Nat.mul_succ]
    _ = ζ ^ k.val * ζ ^ (k.val * j.val) := by
      rw [pow_add]
      ring

private theorem eigenvalue_injective : Function.Injective eigenvalue := by
  intro k l h
  apply Fin.ext
  exact ζ_primitive.pow_inj k.isLt l.isLt (by simpa [eigenvalue] using h)

theorem dftBasis_linearIndependent : LinearIndependent ℂ dftBasis := by
  refine Module.End.eigenvectors_linearIndependent' shiftLinear eigenvalue eigenvalue_injective
    dftBasis ?_
  intro k
  rw [Module.End.hasEigenvector_iff]
  constructor
  · rw [Module.End.mem_eigenspace_iff]
    simpa [shiftLinear] using dftBasis_is_tick_eigenvector k
  · intro hzero
    have h0 := congrFun hzero (0 : Fin 8)
    simpa [dftBasis] using h0

noncomputable def dftTickBasis : Module.Basis (Fin 8) ℂ Signal8 :=
  basisOfLinearIndependentOfCardEqFinrank dftBasis_linearIndependent (by
    rw [Fintype.card_fin, Module.finrank_fin_fun])

theorem dftTickBasis_is_tick_eigenvector (k : Fin 8) :
    shift (dftTickBasis k) = eigenvalue k • dftTickBasis k := by
  simpa [dftTickBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
    using dftBasis_is_tick_eigenvector k

theorem spectral_completeness_boundary :
    (¬ ∃ (b : Module.Basis (Fin 8) ℝ RealSignal8) (mu : Fin 8 → ℝ),
        ∀ k, realShift (b k) = mu k • b k) ∧
    (∃ (b : Module.Basis (Fin 8) ℂ Signal8) (mu : Fin 8 → ℂ),
        ∀ k, shift (b k) = mu k • b k) := by
  exact ⟨no_real_tick_eigenbasis,
    ⟨dftTickBasis, eigenvalue, dftTickBasis_is_tick_eigenvector⟩⟩

end

end ComplexStructureForcing
end Foundation
end RecognitionPhysics.Derivation

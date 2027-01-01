import Mathlib
import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
import RecognitionPhysics.Derivation.Patterns

/-!
# Clifford generators on the cube

The representation and its injectivity are algebraic statements about
the given vector space and form.
-/

namespace RecognitionPhysics.Derivation
namespace Patterns
namespace HypercubeCliffordTower

open scoped BigOperators

def bitNat (b : Bool) : ℕ := if b then 1 else 0

def weight {n : ℕ} (p : Pattern n) : ℕ :=
  ∑ i : Fin n, bitNat (p i)

def belowIndex {n : ℕ} (i : Fin n) (j : Fin i.val) : Fin n :=
  ⟨j.val, lt_trans j.isLt i.isLt⟩

def prefixWeight {n : ℕ} (i : Fin n) (p : Pattern n) : ℕ :=
  ∑ j : Fin i.val, bitNat (p (belowIndex i j))

def jwCoeff {n : ℕ} (i : Fin n) (p : Pattern n) : ℤ :=
  (-1 : ℤ) ^ prefixWeight i p

def parityCoeff {n : ℕ} (p : Pattern n) : ℤ :=
  (-1 : ℤ) ^ weight p

def flipAt {n : ℕ} (i : Fin n) (p : Pattern n) : Pattern n :=
  fun j => if j = i then !(p j) else p j

structure SignedStep (n : ℕ) where
  sign : Pattern n → ℤ
  perm : Pattern n → Pattern n

def jwStep {n : ℕ} (i : Fin n) : SignedStep n where
  sign := jwCoeff i
  perm := flipAt i

def joinPattern {m n : ℕ} (a : Pattern m) (b : Pattern n) : Pattern (m + n) :=
  Fin.addCases a b

def leftPattern {m n : ℕ} (p : Pattern (m + n)) : Pattern m :=
  fun i => p (Fin.castAdd n i)

def rightPattern {m n : ℕ} (p : Pattern (m + n)) : Pattern n :=
  fun j => p (Fin.natAdd m j)

def leftAxis {m : ℕ} (n : ℕ) (i : Fin m) : Fin (m + n) :=
  Fin.castAdd n i

def rightAxis (m : ℕ) {n : ℕ} (j : Fin n) : Fin (m + n) :=
  Fin.natAdd m j

theorem natAdd_ne_castAdd {m n : ℕ} (j : Fin n) (i : Fin m) :
    Fin.natAdd m j ≠ Fin.castAdd n i := by
  intro h
  have hv := congrArg Fin.val h
  simp at hv
  omega

theorem castAdd_ne_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.castAdd n i ≠ Fin.natAdd m j :=
  Ne.symm (natAdd_ne_castAdd j i)

@[simp] theorem joinPattern_left {m n : ℕ} (a : Pattern m) (b : Pattern n)
    (i : Fin m) :
    joinPattern a b (Fin.castAdd n i) = a i := by
  simp [joinPattern]

@[simp] theorem joinPattern_right {m n : ℕ} (a : Pattern m) (b : Pattern n)
    (j : Fin n) :
    joinPattern a b (Fin.natAdd m j) = b j := by
  simp [joinPattern]

@[simp] theorem leftPattern_joinPattern {m n : ℕ} (a : Pattern m) (b : Pattern n) :
    leftPattern (joinPattern a b) = a := by
  funext i
  simp [leftPattern]

@[simp] theorem rightPattern_joinPattern {m n : ℕ} (a : Pattern m) (b : Pattern n) :
    rightPattern (joinPattern a b) = b := by
  funext j
  simp [rightPattern]

theorem joinPattern_parts {m n : ℕ} (p : Pattern (m + n)) :
    joinPattern (leftPattern p) (rightPattern p) = p := by
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro j
  · simp [joinPattern, leftPattern]
  · simp [joinPattern, rightPattern]

theorem flipAt_left_block {m n : ℕ} (i : Fin m)
    (a : Pattern m) (b : Pattern n) :
    flipAt (leftAxis n i) (joinPattern a b) =
      joinPattern (flipAt i a) b := by
  funext k
  refine Fin.addCases ?_ ?_ k <;> intro j
  · simp [flipAt, leftAxis, joinPattern]
  · simp [flipAt, leftAxis, joinPattern, natAdd_ne_castAdd]

theorem flipAt_right_block {m n : ℕ} (j : Fin n)
    (a : Pattern m) (b : Pattern n) :
    flipAt (rightAxis m j) (joinPattern a b) =
      joinPattern a (flipAt j b) := by
  funext k
  refine Fin.addCases ?_ ?_ k <;> intro i
  · simp [flipAt, rightAxis, joinPattern, castAdd_ne_natAdd]
  · simp [flipAt, rightAxis, joinPattern]

theorem prefixWeight_left_block {m n : ℕ} (i : Fin m)
    (a : Pattern m) (b : Pattern n) :
    prefixWeight (leftAxis n i) (joinPattern a b) = prefixWeight i a := by
  unfold prefixWeight leftAxis
  apply Fintype.sum_congr
  intro j
  change bitNat (joinPattern a b (Fin.castAdd n (belowIndex i j))) =
    bitNat (a (belowIndex i j))
  simp

theorem prefixWeight_right_block {m n : ℕ} (j : Fin n)
    (a : Pattern m) (b : Pattern n) :
    prefixWeight (rightAxis m j) (joinPattern a b) =
      weight a + prefixWeight j b := by
  unfold prefixWeight weight rightAxis
  change
    (∑ x : Fin (m + j.val),
      bitNat (joinPattern a b ⟨x.val, by omega⟩)) =
    (∑ i : Fin m, bitNat (a i)) +
      ∑ x : Fin j.val, bitNat (b ⟨x.val, by omega⟩)
  rw [Fin.sum_univ_add]
  congr 1
  · apply Fintype.sum_congr
    intro x
    change bitNat (joinPattern a b (Fin.castAdd n x)) = bitNat (a x)
    simp
  · apply Fintype.sum_congr
    intro x
    change
      bitNat (joinPattern a b (Fin.natAdd m (belowIndex j x))) =
        bitNat (b (belowIndex j x))
    simp

theorem jwStep_left_block {m n : ℕ} (i : Fin m)
    (a : Pattern m) (b : Pattern n) :
    ((jwStep (leftAxis n i)).sign (joinPattern a b),
      (jwStep (leftAxis n i)).perm (joinPattern a b)) =
    ((jwStep i).sign a, joinPattern ((jwStep i).perm a) b) := by
  apply Prod.ext
  · simp [jwStep, jwCoeff, prefixWeight_left_block]
  · exact flipAt_left_block i a b

theorem jwStep_right_block {m n : ℕ} (j : Fin n)
    (a : Pattern m) (b : Pattern n) :
    ((jwStep (rightAxis m j)).sign (joinPattern a b),
      (jwStep (rightAxis m j)).perm (joinPattern a b)) =
    (parityCoeff a * (jwStep j).sign b,
      joinPattern a ((jwStep j).perm b)) := by
  apply Prod.ext
  · simp [jwStep, jwCoeff, parityCoeff, prefixWeight_right_block, pow_add]
  · exact flipAt_right_block j a b

abbrev CubeSpinor (n : ℕ) := Pattern n → ℝ

noncomputable def jwOp {n : ℕ} (i : Fin n) : Module.End ℝ (CubeSpinor n) where
  toFun v p := (jwCoeff i p : ℝ) * v (flipAt i p)
  map_add' x y := by
    funext p
    simp only [Pi.add_apply]
    ring
  map_smul' c x := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

noncomputable def gammaOp (n : ℕ) : Module.End ℝ (CubeSpinor n) where
  toFun v p := (parityCoeff p : ℝ) * v p
  map_add' x y := by
    funext p
    simp only [Pi.add_apply]
    ring
  map_smul' c x := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

noncomputable def joinFunctionEquiv (m n : ℕ) :
    (Pattern n → CubeSpinor m) ≃ₗ[ℝ] CubeSpinor (m + n) where
  toFun f p := f (rightPattern p) (leftPattern p)
  invFun g b a := g (joinPattern a b)
  left_inv f := by
    funext b a
    simp
  right_inv g := by
    funext p
    change g (joinPattern (leftPattern p) (rightPattern p)) = g p
    rw [joinPattern_parts]
  map_add' f g := by
    funext p
    rfl
  map_smul' c f := by
    funext p
    rfl

noncomputable def tensorJoinEquiv (m n : ℕ) :
    TensorProduct ℝ (CubeSpinor m) (CubeSpinor n) ≃ₗ[ℝ] CubeSpinor (m + n) := by
  classical
  exact (TensorProduct.piScalarRight ℝ ℝ (CubeSpinor m) (Pattern n)).trans
    (joinFunctionEquiv m n)

@[simp] theorem tensorJoinEquiv_tmul_apply {m n : ℕ}
    (x : CubeSpinor m) (y : CubeSpinor n) (a : Pattern m) (b : Pattern n) :
    tensorJoinEquiv m n (x ⊗ₜ[ℝ] y) (joinPattern a b) = x a * y b := by
  classical
  simp only [tensorJoinEquiv, joinFunctionEquiv, LinearEquiv.trans_apply]
  rw [TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul]
  simp [smul_eq_mul, mul_comm]

theorem jwOp_left_tmul_apply {m n : ℕ} (i : Fin m)
    (x : CubeSpinor m) (y : CubeSpinor n)
    (a : Pattern m) (b : Pattern n) :
    jwOp (leftAxis n i) (tensorJoinEquiv m n (x ⊗ₜ[ℝ] y))
        (joinPattern a b) =
      tensorJoinEquiv m n ((jwOp i x) ⊗ₜ[ℝ] y) (joinPattern a b) := by
  simp [jwOp, tensorJoinEquiv_tmul_apply, prefixWeight_left_block,
    flipAt_left_block, jwCoeff]
  ring

theorem jwOp_right_tmul_apply {m n : ℕ} (j : Fin n)
    (x : CubeSpinor m) (y : CubeSpinor n)
    (a : Pattern m) (b : Pattern n) :
    jwOp (rightAxis m j) (tensorJoinEquiv m n (x ⊗ₜ[ℝ] y))
        (joinPattern a b) =
      tensorJoinEquiv m n ((gammaOp m x) ⊗ₜ[ℝ] (jwOp j y))
        (joinPattern a b) := by
  simp [jwOp, gammaOp, tensorJoinEquiv_tmul_apply,
    prefixWeight_right_block, flipAt_right_block, jwCoeff, parityCoeff,
    pow_add]
  ring

theorem jwOp_left_block {m n : ℕ} (i : Fin m) :
    (jwOp (leftAxis n i)).comp (tensorJoinEquiv m n).toLinearMap =
      (tensorJoinEquiv m n).toLinearMap.comp
        (TensorProduct.map (jwOp i) LinearMap.id) := by
  apply TensorProduct.ext
  ext x y p
  have h := jwOp_left_tmul_apply i x y (leftPattern p) (rightPattern p)
  rw [joinPattern_parts] at h
  simpa using h

theorem jwOp_right_block {m n : ℕ} (j : Fin n) :
    (jwOp (rightAxis m j)).comp (tensorJoinEquiv m n).toLinearMap =
      (tensorJoinEquiv m n).toLinearMap.comp
        (TensorProduct.map (gammaOp m) (jwOp j)) := by
  apply TensorProduct.ext
  ext x y p
  have h := jwOp_right_tmul_apply j x y (leftPattern p) (rightPattern p)
  rw [joinPattern_parts] at h
  simpa using h

theorem prefixWeight_flipAt_self {n : ℕ} (i : Fin n) (p : Pattern n) :
    prefixWeight i (flipAt i p) = prefixWeight i p := by
  unfold prefixWeight
  apply Fintype.sum_congr
  intro j
  have hne : belowIndex i j ≠ i := by
    intro h
    have hv := congrArg Fin.val h
    simp [belowIndex] at hv
    omega
  simp [flipAt, hne]

theorem flipAt_involutive {n : ℕ} (i : Fin n) (p : Pattern n) :
    flipAt i (flipAt i p) = p := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flipAt]
  · simp [flipAt, h]

theorem jwCoeff_square {n : ℕ} (i : Fin n) (p : Pattern n) :
    jwCoeff i p * jwCoeff i p = 1 := by
  simp only [jwCoeff]
  calc
    (-1 : ℤ) ^ prefixWeight i p * (-1 : ℤ) ^ prefixWeight i p =
        (-1 : ℤ) ^ (prefixWeight i p + prefixWeight i p) := by
          rw [pow_add]
    _ = (-1 : ℤ) ^ (2 * prefixWeight i p) := by
          congr 1
          omega
    _ = ((-1 : ℤ) ^ 2) ^ prefixWeight i p := by
          rw [pow_mul]
    _ = 1 := by norm_num

theorem jwOp_square {n : ℕ} (i : Fin n) :
    (jwOp i).comp (jwOp i) = LinearMap.id := by
  ext v p
  simp only [jwOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    LinearMap.id_apply]
  rw [show jwCoeff i (flipAt i p) = jwCoeff i p by
    simp [jwCoeff, prefixWeight_flipAt_self], flipAt_involutive, ← mul_assoc]
  have hs : (jwCoeff i p : ℝ) * (jwCoeff i p : ℝ) = 1 := by
    exact_mod_cast jwCoeff_square i p
  rw [hs, one_mul]

theorem parityCoeff_square {n : ℕ} (p : Pattern n) :
    parityCoeff p * parityCoeff p = 1 := by
  simp only [parityCoeff]
  calc
    (-1 : ℤ) ^ weight p * (-1 : ℤ) ^ weight p =
        (-1 : ℤ) ^ (weight p + weight p) := by rw [pow_add]
    _ = (-1 : ℤ) ^ (2 * weight p) := by
          congr 1
          omega
    _ = ((-1 : ℤ) ^ 2) ^ weight p := by rw [pow_mul]
    _ = 1 := by norm_num

theorem gammaOp_square (n : ℕ) :
    (gammaOp n).comp (gammaOp n) = LinearMap.id := by
  ext v p
  simp only [gammaOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    LinearMap.id_apply]
  rw [← mul_assoc]
  have hs : (parityCoeff p : ℝ) * (parityCoeff p : ℝ) = 1 := by
    exact_mod_cast parityCoeff_square p
  rw [hs, one_mul]

def bitSign (b : Bool) : ℤ := if b then -1 else 1

theorem bitSign_not (b : Bool) : bitSign (!b) = -bitSign b := by
  cases b <;> rfl

theorem parityCoeff_eq_prod {n : ℕ} (p : Pattern n) :
    parityCoeff p = ∏ i : Fin n, bitSign (p i) := by
  have h := Finset.prod_pow_eq_pow_sum (Finset.univ : Finset (Fin n))
    (fun i => bitNat (p i)) (-1 : ℤ)
  simpa [parityCoeff, weight, bitSign, bitNat] using h.symm

theorem jwCoeff_eq_prod {n : ℕ} (i : Fin n) (p : Pattern n) :
    jwCoeff i p = ∏ j : Fin i.val, bitSign (p (belowIndex i j)) := by
  have h := Finset.prod_pow_eq_pow_sum (Finset.univ : Finset (Fin i.val))
    (fun j => bitNat (p (belowIndex i j))) (-1 : ℤ)
  simpa [jwCoeff, prefixWeight, bitSign, bitNat] using h.symm

theorem prod_bitSign_flip {k : ℕ} (f : Fin k → Bool) (q : Fin k) :
    (∏ x : Fin k, bitSign (if x = q then !(f x) else f x)) =
      -(∏ x : Fin k, bitSign (f x)) := by
  classical
  let g : Fin k → ℤ := fun x => bitSign (if x = q then !(f x) else f x)
  let h : Fin k → ℤ := fun x => bitSign (f x)
  have hg := Finset.prod_eq_mul_prod_diff_singleton
    (s := Finset.univ) (i := q) (Finset.mem_univ q) g
  have hh := Finset.prod_eq_mul_prod_diff_singleton
    (s := Finset.univ) (i := q) (Finset.mem_univ q) h
  have hrest :
      ∏ x ∈ (Finset.univ : Finset (Fin k)) \ {q}, g x =
        ∏ x ∈ (Finset.univ : Finset (Fin k)) \ {q}, h x := by
    apply Finset.prod_congr rfl
    intro x hx
    have hne : x ≠ q := by simpa using hx
    simp [g, h, hne]
  rw [hg, hh, hrest]
  simp [g, h, bitSign_not]

theorem parityCoeff_flipAt {n : ℕ} (i : Fin n) (p : Pattern n) :
    parityCoeff (flipAt i p) = -parityCoeff p := by
  rw [parityCoeff_eq_prod, parityCoeff_eq_prod]
  simpa [flipAt] using prod_bitSign_flip p i

theorem jwCoeff_flipAt_of_lt {n : ℕ} {i j : Fin n}
    (hji : j.val < i.val) (p : Pattern n) :
    jwCoeff i (flipAt j p) = -jwCoeff i p := by
  classical
  let q : Fin i.val := ⟨j.val, hji⟩
  rw [jwCoeff_eq_prod, jwCoeff_eq_prod]
  have hfun :
      (fun x : Fin i.val => bitSign (flipAt j p (belowIndex i x))) =
      (fun x : Fin i.val =>
        bitSign (if x = q then !(p (belowIndex i x))
          else p (belowIndex i x))) := by
    funext x
    by_cases hx : x = q
    · subst x
      have heq : belowIndex i q = j := by
        apply Fin.ext
        rfl
      simp [flipAt, heq]
    · have hne : belowIndex i x ≠ j := by
        intro heq
        apply hx
        apply Fin.ext
        change x.val = q.val
        change x.val = j.val
        exact congrArg (fun z : Fin n => z.val) heq
      simp [flipAt, hx, hne]
  rw [hfun]
  exact prod_bitSign_flip (fun x => p (belowIndex i x)) q

theorem jwCoeff_flipAt_of_not_lt {n : ℕ} {i j : Fin n}
    (hji : ¬ j.val < i.val) (p : Pattern n) :
    jwCoeff i (flipAt j p) = jwCoeff i p := by
  rw [jwCoeff_eq_prod, jwCoeff_eq_prod]
  apply Fintype.prod_congr
  intro x
  have hne : belowIndex i x ≠ j := by
    intro heq
    apply hji
    have hv : x.val = j.val :=
      congrArg (fun z : Fin n => z.val) heq
    omega
  simp [flipAt, hne]

theorem flipAt_comm {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (p : Pattern n) :
    flipAt i (flipAt j p) = flipAt j (flipAt i p) := by
  funext k
  by_cases hki : k = i
  · subst k
    simp [flipAt, hij]
  · by_cases hkj : k = j
    · subst k
      simp [flipAt, Ne.symm hij]
    · simp [flipAt, hki, hkj]

theorem gammaOp_anticomm {n : ℕ} (i : Fin n) :
    (gammaOp n).comp (jwOp i) = -((jwOp i).comp (gammaOp n)) := by
  ext v p
  simp only [gammaOp, jwOp, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.comp_apply, LinearMap.neg_apply, Pi.neg_apply]
  rw [parityCoeff_flipAt]
  push_cast
  ring

theorem jwOp_anticomm {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (jwOp i).comp (jwOp j) = -((jwOp j).comp (jwOp i)) := by
  ext v p
  simp only [jwOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    LinearMap.neg_apply, Pi.neg_apply]
  have hv : i.val ≠ j.val := by
    intro h
    exact hij (Fin.ext h)
  by_cases hlt : i.val < j.val
  · rw [jwCoeff_flipAt_of_lt hlt,
      jwCoeff_flipAt_of_not_lt (by omega : ¬ j.val < i.val),
      flipAt_comm hij]
    push_cast
    ring
  · have hgt : j.val < i.val := by omega
    rw [jwCoeff_flipAt_of_not_lt (by omega : ¬ i.val < j.val),
      jwCoeff_flipAt_of_lt hgt, flipAt_comm hij]
    push_cast
    ring

theorem weightedSum_square
    {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Ring A] [Algebra ℝ A]
    (T : ι → A)
    (hsq : ∀ i, T i * T i = 1)
    (hanti : ∀ i j, i ≠ j → T i * T j = -(T j * T i))
    (c : ι → ℝ) :
    (∑ i, c i • T i) * (∑ i, c i • T i) =
      (∑ i, (c i) ^ 2) • (1 : A) := by
  classical
  suffices h : ∀ s : Finset ι,
      (∑ i ∈ s, c i • T i) * (∑ i ∈ s, c i • T i) =
        (∑ i ∈ s, (c i) ^ 2) • (1 : A) by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      let X : A := c a • T a
      let Y : A := ∑ i ∈ s, c i • T i
      have hXY : X * Y = -(Y * X) := by
        dsimp [X, Y]
        rw [Finset.mul_sum, Finset.sum_mul]
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        have hai : a ≠ i := by
          intro h
          subst i
          exact ha hi
        simp only [smul_mul_smul]
        rw [hanti a i hai]
        rw [mul_comm (c a) (c i)]
        simp
      calc
        (X + Y) * (X + Y) = X * X + X * Y + Y * X + Y * Y := by
          noncomm_ring
        _ = X * X + Y * Y := by
          rw [hXY]
          simp
        _ = (c a) ^ 2 • (1 : A) +
            (∑ i ∈ s, (c i) ^ 2) • (1 : A) := by
          rw [ih]
          simp [X, hsq, smul_smul, pow_two]
        _ = ((c a) ^ 2 + ∑ i ∈ s, (c i) ^ 2) • (1 : A) := by
          rw [add_smul]

noncomputable def cubeQ (n : ℕ) : QuadraticForm ℝ (Fin n → ℝ) :=
  ∑ i : Fin n, QuadraticMap.sq.comp (LinearMap.proj i)

abbrev CubeClifford (n : ℕ) := CliffordAlgebra (cubeQ n)

@[simp] theorem cubeQ_apply (n : ℕ) (v : Fin n → ℝ) :
    cubeQ n v = ∑ i : Fin n, (v i) ^ 2 := by
  simp [cubeQ, pow_two]

theorem jwOp_mul_self {n : ℕ} (i : Fin n) :
    jwOp i * jwOp i = 1 :=
  jwOp_square i

theorem jwOp_mul_anticomm {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    jwOp i * jwOp j = -(jwOp j * jwOp i) :=
  jwOp_anticomm hij

noncomputable def jwGeneratorMap (n : ℕ) :
    (Fin n → ℝ) →ₗ[ℝ] Module.End ℝ (CubeSpinor n) where
  toFun v := ∑ i : Fin n, v i • jwOp i
  map_add' v w := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [mul_smul]

theorem jwGeneratorMap_square (n : ℕ) (v : Fin n → ℝ) :
    jwGeneratorMap n v * jwGeneratorMap n v =
      algebraMap ℝ (Module.End ℝ (CubeSpinor n)) (cubeQ n v) := by
  change
    (∑ i : Fin n, v i • jwOp i) * (∑ i : Fin n, v i • jwOp i) =
      algebraMap ℝ (Module.End ℝ (CubeSpinor n)) (cubeQ n v)
  rw [weightedSum_square (jwOp : Fin n → Module.End ℝ (CubeSpinor n))
    jwOp_mul_self (fun i j hij => jwOp_mul_anticomm hij) v]
  rw [cubeQ_apply, Algebra.smul_def, mul_one]

noncomputable def jwCliffordRep (n : ℕ) :
    CubeClifford n →ₐ[ℝ] Module.End ℝ (CubeSpinor n) :=
  CliffordAlgebra.lift (cubeQ n) ⟨jwGeneratorMap n, jwGeneratorMap_square n⟩

@[simp] theorem jwCliffordRep_generator (n : ℕ) (v : Fin n → ℝ) :
    jwCliffordRep n (CliffordAlgebra.ι (cubeQ n) v) = jwGeneratorMap n v := by
  exact CliffordAlgebra.lift_ι_apply _ _ v

noncomputable def axisVector {n : ℕ} (i : Fin n) : Fin n → ℝ :=
  Pi.single i 1

@[simp] theorem jwGeneratorMap_axis {n : ℕ} (i : Fin n) :
    jwGeneratorMap n (axisVector i) = jwOp i := by
  classical
  simp [jwGeneratorMap, axisVector]

@[simp] theorem jwCliffordRep_axis {n : ℕ} (i : Fin n) :
    jwCliffordRep n (CliffordAlgebra.ι (cubeQ n) (axisVector i)) = jwOp i := by
  rw [jwCliffordRep_generator, jwGeneratorMap_axis]

noncomputable def splitLinearEquiv (m n : ℕ) :
    (Fin (m + n) → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) × (Fin n → ℝ) where
  toFun v :=
    (fun i => v (Fin.castAdd n i), fun j => v (Fin.natAdd m j))
  invFun v := Fin.addCases v.1 v.2
  left_inv v := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  right_inv v := by
    ext i <;> simp
  map_add' x y := by
    ext i <;> rfl
  map_smul' c x := by
    ext i <;> rfl

noncomputable def splitIsometry (m n : ℕ) :
    (cubeQ (m + n)).IsometryEquiv ((cubeQ m).prod (cubeQ n)) where
  toLinearEquiv := splitLinearEquiv m n
  map_app' v := by
    simp [cubeQ, splitLinearEquiv, Fin.sum_univ_add]

noncomputable def cubeCliffordGradedProductEquiv (m n : ℕ) :=
  (CliffordAlgebra.equivOfIsometry (splitIsometry m n)).trans
    (CliffordAlgebra.prodEquiv (cubeQ m) (cubeQ n))

theorem cubeCliffordGradedProductEquiv_injective (m n : ℕ) :
    Function.Injective (cubeCliffordGradedProductEquiv m n) :=
  (cubeCliffordGradedProductEquiv m n).injective

theorem cubeQ_one_generator :
    cubeQ 1 (fun _ => (1 : ℝ)) = 1 := by
  simp [cubeQ]

def emptyPattern (n : ℕ) : Pattern n := fun _ => false

@[simp] theorem emptyPattern_apply (n : ℕ) (i : Fin n) : emptyPattern n i = false := rfl

instance instDecidableEqPattern {n : ℕ} : DecidableEq (Pattern n) :=
  inferInstanceAs (DecidableEq (Fin n → Bool))

def cubeBasis {n : ℕ} (p : Pattern n) : CubeSpinor n :=
  fun q => if q = p then 1 else 0

@[simp] theorem cubeBasis_apply {n : ℕ} (p q : Pattern n) :
    cubeBasis p q = if q = p then 1 else 0 := rfl

theorem jwCoeff_ne_zero_real {n : ℕ} (i : Fin n) (p : Pattern n) :
    (jwCoeff i p : ℝ) ≠ 0 := by
  rw [jwCoeff, Int.cast_ne_zero]
  exact pow_ne_zero _ (by norm_num)

theorem jwOp_single {n : ℕ} (i : Fin n) (p : Pattern n) :
    jwOp i (cubeBasis p) = (jwCoeff i p : ℝ) • cubeBasis (flipAt i p) := by
  funext q
  simp only [jwOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, cubeBasis_apply,
    smul_eq_mul]
  by_cases h : q = flipAt i p
  · subst h
    simp [flipAt_involutive, jwCoeff, prefixWeight_flipAt_self]
  · have h' : flipAt i q ≠ p := by
      intro hh
      apply h
      have hq := congrArg (flipAt i) hh
      rw [flipAt_involutive] at hq
      exact hq
    simp [h, h']

def flipList {n : ℕ} (l : List (Fin n)) (p : Pattern n) : Pattern n :=
  l.foldr (fun i q => flipAt i q) p

@[simp] theorem flipList_nil {n : ℕ} (p : Pattern n) : flipList [] p = p := rfl

@[simp] theorem flipList_cons {n : ℕ} (i : Fin n) (l : List (Fin n)) (p : Pattern n) :
    flipList (i :: l) p = flipAt i (flipList l p) := rfl

noncomputable def jwListOp {n : ℕ} (l : List (Fin n)) : Module.End ℝ (CubeSpinor n) :=
  (l.map jwOp).prod

@[simp] theorem jwListOp_nil {n : ℕ} :
    jwListOp ([] : List (Fin n)) = 1 := rfl

@[simp] theorem jwListOp_cons {n : ℕ} (i : Fin n) (l : List (Fin n)) :
    jwListOp (i :: l) = jwOp i * jwListOp l := by
  simp [jwListOp]

theorem jwListOp_single {n : ℕ} (l : List (Fin n)) (p : Pattern n) :
    ∃ ε : ℝ, ε ≠ 0 ∧ jwListOp l (cubeBasis p) = ε • cubeBasis (flipList l p) := by
  induction l generalizing p with
  | nil => exact ⟨1, one_ne_zero, by simp⟩
  | cons i rest ih =>
      obtain ⟨ε', hε', h⟩ := ih p
      refine ⟨ε' * jwCoeff i (flipList rest p),
        mul_ne_zero hε' (jwCoeff_ne_zero_real _ _), ?_⟩
      calc jwListOp (i :: rest) (cubeBasis p)
          = jwOp i (jwListOp rest (cubeBasis p)) := by
              rw [jwListOp_cons, Module.End.mul_apply]
        _ = jwOp i (ε' • cubeBasis (flipList rest p)) := by rw [h]
        _ = ε' • jwOp i (cubeBasis (flipList rest p)) := by rw [map_smul]
        _ = ε' • (jwCoeff i (flipList rest p) : ℝ) •
              cubeBasis (flipAt i (flipList rest p)) := by rw [jwOp_single]
        _ = (ε' * jwCoeff i (flipList rest p)) •
              cubeBasis (flipList (i :: rest) p) := by
              rw [mul_smul, flipList_cons]

noncomputable def evalEmpty (n : ℕ) : Module.End ℝ (CubeSpinor n) →ₗ[ℝ] CubeSpinor n where
  toFun A := A (cubeBasis (emptyPattern n))
  map_add' := fun A B => rfl
  map_smul' := fun A r => rfl

def patternOf {n : ℕ} (I : Finset (Fin n)) : Pattern n := fun i => decide (i ∈ I)

theorem patternOf_injective {n : ℕ} : Function.Injective (@patternOf n) := by
  intro I J h
  ext i
  have hi := congrFun h i
  exact decide_eq_decide.mp hi

theorem flipList_nodup_empty {n : ℕ} (l : List (Fin n)) (hl : l.Nodup) :
    flipList l (emptyPattern n) = patternOf (l.toFinset) := by
  induction l with
  | nil => funext i; simp [flipList, patternOf, emptyPattern]
  | cons a rest ih =>
      have hr : rest.Nodup := (List.nodup_cons.mp hl).2
      have ha : a ∉ rest := (List.nodup_cons.mp hl).1
      funext i
      rw [flipList_cons, ih hr, List.toFinset_cons]
      by_cases hi : i = a
      · subst hi
        simp [flipAt, patternOf, ha, List.mem_toFinset]
      · simp [flipAt, patternOf, hi, List.mem_toFinset, Finset.mem_insert]

theorem evalEmpty_jwListOp {n : ℕ} (l : List (Fin n)) (hl : l.Nodup) :
    ∃ ε : ℝ, ε ≠ 0 ∧
      evalEmpty n (jwListOp l) = ε • cubeBasis (patternOf l.toFinset) := by
  obtain ⟨ε, hε, h⟩ := jwListOp_single l (emptyPattern n)
  rw [flipList_nodup_empty l hl] at h
  exact ⟨ε, hε, h⟩

noncomputable def axisOp {n : ℕ} (I : Finset (Fin n)) : Module.End ℝ (CubeSpinor n) :=
  jwListOp (I.sort (· ≤ ·))

theorem evalEmpty_axisOp {n : ℕ} (I : Finset (Fin n)) :
    ∃ ε : ℝ, ε ≠ 0 ∧ evalEmpty n (axisOp I) = ε • cubeBasis (patternOf I) := by
  have hl := I.sort_nodup (· ≤ ·)
  have hs := I.sort_toFinset (· ≤ ·)
  obtain ⟨ε, hε, h⟩ := evalEmpty_jwListOp (I.sort (· ≤ ·)) hl
  rw [hs] at h
  exact ⟨ε, hε, h⟩

theorem cubeBasis_linearIndependent {n : ℕ} :
    LinearIndependent ℝ (@cubeBasis n) := by
  classical
  have h : (@cubeBasis n) = ⇑(Pi.basisFun ℝ (Pattern n)) := by
    funext p
    rw [Pi.basisFun_apply]
    funext q
    simp [cubeBasis, Pi.single_apply]
  rw [h]
  exact (Pi.basisFun ℝ (Pattern n)).linearIndependent

theorem axisOp_linearIndependent {n : ℕ} :
    LinearIndependent ℝ (@axisOp n) := by
  classical
  choose ε hε h using @evalEmpty_axisOp n
  have hbase : LinearIndependent ℝ (fun I : Finset (Fin n) => cubeBasis (patternOf I)) :=
    cubeBasis_linearIndependent.comp patternOf patternOf_injective
  have hscale : LinearIndependent ℝ
      (fun I : Finset (Fin n) => (ε I) • cubeBasis (patternOf I)) := by
    have hunit : LinearIndependent ℝ
        (fun I : Finset (Fin n) => (Units.mk0 (ε I) (hε I) : ℝ) • cubeBasis (patternOf I)) :=
      hbase.units_smul (fun I => Units.mk0 (ε I) (hε I))
    simpa using hunit
  have heq : (fun I : Finset (Fin n) => (ε I) • cubeBasis (patternOf I)) =
      (evalEmpty n) ∘ axisOp := by
    funext I
    exact (h I).symm
  rw [heq] at hscale
  exact LinearIndependent.of_comp (evalEmpty n) hscale

noncomputable def genVec (n : ℕ) (i : Fin n) : CubeClifford n :=
  CliffordAlgebra.ι (cubeQ n) (axisVector i)

theorem cubeQ_axisVector {n : ℕ} (i : Fin n) : cubeQ n (axisVector i) = 1 := by
  rw [cubeQ_apply]
  simp [axisVector, Pi.single_apply, Finset.sum_ite_eq']

theorem genVec_sq (n : ℕ) (i : Fin n) : genVec n i * genVec n i = 1 := by
  rw [genVec, CliffordAlgebra.ι_sq_scalar, cubeQ_axisVector]
  exact map_one _

theorem cubeQ_isOrtho_axisVector {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (cubeQ n).IsOrtho (axisVector i) (axisVector j) := by
  rw [QuadraticMap.isOrtho_def, cubeQ_apply, cubeQ_apply, cubeQ_apply,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hik : axisVector i k = if k = i then (1:ℝ) else 0 := by
    simp [axisVector, Pi.single_apply]
  have hjk : axisVector j k = if k = j then (1:ℝ) else 0 := by
    simp [axisVector, Pi.single_apply]
  rw [Pi.add_apply, hik, hjk]
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hij, hij.symm]
    · simp [hki, hkj]

theorem genVec_anticomm {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    genVec n i * genVec n j = -(genVec n j * genVec n i) :=
  CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (cubeQ_isOrtho_axisVector hij)

noncomputable def mList (n : ℕ) (l : List (Fin n)) : CubeClifford n :=
  (l.map (genVec n)).prod

@[simp] theorem mList_nil (n : ℕ) : mList n ([] : List (Fin n)) = 1 := rfl

@[simp] theorem mList_cons (n : ℕ) (a : Fin n) (l : List (Fin n)) :
    mList n (a :: l) = genVec n a * mList n l := by
  simp [mList]

noncomputable def mono (n : ℕ) (I : Finset (Fin n)) : CubeClifford n :=
  mList n (I.sort (· ≤ ·))

theorem mList_eq_mono_of_sorted {n : ℕ} {l : List (Fin n)}
    (hs : l.Sorted (· ≤ ·)) (hn : l.Nodup) :
    mList n l = mono n l.toFinset := by
  have h : (l.toFinset).sort (· ≤ ·) = l := (List.toFinset_sort _ hn).mpr hs
  rw [mono, h]

theorem genVec_mul_mList_insert {n : ℕ} (i : Fin n) :
    ∀ (l : List (Fin n)), l.Sorted (· ≤ ·) → l.Nodup → i ∉ l →
      ∃ ε : ℝ, genVec n i * mList n l = ε • mList n (l.orderedInsert (· ≤ ·) i) := by
  intro l
  induction l with
  | nil =>
      intro _ _ _
      exact ⟨1, by simp [mList_nil, mList_cons, List.orderedInsert_nil]⟩
  | cons j l' ih =>
      intro hs hn hi
      have hs' : l'.Sorted (· ≤ ·) := (List.pairwise_cons.mp hs).2
      have hn' : l'.Nodup := hn.of_cons
      have hi' : i ∉ l' := fun h => hi (List.mem_cons_of_mem _ h)
      have hij : i ≠ j := by
        rintro rfl
        exact hi List.mem_cons_self
      obtain ⟨ε', hε'⟩ := ih hs' hn' hi'
      by_cases hle : i ≤ j
      · refine ⟨1, ?_⟩
        rw [List.orderedInsert_cons_of_le (· ≤ ·) l' hle, one_smul]
        simp only [mList_cons]
      · refine ⟨-ε', ?_⟩
        rw [mList_cons, List.orderedInsert_of_not_le (· ≤ ·) l' hle, mList_cons,
          ← mul_assoc, genVec_anticomm hij, neg_mul, mul_assoc, hε', mul_smul_comm,
          ← neg_smul]

theorem genVec_mul_mList_erase {n : ℕ} (i : Fin n) :
    ∀ (l : List (Fin n)), l.Sorted (· ≤ ·) → l.Nodup → i ∈ l →
      ∃ ε : ℝ, genVec n i * mList n l = ε • mList n (l.erase i) := by
  intro l
  induction l with
  | nil =>
      intro _ _ hi
      exact absurd hi List.not_mem_nil
  | cons j l' ih =>
      intro hs hn hi
      have hs' : l'.Sorted (· ≤ ·) := (List.pairwise_cons.mp hs).2
      have hn' : l'.Nodup := hn.of_cons
      by_cases hij : i = j
      · subst hij
        refine ⟨1, ?_⟩
        rw [List.erase_cons_head, one_smul, mList_cons, ← mul_assoc, genVec_sq, one_mul]
      · have hi' : i ∈ l' := (List.mem_cons.mp hi).resolve_left hij
        obtain ⟨ε', hε'⟩ := ih hs' hn' hi'
        refine ⟨-ε', ?_⟩
        rw [mList_cons, List.erase_cons_tail (not_beq_of_ne (Ne.symm hij)), mList_cons,
          ← mul_assoc, genVec_anticomm hij, neg_mul, mul_assoc, hε', mul_smul_comm,
          ← neg_smul]

theorem jwCliffordRep_genVec (n : ℕ) (i : Fin n) :
    jwCliffordRep n (genVec n i) = jwOp i := by
  rw [genVec, jwCliffordRep_generator]
  simp [jwGeneratorMap, axisVector, Pi.single_apply]

theorem jwCliffordRep_mList (n : ℕ) (l : List (Fin n)) :
    jwCliffordRep n (mList n l) = jwListOp l := by
  induction l with
  | nil => simp [mList_nil, jwListOp_nil]
  | cons a rest ih =>
      rw [mList_cons, map_mul, jwCliffordRep_genVec, ih, jwListOp_cons]

theorem jwCliffordRep_mono (n : ℕ) (I : Finset (Fin n)) :
    jwCliffordRep n (mono n I) = axisOp I := by
  rw [mono, axisOp, jwCliffordRep_mList]

theorem mono_empty (n : ℕ) : mono n ∅ = 1 := by
  rw [mono, Finset.sort_empty, mList_nil]

theorem mono_singleton (n : ℕ) (i : Fin n) : mono n {i} = genVec n i := by
  rw [mono, Finset.sort_singleton, mList_cons, mList_nil, mul_one]

theorem eq_sum_smul_axisVector {n : ℕ} (v : Fin n → ℝ) :
    v = ∑ i : Fin n, v i • axisVector i := by
  funext j
  simp [axisVector, Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]

theorem ι_eq_sum_genVec {n : ℕ} (v : Fin n → ℝ) :
    CliffordAlgebra.ι (cubeQ n) v = ∑ i : Fin n, v i • genVec n i := by
  conv_lhs => rw [eq_sum_smul_axisVector v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  rfl

theorem pairwise_erase {n : ℕ} {l : List (Fin n)} (hs : l.Pairwise (· ≤ ·)) (i : Fin n) :
    (l.erase i).Pairwise (· ≤ ·) :=
  List.Pairwise.sublist List.erase_sublist hs

theorem nodup_orderedInsert {n : ℕ} {l : List (Fin n)} (hn : l.Nodup) {i : Fin n}
    (hi : i ∉ l) : (l.orderedInsert (· ≤ ·) i).Nodup :=
  (List.perm_orderedInsert (· ≤ ·) i l).nodup_iff.mpr (List.nodup_cons.mpr ⟨hi, hn⟩)

theorem genVec_mul_mono_mem_span {n : ℕ} (i : Fin n) (K : Finset (Fin n)) :
    genVec n i * mono n K ∈ Submodule.span ℝ (Set.range (mono n)) := by
  have hs : (K.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort K (· ≤ ·)
  have hn : (K.sort (· ≤ ·)).Nodup := Finset.sort_nodup K (· ≤ ·)
  by_cases hi : i ∈ K
  · have hil : i ∈ K.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hi
    obtain ⟨ε, hε⟩ := genVec_mul_mList_erase i (K.sort (· ≤ ·)) hs hn hil
    have e1 : genVec n i * mono n K = ε • mList n ((K.sort (· ≤ ·)).erase i) := hε
    rw [e1, mList_eq_mono_of_sorted (pairwise_erase hs i) (hn.erase i)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · have hil : i ∉ K.sort (· ≤ ·) := fun h => hi ((Finset.mem_sort (· ≤ ·)).mp h)
    obtain ⟨ε, hε⟩ := genVec_mul_mList_insert i (K.sort (· ≤ ·)) hs hn hil
    have e1 : genVec n i * mono n K =
        ε • mList n ((K.sort (· ≤ ·)).orderedInsert (· ≤ ·) i) := hε
    rw [e1, mList_eq_mono_of_sorted (List.Pairwise.orderedInsert i _ hs)
      (nodup_orderedInsert hn hil)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem genVec_mul_mem_span_range_mono {n : ℕ} (i : Fin n) {x : CubeClifford n}
    (hx : x ∈ Submodule.span ℝ (Set.range (mono n))) :
    genVec n i * x ∈ Submodule.span ℝ (Set.range (mono n)) := by
  refine Submodule.span_induction
    (p := fun y _ => genVec n i * y ∈ Submodule.span ℝ (Set.range (mono n)))
    ?_ ?_ ?_ ?_ hx
  · intro y hy
    obtain ⟨K, rfl⟩ := hy
    exact genVec_mul_mono_mem_span i K
  · show genVec n i * (0 : CubeClifford n) ∈ _
    rw [mul_zero]
    exact Submodule.zero_mem _
  · intro a b _ _ iha ihb
    show genVec n i * (a + b) ∈ _
    rw [mul_add]
    exact Submodule.add_mem _ iha ihb
  · intro r a _ iha
    show genVec n i * (r • a) ∈ _
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ iha

theorem mul_mem_span_range_mono {n : ℕ} (a : CubeClifford n) :
    ∀ x ∈ Submodule.span ℝ (Set.range (mono n)),
      a * x ∈ Submodule.span ℝ (Set.range (mono n)) := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r =>
      intro x hx
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ _ hx
  | ι v =>
      intro x hx
      rw [ι_eq_sum_genVec, Finset.sum_mul]
      apply Submodule.sum_mem
      intro i _
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ _ (genVec_mul_mem_span_range_mono i hx)
  | mul a b iha ihb =>
      intro x hx
      rw [mul_assoc]
      exact iha _ (ihb _ hx)
  | add a b iha ihb =>
      intro x hx
      rw [add_mul]
      exact Submodule.add_mem _ (iha _ hx) (ihb _ hx)

theorem span_range_mono (n : ℕ) :
    Submodule.span ℝ (Set.range (mono n)) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro y
  have h1 : (1 : CubeClifford n) ∈ Submodule.span ℝ (Set.range (mono n)) := by
    rw [← mono_empty n]
    exact Submodule.subset_span ⟨∅, rfl⟩
  have h := mul_mem_span_range_mono y 1 h1
  rwa [mul_one] at h

theorem jwCliffordRep_injective (n : ℕ) : Function.Injective (jwCliffordRep n) := by
  have hmap : ∀ I : Finset (Fin n), jwCliffordRep n (mono n I) = axisOp I :=
    jwCliffordRep_mono n
  have hspan := span_range_mono n
  have hindep := axisOp_linearIndependent (n := n)
  suffices hker : LinearMap.ker (jwCliffordRep n).toLinearMap = ⊥ from
    LinearMap.ker_eq_bot.mp hker
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  rw [LinearMap.mem_ker] at hx
  have hxtop : x ∈ Submodule.span ℝ (Set.range (mono n)) := by
    rw [hspan]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hxtop
  rw [← Finsupp.linearCombination_apply] at hc
  have hcomp : (jwCliffordRep n).toLinearMap ∘ (mono n) = axisOp (n := n) := by
    funext I
    rw [Function.comp_apply, AlgHom.toLinearMap_apply, hmap I]
  have hstep : (jwCliffordRep n).toLinearMap (Finsupp.linearCombination ℝ (mono n) c)
      = Finsupp.linearCombination ℝ (axisOp (n := n)) c := by
    rw [LinearMap.map_finsupp_linearCombination, hcomp]
  rw [← hc] at hx
  rw [hstep] at hx
  have hc0 : c = 0 := linearIndependent_iff.mp hindep c hx
  rw [← hc, hc0]
  exact map_zero _

end HypercubeCliffordTower
end Patterns
end RecognitionPhysics.Derivation

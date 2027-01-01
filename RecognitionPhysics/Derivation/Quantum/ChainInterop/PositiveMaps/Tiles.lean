import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.TilesVectors

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def tileWeight (k : Fin 5) : ℂ := if k = 4 then 1 / 9 else 1 / 2

def tilesComplement : Bipartite (Fin 3) (Fin 3) :=
  1 - ∑ k : Fin 5, tileWeight k • pure (tileProduct k)

def tilesDensity : Bipartite (Fin 3) (Fin 3) := (1 / 4 : ℝ) • tilesComplement

def tilesGroup (p : Fin 3 × Fin 3) : Fin 5 :=
  if p.1.val = 0 then (if p.2.val = 2 then 1 else 0) else
  if p.1.val = 1 then (if p.2.val = 0 then 3 else if p.2.val = 1 then 4 else 1) else
    (if p.2.val = 0 then 3 else 2)

theorem tilesComplement_entry (p q : Fin 3 × Fin 3) :
    tilesComplement p q =
      (if tilesGroup p = tilesGroup q then
        (if tilesGroup p = 4 then 1 else 1 / 2 : ℂ) else 0) - 1 / 9 := by
  rcases p with ⟨i,j⟩
  rcases q with ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Fin.ext_iff, tilesComplement, tilesGroup, tileWeight, tileProduct,
      tilesA, tilesB, pure, productVector, Matrix.vecMulVec_apply,
      Matrix.one_apply, Matrix.sum_apply, Fin.sum_univ_succ]

theorem tilesComplement_gram : tilesComplementᴴ * tilesComplement = tilesComplement := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l
  all_goals
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_succ]
    norm_num [Fin.ext_iff, tilesComplement_entry, tilesGroup]

theorem tilesDensity_PPT : PPT tilesDensity := by
  have hp : tilesComplement.PosSemidef := by
    rw [← tilesComplement_gram]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hρ : tilesDensity.PosSemidef := hp.smul (by norm_num : (0 : ℝ) ≤ 1 / 4)
  refine ⟨hρ, ?_⟩
  have he : partialTranspose tilesDensity = tilesDensity := by
    ext ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [Fin.ext_iff, partialTranspose, tilesDensity, tilesComplement_entry, tilesGroup]
  rw [he]
  exact hρ

theorem tilesDensity_trace : Matrix.trace tilesDensity = 1 := by
  simp only [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_succ]
  norm_num [Fin.ext_iff, tilesDensity, tilesComplement_entry, tilesGroup]

theorem tilesDensity_annihilates (k : Fin 5) : tilesDensity *ᵥ tileProduct k = 0 := by
  ext ⟨i,j⟩
  fin_cases k <;> fin_cases i <;> fin_cases j
  all_goals
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ]
    norm_num [Fin.ext_iff, tilesDensity, tilesComplement_entry, tilesGroup,
      tileProduct, tilesA, tilesB, productVector]

theorem pure_quadratic {A : Type*} [Fintype A] (v z : A → ℂ) :
    star z ⬝ᵥ (pure v *ᵥ z) = (Complex.normSq (star v ⬝ᵥ z) : ℂ) := by
  rw [pure, Matrix.vecMulVec_mulVec]
  change (∑ i, star (z i) * (v i * (star v ⬝ᵥ z))) = _
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  change (star z ⬝ᵥ v) * (star v ⬝ᵥ z) = _
  rw [show star z ⬝ᵥ v = star (star v ⬝ᵥ z) from Matrix.star_dotProduct z v]
  exact Complex.normSq_eq_conj_mul_self.symm

theorem sum_pure_kernel {A L : Type*} [Fintype A] [Fintype L]
    (v : L → A → ℂ) (z : A → ℂ) (h : (∑ l, pure (v l)) *ᵥ z = 0) (l : L) :
    star (v l) ⬝ᵥ z = 0 := by
  have hc := congrArg (fun y => star z ⬝ᵥ y) h
  have hs : (∑ l, Complex.normSq (star (v l) ⬝ᵥ z)) = 0 := by
    apply Complex.ofReal_injective
    simpa only [Matrix.sum_mulVec, dotProduct_sum, pure_quadratic,
      Complex.ofReal_sum, dotProduct_zero, Complex.ofReal_zero] using hc
  exact Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg _)).mp hs
      l (Finset.mem_univ _))

theorem tilesDensity_not_separable : ¬Separable tilesDensity := by
  rintro ⟨n, a, b, hρ⟩
  have hv (l : Fin n) : productVector (a l) (b l) = 0 := by
    have ho (k : Fin 5) : star (tileProduct k) ⬝ᵥ productVector (a l) (b l) = 0 := by
      have hz := tilesDensity_annihilates k
      rw [hρ] at hz
      have hi := sum_pure_kernel (fun t => productVector (a t) (b t)) (tileProduct k) hz l
      rw [Matrix.star_dotProduct, hi, star_zero]
    rcases tiles_unextendible (a l) (b l) ho with ha | hb
    · ext i; simp [productVector, ha]
    · ext i; simp [productVector, hb]
  have hzero : tilesDensity = 0 := by
    rw [hρ]
    apply Finset.sum_eq_zero
    intro l _
    simp [hv l, pure]
  have ht := tilesDensity_trace
  rw [hzero, Matrix.trace_zero] at ht
  norm_num at ht

theorem ppt_incomplete_three_by_three : ¬PPTComplete 3 3 :=
  fun h => tilesDensity_not_separable (h tilesDensity tilesDensity_PPT)

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps

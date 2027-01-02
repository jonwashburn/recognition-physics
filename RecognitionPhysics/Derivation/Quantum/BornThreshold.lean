import RecognitionPhysics.Derivation.Quantum.BornRank
import RecognitionPhysics.Derivation.Foundation.BornLawCarrierScope

/-!
# Where the square rule can fail

The ordinary length is a genuine alternative on a real line. The same
alternative works on a complex line if one tests only complex-orthogonal
parts. The real splitting law on that complex line excludes it.
-/

namespace RecognitionPhysics.Derivation.Quantum.PassThreshold

open Foundation.BornLawFromThePass Foundation.BornLawCarrierScope

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A witness in every dimension. The orthogonal split law constrains
only vectors in the unit ball. -/
def squared (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : PassLaw E where
  count x := ‖x‖ ^ 2
  nonneg x := sq_nonneg _
  unit x hx := by rw [hx,one_pow]
  split v w h _ := by rw [norm_add_sq_real,h]; ring

def length (hd : Module.finrank ℝ E = 1) : PassLaw E where
  count := norm
  nonneg := norm_nonneg
  unit _ h := h
  split x y ho _ := by
    by_cases hx : x = 0
    · simp [hx]
    obtain ⟨c,rfl⟩ := exists_smul_eq_of_finrank_eq_one hd hx y
    rw [real_inner_smul_right] at ho
    have hz := (mul_eq_zero.mp ho).resolve_right (inner_self_ne_zero.mpr hx)
    simp [hz]

theorem line_counterexample (hd : Module.finrank ℝ E = 1) :
    ∃ x : E, ‖x‖ = 1 / 2 ∧ (length hd).count x = 1 / 2 ∧
      (squared E).count x = 1 / 4 := by
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank ℝ E by omega)
  obtain ⟨z,hz⟩ := exists_ne (0 : E)
  let x := (1 / 2 : ℝ) • (‖z‖⁻¹ • z)
  have he : ‖x‖ = 1 / 2 := by
    unfold x
    rw [norm_smul,unit_rescale hz,Real.norm_eq_abs]
    norm_num
  exact ⟨x,he,he,by change ‖x‖ ^ 2 = _; rw [he]; norm_num⟩

/-- Exactly one real dimension permits disagreement in the closed unit
ball. In dimension zero the only input is zero. -/
theorem square_iff :
    (∀ (L : PassLaw E) (x : E), ‖x‖ ≤ 1 → L.count x = ‖x‖ ^ 2) ↔
      Module.finrank ℝ E ≠ 1 := by
  refine ⟨?_,fun hd L x hx => square L hd x hx⟩
  intro h hd
  obtain ⟨x,hx,hl,_⟩ := line_counterexample hd
  have he := h (length hd) x (by rw [hx]; norm_num)
  rw [hl,hx] at he
  norm_num at he

/-- No lower bound on the number of complex coordinates is needed. -/
theorem complex_square {ι : Type} [Fintype ι] (L : PassLaw (EuclideanSpace ℝ (ι × Bool)))
    (φ : EuclideanSpace ℂ ι) (hφ : ‖φ‖ ≤ 1) :
    L.count (realify φ) = ‖φ‖ ^ 2 := by
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (ι × Bool)) ≠ 1 := by
    rw [finrank_euclideanSpace,Fintype.card_prod,Fintype.card_bool]
    omega
  rw [square L hd _ (by rw [norm_realify]; exact hφ),norm_realify]

/-- The one-coordinate conclusion uses real orthogonality. Length
satisfies all the corresponding complex-orthogonal tests on ℂ. -/
theorem complex_only_insufficient :
    ∃ g : ℂ → ℝ, (∀ z, 0 ≤ g z) ∧ (∀ z, ‖z‖ = 1 → g z = 1) ∧
      (∀ z w, inner ℂ z w = 0 → ‖z+w‖ ≤ 1 → g (z+w) = g z + g w) ∧
      ∃ z, ‖z‖ ≤ 1 ∧ g z ≠ ‖z‖ ^ 2 := by
  refine ⟨norm,norm_nonneg,fun _ h => h,?_,1/2,?_⟩
  · intro z w ho _
    simp only [RCLike.inner_apply,mul_eq_zero,map_eq_zero] at ho
    rcases ho with rfl | rfl <;> simp
  · norm_num

/-- In a complete reading the orthogonal parts sum to a unit vector.
A countable family is allowed whenever its sum exists. Even on a real
line the conclusion survives, since every nonzero part is then the whole. -/
theorem reading (L : PassLaw E) {ω : Type*} {v : ω → E} {x : E}
    (ho : ∀ i j, i ≠ j → inner ℝ (v i) (v j) = 0)
    (hs : HasSum v x) (hx : ‖x‖ = 1) :
    (∀ i, L.count (v i) = ‖v i‖ ^ 2) ∧ HasSum (fun i => L.count (v i)) 1 := by
  have hen : HasSum (fun i => ‖v i‖ ^ 2) 1 := by
    have ht : Filter.Tendsto (fun s : Finset ω => ∑ i ∈ s, v i) Filter.atTop (nhds x) := hs
    have he := ht.norm.pow 2
    simp only [hx,one_pow,sq_norm_sum ho] at he
    exact he
  suffices h : ∀ i, L.count (v i) = ‖v i‖ ^ 2 from ⟨h,hen.congr_fun h⟩
  intro i
  by_cases hi : v i = 0
  · simp [hi,L.count_zero]
  by_cases hd : Module.finrank ℝ E = 1
  · have off (j) (hj : j ≠ i) : v j = 0 := by
      obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one hd hi (v j)
      have h := ho i j hj.symm
      rw [← hc,real_inner_smul_right] at h
      rw [← hc,(mul_eq_zero.mp h).resolve_right (inner_self_ne_zero.mpr hi),zero_smul]
    rw [← hs.unique (hasSum_single (f := v) i off),L.unit x hx,hx,one_pow]
  · have h := le_hasSum hen i (fun j _ => sq_nonneg _)
    exact square L hd _ (by nlinarith)

end
end RecognitionPhysics.Derivation.Quantum.PassThreshold

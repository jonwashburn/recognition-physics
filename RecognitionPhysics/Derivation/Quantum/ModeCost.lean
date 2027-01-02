import RecognitionPhysics.Physics.BornRuleForcing
import RecognitionPhysics.Derivation.Foundation.ComplexStructureForcing

/-!
# Which unitaries can avoid an increase of mode cost?

On the eight-coordinate carrier, testing only normalized signals with strictly
positive input and output magnitudes already forces a permutation
and a phase at each coordinate. The comparison never evaluates the
cost of an absent mode.
-/

namespace RecognitionPhysics.Derivation.Quantum.ModeCost

open Foundation.ComplexStructureForcing Cost Matrix Filter Topology

noncomputable section

abbrev WaveMatrix := Matrix (Fin 8) (Fin 8) ℂ

def Occupied (f : Signal8) : Prop := ∀ i, f i ≠ 0

def Nonincreasing (U : WaveMatrix) : Prop :=
  ∀ f : Signal8, Physics.BornRule.IsNormalized f → Occupied f → Occupied (U *ᵥ f) →
    totalModeCost (U *ᵥ f) ≤ totalModeCost f

def PhasePermutation (U : WaveMatrix) : Prop :=
  ∃ (p : Equiv.Perm (Fin 8)) (c : Fin 8 → ℂ), (∀ i, ‖c i‖ = 1) ∧
    ∀ f : Signal8, ∀ i, (U *ᵥ f) i = c i * f (p i)

def scale (f : Signal8) : ℂ := ((Real.sqrt (∑ j, ‖f j‖ ^ 2) : ℂ))⁻¹

theorem energy_pos {f : Signal8} (h : Occupied f) : 0 < ∑ j, ‖f j‖ ^ 2 :=
  Finset.sum_pos (fun j _ => sq_pos_of_pos (norm_pos_iff.mpr (h j))) Finset.univ_nonempty

theorem scale_ne_zero {f : Signal8} (h : Occupied f) : scale f ≠ 0 :=
  inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (energy_pos h)).ne')

theorem scaled {f : Signal8} (h : Occupied f) : Physics.BornRule.IsNormalized (scale f • f) := by
  simp only [Physics.BornRule.IsNormalized, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    ← Finset.mul_sum, scale, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (energy_pos h).le]
  exact inv_mul_cancel₀ (energy_pos h).ne'

theorem occupied_smul {f : Signal8} {c : ℂ} (hc : c ≠ 0) (h : Occupied f) :
    Occupied (c • f) := fun i => mul_ne_zero hc (h i)

theorem cost_barrier {f : Signal8} (h : Occupied f) (i : Fin 8) :
    1 ≤ 2 * ‖f i‖ * (totalModeCost f + 1) := by
  have hi := norm_pos_iff.mpr (h i)
  have hle : Jcost ‖f i‖ ≤ totalModeCost f :=
    Finset.single_le_sum (f := fun j => Jcost ‖f j‖)
      (fun j _ => Jcost_nonneg (norm_pos_iff.mpr (h j))) (Finset.mem_univ i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_left hle 1)
    (show 0 ≤ 2 * ‖f i‖ by positivity))
  unfold Jcost
  nlinarith [mul_inv_cancel₀ hi.ne', sq_nonneg ‖f i‖]

/-- A disappearing coordinate would make the output cost unbounded
on a punctured path with bounded input cost. -/
theorem preserves_occupied {U : WaveMatrix} (hu : Uᴴ * U = 1)
    (hc : Nonincreasing U) {f : Signal8} (hf : Occupied f) : Occupied (U *ᵥ f) := by
  intro i hi
  let w : Signal8 := Uᴴ *ᵥ (fun _ => 1)
  let x (t : ℝ) := f + (t : ℂ) • w
  have eq (t : ℝ) (j) : (U *ᵥ x t) j = (U *ᵥ f) j + t := by
    simp [x, w, mulVec_add, mulVec_smul, mulVec_mulVec, Matrix.mul_eq_one_comm.mp hu]
  have cx (j : Fin 8) : Continuous (fun t => x t j) := by
    simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have x0 : x 0 = f := by simp [x]
  have ex : ∀ᶠ t in 𝓝[>] (0 : ℝ), Occupied (x t) := by
    apply eventually_all.mpr
    intro j
    exact ((cx j).continuousAt.eventually_ne (show x 0 j ≠ 0 by rw [x0]; exact hf j)).filter_mono
      nhdsWithin_le_nhds
  have ey : ∀ᶠ t in 𝓝[>] (0 : ℝ), Occupied (U *ᵥ x t) := by
    apply eventually_all.mpr
    intro j
    by_cases hj : (U *ᵥ f) j = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      rw [eq,hj,zero_add]
      exact Complex.ofReal_ne_zero.mpr ht'.ne'
    · have cj : Continuous (fun t : ℝ => (U *ᵥ f) j + t) := by fun_prop
      simp only [eq]
      exact (cj.continuousAt.eventually_ne
        (show (U *ᵥ f) j + ((0 : ℝ) : ℂ) ≠ 0 by simpa using hj)).filter_mono nhdsWithin_le_nhds

  have cs : ContinuousAt (fun t => scale (x t)) 0 := by
    have energy : Continuous (fun t => ∑ j, ‖x t j‖ ^ 2) := by
      generalize (Finset.univ : Finset (Fin 8)) = s
      induction s using Finset.induction_on with
      | empty => simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
      | @insert j s hj ih => simpa only [Finset.sum_insert hj] using ((cx j).norm.pow 2).add ih
    have hn := (Real.sqrt_pos_of_pos (energy_pos hf)).ne'
    refine (Complex.continuous_ofReal.comp energy.sqrt).continuousAt.inv₀ ?_
    simpa [Function.comp_def,x0] using hn
  let y (t : ℝ) := scale (x t) • x t
  have cc : ContinuousAt (fun t => totalModeCost (y t)) 0 := by
    unfold totalModeCost
    have each (j : Fin 8) : ContinuousAt (fun t => Jcost ‖y t j‖) 0 := by
      have hj : ‖y 0 j‖ ≠ 0 := by
        apply norm_ne_zero_iff.mpr
        unfold y
        rw [x0]
        exact occupied_smul (scale_ne_zero hf) hf j
      have hn : ContinuousAt (fun t => ‖y t j‖) 0 := (cs.mul (cx j).continuousAt).norm
      exact ((hn.add (hn.inv₀ hj)).div_const _).sub continuousAt_const
    generalize (Finset.univ : Finset (Fin 8)) = s
    induction s using Finset.induction_on with
    | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) 0)
    | @insert j s hj ih => simpa only [Finset.sum_insert hj] using (each j).add ih

  have lim : Tendsto (fun t : ℝ => 2 * ‖scale (x t) * (t : ℂ)‖ * (totalModeCost (y t) + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ht : ContinuousAt
        (fun t : ℝ => 2 * ‖scale (x t) * (t : ℂ)‖ * (totalModeCost (y t) + 1)) 0 :=
      (continuousAt_const.mul (cs.mul Complex.continuous_ofReal.continuousAt).norm).mul
        (cc.add continuousAt_const)
    simpa using ht.continuousWithinAt (s := Set.Ioi (0 : ℝ)) |>.tendsto
  have bad : (1 : ℝ) ≤ 0 := by
    apply ge_of_tendsto lim
    filter_upwards [ex,ey] with t ht ht'
    have hout : Occupied (U *ᵥ y t) := by
      rw [show y t = scale (x t) • x t by rfl, mulVec_smul]
      exact occupied_smul (scale_ne_zero ht) ht'
    have le := hc (y t) (scaled ht) (occupied_smul (scale_ne_zero ht) ht) hout
    have hb := cost_barrier hout i
    have he : (U *ᵥ y t) i = scale (x t) * (t : ℂ) := by
      simp only [y, mulVec_smul, Pi.smul_apply, smul_eq_mul, eq,hi,zero_add]
    rw [he] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (by gcongr) (by positivity))
  norm_num at bad


/-- For a nonzero row entry, varying just that input coordinate would
cancel the row unless this entry accounts for the whole output. -/
theorem row_contribution {U : WaveMatrix} (h : ∀ f, Occupied f → Occupied (U *ᵥ f))
    {i j : Fin 8} (hij : U i j ≠ 0) {f : Signal8} (hf : Occupied f) :
    (U *ᵥ f) i = U i j * f j := by
  let t := (U *ᵥ f) i / U i j
  by_contra hn
  have hx : Occupied (f - t • (Pi.single j 1 : Signal8)) := by
    intro k
    by_cases hk : k = j
    · subst k
      simp only [Pi.sub_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
      intro e
      have ht : f j = t := sub_eq_zero.mp e
      exact hn (by rw [ht, mul_comm, div_mul_cancel₀ _ hij])
    · simpa [Pi.single_eq_of_ne hk] using hf k
  apply h _ hx i
  rw [mulVec_sub, mulVec_smul, mulVec_single_one]
  change (U *ᵥ f) i - t * U i j = 0
  rw [div_mul_cancel₀ _ hij,sub_self]

theorem one_per_row {U : WaveMatrix} (h : ∀ f, Occupied f → Occupied (U *ᵥ f))
    {i j k : Fin 8} (hj : U i j ≠ 0) (hk : U i k ≠ 0) : j = k := by
  by_contra hn
  have h1 : Occupied 1 := by intro a; simp
  have h2 : Occupied (1 + Pi.single j 1) := by
    intro a
    by_cases e : a = j
    · subst a; norm_num
    · simp [Pi.single_eq_of_ne e]
  have e := (row_contribution h hj h1).symm.trans (row_contribution h hk h1)
  have e' := (row_contribution h hj h2).symm.trans (row_contribution h hk h2)
  simp only [Pi.one_apply, mul_one] at e
  simp [Pi.single_eq_of_ne (Ne.symm hn),e] at e'
  exact hk (by linear_combination e')

theorem phase_of_nonincreasing {U : WaveMatrix} (hu : Uᴴ * U = 1)
    (hc : Nonincreasing U) : PhasePermutation U := by
  have h (f) (hf : Occupied f) := preserves_occupied hu hc hf
  have hv := Matrix.mul_eq_one_comm.mp hu
  have ne (i) : ∃ j, U i j ≠ 0 := by
    by_contra! he
    have hi := congrArg (fun M : WaveMatrix => M i i) hv
    simp [Matrix.mul_apply,he] at hi
  choose p hp using ne
  have other (i j) (hne : j ≠ p i) : U i j = 0 := by
    by_contra hn
    exact hne (one_per_row h hn (hp i))
  have onto : Function.Surjective p := by
    intro j
    by_contra! hn
    have hj := congrArg (fun M : WaveMatrix => M j j) hu
    have ez (k) : U k j = 0 := other k j (hn k).symm
    simp [Matrix.mul_apply, ez] at hj

  refine ⟨Equiv.ofBijective p ⟨Finite.injective_iff_surjective.mpr onto, onto⟩,
    fun i => U i (p i), ?_, ?_⟩
  · intro i
    have he : U i (p i) * star (U i (p i)) = 1 := by
      have e := congrArg (fun M : WaveMatrix => M i i) hv
      simp only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.conjTranspose_apply] at e
      rw [Finset.sum_eq_single (p i)] at e
      · exact e
      · intro j _ hj
        rw [other i j hj, zero_mul]
      · simp
    have ht := congrArg norm he
    rw [norm_mul, norm_star, norm_one] at ht
    nlinarith [norm_nonneg (U i (p i))]
  · intro f i
    change (∑ j, U i j * f j) = U i (p i) * f (p i)
    rw [Finset.sum_eq_single (p i)]
    · intro j _ hj
      rw [other i j hj, zero_mul]
    · simp

theorem PhasePermutation.cost_eq {U : WaveMatrix} (h : PhasePermutation U) (f) :
    totalModeCost (U *ᵥ f) = totalModeCost f := by
  obtain ⟨p,c,hc,he⟩ := h
  simp only [totalModeCost, he, norm_mul, hc, one_mul]
  exact Equiv.sum_comp p (fun j => Jcost ‖f j‖)

theorem nonincreasing_iff {U : WaveMatrix} (hu : Uᴴ * U = 1) :
    Nonincreasing U ↔ PhasePermutation U :=
  ⟨phase_of_nonincreasing hu, fun h f _ _ _ => (h.cost_eq f).le⟩

/-- Even with every coordinate occupied on both sides, the normalized
eight-point Fourier matrix can strictly increase mode cost. -/
theorem fourier_increases :
    ∃ f : Signal8, Physics.BornRule.IsNormalized f ∧ Occupied f ∧ Occupied (Spectral.dft8_matrix *ᵥ f) ∧
      totalModeCost f < totalModeCost (Spectral.dft8_matrix *ᵥ f) := by
  by_contra! hn
  have h (f : Signal8) (hf : Occupied f) :=
    preserves_occupied Spectral.dft8_unitary hn hf
  have e (k : Fin 8) : Spectral.dft8_matrix 0 k ≠ 0 := by
    simp [Spectral.dft8_matrix,Spectral.dft8_entry]
  exact (show (0 : Fin 8) ≠ 1 by decide) (one_per_row h (e 0) (e 1))

/-- Preserving all the indicated complex inner products already
makes the function linear on this fixed finite carrier. -/
theorem inner_representation (E : Signal8 → Signal8)
    (h : ∀ f g, inner8 (E f) (E g) = inner8 f g) :
    ∃ U : WaveMatrix, Uᴴ * U = 1 ∧ ∀ f, E f = U *ᵥ f := by
  let e (j : Fin 8) : Signal8 := Pi.single j 1
  let U : WaveMatrix := fun i j => E (e j) i
  have hb (j) (f) : inner8 (e j) f = f j := by
    simp [inner8, e, Pi.single_apply, ite_mul]
  have hu : Uᴴ * U = 1 := by
    ext i j
    change inner8 (E (e i)) (E (e j)) = (1 : WaveMatrix) i j
    rw [h,hb]
    simp [e, Pi.single_apply, Matrix.one_apply]
  refine ⟨U,hu,?_⟩
  intro f
  have hx : Uᴴ *ᵥ E f = f := by
    funext i
    change inner8 (E (e i)) (E f) = f i
    rw [h,hb]
  conv_rhs => rw [← hx, mulVec_mulVec, Matrix.mul_eq_one_comm.mp hu, one_mulVec]

/-- Exact description of every map in the named public structure. -/
theorem evolution_form (E : UnitaryEvolution) :
    ∃ U : WaveMatrix, Uᴴ * U = 1 ∧ PhasePermutation U ∧
      (∀ f, E.evolve f = U *ᵥ f) ∧
      ∀ f, totalModeCost (E.evolve f) = totalModeCost f := by
  obtain ⟨U,hu,he⟩ := inner_representation E.evolve E.preserves_inner
  have hc : Nonincreasing U := by
    intro f _ _ _
    rw [← he]
    exact E.cost_nonincreasing f
  have hp := phase_of_nonincreasing hu hc
  exact ⟨U,hu,hp,he,fun f => by rw [he]; exact hp.cost_eq f⟩

theorem fourier_born_boundary :
    ∃ f : Signal8, Physics.BornRule.IsNormalized f ∧ Occupied f ∧
      Physics.BornRule.IsNormalized (Spectral.dft8_matrix *ᵥ f) ∧
      Occupied (Spectral.dft8_matrix *ᵥ f) ∧
      totalModeCost f < totalModeCost (Spectral.dft8_matrix *ᵥ f) := by
  obtain ⟨f,hf,hx,hy,hc⟩ := fourier_increases
  exact ⟨f,hf,hx,Physics.BornRuleForcing.dft8_preserves_normalized f hf,hy,hc⟩

end
end RecognitionPhysics.Derivation.Quantum.ModeCost

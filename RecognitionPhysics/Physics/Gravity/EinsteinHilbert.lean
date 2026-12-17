import RecognitionPhysics.Physics.Gravity.Palatini

/-!
# The vacuum Einstein equations from the Einstein-Hilbert variation

We integrate the difference of the two densities. Its support stays inside
the support of the variation, even when the original metric has infinite
total volume. The first variation is tested against all compactly supported
smooth symmetric inverse-metric variations.
-/

open MeasureTheory Set Metric
open scoped ContDiff Topology Matrix.Norms.Elementwise

namespace RecognitionPhysics.Physics.Gravity

noncomputable section

variable (g : SmoothMetric) (h : CompactSmoothVariation)

def actionDiff (ε : ℝ) : ℝ :=
  ∫ x : Coord, (ehDensityOf (variedMetricRaw g h ε) x - ehDensity g x)

theorem densityDiff_tsupport_subset (ε : ℝ) :
    tsupport (fun x => ehDensityOf (variedMetricRaw g h ε) x - ehDensity g x) ⊆
      tsupport h.val := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra ho
  exact hx (sub_eq_zero.mpr (ehDensity_outside g h ε ho))

theorem densityDiff_compactSupport (ε : ℝ) :
    HasCompactSupport (fun x => ehDensityOf (variedMetricRaw g h ε) x - ehDensity g x) :=
  h.compactSupport.isCompact.of_isClosed_subset (isClosed_tsupport _)
    (densityDiff_tsupport_subset g h ε)

theorem densityDiff_smoothOn {δ : ℝ} (hd : ∀ ε ∈ ball (0 : ℝ) δ, ∀ x,
    (variedInv g h ε x).det ≠ 0) :
    ContDiffOn ℝ ∞ (fun p : Coord × ℝ =>
      ehDensityOf (variedMetricRaw g h p.2) p.1 - ehDensity g p.1) (univ ×ˢ ball 0 δ) :=
  (ehDensity_smoothOn g h hd).sub ((ehDensity_smooth g).comp contDiff_fst).contDiffOn

theorem densityDiff_integrable {δ : ℝ} (hd : ∀ ε ∈ ball (0 : ℝ) δ, ∀ x,
    (variedInv g h ε x).det ≠ 0) {ε : ℝ} (he : ε ∈ ball (0 : ℝ) δ) :
    Integrable (fun x => ehDensityOf (variedMetricRaw g h ε) x - ehDensity g x) := by
  have hc := (densityDiff_smoothOn g h hd).comp_contDiff
    (contDiff_id.prodMk (contDiff_const (c := ε))) (fun x => ⟨mem_univ x, he⟩)
  exact hc.continuous.integrable_of_hasCompactSupport (densityDiff_compactSupport g h ε)

private theorem pairing_integrable :
    Integrable (fun x => (∑ i, ∑ j, einstein g x i j * h.val x i j) * g.vol x) := by
  have hc : ContDiff ℝ ∞ (fun x => (∑ i, ∑ j, einstein g x i j * h.val x i j) * g.vol x) :=
    (ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      (einstein_smooth g i j).mul (contDiff_matrix_apply h.smooth i j)).mul g.vol_smooth
  refine hc.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro h.compactSupport.isCompact ?_)
  intro x hx
  simp [image_eq_zero_of_notMem_tsupport hx]

theorem einstein_hilbert_first_variation :
    HasDerivAt (actionDiff g h)
      (∫ x : Coord, (∑ μ, ∑ ν, einstein g x μ ν * h.val x μ ν) * g.vol x) 0 := by
  obtain ⟨δ, hδ, hd⟩ := exists_pos_variedInv_nondeg g h
  let F := fun x ε => ehDensityOf (variedMetricRaw g h ε) x - ehDensity g x
  have hs : ∀ x ∉ tsupport h.val, ∀ ε ∈ ball (0 : ℝ) δ, F x ε = 0 :=
    fun _ hx ε _ => sub_eq_zero.mpr (ehDensity_outside g h ε hx)
  refine (hasDerivAt_integral_of_smooth_compact_infty (F := F) hδ h.compactSupport.isCompact
    (densityDiff_smoothOn g h hd) hs).congr_deriv ?_
  let W := fun (i : Fin 4) (x : Coord) => g.vol x * palatiniVec g h x i
  have hw (i) : ContDiff ℝ ∞ (W i) := g.vol_smooth.mul (palatiniVec_smooth g h i)
  have hk (i) : HasCompactSupport (W i) := (palatiniVec_compactSupport g h i).mul_left
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (partialDeriv i (W i)) :=
    (partialDeriv_contDiff_infty i (hw i)).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv i (hk i))
  have df (x : Coord) : deriv (F x) 0 =
      (∑ i, ∑ j, einstein g x i j * h.val x i j) * g.vol x + ∑ i, partialDeriv i (W i) x :=
    ((hasDerivAt_ehDensity g h x).sub_const (ehDensity g x)).deriv
  simp only [df]
  rw [integral_add (pairing_integrable g h)
        (integrable_finset_sum _ (f := fun i => partialDeriv i (W i)) hi),
      integral_finset_sum _ (f := fun i => partialDeriv i (W i)) hi]
  simp [integral_partialDeriv_eq_zero_infty (hw _) (hk _)]

def IsStationaryEH (g : SmoothMetric) : Prop :=
  ∀ h : CompactSmoothVariation, deriv (actionDiff g h) 0 = 0

/-! A scalar test function in the two transposed positions also works on
the diagonal, where it simply tests twice the same component. -/

private def symPair (a b : Fin 4) : Mat4 :=
  Matrix.single a b 1 + Matrix.single b a 1

private def testVariation (a b : Fin 4) (φ : Coord → ℝ) (hs : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) : CompactSmoothVariation where
  val x := φ x • symPair a b
  symm x := by
    rw [Matrix.transpose_smul, symPair, Matrix.transpose_add,
      Matrix.transpose_single, Matrix.transpose_single, add_comm]
  smooth := hs.smul contDiff_const
  compactSupport := hk.smul_right (f' := fun _ => symPair a b)

private theorem test_pairing (a b : Fin 4) (φ : Coord → ℝ) (hs : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (x : Coord) :
    (∑ i, ∑ j, einstein g x i j * (testVariation a b φ hs hk).val x i j) * g.vol x =
      (einstein g x a b + einstein g x b a) * g.vol x * φ x := by
  have single (k l : Fin 4) :
      (∑ i, ∑ j, einstein g x i j * (Matrix.single k l (1 : ℝ) : Mat4) i j) =
        einstein g x k l := by
    simp [Matrix.single, ite_and, mul_ite]
  simp only [testVariation, symPair, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    mul_left_comm (einstein g x _ _) (φ x), ← Finset.mul_sum, mul_add,
    Finset.sum_add_distrib, single]
  ring

theorem stationary_iff_einstein_zero :
    IsStationaryEH g ↔ ∀ x μ ν, einstein g x μ ν = 0 := by
  constructor
  · intro hstat x a b
    have hc := ((einstein_smooth g a b).add (einstein_smooth g b a)).mul g.vol_smooth
    have hz : (einstein g x a b + einstein g x b a) * g.vol x = 0 := by
      refine eq_zero_of_integral_mul_eq_zero hc.continuous (fun φ hs hk => ?_) x
      have he := hstat (testVariation a b φ hs hk)
      rw [(einstein_hilbert_first_variation g _).deriv] at he
      simpa only [test_pairing] using he
    have hsum := (mul_eq_zero.mp hz).resolve_right (g.vol_ne_zero x)
    rw [einstein_symm g x b a] at hsum
    linarith
  · intro he v
    rw [(einstein_hilbert_first_variation g v).deriv]
    simp [he]

theorem stationary_iff_ricci_zero :
    IsStationaryEH g ↔ ∀ x μ ν, ricci g x μ ν = 0 := by
  rw [stationary_iff_einstein_zero]
  exact forall_congr' (einstein_zero_iff_ricci_zero g)

theorem minkowski_stationary : IsStationaryEH minkowskiMetric :=
  (stationary_iff_einstein_zero _).mpr minkowski_einstein_zero

theorem curvedLorentzian_not_stationary : ¬ IsStationaryEH curvedLorentzianMetric := by
  obtain ⟨x, μ, ν, hn⟩ := curvedLorentzian_einstein_ne_zero
  exact fun he => hn ((stationary_iff_einstein_zero _).mp he x μ ν)

end

end RecognitionPhysics.Physics.Gravity

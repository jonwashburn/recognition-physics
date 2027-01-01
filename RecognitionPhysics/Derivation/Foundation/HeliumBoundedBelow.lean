import RecognitionPhysics.Derivation.Foundation.HydrogenLowerBound
import RecognitionPhysics.Derivation.Foundation.HylleraasCertificate

namespace RecognitionPhysics.Derivation.Foundation.HeliumBoundedBelow

open MeasureTheory Set Metric AtomicForms VariationalGround HylleraasSix

noncomputable section

theorem hydrogen_Z2 {φ : Space 3 → ℝ} (hL : ∃ C, LipschitzWith C φ) (hs : HasCompactSupport φ) :
    -2 * (∫ x, φ x ^ 2) ≤ (1 / 2) * (∫ x, kineticDensity φ x) - 2 * ∫ x, φ x ^ 2 / ‖x‖ := by
  by_cases h0 : ∃ x, φ x ≠ 0
  · have hA : Admissible (dilate (1 / 2) φ) := admissible_dilate (by norm_num) ⟨hL, hs, h0⟩
    have hl := HydrogenLowerBound.hydrogen_form_lower hA
    have hN : (∫ x, dilate (1 / 2) φ x ^ 2) = |((1 / 2 : ℝ) ^ 3)⁻¹| * ∫ x, φ x ^ 2 :=
      normSq_dilate (n := 3) φ (1 / 2)
    have hK : (∫ x, kineticDensity (dilate (1 / 2) φ) x) =
        (1 / 2 : ℝ) ^ 2 * (|((1 / 2 : ℝ) ^ 3)⁻¹| * ∫ x, kineticDensity φ x) :=
      kinetic_dilate (n := 3) φ (1 / 2)
    have hV : (∫ x, dilate (1 / 2) φ x ^ 2 / ‖x‖) =
        (1 / 2 : ℝ) * (|((1 / 2 : ℝ) ^ 3)⁻¹| * ∫ x, φ x ^ 2 / ‖x‖) :=
      potential_dilate (n := 3) φ (fun z => ‖z‖) (by norm_num)
        (fun z => norm_smul_pos (by norm_num) z)
    rw [hN, hK, hV] at hl
    have h8 : |((1 / 2 : ℝ) ^ 3)⁻¹| = 8 := by norm_num
    rw [h8] at hl
    linarith
  · push_neg at h0
    have hφ : φ = fun _ => 0 := funext h0
    subst hφ
    simp [kineticDensity]

def join (x y : Space 3) : Space 6 := WithLp.toLp 2 (Fin.append (fun i => x i) (fun i => y i))

theorem join_castAdd (x y : Space 3) (i : Fin 3) : join x y (Fin.castAdd 3 i) = x i :=
  Fin.append_left _ _ i

theorem join_natAdd (x y : Space 3) (i : Fin 3) : join x y (Fin.natAdd 3 i) = y i :=
  Fin.append_right _ _ i

theorem ext6 {z w : Space 6} (h1 : ∀ i : Fin 3, z (Fin.castAdd 3 i) = w (Fin.castAdd 3 i))
    (h2 : ∀ i : Fin 3, z (Fin.natAdd 3 i) = w (Fin.natAdd 3 i)) : z = w := by
  ext j
  exact Fin.addCases (m := 3) (n := 3) (motive := fun j => z j = w j) h1 h2 j

theorem pos1_join (x y : Space 3) : pos1 (join x y) = x := by
  ext i
  exact join_castAdd x y i

theorem pos2_join (x y : Space 3) : pos2 (join x y) = y := by
  ext i
  exact join_natAdd x y i

theorem join_pos (z : Space 6) : join (pos1 z) (pos2 z) = z :=
  ext6 (fun i => join_castAdd _ _ i) (fun i => join_natAdd _ _ i)

theorem join_add (x x' y y' : Space 3) : join (x + x') (y + y') = join x y + join x' y' :=
  ext6 (fun i => by simp only [PiLp.add_apply, join_castAdd])
    (fun i => by simp only [PiLp.add_apply, join_natAdd])

theorem join_smul (c : ℝ) (x y : Space 3) : join (c • x) (c • y) = c • join x y :=
  ext6 (fun i => by simp only [PiLp.smul_apply, join_castAdd])
    (fun i => by simp only [PiLp.smul_apply, join_natAdd])

theorem norm_join_sq (x y : Space 3) : ‖join x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_add (a := 3) (b := 3)]
  simp only [join_castAdd, join_natAdd]

theorem norm_le_join_left (x y : Space 3) : ‖x‖ ≤ ‖join x y‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [norm_join_sq]; nlinarith [sq_nonneg ‖y‖])

theorem norm_le_join_right (x y : Space 3) : ‖y‖ ≤ ‖join x y‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [norm_join_sq]; nlinarith [sq_nonneg ‖x‖])

def joinL : (Space 3 × Space 3) →ₗ[ℝ] Space 6 where
  toFun p := join p.1 p.2
  map_add' p q := join_add p.1 q.1 p.2 q.2
  map_smul' c p := join_smul c p.1 p.2

theorem continuous_join : Continuous fun p : Space 3 × Space 3 => join p.1 p.2 :=
  joinL.continuous_of_finiteDimensional

def splitE : Space 6 ≃ᵐ Space 3 × Space 3 where
  toFun z := (pos1 z, pos2 z)
  invFun p := join p.1 p.2
  left_inv z := join_pos z
  right_inv p := by simp [pos1_join, pos2_join]
  measurable_toFun := split_measurePreserving.measurable
  measurable_invFun := continuous_join.measurable

theorem splitE_symm_apply (p : Space 3 × Space 3) : splitE.symm p = join p.1 p.2 := rfl

theorem splitE_symm_mp : MeasurePreserving splitE.symm volume volume :=
  MeasurePreserving.symm splitE split_measurePreserving

def swapJoin : Space 3 × Space 3 ≃ᵐ Space 6 := MeasurableEquiv.prodComm.trans splitE.symm

theorem swapJoin_apply (p : Space 3 × Space 3) : swapJoin p = join p.2 p.1 := rfl

theorem swapJoin_mp : MeasurePreserving swapJoin volume volume := by
  have hs : MeasurePreserving (MeasurableEquiv.prodComm : Space 3 × Space 3 ≃ᵐ Space 3 × Space 3)
      volume volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  exact splitE_symm_mp.comp hs

def emb1 : Space 3 →L[ℝ] Space 6 := LinearMap.toContinuousLinearMap
  { toFun := fun v => join v 0
    map_add' := fun a b => by simpa using join_add a b 0 0
    map_smul' := fun c a => by simpa using join_smul c a 0 }

def emb2 : Space 3 →L[ℝ] Space 6 := LinearMap.toContinuousLinearMap
  { toFun := fun v => join 0 v
    map_add' := fun a b => by simpa using join_add 0 0 a b
    map_smul' := fun c a => by simpa using join_smul c 0 a }

theorem emb1_apply (v : Space 3) : emb1 v = join v 0 := rfl

theorem emb2_apply (v : Space 3) : emb2 v = join 0 v := rfl

theorem natAdd_ne_castAdd (k i : Fin 3) : Fin.natAdd 3 k ≠ Fin.castAdd 3 i := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_natAdd, Fin.val_castAdd] at this
  have := i.isLt
  omega

theorem emb1_single (i : Fin 3) :
    emb1 (EuclideanSpace.single i 1) = EuclideanSpace.single (Fin.castAdd 3 i) 1 := by
  rw [emb1_apply]
  refine ext6 (fun k => ?_) (fun k => ?_)
  · rw [join_castAdd, EuclideanSpace.single_apply, EuclideanSpace.single_apply]
    simp only [(Fin.castAdd_injective 3 3).eq_iff]
  · rw [join_natAdd, EuclideanSpace.single_apply, if_neg (natAdd_ne_castAdd k i)]
    rfl

theorem emb2_single (i : Fin 3) :
    emb2 (EuclideanSpace.single i 1) = EuclideanSpace.single (Fin.natAdd 3 i) 1 := by
  rw [emb2_apply]
  refine ext6 (fun k => ?_) (fun k => ?_)
  · rw [join_castAdd, EuclideanSpace.single_apply, if_neg (natAdd_ne_castAdd i k).symm]
    rfl
  · rw [join_natAdd, EuclideanSpace.single_apply, EuclideanSpace.single_apply]
    simp only [(Fin.natAdd_injective 3 3).eq_iff]

def kinL (Φ : Space 6 → ℝ) (L : Space 3 →L[ℝ] Space 6) (z : Space 6) : ℝ :=
  ∑ i : Fin 3, (fderiv ℝ Φ z (L (EuclideanSpace.single i 1))) ^ 2

theorem kin_split (Φ : Space 6 → ℝ) (z : Space 6) :
    kineticDensity Φ z = kinL Φ emb1 z + kinL Φ emb2 z := by
  unfold kineticDensity kinL
  rw [Fin.sum_univ_add (a := 3) (b := 3)]
  simp only [emb1_single, emb2_single]

theorem fderiv_zero_off {n : ℕ} {Φ : Space n → ℝ} {z : Space n} (hz : z ∉ tsupport Φ) :
    fderiv ℝ Φ z = 0 := by
  have hnhds : Φ =ᶠ[nhds z] fun _ => (0 : ℝ) := by
    filter_upwards [(isClosed_tsupport Φ).isOpen_compl.mem_nhds hz] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [hnhds.fderiv_eq]
  exact fderiv_const_apply 0

theorem kinL_integrable {Φ : Space 6 → ℝ} (hΦ : Admissible Φ) (L : Space 3 →L[ℝ] Space 6) :
    Integrable (kinL Φ L) := by
  obtain ⟨⟨C, hC⟩, hs, _⟩ := hΦ
  have hK : IsCompact (tsupport Φ) := hs
  have hind : Integrable ((tsupport Φ).indicator fun _ => (1 : ℝ)) :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator
      (isClosed_tsupport Φ).measurableSet
  have hmeas : AEStronglyMeasurable (kinL Φ L) volume :=
    (Finset.measurable_sum _ fun i _ =>
      (measurable_fderiv_apply_const ℝ Φ _).pow_const 2).aestronglyMeasurable
  have heq : kinL Φ L = fun z => kinL Φ L z * (tsupport Φ).indicator (fun _ => (1 : ℝ)) z := by
    funext z
    by_cases hz : z ∈ tsupport Φ
    · simp [Set.indicator_of_mem hz]
    · simp [Set.indicator_of_notMem hz, kinL, fderiv_zero_off hz]
  rw [heq]
  refine hind.bdd_mul hmeas (c := ∑ i : Fin 3, ((C : ℝ) * ‖L (EuclideanSpace.single i 1)‖) ^ 2)
    (ae_of_all _ fun z => ?_)
  unfold kinL
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  apply Finset.sum_le_sum
  intro i _
  have h1 := (fderiv ℝ Φ z).le_opNorm (L (EuclideanSpace.single i 1))
  have h2 := norm_fderiv_le_of_lipschitz ℝ hC (x₀ := z)
  rw [Real.norm_eq_abs] at h1
  have h3 : |fderiv ℝ Φ z (L (EuclideanSpace.single i 1))| ≤
      C * ‖L (EuclideanSpace.single i 1)‖ :=
    h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  exact sq_le_sq' (abs_le.mp h3).1 (abs_le.mp h3).2

theorem slice_bound {Φ : Space 6 → ℝ} (hΦ : Admissible Φ) (T : Space 3 × Space 3 ≃ᵐ Space 6)
    (hT : MeasurePreserving T volume volume) (L : Space 3 →L[ℝ] Space 6)
    (hTL : ∀ a b, T (a, b) = T (a, 0) + L b)
    (hna : ∀ a b, ‖a‖ ≤ ‖T (a, b)‖) (hnb : ∀ a b, ‖b‖ ≤ ‖T (a, b)‖)
    (r : Space 6 → ℝ) (hr : ∀ p, r (T p) = ‖p.2‖) :
    -2 * normSq Φ ≤ (1 / 2) * integ (kinL Φ L) - 2 * integ (fun z => Φ z ^ 2 / r z) := by
  have hKL := kinL_integrable hΦ L
  obtain ⟨⟨C, hC⟩, hs, _⟩ := hΦ
  have hcont : Continuous Φ := hC.continuous
  obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support hs
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall (0 : Space 6)
  have hemb := T.measurableEmbedding

  have hfun : ∀ a, (fun b => Φ (T (a, b))) = fun b => Φ (T (a, 0) + L b) :=
    fun a => funext fun b => by rw [hTL a b]
  have hlip : ∀ a, ∃ C', LipschitzWith C' fun b => Φ (T (a, b)) := by
    intro a
    refine ⟨C * ‖L‖₊, ?_⟩
    rw [hfun a]
    have hL : LipschitzWith ‖L‖₊ fun b => T (a, 0) + L b :=
      LipschitzWith.of_dist_le_mul fun b b' => by
        rw [dist_add_left]
        exact L.lipschitz.dist_le_mul b b'
    exact hC.comp hL
  have hsupp : ∀ a, HasCompactSupport fun b => Φ (T (a, b)) := by
    intro a
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Space 3) R)
    intro b hb
    by_contra hne
    have hmem : T (a, b) ∈ closedBall (0 : Space 6) R :=
      hR (subset_tsupport Φ (Function.mem_support.mpr hne))
    rw [mem_closedBall, dist_zero_right] at hmem hb
    exact hb ((hnb a b).trans hmem)
  have hkin : ∀ a b, DifferentiableAt ℝ Φ (T (a, b)) →
      kineticDensity (fun b => Φ (T (a, b))) b = kinL Φ L (T (a, b)) := by
    intro a b hd
    rw [hTL a b] at hd
    have hcomp : HasFDerivAt (fun b => Φ (T (a, 0) + L b))
        ((fderiv ℝ Φ (T (a, 0) + L b)).comp L) b :=
      hd.hasFDerivAt.comp b (L.hasFDerivAt.const_add (T (a, 0)))
    unfold kineticDensity kinL
    rw [hfun a, hcomp.fderiv, hTL a b]
    rfl
  have hH : ∀ a, -2 * (∫ b, Φ (T (a, b)) ^ 2) ≤
      (1 / 2) * (∫ b, kineticDensity (fun b => Φ (T (a, b))) b) -
        2 * ∫ b, Φ (T (a, b)) ^ 2 / ‖b‖ :=
    fun a => hydrogen_Z2 (hlip a) (hsupp a)

  have hN6 : Integrable (fun z => Φ z ^ 2) := by
    have : HasCompactSupport fun z => Φ z ^ 2 :=
      hs.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
    exact (hcont.pow 2).integrable_of_hasCompactSupport this
  have hNp : Integrable (fun p => Φ (T p) ^ 2) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hT.integrable_comp_emb hemb).mpr hN6
  have hKp : Integrable (fun p => kinL Φ L (T p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hT.integrable_comp_emb hemb).mpr hKL
  have hVp : Integrable (fun p : Space 3 × Space 3 => Φ (T p) ^ 2 / ‖p.2‖)
      (volume.prod volume) := by
    have hI1 : Integrable (fun a : Space 3 =>
        M ^ 2 * (closedBall (0 : Space 3) R).indicator (fun _ => (1 : ℝ)) a) :=
      ((integrableOn_const (isCompact_closedBall (0 : Space 3) R).measure_lt_top.ne).integrable_indicator
        measurableSet_closedBall).const_mul _
    have hI := hI1.mul_prod (HydrogenLowerBound.invNormBall_integrable (R + 1))
    refine hI.mono' ?_ (ae_of_all _ fun p => ?_)
    · exact (((hcont.measurable.comp T.measurable).pow_const 2).div
        (measurable_norm.comp measurable_snd)).aestronglyMeasurable
    · obtain ⟨a, b⟩ := p
      dsimp only
      have hnn : 0 ≤ Φ (T (a, b)) ^ 2 / ‖b‖ := div_nonneg (sq_nonneg _) (norm_nonneg _)
      have hinv : 0 ≤ HydrogenLowerBound.invNormBall (R + 1) b := by
        unfold HydrogenLowerBound.invNormBall
        split_ifs <;> positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      by_cases h0 : Φ (T (a, b)) = 0
      · rw [h0, zero_pow two_ne_zero, zero_div]
        exact mul_nonneg (mul_nonneg (sq_nonneg _)
          (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) hinv
      · have hmem : T (a, b) ∈ closedBall (0 : Space 6) R :=
          hR (subset_tsupport Φ (Function.mem_support.mpr h0))
        rw [mem_closedBall, dist_zero_right] at hmem
        have ha : a ∈ closedBall (0 : Space 3) R := by
          rw [mem_closedBall, dist_zero_right]
          exact (hna a b).trans hmem
        have hb : ‖b‖ < R + 1 := by linarith [hnb a b]
        rw [Set.indicator_of_mem ha]
        unfold HydrogenLowerBound.invNormBall
        rw [if_pos hb]
        have hΦM : Φ (T (a, b)) ^ 2 ≤ M ^ 2 := by
          have := hM (T (a, b))
          rw [Real.norm_eq_abs] at this
          exact sq_le_sq' (abs_le.mp this).1 (abs_le.mp this).2
        calc Φ (T (a, b)) ^ 2 / ‖b‖ = Φ (T (a, b)) ^ 2 * (1 / ‖b‖) := by ring
          _ ≤ M ^ 2 * (1 / ‖b‖) := mul_le_mul_of_nonneg_right hΦM (by positivity)
          _ = M ^ 2 * 1 * (1 / ‖b‖) := by ring

  have hdiff : ∀ᵐ a, ∀ᵐ b, DifferentiableAt ℝ Φ (T (a, b)) := by
    have h6 : ∀ᵐ z, DifferentiableAt ℝ Φ z := hC.ae_differentiableAt (μ := volume)
    have hp : ∀ᵐ p ∂(volume : Measure (Space 3 × Space 3)), DifferentiableAt ℝ Φ (T p) :=
      hT.quasiMeasurePreserving.ae h6
    rw [Measure.volume_eq_prod] at hp
    exact Measure.ae_ae_of_ae_prod hp
  have hKa : (fun a => ∫ b, kineticDensity (fun b => Φ (T (a, b))) b) =ᵐ[volume]
      fun a => ∫ b, kinL Φ L (T (a, b)) := by
    filter_upwards [hdiff] with a ha
    exact integral_congr_ae (by filter_upwards [ha] with b hb; exact hkin a b hb)

  have e1 : normSq Φ = ∫ a, ∫ b, Φ (T (a, b)) ^ 2 := by
    have h := hT.integral_comp hemb (fun z => Φ z ^ 2)
    rw [Measure.volume_eq_prod, integral_prod _ hNp] at h
    exact h.symm
  have e2 : integ (kinL Φ L) = ∫ a, ∫ b, kineticDensity (fun b => Φ (T (a, b))) b := by
    have h := hT.integral_comp hemb (kinL Φ L)
    rw [Measure.volume_eq_prod, integral_prod _ hKp] at h
    rw [integral_congr_ae hKa]
    exact h.symm
  have e3 : integ (fun z => Φ z ^ 2 / r z) = ∫ a, ∫ b, Φ (T (a, b)) ^ 2 / ‖b‖ := by
    have h := hT.integral_comp hemb (fun z => Φ z ^ 2 / r z)
    have hfun' : (fun p : Space 3 × Space 3 => Φ (T p) ^ 2 / r (T p)) =
        fun p => Φ (T p) ^ 2 / ‖p.2‖ := funext fun p => by rw [hr p]
    rw [hfun', Measure.volume_eq_prod, integral_prod _ hVp] at h
    exact h.symm

  have hIN : Integrable (fun a => ∫ b, Φ (T (a, b)) ^ 2) := hNp.integral_prod_left
  have hIV : Integrable (fun a => ∫ b, Φ (T (a, b)) ^ 2 / ‖b‖) := hVp.integral_prod_left
  have hIK : Integrable (fun a => ∫ b, kineticDensity (fun b => Φ (T (a, b))) b) :=
    hKp.integral_prod_left.congr hKa.symm
  have hmono : (∫ a, -2 * ∫ b, Φ (T (a, b)) ^ 2) ≤
      ∫ a, ((1 / 2) * (∫ b, kineticDensity (fun b => Φ (T (a, b))) b) -
        2 * ∫ b, Φ (T (a, b)) ^ 2 / ‖b‖) :=
    integral_mono (hIN.const_mul (-2)) ((hIK.const_mul (1 / 2)).sub (hIV.const_mul 2)) hH
  rw [integral_const_mul, integral_sub (hIK.const_mul _) (hIV.const_mul _), integral_const_mul,
    integral_const_mul] at hmono
  rw [e1, e2, e3]
  exact hmono

theorem helium_energy_ge {Φ : Space 6 → ℝ} (hΦ : Admissible Φ) :
    -4 * normSq Φ ≤ heliumEnergy (1 / 2) 1 2 Φ := by
  have h1 := slice_bound hΦ swapJoin swapJoin_mp emb1
    (fun a b => by
      rw [swapJoin_apply, swapJoin_apply, emb1_apply]
      simpa using join_add 0 b a 0)
    (fun a b => by rw [swapJoin_apply]; exact norm_le_join_right b a)
    (fun a b => by rw [swapJoin_apply]; exact norm_le_join_left b a)
    r1 (fun p => by rw [swapJoin_apply, r1_eq, pos1_join])
  have h2 := slice_bound hΦ splitE.symm splitE_symm_mp emb2
    (fun a b => by
      rw [splitE_symm_apply, splitE_symm_apply, emb2_apply]
      simpa using join_add a 0 0 b)
    (fun a b => by rw [splitE_symm_apply]; exact norm_le_join_left a b)
    (fun a b => by rw [splitE_symm_apply]; exact norm_le_join_right a b)
    r2 (fun p => by rw [splitE_symm_apply, r2_eq, pos2_join])
  have hk : integ (kineticDensity Φ) = integ (kinL Φ emb1) + integ (kinL Φ emb2) := by
    unfold integ
    rw [← integral_add (kinL_integrable hΦ emb1) (kinL_integrable hΦ emb2)]
    exact integral_congr_ae (ae_of_all _ fun z => kin_split Φ z)
  have h12 : 0 ≤ integ fun z => Φ z ^ 2 / r12 z :=
    integral_nonneg fun z => div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  unfold heliumEnergy
  rw [hk]
  linarith

theorem helium_bounded_below : BoundedBelow (heliumProblem (1 / 2) 1 2) := by
  refine ⟨-4, ?_⟩
  rintro _ ⟨Φ, hΦ, rfl⟩
  have hN := normSq_pos hΦ
  unfold rayleigh
  simp only [heliumProblem]
  rw [le_div_iff₀ hN]
  exact helium_energy_ge hΦ

def tent6 (z : Space 6) : ℝ := max 0 (1 - ‖z‖)

theorem tent6_admissible : Admissible tent6 := by
  refine ⟨⟨0 + 1, ?_⟩, ?_, ⟨0, by simp [tent6]⟩⟩
  · have h1 : LipschitzWith (0 + 1) fun z : Space 6 => (1 : ℝ) - ‖z‖ :=
      (LipschitzWith.const (1 : ℝ)).sub (lipschitzWith_one_norm (E := Space 6))
    exact h1.const_max 0
  · apply HasCompactSupport.intro (isCompact_closedBall (0 : Space 6) 1)
    intro z hz
    simp only [mem_closedBall, dist_zero_right, not_le] at hz
    simp only [tent6]
    exact max_eq_left (by linarith)

theorem helium_ground_ge : -4 ≤ groundEnergy (heliumProblem (1 / 2) 1 2) := by
  apply le_ground (heliumProblem (1 / 2) 1 2) ⟨tent6, tent6_admissible⟩
  intro Φ hΦ
  have hN := normSq_pos hΦ
  unfold rayleigh
  simp only [heliumProblem]
  rw [le_div_iff₀ hN]
  exact helium_energy_ge hΦ

theorem helium_ground_le : groundEnergy (heliumProblem (1 / 2) 1 2) ≤ -29036 / 10000 :=
  HylleraasCertificate.helium_ground_le_13 helium_bounded_below

end

end RecognitionPhysics.Derivation.Foundation.HeliumBoundedBelow

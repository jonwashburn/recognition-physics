import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeMomentumTail

noncomputable section
namespace RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement
open MeasureTheory Filter RecognitionPhysics.Derivation.Quantum.RecognitionFirst.SchwartzCanonicalOperators
open scoped Topology

def cyclicBoundary (j : ℕ) (f : ContinuumH) : ContinuumH :=
  (((2 * weylMesh (dyadicSize j))⁻¹ : ℝ) : ℂ) •
    finiteInclusion (dyadicSize j) (cellBoundaryCoefficients (dyadicSize j) (dyadicHalf j) f)

theorem finiteCentralDifference_embedding (j : ℕ) (f : ContinuumH) :
    finiteInclusion (dyadicSize j)
      (finiteCentralDifference (dyadicSize j) ((finiteInclusion (dyadicSize j)).adjoint f)) =
      dyadicProjection j (centralDifference (weylMesh (dyadicSize j)) f) + cyclicBoundary j f := by
  rw [finiteCentralDifference_adjoint _ _ (dyadicSize_twice_half j), map_add, map_smul,
    finiteInclusion_comp_adjoint_eq_projection]
  rfl

theorem cyclicBoundary_norm_bound (j : ℕ) (f g : ContinuumH)
    (hg : ∀ᵐ x ∂volume, g x = (x : ℂ)^2 * f x) :
    ‖cyclicBoundary j f‖ ≤ 32 * weylMesh (dyadicSize j) * ‖g‖ := by
  let δ := weylMesh (dyadicSize j)
  have hδ : 0 < δ := weylMesh_pos _
  have hb : ‖cellBoundaryCoefficients (dyadicSize j) (dyadicHalf j) f‖ ≤ 64 * δ^2 * ‖g‖ := by
    have h₁ := dyadic_edge_coeff_bound j (-dyadicHalf j - 1) (Or.inl rfl) f g hg
    have h₂ := dyadic_edge_coeff_bound j (-dyadicHalf j) (Or.inr (Or.inl rfl)) f g hg
    have h₃ := dyadic_edge_coeff_bound j (dyadicHalf j - 1) (Or.inr (Or.inr (Or.inl rfl))) f g hg
    have h₄ := dyadic_edge_coeff_bound j (dyadicHalf j) (Or.inr (Or.inr (Or.inr rfl))) f g hg
    unfold cellBoundaryCoefficients
    refine (norm_add_le _ _).trans ?_
    rw [EuclideanSpace.norm_single, EuclideanSpace.norm_single]
    have hn₁ := norm_sub_le (cellCoeff δ (-dyadicHalf j - 1) f) (cellCoeff δ (dyadicHalf j - 1) f)
    have hn₂ := norm_sub_le (cellCoeff δ (-dyadicHalf j) f) (cellCoeff δ (dyadicHalf j) f)
    dsimp [δ] at *
    linarith
  have hs : ‖(((2 * δ)⁻¹ : ℝ) : ℂ)‖ = (2 * δ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  unfold cyclicBoundary
  rw [norm_smul]
  change ‖(((2 * δ)⁻¹ : ℝ) : ℂ)‖ *
    ‖finiteL2Isometry (dyadicSize j) (cellBoundaryCoefficients (dyadicSize j) (dyadicHalf j) f)‖ ≤ _
  rw [LinearIsometry.norm_map, hs]
  calc
    _ ≤ (2 * δ)⁻¹ * (64 * δ^2 * ‖g‖) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 32 * δ * ‖g‖ := by field_simp; ring

theorem cyclicBoundary_tendsto (f g : ContinuumH)
    (hg : ∀ᵐ x ∂volume, g x = (x : ℂ)^2 * f x) :
    Tendsto (fun j => cyclicBoundary j f) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (fun j => cyclicBoundary_norm_bound j f g hg)
  simpa only [mul_zero, zero_mul] using (dyadic_mesh_tendsto.const_mul 32).mul_const ‖g‖

theorem cyclicBoundary_schwartz_tendsto (f : Domain) :
    Tendsto (fun j => cyclicBoundary j (inclusion f)) atTop (𝓝 0) := by
  apply cyclicBoundary_tendsto _ (inclusion (position (position f)))
  filter_upwards [f.coeFn_toLp 2 volume, (position (position f)).coeFn_toLp 2 volume] with x hf hg
  change inclusion f x = f x at hf
  change inclusion (position (position f)) x = position (position f) x at hg
  rw [hg, hf]
  simp only [position_apply]
  ring

def finiteMomentum (j : ℕ) (action : ℝ) (c : EuclideanSpace ℂ (ZMod (dyadicSize j))) :
    EuclideanSpace ℂ (ZMod (dyadicSize j)) :=
  (-Complex.I * (action : ℂ)) • finiteCentralDifference (dyadicSize j) c

theorem finiteMomentum_embedding (j : ℕ) (action : ℝ) (f : ContinuumH) :
    finiteInclusion (dyadicSize j)
      (finiteMomentum j action ((finiteInclusion (dyadicSize j)).adjoint f)) =
      (-Complex.I * (action : ℂ)) •
        dyadicProjection j (centralDifference (weylMesh (dyadicSize j)) f) +
      (-Complex.I * (action : ℂ)) • cyclicBoundary j f := by
  rw [finiteMomentum, map_smul, finiteCentralDifference_embedding, smul_add]

theorem native_momentum_tendsto (action : ℝ) (f : Domain) :
    Tendsto (fun j => finiteInclusion (dyadicSize j)
      (finiteMomentum j action ((finiteInclusion (dyadicSize j)).adjoint (inclusion f))))
      atTop (𝓝 (inclusion (momentum action f))) := by
  simp_rw [finiteMomentum_embedding]
  have ht := (projected_central_momentum_tendsto action f).add
    ((cyclicBoundary_schwartz_tendsto f).const_smul (-Complex.I * (action : ℂ)))
  simpa only [smul_zero, add_zero] using ht

theorem native_momentum_graph_schwartz (action : ℝ) (f : Domain) :
    Tendsto (fun j =>
      (finiteInclusion (dyadicSize j) ((finiteInclusion (dyadicSize j)).adjoint (inclusion f)),
       finiteInclusion (dyadicSize j)
         (finiteMomentum j action ((finiteInclusion (dyadicSize j)).adjoint (inclusion f)))))
      atTop (𝓝 (inclusion f, maximalMomentum action (momentumDomain action f))) := by
  have hfirst : Tendsto (fun j => finiteInclusion (dyadicSize j)
      ((finiteInclusion (dyadicSize j)).adjoint (inclusion f))) atTop (𝓝 (inclusion f)) := by
    simpa only [finiteInclusion_comp_adjoint_eq_projection] using dyadicProjection_tendsto (inclusion f)
  simpa only [maximalMomentum_on_schwartz] using hfirst.prodMk_nhds (native_momentum_tendsto action f)

theorem native_canonical_graph_schwartz (action : ℝ) (f : Domain) :
    Tendsto (fun j =>
      (finiteInclusion (dyadicSize j) ((finiteInclusion (dyadicSize j)).adjoint (inclusion f)),
       finiteL2 (dyadicSize j)
         (finitePosition j ((finiteInclusion (dyadicSize j)).adjoint (inclusion f))),
       finiteInclusion (dyadicSize j)
         (finiteMomentum j action ((finiteInclusion (dyadicSize j)).adjoint (inclusion f)))))
      atTop (𝓝 (inclusion f, maximalPosition (positionDomain f),
        maximalMomentum action (momentumDomain action f))) := by
  have hx := native_position_graph_maximal (positionDomain f)
  have hp := native_momentum_graph_schwartz action f
  exact hp.fst_nhds.prodMk_nhds (hx.snd_nhds.prodMk_nhds hp.snd_nhds)

end RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Instances.RealVectorSpace
import RecognitionPhysics.Derivation.Cost.CalibrationBoundary.LogEmbedding

namespace RecognitionPhysics.Derivation
namespace Cost
namespace CalibrationBoundary

noncomputable section

open Set Filter
open scoped Topology

namespace PositiveRationals

def LocallyBoundedAtZero (f : logLattice → ℝ) : Prop :=
  ∃ U ∈ 𝓝 (0 : logLattice), ∃ B : ℝ, ∀ x ∈ U, |f x| ≤ B

def IsLinearRestriction (f : logLattice → ℝ) : Prop :=
  ∃ lam : ℝ, ∀ x : logLattice, f x = lam * (x : ℝ)

def coshCost (a : logLattice → ℝ) (x : logLattice) : ℝ :=
  Real.cosh (a x) - 1

def linearCoshCost (lam : ℝ) (x : logLattice) : ℝ :=
  Real.cosh (lam * (x : ℝ)) - 1

@[simp] theorem coshCost_of_linear (lam : ℝ) :
    coshCost (fun x : logLattice => lam * (x : ℝ)) = linearCoshCost lam := by
  rfl

theorem linearRestriction_continuous (f : logLattice →+ ℝ)
    (hf : IsLinearRestriction f) : Continuous f := by
  rcases hf with ⟨lam, hlam⟩
  have hcont : Continuous fun x : logLattice => lam * (x : ℝ) :=
    continuous_const.mul continuous_subtype_val
  exact hcont.congr fun x => (hlam x).symm

theorem locallyBoundedAtZero_of_continuousAt (f : logLattice →+ ℝ)
    (hf : ContinuousAt f 0) : LocallyBoundedAtZero f := by
  refine ⟨f ⁻¹' Metric.ball (0 : ℝ) 1, ?_, 1, ?_⟩
  · have hpre : f ⁻¹' Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : logLattice) := by
      exact hf (by simpa [f.map_zero] using Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    exact hpre
  · intro x hx
    exact le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hx)

theorem continuousAt_zero_of_locallyBoundedAtZero (f : logLattice →+ ℝ)
    (hf : LocallyBoundedAtZero f) : ContinuousAt f 0 := by
  rcases hf with ⟨U, hU, B, hB⟩
  have hbounded : Bornology.IsBounded (f '' U) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨max B 0, ?_⟩
    rintro y ⟨x, hxU, rfl⟩
    simpa [Real.norm_eq_abs] using (hB x hxU).trans (le_max_left B 0)
  exact (f.continuous_of_isBounded_nhds_zero hU hbounded).continuousAt

theorem continuousAt_zero_iff_locallyBoundedAtZero (f : logLattice →+ ℝ) :
    ContinuousAt f 0 ↔ LocallyBoundedAtZero f :=
  ⟨locallyBoundedAtZero_of_continuousAt f, continuousAt_zero_of_locallyBoundedAtZero f⟩

private noncomputable def continuousExtension (f : logLattice →+ ℝ) (_hf : Continuous f) :
    ℝ → ℝ :=
  dense_logLattice.extend f

private theorem continuousExtension_continuous (f : logLattice →+ ℝ) (hf : Continuous f) :
    Continuous (continuousExtension f hf) := by
  let i : logLattice → ℝ := fun x => x
  have hi : IsUniformInducing i := isUniformInducing_val (logLattice : Set ℝ)
  have hd : DenseRange i := by
    simpa [i, DenseRange, Subtype.range_val] using dense_logLattice
  have hfu : UniformContinuous f := uniformContinuous_addMonoidHom_of_continuous hf
  simpa [continuousExtension, Dense.extend] using
    (uniformContinuous_uniformly_extend hi hd hfu).continuous

private theorem continuousExtension_apply (f : logLattice →+ ℝ) (hf : Continuous f)
    (x : logLattice) : continuousExtension f hf x = f x := by
  simpa [continuousExtension] using dense_logLattice.extend_eq hf x

private theorem continuousExtension_add (f : logLattice →+ ℝ) (hf : Continuous f)
    (x y : ℝ) :
    continuousExtension f hf (x + y) =
      continuousExtension f hf x + continuousExtension f hf y := by
  let i : logLattice → ℝ := fun x => x
  have hd : DenseRange i := by
    simpa [i, DenseRange, Subtype.range_val] using dense_logLattice
  let F := continuousExtension f hf
  have hF : Continuous F := continuousExtension_continuous f hf
  change F (x + y) = F x + F y
  refine DenseRange.induction_on₂ hd ?_ ?_ x y
  · exact isClosed_eq (hF.comp continuous_add) ((hF.comp continuous_fst).add (hF.comp continuous_snd))
  · intro a b
    dsimp [F, i]
    rw [continuousExtension_apply f hf a, continuousExtension_apply f hf b]
    simpa [f.map_add] using continuousExtension_apply f hf (a + b)

private noncomputable def continuousExtensionAddHom (f : logLattice →+ ℝ) (hf : Continuous f) :
    ℝ →+ ℝ where
  toFun := continuousExtension f hf
  map_zero' := by
    simpa using continuousExtension_apply f hf (0 : logLattice)
  map_add' := continuousExtension_add f hf

private theorem continuousExtensionAddHom_continuous (f : logLattice →+ ℝ) (hf : Continuous f) :
    Continuous (continuousExtensionAddHom f hf) :=
  continuousExtension_continuous f hf

private theorem continuousExtensionAddHom_apply (f : logLattice →+ ℝ) (hf : Continuous f)
    (x : logLattice) : continuousExtensionAddHom f hf x = f x :=
  continuousExtension_apply f hf x

private theorem continuous_addHom_real_linear (F : ℝ →+ ℝ) (hF : Continuous F) :
    ∀ x : ℝ, F x = F 1 * x := by
  intro x
  let L := F.toRealLinearMap hF
  have h := L.map_smul x (1 : ℝ)
  simpa [L, smul_eq_mul, mul_comm] using h

theorem isLinearRestriction_of_continuous (f : logLattice →+ ℝ) (hf : Continuous f) :
    IsLinearRestriction f := by
  let F := continuousExtensionAddHom f hf
  refine ⟨F 1, ?_⟩
  intro x
  rw [← continuousExtensionAddHom_apply f hf x]
  exact continuous_addHom_real_linear F (continuousExtensionAddHom_continuous f hf) x

theorem continuousAt_zero_iff_isLinearRestriction (f : logLattice →+ ℝ) :
    ContinuousAt f 0 ↔ IsLinearRestriction f := by
  constructor
  · intro hf0
    exact isLinearRestriction_of_continuous f (continuous_of_continuousAt_zero f hf0)
  · intro hf
    exact (linearRestriction_continuous f hf).continuousAt

theorem locallyBoundedAtZero_iff_isLinearRestriction (f : logLattice →+ ℝ) :
    LocallyBoundedAtZero f ↔ IsLinearRestriction f := by
  rw [← continuousAt_zero_iff_locallyBoundedAtZero, continuousAt_zero_iff_isLinearRestriction]

theorem coshCost_nonneg (a : logLattice → ℝ) (x : logLattice) :
    0 ≤ coshCost a x := by
  dsimp [coshCost]
  linarith [Real.one_le_cosh (a x)]

theorem abs_le_arcosh_of_coshCost_le {a : logLattice → ℝ} {x : logLattice} {C : ℝ}
    (hC : coshCost a x ≤ C) : |a x| ≤ Real.arcosh (C + 1) := by
  have hC0 : 0 ≤ C := (coshCost_nonneg a x).trans hC
  have hC1 : 1 ≤ C + 1 := by linarith
  have hcosh : Real.cosh (a x) ≤ C + 1 := by
    dsimp [coshCost] at hC
    linarith
  have hcosh' : Real.cosh (a x) ≤ Real.cosh (Real.arcosh (C + 1)) := by
    simpa [Real.cosh_arcosh hC1] using hcosh
  have habs : |a x| ≤ |Real.arcosh (C + 1)| := Real.cosh_le_cosh.mp hcosh'
  simpa [abs_of_nonneg (Real.arcosh_nonneg hC1)] using habs

theorem locallyBoundedAtZero_of_coshCost_bddAbove_on_open (f : logLattice →+ ℝ)
    {U : Set logLattice} (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hUbdd : BddAbove (coshCost f '' U)) : LocallyBoundedAtZero f := by
  rcases hUne with ⟨x₀, hx₀U⟩
  rcases hUbdd with ⟨C, hC⟩
  let V : Set logLattice := {z | x₀ + z ∈ U}
  have hV : V ∈ 𝓝 (0 : logLattice) := by
    have hpre : (fun z : logLattice => x₀ + z) ⁻¹' U ∈ 𝓝 (0 : logLattice) :=
      (continuous_const.add continuous_id).continuousAt
        (hUopen.mem_nhds (by simpa using hx₀U : x₀ + (0 : logLattice) ∈ U))
    simpa [V] using hpre
  refine ⟨V, hV, Real.arcosh (C + 1) + |f x₀|, ?_⟩
  intro z hzV
  have hzU : x₀ + z ∈ U := hzV
  have hmem : coshCost f (x₀ + z) ∈ coshCost f '' U := ⟨x₀ + z, hzU, rfl⟩
  have hcost : coshCost f (x₀ + z) ≤ C := hC hmem
  have hsum := abs_le_arcosh_of_coshCost_le (a := f) hcost
  calc
    |f z| = |f (x₀ + z) - f x₀| := by simp [f.map_add]
    _ ≤ |f (x₀ + z)| + |f x₀| := by
      simpa [sub_eq_add_neg] using abs_add_le (f (x₀ + z)) (-f x₀)
    _ ≤ Real.arcosh (C + 1) + |f x₀| := add_le_add hsum le_rfl

theorem coshCost_bddAbove_on_open_imp_linear (f : logLattice →+ ℝ)
    {U : Set logLattice} (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hUbdd : BddAbove (coshCost f '' U)) : IsLinearRestriction f :=
  (locallyBoundedAtZero_iff_isLinearRestriction f).mp
    (locallyBoundedAtZero_of_coshCost_bddAbove_on_open f hUopen hUne hUbdd)

theorem coshCost_not_bddAbove_on_nonempty_open_of_not_linear (f : logLattice →+ ℝ)
    (hf : ¬ IsLinearRestriction f) :
    ∀ ⦃U : Set logLattice⦄, IsOpen U → U.Nonempty → ¬ BddAbove (coshCost f '' U) := by
  intro U hUopen hUne hUbdd
  exact hf (coshCost_bddAbove_on_open_imp_linear f hUopen hUne hUbdd)

end PositiveRationals

end

end CalibrationBoundary
end Cost
end RecognitionPhysics.Derivation

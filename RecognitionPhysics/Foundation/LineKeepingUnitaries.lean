import Mathlib

namespace RecognitionPhysics
namespace Foundation
namespace LineKeepingUnitaries

open Complex NormedSpace selfAdjoint Unitary Topology
open scoped ComplexConjugate InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

noncomputable def lineOp (v₀ : E) : E →L[ℂ] E := (innerSL ℂ v₀).smulRight v₀

omit [CompleteSpace E] in
theorem lineOp_apply (v₀ x : E) : lineOp v₀ x = ⟪v₀, x⟫_ℂ • v₀ := rfl

theorem isSelfAdjoint_lineOp (v₀ : E) : IsSelfAdjoint (lineOp v₀) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, lineOp_apply, inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

def lineKeeping (v₀ : E) : Subgroup (unitary (E →L[ℂ] E)) where
  carrier := {u | Commute (u : E →L[ℂ] E) (lineOp v₀)}
  mul_mem' {a b} ha hb := by
    show Commute ((a * b : unitary (E →L[ℂ] E)) : E →L[ℂ] E) (lineOp v₀)
    rw [Submonoid.coe_mul]
    exact Commute.mul_left ha hb
  one_mem' := by
    show Commute ((1 : unitary (E →L[ℂ] E)) : E →L[ℂ] E) (lineOp v₀)
    rw [OneMemClass.coe_one]
    exact Commute.one_left _
  inv_mem' {a} ha := by
    show Commute ((a⁻¹ : unitary (E →L[ℂ] E)) : E →L[ℂ] E) (lineOp v₀)
    rw [← Unitary.star_eq_inv, Unitary.coe_star]
    have h := Commute.star_star ha
    rwa [(isSelfAdjoint_lineOp v₀).star_eq] at h

theorem mem_lineKeeping {v₀ : E} {u : unitary (E →L[ℂ] E)} :
    u ∈ lineKeeping v₀ ↔ Commute (u : E →L[ℂ] E) (lineOp v₀) := Iff.rfl

theorem star_commute_of_mem {v₀ : E} {u : unitary (E →L[ℂ] E)} (hu : u ∈ lineKeeping v₀) :
    Commute (star (u : E →L[ℂ] E)) (lineOp v₀) := by
  have h := Commute.star_star (mem_lineKeeping.mp hu)
  rwa [(isSelfAdjoint_lineOp v₀).star_eq] at h

theorem inner_unitary (u : unitary (E →L[ℂ] E)) (a b : E) :
    ⟪(u : E →L[ℂ] E) a, (u : E →L[ℂ] E) b⟫_ℂ = ⟪a, b⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_apply,
    Unitary.star_mul_self_of_mem u.2, ContinuousLinearMap.one_apply]

theorem mem_lineKeeping_iff_line {v₀ : E} (hv : v₀ ≠ 0) (u : unitary (E →L[ℂ] E)) :
    u ∈ lineKeeping v₀ ↔ ∃ c : ℂ, (u : E →L[ℂ] E) v₀ = c • v₀ := by
  have hvv : ⟪v₀, v₀⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hv
  constructor
  · intro h
    have h1 := congrArg (fun T : E →L[ℂ] E => T v₀) (mem_lineKeeping.mp h).eq
    simp only [ContinuousLinearMap.mul_apply, lineOp_apply, map_smul] at h1
    refine ⟨(⟪v₀, v₀⟫_ℂ)⁻¹ * ⟪v₀, (u : E →L[ℂ] E) v₀⟫_ℂ, ?_⟩
    rw [mul_smul, ← h1, inv_smul_smul₀ hvv]
  · rintro ⟨c, hc⟩
    have hcc : (starRingEnd ℂ) c * c = 1 := by
      have h := inner_unitary u v₀ v₀
      rw [hc, inner_smul_left, inner_smul_right, ← mul_assoc] at h
      exact mul_right_cancel₀ hvv (h.trans (one_mul _).symm)
    have hc0 : c ≠ 0 := fun h0 => by rw [h0, mul_zero] at hcc; exact zero_ne_one hcc
    have hstar : (star (u : E →L[ℂ] E)) v₀ = (starRingEnd ℂ) c • v₀ := by
      have h := congrArg (fun T : E →L[ℂ] E => T v₀) (Unitary.star_mul_self_of_mem u.2)
      simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply, hc, map_smul] at h
      have hinv : (starRingEnd ℂ) c = c⁻¹ := eq_inv_of_mul_eq_one_left hcc
      rw [hinv]
      calc (star (u : E →L[ℂ] E)) v₀ = c⁻¹ • (c • (star (u : E →L[ℂ] E)) v₀) := (inv_smul_smul₀ hc0 _).symm
        _ = c⁻¹ • v₀ := by rw [h]
    show (u : E →L[ℂ] E) * lineOp v₀ = lineOp v₀ * u
    ext x
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, lineOp_apply, lineOp_apply, map_smul, hc,
      ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hstar, inner_smul_left,
      Complex.conj_conj, smul_smul, mul_comm]

section FiniteDim

variable [FiniteDimensional ℂ E]

noncomputable def endAlgEquiv : Module.End ℂ E ≃ₐ[ℂ] (E →L[ℂ] E) :=
  AlgEquiv.ofLinearEquiv LinearMap.toContinuousLinearMap (by ext; rfl) (fun _ _ => by ext; rfl)

omit [CompleteSpace E] in

theorem spectrum_finite (T : E →L[ℂ] E) : (spectrum ℂ T).Finite := by
  have h : endAlgEquiv (T : Module.End ℂ E) = T := by ext; rfl
  rw [← h, AlgEquiv.spectrum_eq]
  exact Module.End.finite_spectrum _

noncomputable def halfAngle (z : ℂ) : ℂ := Complex.exp (((arg z / 2 : ℝ) : ℂ) * I)

theorem norm_halfAngle (z : ℂ) : ‖halfAngle z‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem halfAngle_mul_self {z : ℂ} (hz : ‖z‖ = 1) : halfAngle z * halfAngle z = z := by
  unfold halfAngle
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_halves]
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at h
  exact h

theorem halfAngle_ne_neg_one (z : ℂ) : halfAngle z ≠ -1 := by
  intro h
  have hre := congrArg Complex.re h
  unfold halfAngle at hre
  rw [Complex.exp_ofReal_mul_I_re, Complex.neg_re, Complex.one_re] at hre
  have hcos : 0 ≤ Real.cos (arg z / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith [Complex.arg_le_pi z]⟩
  linarith

noncomputable def halfRoot (u : unitary (E →L[ℂ] E)) : E →L[ℂ] E := cfc halfAngle (u : E →L[ℂ] E)

theorem halfAngle_continuousOn (u : unitary (E →L[ℂ] E)) :
    ContinuousOn halfAngle (spectrum ℂ (u : E →L[ℂ] E)) :=
  (spectrum_finite _).continuousOn _

theorem spectrum_halfRoot (u : unitary (E →L[ℂ] E)) :
    spectrum ℂ (halfRoot u) = halfAngle '' spectrum ℂ (u : E →L[ℂ] E) :=
  cfc_map_spectrum halfAngle (u : E →L[ℂ] E) (ha := isStarNormal_of_mem_unitary u.2)
    (hf := halfAngle_continuousOn u)

theorem halfRoot_mem (u : unitary (E →L[ℂ] E)) : halfRoot u ∈ unitary (E →L[ℂ] E) := by
  rw [unitary_iff_isStarNormal_and_spectrum_subset_unitary, spectrum_halfRoot]
  refine ⟨by unfold halfRoot; infer_instance, ?_⟩
  rintro _ ⟨z, _, rfl⟩
  rw [SetLike.mem_coe, Unitary.mem_iff, Complex.star_def, Complex.conj_mul', Complex.mul_conj', norm_halfAngle]
  simp

theorem halfRoot_mul_self (u : unitary (E →L[ℂ] E)) : halfRoot u * halfRoot u = u := by
  unfold halfRoot
  rw [← cfc_mul halfAngle halfAngle (u : E →L[ℂ] E) (hf := halfAngle_continuousOn u)
    (hg := halfAngle_continuousOn u)]
  conv_rhs => rw [← cfc_id' ℂ (u : E →L[ℂ] E) (ha := isStarNormal_of_mem_unitary u.2)]
  apply cfc_congr
  intro z hz
  exact halfAngle_mul_self (mem_sphere_zero_iff_norm.mp (spectrum.subset_circle_of_unitary u.2 hz))

omit [FiniteDimensional ℂ E] in

theorem halfRoot_commute {v₀ : E} {u : unitary (E →L[ℂ] E)} (hu : u ∈ lineKeeping v₀) :
    Commute (halfRoot u) (lineOp v₀) :=
  Commute.cfc (mem_lineKeeping.mp hu) (star_commute_of_mem hu) halfAngle

end FiniteDim

theorem joinedIn_of_norm_lt_two {v₀ : E} {w : unitary (E →L[ℂ] E)} (hw : w ∈ lineKeeping v₀)
    (hnorm : ‖(w : E →L[ℂ] E) - 1‖ < 2) :
    JoinedIn (lineKeeping v₀ : Set (unitary (E →L[ℂ] E))) 1 w := by
  have hx : Commute ((argSelfAdjoint w : selfAdjoint (E →L[ℂ] E)) : E →L[ℂ] E) (lineOp v₀) := by
    rw [Unitary.argSelfAdjoint_coe]
    exact Commute.cfc (mem_lineKeeping.mp hw) (star_commute_of_mem hw) _
  refine ⟨(expUnitaryPathToOne (argSelfAdjoint w)).cast rfl (expUnitary_argSelfAdjoint hnorm).symm, fun t => ?_⟩
  simp only [Path.cast_coe, selfAdjoint.expUnitaryPathToOne_apply]
  rw [SetLike.mem_coe, mem_lineKeeping, selfAdjoint.expUnitary_coe]
  have hsmul : Commute (lineOp v₀) (I • (((t : ℝ) • argSelfAdjoint w : selfAdjoint (E →L[ℂ] E)) : E →L[ℂ] E)) := by
    rw [selfAdjoint.val_smul]
    exact (hx.symm.smul_right (t : ℝ)).smul_right I
  exact (Commute.exp_right ℂ hsmul).symm

variable [FiniteDimensional ℂ E]

theorem joinedIn_one {v₀ : E} {u : unitary (E →L[ℂ] E)} (hu : u ∈ lineKeeping v₀) :
    JoinedIn (lineKeeping v₀ : Set (unitary (E →L[ℂ] E))) 1 u := by
  set r : unitary (E →L[ℂ] E) := ⟨halfRoot u, halfRoot_mem u⟩ with hr
  have hrK : r ∈ lineKeeping v₀ := halfRoot_commute hu
  have hr2 : ‖(r : E →L[ℂ] E) - 1‖ < 2 := by
    rw [Unitary.norm_sub_one_lt_two_iff r.2]
    show (-1 : ℂ) ∉ spectrum ℂ (halfRoot u)
    rw [spectrum_halfRoot]
    rintro ⟨z, _, hz⟩
    exact halfAngle_ne_neg_one z hz
  obtain ⟨γ, hγ⟩ := joinedIn_of_norm_lt_two hrK hr2
  have hrr : r * r = u := Subtype.ext (halfRoot_mul_self u)
  refine ⟨(γ.mul γ).cast (one_mul 1).symm hrr.symm, fun t => ?_⟩
  simp only [Path.cast_coe, Path.mul_apply]
  exact (lineKeeping v₀).mul_mem (hγ t) (hγ t)

theorem isPathConnected_lineKeeping (v₀ : E) :
    IsPathConnected (lineKeeping v₀ : Set (unitary (E →L[ℂ] E))) :=
  ⟨1, (lineKeeping v₀).one_mem, fun _ hy => joinedIn_one hy⟩

theorem lineKeeping_le_of_nhds (v₀ : E) {G : Subgroup (unitary (E →L[ℂ] E))}
    {O : Set (unitary (E →L[ℂ] E))} (hO : IsOpen O) (h1 : (1 : unitary (E →L[ℂ] E)) ∈ O)
    (hOG : O ∩ (lineKeeping v₀ : Set (unitary (E →L[ℂ] E))) ⊆ G) : lineKeeping v₀ ≤ G := by
  set K := lineKeeping v₀
  set H : Subgroup K := G.subgroupOf K
  have hnhds : (H : Set K) ∈ 𝓝 (1 : K) := by
    have hpre : (Subtype.val ⁻¹' O : Set K) ∈ 𝓝 (1 : K) := (hO.preimage continuous_subtype_val).mem_nhds h1
    refine Filter.mem_of_superset hpre fun x hx => ?_
    exact Subgroup.mem_subgroupOf.mpr (hOG ⟨hx, x.2⟩)
  have hopen : IsOpen (H : Set K) := Subgroup.isOpen_of_mem_nhds H hnhds
  have hclosed : IsClosed (H : Set K) := Subgroup.isClosed_of_isOpen H hopen
  haveI : PathConnectedSpace K := isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_lineKeeping v₀)
  have huniv : (H : Set K) = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨1, H.one_mem⟩
  intro x hx
  have hmem : (⟨x, hx⟩ : K) ∈ (H : Set K) := huniv ▸ Set.mem_univ _
  exact Subgroup.mem_subgroupOf.mp hmem

theorem lineKeeping_le_of_nhds_op (v₀ : E) {G : Subgroup (unitary (E →L[ℂ] E))}
    {O : Set (E →L[ℂ] E)} (hO : IsOpen O) (h1 : (1 : E →L[ℂ] E) ∈ O)
    (hOG : ∀ u ∈ lineKeeping v₀, (u : E →L[ℂ] E) ∈ O → u ∈ G) : lineKeeping v₀ ≤ G :=
  lineKeeping_le_of_nhds v₀ (O := Subtype.val ⁻¹' O) (hO.preimage continuous_subtype_val)
    (by rw [Set.mem_preimage, OneMemClass.coe_one]; exact h1) (fun u hu => hOG u hu.2 hu.1)

end LineKeepingUnitaries
end Foundation
end RecognitionPhysics

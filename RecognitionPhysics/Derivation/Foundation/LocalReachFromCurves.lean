import Mathlib

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace LocalReachFromCurves

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def tangentLine (v0 : E) : Submodule ℝ (E →L[ℂ] E) where
  carrier := {X | star X = -X ∧ ∃ c : ℂ, X v0 = c • v0}
  add_mem' := by
    rintro X Y ⟨hX, c, hc⟩ ⟨hY, d, hd⟩
    refine ⟨by rw [star_add, hX, hY, neg_add], c + d, ?_⟩
    rw [ContinuousLinearMap.add_apply, hc, hd, add_smul]
  zero_mem' := ⟨by rw [star_zero, neg_zero], 0, by simp⟩
  smul_mem' := by
    rintro r X ⟨hX, c, hc⟩
    refine ⟨?_, (r : ℂ) * c, ?_⟩
    · rw [star_smul, hX, smul_neg, star_trivial]
    · rw [ContinuousLinearMap.smul_apply, hc, mul_smul, Complex.coe_smul]

noncomputable def cayley (u : E →L[ℂ] E) : E →L[ℂ] E := (1 - u) * Ring.inverse (1 + u)

omit [FiniteDimensional ℂ E] in
theorem cayley_one : cayley (1 : E →L[ℂ] E) = 0 := by
  simp [cayley]

omit [FiniteDimensional ℂ E] in
theorem one_add_cayley {u : E →L[ℂ] E} (hu : IsUnit (1 + u)) :
    1 + cayley u = (2 : ℂ) • Ring.inverse (1 + u) := by
  have h1 : (1 + u) * Ring.inverse (1 + u) = 1 := Ring.mul_inverse_cancel _ hu
  calc 1 + cayley u = (1 + u) * Ring.inverse (1 + u) + (1 - u) * Ring.inverse (1 + u) := by rw [h1, cayley]
    _ = ((1 + u) + (1 - u)) * Ring.inverse (1 + u) := by rw [← add_mul]
    _ = (2 : ℂ) • Ring.inverse (1 + u) := by
      rw [show (1 + u) + (1 - u) = (2 : ℂ) • (1 : E →L[ℂ] E) by rw [two_smul]; abel, smul_mul_assoc, one_mul]

omit [FiniteDimensional ℂ E] in
theorem one_sub_cayley {u : E →L[ℂ] E} (hu : IsUnit (1 + u)) :
    1 - cayley u = (2 : ℂ) • (u * Ring.inverse (1 + u)) := by
  have h1 : (1 + u) * Ring.inverse (1 + u) = 1 := Ring.mul_inverse_cancel _ hu
  calc 1 - cayley u = (1 + u) * Ring.inverse (1 + u) - (1 - u) * Ring.inverse (1 + u) := by rw [h1, cayley]
    _ = ((1 + u) - (1 - u)) * Ring.inverse (1 + u) := by rw [← sub_mul]
    _ = (2 : ℂ) • (u * Ring.inverse (1 + u)) := by
      rw [show (1 + u) - (1 - u) = (2 : ℂ) • u by rw [two_smul]; abel, smul_mul_assoc]

omit [FiniteDimensional ℂ E] in
theorem ringInverse_one_add_cayley {u : E →L[ℂ] E} (hu : IsUnit (1 + u)) :
    Ring.inverse (1 + cayley u) = (1 / 2 : ℂ) • (1 + u) := by
  have h1 : (1 + u) * Ring.inverse (1 + u) = 1 := Ring.mul_inverse_cancel _ hu
  have h2 : Ring.inverse (1 + u) * (1 + u) = 1 := Ring.inverse_mul_cancel _ hu
  let w : (E →L[ℂ] E)ˣ :=
    { val := 1 + cayley u
      inv := (1 / 2 : ℂ) • (1 + u)
      val_inv := by
        rw [one_add_cayley hu, smul_mul_smul_comm, h2]
        norm_num
      inv_val := by
        rw [one_add_cayley hu, smul_mul_smul_comm, h1]
        norm_num }
  exact Ring.inverse_unit w

omit [FiniteDimensional ℂ E] in
theorem isUnit_one_add_cayley {u : E →L[ℂ] E} (hu : IsUnit (1 + u)) : IsUnit (1 + cayley u) := by
  have h1 : (1 + u) * Ring.inverse (1 + u) = 1 := Ring.mul_inverse_cancel _ hu
  have h2 : Ring.inverse (1 + u) * (1 + u) = 1 := Ring.inverse_mul_cancel _ hu
  refine ⟨⟨1 + cayley u, (1 / 2 : ℂ) • (1 + u), ?_, ?_⟩, rfl⟩
  · rw [one_add_cayley hu, smul_mul_smul_comm, h2]
    norm_num
  · rw [one_add_cayley hu, smul_mul_smul_comm, h1]
    norm_num

omit [FiniteDimensional ℂ E] in

theorem cayley_cayley {u : E →L[ℂ] E} (hu : IsUnit (1 + u)) : cayley (cayley u) = u := by
  have h2 : Ring.inverse (1 + u) * (1 + u) = 1 := Ring.inverse_mul_cancel _ hu
  rw [cayley, one_sub_cayley hu, ringInverse_one_add_cayley hu, smul_mul_smul_comm, mul_assoc, h2, mul_one]
  norm_num

omit [FiniteDimensional ℂ E] in
theorem ringInverse_commute {u : E →L[ℂ] E} (hu : IsUnit (1 + u)) :
    Ring.inverse (1 + u) * u = u * Ring.inverse (1 + u) := by
  have h1 : (1 + u) * Ring.inverse (1 + u) = 1 := Ring.mul_inverse_cancel _ hu
  have h2 : Ring.inverse (1 + u) * (1 + u) = 1 := Ring.inverse_mul_cancel _ hu
  have hc : (1 + u) * u = u * (1 + u) := by rw [add_mul, mul_add, one_mul, mul_one]
  calc Ring.inverse (1 + u) * u = Ring.inverse (1 + u) * u * ((1 + u) * Ring.inverse (1 + u)) := by rw [h1, mul_one]
    _ = Ring.inverse (1 + u) * ((u * (1 + u)) * Ring.inverse (1 + u)) := by simp only [mul_assoc]
    _ = Ring.inverse (1 + u) * (((1 + u) * u) * Ring.inverse (1 + u)) := by rw [hc]
    _ = (Ring.inverse (1 + u) * (1 + u)) * (u * Ring.inverse (1 + u)) := by simp only [mul_assoc]
    _ = u * Ring.inverse (1 + u) := by rw [h2, one_mul]

theorem star_cayley {u : E →L[ℂ] E} (hu1 : star u * u = 1) (hu2 : u * star u = 1) (hu : IsUnit (1 + u)) :
    star (cayley u) = -cayley u := by
  have h1 : (1 + u) * Ring.inverse (1 + u) = 1 := Ring.mul_inverse_cancel _ hu
  have h2 : Ring.inverse (1 + u) * (1 + u) = 1 := Ring.inverse_mul_cancel _ hu

  have hinv : Ring.inverse (1 + star u) = Ring.inverse (1 + u) * u := by
    have e1 : (1 + star u) * (Ring.inverse (1 + u) * u) = 1 := by
      have : 1 + star u = star u * (1 + u) := by rw [mul_add, mul_one, hu1, add_comm]
      rw [this, mul_assoc, ← mul_assoc (1 + u), h1, one_mul, hu1]
    have e2 : (Ring.inverse (1 + u) * u) * (1 + star u) = 1 := by
      rw [mul_assoc, mul_add, mul_one, hu2, show u + 1 = 1 + u from add_comm u 1, h2]
    exact Ring.inverse_unit ⟨1 + star u, Ring.inverse (1 + u) * u, e1, e2⟩
  rw [cayley, star_mul, ← Ring.inverse_star, star_add, star_one, star_sub, star_one, hinv]
  have hc := ringInverse_commute hu
  calc Ring.inverse (1 + u) * u * (1 - star u) = Ring.inverse (1 + u) * (u - u * star u) := by
        rw [mul_assoc, mul_sub, mul_one]
    _ = Ring.inverse (1 + u) * (u - 1) := by rw [hu2]
    _ = -(Ring.inverse (1 + u) * (1 - u)) := by rw [← mul_neg, neg_sub]
    _ = -((1 - u) * Ring.inverse (1 + u)) := by rw [mul_sub, sub_mul, mul_one, one_mul, hc]

omit [FiniteDimensional ℂ E] in

theorem cayley_apply_of_line {u : E →L[ℂ] E} (hu : IsUnit (1 + u)) {v0 : E} (hv0 : v0 ≠ 0) {c : ℂ}
    (hc : u v0 = c • v0) : ∃ d : ℂ, cayley u v0 = d • v0 := by
  have h2 : Ring.inverse (1 + u) * (1 + u) = 1 := Ring.inverse_mul_cancel _ hu
  have hpl : (1 + u) v0 = (1 + c) • v0 := by
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply, hc, add_smul, one_smul]
  have hR : (1 + c) • Ring.inverse (1 + u) v0 = v0 := by
    rw [← ContinuousLinearMap.map_smul, ← hpl, ← ContinuousLinearMap.mul_apply, h2, ContinuousLinearMap.one_apply]
  have hc1 : 1 + c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hR
    exact hv0 hR.symm
  have hRv : Ring.inverse (1 + u) v0 = (1 + c)⁻¹ • v0 := by
    rw [← hR, smul_smul, inv_mul_cancel₀ hc1, one_smul, hR]
  refine ⟨(1 + c)⁻¹ * (1 - c), ?_⟩
  rw [cayley, ContinuousLinearMap.mul_apply, hRv, ContinuousLinearMap.map_smul, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply, hc, ← one_smul ℂ v0, smul_smul, ← sub_smul, smul_smul, mul_one, one_smul]

noncomputable def twoUnit : (E →L[ℂ] E)ˣ where
  val := 1 + 1
  inv := (1 / 2 : ℂ) • 1
  val_inv := by
    rw [mul_smul_comm, mul_one, ← two_smul ℂ (1 : E →L[ℂ] E), smul_smul]
    norm_num
  inv_val := by
    rw [smul_mul_assoc, one_mul, ← two_smul ℂ (1 : E →L[ℂ] E), smul_smul]
    norm_num

theorem hasStrictFDerivAt_cayley_one :
    HasStrictFDerivAt (cayley (E := E)) (-(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (E →L[ℂ] E)) 1 := by
  have ha : HasStrictFDerivAt (fun u : E →L[ℂ] E => 1 - u) (-ContinuousLinearMap.id ℝ (E →L[ℂ] E)) 1 :=
    (hasStrictFDerivAt_id (1 : E →L[ℂ] E)).const_sub 1
  have hinv := hasStrictFDerivAt_ringInverse (𝕜 := ℝ) (twoUnit (E := E))
  have hadd : HasStrictFDerivAt (fun u : E →L[ℂ] E => 1 + u) (ContinuousLinearMap.id ℝ (E →L[ℂ] E)) 1 :=
    (hasStrictFDerivAt_id (1 : E →L[ℂ] E)).const_add 1
  have hb : HasStrictFDerivAt (fun u : E →L[ℂ] E => Ring.inverse (1 + u))
      ((-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℂ] E) ↑(twoUnit (E := E))⁻¹ ↑(twoUnit (E := E))⁻¹).comp
        (ContinuousLinearMap.id ℝ (E →L[ℂ] E))) 1 :=
    hinv.comp (1 : E →L[ℂ] E) hadd
  have hc := ha.mul' hb
  have h2 : Ring.inverse ((1 : E →L[ℂ] E) + 1) = (1 / 2 : ℂ) • 1 := Ring.inverse_unit (twoUnit (E := E))
  refine hc.congr_fderiv (ContinuousLinearMap.ext fun H => ?_)
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, sub_self,
    smul_eq_mul, zero_mul, zero_add, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, h2,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, mul_smul_comm, mul_one, smul_neg, neg_smul]
  congr 1
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.coe_smul]

noncomputable def curveProd {m : ℕ} (γ : Fin m → ℝ → E →L[ℂ] E) (t : Fin m → ℝ) : E →L[ℂ] E :=
  ((List.finRange m).map (fun i => γ i (t i))).prod

set_option maxHeartbeats 1000000 in

theorem hasStrictFDerivAt_curveProd {m : ℕ} (γ : Fin m → ℝ → E →L[ℂ] E) (X : Fin m → E →L[ℂ] E)
    (h0 : ∀ i, γ i 0 = 1) (hd : ∀ i, HasStrictDerivAt (γ i) (X i) 0) :
    HasStrictFDerivAt (curveProd γ)
      (∑ i, (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).smulRight (X i)) 0 := by
  let Gf : (Fin m → ℝ) → (Fin m → E →L[ℂ] E) := fun t i => γ i (t i)
  let G' : (Fin m → ℝ) →L[ℝ] (Fin m → E →L[ℂ] E) :=
    ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).smulRight (X i)
  have hG : HasStrictFDerivAt Gf G' 0 := by
    apply hasStrictFDerivAt_pi''
    intro i
    have hp : HasStrictFDerivAt (fun t : Fin m → ℝ => t i) (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ) 0 :=
      (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).hasStrictFDerivAt
    have hgi : HasStrictFDerivAt (γ i) ((1 : ℝ →L[ℝ] ℝ).smulRight (X i)) ((fun t : Fin m → ℝ => t i) 0) := by
      simpa using (hd i).hasStrictFDerivAt
    refine (hgi.comp (0 : Fin m → ℝ) hp).congr_fderiv ?_
    ext s
    simp [G']
  have hP := hasStrictFDerivAt_list_prod_finRange' (𝕜 := ℝ) (x := Gf 0)
  have hcomp := hP.comp (0 : Fin m → ℝ) hG
  have hone : ∀ l : List (Fin m), (l.map (Gf 0)).prod = 1 := fun l =>
    List.prod_eq_one fun x hx => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
      exact h0 j
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun s => ?_)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, hone, hone, smul_eq_mul, one_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_one]
  rfl

omit [FiniteDimensional ℂ E] in
theorem curveProd_zero {m : ℕ} (γ : Fin m → ℝ → E →L[ℂ] E) (h0 : ∀ i, γ i 0 = 1) : curveProd γ 0 = 1 :=
  List.prod_eq_one fun x hx => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    exact h0 j

theorem curveProd_mem {m : ℕ} (G : Subgroup (unitary (E →L[ℂ] E))) (γ : Fin m → ℝ → E →L[ℂ] E)
    (hγG : ∀ i t, ∃ g ∈ G, (g : E →L[ℂ] E) = γ i t) (t : Fin m → ℝ) :
    ∃ g ∈ G, (g : E →L[ℂ] E) = curveProd γ t := by
  choose g hgG hg using hγG
  refine ⟨((List.finRange m).map (fun i => g i (t i))).prod, ?_, ?_⟩
  · apply Subgroup.list_prod_mem
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    exact hgG j (t j)
  · rw [Submonoid.coe_list_prod, List.map_map]
    simp only [curveProd, Function.comp_def, hg]

theorem isOpen_isUnit_one_add : IsOpen {x : E →L[ℂ] E | IsUnit (1 + x)} :=
  Units.isOpen.preimage (continuous_const.add continuous_id)

theorem continuousOn_cayley : ContinuousOn (cayley (E := E)) {x | IsUnit (1 + x)} := by
  intro x hx
  obtain ⟨w, hw⟩ := hx
  have hinv : ContinuousAt (fun y : E →L[ℂ] E => Ring.inverse (1 + y)) x := by
    have h1 : ContinuousAt (fun y : E →L[ℂ] E => Ring.inverse y) (1 + x) := by
      rw [← hw]
      exact NormedRing.inverse_continuousAt w
    exact h1.comp (continuous_const.add continuous_id).continuousAt
  exact ((continuous_const.sub continuous_id).continuousAt.mul hinv).continuousWithinAt

theorem cayley_mem_tangentLine {u : E →L[ℂ] E} (hu : u ∈ unitary (E →L[ℂ] E)) (h1 : IsUnit (1 + u)) {v0 : E}
    (hv0 : v0 ≠ 0) (hline : ∃ c : ℂ, u v0 = c • v0) : cayley u ∈ tangentLine v0 := by
  obtain ⟨c, hc⟩ := hline
  exact ⟨star_cayley (Unitary.star_mul_self_of_mem hu) (Unitary.mul_star_self_of_mem hu) h1,
    cayley_apply_of_line h1 hv0 hc⟩

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 400000 in

theorem exists_open_subset_of_spanning_curves {v0 : E} (hv0 : v0 ≠ 0) (G : Subgroup (unitary (E →L[ℂ] E)))
    (hGK : ∀ g ∈ G, ∃ c : ℂ, (g : E →L[ℂ] E) v0 = c • v0) {m : ℕ} (γ : Fin m → ℝ → E →L[ℂ] E)
    (X : Fin m → E →L[ℂ] E) (hγG : ∀ i t, ∃ g ∈ G, (g : E →L[ℂ] E) = γ i t) (h0 : ∀ i, γ i 0 = 1)
    (hd : ∀ i, HasStrictDerivAt (γ i) (X i) 0) (hspan : Submodule.span ℝ (Set.range X) = tangentLine v0) :
    ∃ O : Set (unitary (E →L[ℂ] E)), IsOpen O ∧ 1 ∈ O ∧
      ∀ u ∈ O, (∃ c : ℂ, (u : E →L[ℂ] E) v0 = c • v0) → u ∈ G := by
  classical
  haveI hfinC : FiniteDimensional ℂ (E →L[ℂ] E) := inferInstance
  haveI hfinR : FiniteDimensional ℝ (E →L[ℂ] E) := FiniteDimensional.complexToReal _
  haveI hfinK : FiniteDimensional ℝ (tangentLine v0) := FiniteDimensional.finiteDimensional_submodule _
  haveI hcK : CompleteSpace (tangentLine v0) := FiniteDimensional.complete ℝ _
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional (tangentLine v0)
  set F := curveProd γ with hFdef
  have hF0 : F 0 = 1 := curveProd_zero γ h0
  have hF := hasStrictFDerivAt_curveProd γ X h0 hd
  set D : (Fin m → ℝ) →L[ℝ] E →L[ℂ] E :=
    ∑ i, (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).smulRight (X i) with hDdef
  have hC : HasStrictFDerivAt (cayley (E := E)) (-(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (E →L[ℂ] E)) (F 0) := by
    rw [hF0]
    exact hasStrictFDerivAt_cayley_one
  have hCF := hC.comp (0 : Fin m → ℝ) hF
  set Φ : (Fin m → ℝ) → tangentLine v0 := fun t => P (cayley (F t)) with hΦdef
  set Φ' : (Fin m → ℝ) →L[ℝ] tangentLine v0 :=
    P.comp ((-(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (E →L[ℂ] E)).comp D) with hΦ'def
  have hΦ : HasStrictFDerivAt Φ Φ' 0 := P.hasStrictFDerivAt.comp (0 : Fin m → ℝ) hCF

  have hDapply : ∀ s : Fin m → ℝ, D s = ∑ i, s i • X i := fun s => by
    rw [hDdef, ContinuousLinearMap.sum_apply]
    rfl
  have hsurj : LinearMap.range (Φ' : (Fin m → ℝ) →ₗ[ℝ] tangentLine v0) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    have hy : (y : E →L[ℂ] E) ∈ Submodule.span ℝ (Set.range X) := by
      rw [hspan]
      exact y.2
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hy
    refine ⟨fun i => -2 * c i, ?_⟩
    have hval : ((-(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (E →L[ℂ] E)).comp D) (fun i => -2 * c i) = y := by
      rw [ContinuousLinearMap.comp_apply, hDapply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
        ← hc, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
      congr 1
      ring
    show P (((-(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (E →L[ℂ] E)).comp D) (fun i => -2 * c i)) = y
    rw [hval]
    exact hP y
  have hmap := hΦ.map_nhds_eq_of_surj hsurj
  have hΦ0 : Φ 0 = 0 := by
    show P (cayley (F 0)) = 0
    rw [hF0, cayley_one, map_zero]

  have hW : {t : Fin m → ℝ | IsUnit (1 + F t)} ∈ 𝓝 (0 : Fin m → ℝ) := by
    have h1 : IsUnit (1 + F 0) := by
      rw [hF0]
      exact ⟨twoUnit, rfl⟩
    exact hF.continuousAt.preimage_mem_nhds
      ((isOpen_isUnit_one_add.preimage (continuous_id)).mem_nhds h1)
  have himg : Φ '' {t : Fin m → ℝ | IsUnit (1 + F t)} ∈ 𝓝 (0 : tangentLine v0) := by
    rw [← hΦ0, ← hmap]
    exact Filter.image_mem_map hW
  rw [nhds_subtype] at himg
  obtain ⟨V, hV, hVsub⟩ := Filter.mem_comap.1 himg
  obtain ⟨U, hUV, hUopen, hU0⟩ := mem_nhds_iff.1 hV
  refine ⟨Subtype.val ⁻¹' ({x | IsUnit (1 + x)} ∩ cayley ⁻¹' U), ?_, ?_, ?_⟩
  · exact (continuousOn_cayley.isOpen_inter_preimage isOpen_isUnit_one_add hUopen).preimage
      continuous_subtype_val
  · refine ⟨⟨twoUnit, rfl⟩, ?_⟩
    show cayley (1 : E →L[ℂ] E) ∈ U
    rw [cayley_one]
    exact hU0
  · rintro u ⟨hu1, huU⟩ hline
    have hmem : cayley (u : E →L[ℂ] E) ∈ tangentLine v0 := cayley_mem_tangentLine u.2 hu1 hv0 hline
    obtain ⟨t, htW, hΦt⟩ := hVsub (show (⟨_, hmem⟩ : tangentLine v0) ∈ Subtype.val ⁻¹' V from hUV huU)
    obtain ⟨g, hgG, hgF⟩ := curveProd_mem G γ hγG t
    have hgF' : (g : E →L[ℂ] E) = F t := hgF
    have hFt_unit : F t ∈ unitary (E →L[ℂ] E) := hgF' ▸ g.2
    have hFt_line : ∃ c : ℂ, F t v0 = c • v0 := hgF' ▸ hGK g hgG
    have hFt_mem : cayley (F t) ∈ tangentLine v0 := cayley_mem_tangentLine hFt_unit htW hv0 hFt_line
    have hPFt : Φ t = ⟨cayley (F t), hFt_mem⟩ := hP ⟨_, hFt_mem⟩
    have heq : cayley (F t) = cayley (u : E →L[ℂ] E) := congrArg Subtype.val (hPFt.symm.trans hΦt)
    have hFu : F t = u := by
      rw [← cayley_cayley htW, heq, cayley_cayley hu1]
    have hug : u = g := Subtype.ext (by rw [hgF', hFu])
    rw [hug]
    exact hgG

end LocalReachFromCurves
end Foundation
end RecognitionPhysics.Derivation

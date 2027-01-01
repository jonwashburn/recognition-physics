import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.WeylStepEmbedding
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Orthonormal

noncomputable section

namespace RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement

open MeasureTheory
open scoped BigOperators ComplexConjugate

def meshCell (δ : ℝ) (k : ℤ) : Set ℝ := Set.Ico ((k : ℝ) * δ) (((k : ℝ) + 1) * δ)

theorem meshCell_disjoint (δ : ℝ) (hδ : 0 < δ) {k l : ℤ} (hkl : k ≠ l) :
    Disjoint (meshCell δ k) (meshCell δ l) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  change (k : ℝ) * δ ≤ x ∧ x < ((k : ℝ) + 1) * δ at hx
  change (l : ℝ) * δ ≤ x ∧ x < ((l : ℝ) + 1) * δ at hy
  rcases lt_or_gt_of_ne hkl with h | h
  · have hh : (k : ℝ) + 1 ≤ l := by exact_mod_cast (show k + 1 ≤ l by omega)
    nlinarith
  · have hh : (l : ℝ) + 1 ≤ k := by exact_mod_cast (show l + 1 ≤ k by omega)
    nlinarith

def stepCell (δ : ℝ) (k : ℤ) : Lp ℂ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (show MeasurableSet (meshCell δ k) from measurableSet_Ico)
    (by simp [meshCell, Real.volume_Ico]) ((Real.sqrt δ : ℂ)⁻¹)

theorem stepCell_orthonormal (δ : ℝ) (hδ : 0 < δ) : Orthonormal ℂ (stepCell δ) := by
  rw [orthonormal_iff_ite]
  intro k l
  dsimp [stepCell]
  rw [L2.inner_indicatorConstLp_indicatorConstLp
    (hμs := by simp [meshCell, Real.volume_Ico])
    (hμt := by simp [meshCell, Real.volume_Ico])]
  by_cases hkl : k = l
  · subst l
    rw [if_pos rfl, Set.inter_self]
    have hv : volume.real (meshCell δ k) = δ := by
      rw [meshCell, Real.volume_real_Ico_of_le (by nlinarith)]
      ring
    rw [hv, RCLike.inner_apply', ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_inv, Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt (le_of_lt hδ)]
    change (δ : ℂ) * ((δ⁻¹ : ℝ) : ℂ) = 1
    rw [Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hδ))]
  · rw [if_neg hkl, Set.disjoint_iff_inter_eq_empty.mp (meshCell_disjoint δ hδ hkl)]
    simp

def finiteL2 (N : ℕ) [NeZero N] (f : ZMod N → ℂ) : Lp ℂ 2 (volume : Measure ℝ) :=
  ∑ k : ZMod N, f k • stepCell (weylMesh N) (centerRep k)

theorem finiteL2_inner (N : ℕ) [NeZero N] (f g : ZMod N → ℂ) :
    inner ℂ (finiteL2 N f) (finiteL2 N g) = ∑ k : ZMod N, conj (f k) * g k := by
  have ho : Orthonormal ℂ (fun k : ZMod N => stepCell (weylMesh N) (centerRep k)) :=
    (stepCell_orthonormal (weylMesh N) (weylMesh_pos N)).comp
      (centerEmbedding N) (centerEmbedding N).injective
  exact ho.inner_sum f g Finset.univ

def finiteL2Linear (N : ℕ) [NeZero N] :
    EuclideanSpace ℂ (ZMod N) →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun f := finiteL2 N f
  map_add' f g := by simp [finiteL2, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by simp [finiteL2, smul_smul, Finset.smul_sum]

def finiteL2Isometry (N : ℕ) [NeZero N] :
    EuclideanSpace ℂ (ZMod N) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (finiteL2Linear N).isometryOfInner (by
    intro f g
    simpa only [finiteL2Linear, LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.inner_apply, RCLike.inner_apply'] using finiteL2_inner N f g)

theorem mem_meshCell_iff (δ : ℝ) (hδ : 0 < δ) (x : ℝ) (k : ℤ) :
    x ∈ meshCell δ k ↔ ⌊x / δ⌋ = k := by
  simp only [meshCell, Set.mem_Ico, Int.floor_eq_iff,
    le_div_iff₀ hδ, div_lt_iff₀ hδ]

theorem finiteStep_sum (N : ℕ) [NeZero N] (f : ZMod N → ℂ) (x : ℝ) :
    (∑ k : ZMod N, f k * (meshCell (weylMesh N) (centerRep k)).indicator
      (fun _ => (Real.sqrt (weylMesh N) : ℂ)⁻¹) x) = finiteStep N f x := by
  classical
  let q : ℤ := ⌊x / weylMesh N⌋
  by_cases hq : -(N : ℤ) ≤ 2 * q ∧ 2 * q < (N : ℤ)
  · rw [Finset.sum_eq_single (q : ZMod N)]
    · have hm : x ∈ meshCell (weylMesh N) (centerRep (q : ZMod N)) := by
        rw [mem_meshCell_iff _ (weylMesh_pos N), centerRep_intCast q hq]
      rw [Set.indicator_of_mem hm]
      dsimp [finiteStep, stepFunction, centerLift]
      rw [if_pos hq]
      ring
    · intro k _ hk
      have hm : x ∉ meshCell (weylMesh N) (centerRep k) := by
        intro hx
        have he : q = centerRep k := (mem_meshCell_iff _ (weylMesh_pos N) x _).mp hx
        have hc := congrArg (fun z : ℤ => (z : ZMod N)) he
        exact hk (by simpa only [cast_centerRep] using hc.symm)
      rw [Set.indicator_of_notMem hm, mul_zero]
    · simp
  · rw [Finset.sum_eq_zero]
    · dsimp [finiteStep, stepFunction, centerLift]
      rw [if_neg hq, mul_zero]
    · intro k _
      have hm : x ∉ meshCell (weylMesh N) (centerRep k) := by
        intro hx
        have he : q = centerRep k := (mem_meshCell_iff _ (weylMesh_pos N) x _).mp hx
        exact hq (he ▸ centerRep_bounds k)
      rw [Set.indicator_of_notMem hm, mul_zero]

theorem lp_coeFn_finset_sum {ι : Type*} (s : Finset ι)
    (v : ι → Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(∑ i ∈ s, v i)) =ᵐ[volume] (fun x => ∑ i ∈ s, v i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ))
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (v i) (∑ j ∈ s, v j), ih] with x hx hs
      simpa only [Pi.add_apply, hs] using hx

theorem finiteL2_ae_finiteStep (N : ℕ) [NeZero N] (f : ZMod N → ℂ) :
    (⇑(finiteL2 N f)) =ᵐ[volume] finiteStep N f := by
  have hcell (k : ZMod N) :
      (⇑(f k • stepCell (weylMesh N) (centerRep k))) =ᵐ[volume]
        (fun x => f k * (meshCell (weylMesh N) (centerRep k)).indicator
          (fun _ => (Real.sqrt (weylMesh N) : ℂ)⁻¹) x) := by
    filter_upwards [Lp.coeFn_smul (f k) (stepCell (weylMesh N) (centerRep k)),
      (show (⇑(stepCell (weylMesh N) (centerRep k))) =ᵐ[volume] _ from indicatorConstLp_coeFn)]
      with x hx hy
    simpa only [Pi.smul_apply, smul_eq_mul, hy] using hx
  filter_upwards [lp_coeFn_finset_sum Finset.univ
    (fun k => f k • stepCell (weylMesh N) (centerRep k)), Filter.eventually_all.2 hcell]
    with x hx hc
  rw [← finiteStep_sum N f x]
  exact hx.trans (Finset.sum_congr rfl (fun k _ => hc k))

theorem finiteL2_refine (N r : ℕ) [NeZero N] [NeZero r] (f : ZMod N → ℂ) :
    finiteL2 (r * r * N) (finiteRefine N r f) = finiteL2 N f := by
  apply Lp.ext
  exact (finiteL2_ae_finiteStep _ _).trans
    ((Filter.EventuallyEq.of_eq (finiteStep_refine N r f)).trans
      (finiteL2_ae_finiteStep N f).symm)

end RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement

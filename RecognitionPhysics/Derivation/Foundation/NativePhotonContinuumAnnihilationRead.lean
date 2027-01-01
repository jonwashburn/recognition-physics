import RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalProductDensity
import RecognitionPhysics.Derivation.Foundation.NativePhotonInsertionPairing
import RecognitionPhysics.Derivation.Foundation.NativePhotonFockNumberBounds
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonContinuumAnnihilationRead

open NativePhotonFreeField NativePhotonPhysicalField NativePhotonCreation
open NativePhotonTensorInsertion NativePhotonInsertionPairing
open NativePhotonRawProductDensity NativePhotonPhysicalProductDensity
open NativePhotonRawContraction NativePhotonFockOperators NativePhotonVacuumBound
open NativePhotonFockNumberBounds
open scoped InnerProductSpace ENNReal

noncomputable section

theorem basis_hasSum_norm_sq {I E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis I ℂ E) (x : E) :
    HasSum (fun i => ‖inner ℂ (b i) x‖ ^ 2) (‖x‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr_apply_apply,
    LinearIsometryEquiv.norm_map] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (b.repr x)

theorem eq_zero_of_basis_inner {I E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis I ℂ E) (x : E)
    (hx : ∀ i, inner ℂ (b i) x = 0) : x = 0 := by
  apply b.repr.injective
  apply lp.ext
  funext i
  simpa only [b.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply] using hx i

theorem rawTensor_orthonormal {I J : Type*} (n : ℕ)
    (b : HilbertBasis I ℂ (RawSector 1))
    (c : HilbertBasis J ℂ (RawSector n)) :
    Orthonormal ℂ (fun p : I × J => insert n (b p.1) (c p.2)) := by
  classical
  rw [orthonormal_iff_ite]
  intro p q
  rw [insert_inner, (orthonormal_iff_ite.mp b.orthonormal),
    (orthonormal_iff_ite.mp c.orthonormal)]
  by_cases h₁ : p.1 = q.1 <;> by_cases h₂ : p.2 = q.2 <;>
    simp [h₁, h₂, Prod.ext_iff]

theorem rawTensor_orthogonal_eq_bot {I J : Type*} (n : ℕ)
    (b : HilbertBasis I ℂ (RawSector 1))
    (c : HilbertBasis J ℂ (RawSector n)) :
    (Submodule.span ℂ
      (Set.range (fun p : I × J => insert n (b p.1) (c p.2))))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro F hF
  have hh (j : J) : (headInsertCLM n (c j)).adjoint F = 0 := by
    apply eq_zero_of_basis_inner b
    intro i
    rw [(headInsertCLM n (c j)).adjoint_inner_right, headInsertCLM_apply]
    exact hF _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  have ht (g : RawSector 1) : (insertCLM n g).adjoint F = 0 := by
    apply eq_zero_of_basis_inner c
    intro j
    rw [(insertCLM n g).adjoint_inner_right, insertCLM_apply]
    rw [← headInsertCLM_apply n (c j) g,
      ← (headInsertCLM n (c j)).adjoint_inner_right, hh, inner_zero_right]
  apply insert_orthogonal_eq_zero n F
  intro g f
  rw [← insertCLM_apply n g f, ← (insertCLM n g).adjoint_inner_right,
    ht, inner_zero_right]

def rawTensorBasis {I J : Type*} (n : ℕ)
    (b : HilbertBasis I ℂ (RawSector 1))
    (c : HilbertBasis J ℂ (RawSector n)) :
    HilbertBasis (I × J) ℂ (RawSector (n + 1)) :=
  HilbertBasis.mkOfOrthogonalEqBot (rawTensor_orthonormal n b c)
    (rawTensor_orthogonal_eq_bot n b c)

@[simp] theorem rawTensorBasis_apply {I J : Type*} (n : ℕ)
    (b : HilbertBasis I ℂ (RawSector 1))
    (c : HilbertBasis J ℂ (RawSector n)) (p : I × J) :
    rawTensorBasis n b c p = insert n (b p.1) (c p.2) := by
  simp [rawTensorBasis]

theorem hasSum_raw_adjoint_norm_sq {I : Type*} (n : ℕ)
    (b : HilbertBasis I ℂ (RawSector 1)) (F : RawSector (n + 1)) :
    HasSum (fun i => ‖(insertCLM n (b i)).adjoint F‖ ^ 2) (‖F‖ ^ 2) := by
  obtain ⟨S, c, _⟩ := exists_hilbertBasis ℂ (RawSector n)
  have hp : HasSum
      (fun p : I × S => ‖inner ℂ (insert n (b p.1) (c p.2)) F‖ ^ 2)
      (‖F‖ ^ 2) := by
    simpa only [rawTensorBasis_apply] using
      basis_hasSum_norm_sq (rawTensorBasis n b c) F
  apply hp.prod_fiberwise
  intro i
  simpa only [(insertCLM n (b i)).adjoint_inner_right, insertCLM_apply] using
    basis_hasSum_norm_sq c ((insertCLM n (b i)).adjoint F)

def framePacket {I : Type*} (b : HilbertBasis I ℂ (RawSector 1)) (i : I) :
    Sector 1 := (physicalSubmodule 1).orthogonalProjection (b i)

theorem adjoint_insert_projection (n : ℕ) (g : RawSector 1)
    (F : Sector (n + 1)) :
    (insertCLM n ((physicalSubmodule 1).orthogonalProjection g : RawSector 1)).adjoint
        (F : RawSector (n + 1)) =
      (insertCLM n g).adjoint (F : RawSector (n + 1)) := by
  apply ext_inner_left ℂ
  intro f
  let w : Sector 1 :=
    ⟨(headInsertCLM n f).adjoint (F : RawSector (n + 1)),
      head_adjoint_insert_mem_physical n f F F.property⟩
  have hw : inner ℂ
        ((physicalSubmodule 1).orthogonalProjection g : RawSector 1)
        (w : RawSector 1) = inner ℂ g (w : RawSector 1) := by
    exact Submodule.inner_orthogonalProjection_eq_of_mem_right w g
  calc
    _ = inner ℂ
        (insert n ((physicalSubmodule 1).orthogonalProjection g : RawSector 1) f)
        (F : RawSector (n + 1)) :=
      (insertCLM n ((physicalSubmodule 1).orthogonalProjection g : RawSector 1)).adjoint_inner_right f F
    _ = inner ℂ
        ((physicalSubmodule 1).orthogonalProjection g : RawSector 1)
        (w : RawSector 1) :=
      ((headInsertCLM n f).adjoint_inner_right _ F).symm
    _ = inner ℂ g (w : RawSector 1) := hw
    _ = inner ℂ (insert n g f) (F : RawSector (n + 1)) :=
      (headInsertCLM n f).adjoint_inner_right g F
    _ = _ := ((insertCLM n g).adjoint_inner_right f F).symm

theorem annihilateSector_frame_norm_sq {I : Type*} (n : ℕ)
    (b : HilbertBasis I ℂ (RawSector 1)) (i : I) (F : Sector (n + 1)) :
    ‖annihilateSector n (framePacket b i) F‖ ^ 2 =
      ((n : ℝ) + 1) *
        ‖(insertCLM n (b i)).adjoint (F : RawSector (n + 1))‖ ^ 2 := by
  rw [annihilateSector_eq_raw, norm_smul, mul_pow]
  have hs : ‖(Real.sqrt (n + 1) : ℂ)‖ ^ 2 = (n : ℝ) + 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  rw [hs]
  change ((n : ℝ) + 1) *
      ‖(insertCLM n ((physicalSubmodule 1).orthogonalProjection (b i) : RawSector 1)).adjoint
        (F : RawSector (n + 1))‖ ^ 2 = _
  rw [adjoint_insert_projection]

theorem hasSum_annihilateSector_frame {I : Type*} (n : ℕ)
    (b : HilbertBasis I ℂ (RawSector 1)) (F : Sector (n + 1)) :
    HasSum (fun i => ‖annihilateSector n (framePacket b i) F‖ ^ 2)
      (((n : ℝ) + 1) * ‖F‖ ^ 2) := by
  simpa only [annihilateSector_frame_norm_sq] using
    (hasSum_raw_adjoint_norm_sq n b (F : RawSector (n + 1))).mul_left
      ((n : ℝ) + 1)

set_option maxHeartbeats 800000 in

theorem hasSum_annihilation_frame {I : Type*}
    (b : HilbertBasis I ℂ (RawSector 1)) (ψ : Carrier) (hψ : HasFiniteNumber ψ) :
    HasSum (fun i => ‖annihilation (framePacket b i)
      ⟨ψ, finiteNumber_mem_annihilation (framePacket b i) ψ hψ⟩‖ ^ 2)
      (numberMoment ψ) := by
  let f : ℕ × I → ℝ := fun p =>
    ‖annihilateSector p.1 (framePacket b p.2) (ψ (p.1 + 1))‖ ^ 2
  have hf (n : ℕ) : HasSum (fun i => f (n, i))
      (((n : ℝ) + 1) * ‖ψ (n + 1)‖ ^ 2) :=
    hasSum_annihilateSector_frame n b (ψ (n + 1))
  have hrows : Summable (fun n => ∑' i, f (n, i)) := by
    have he : (fun n => ∑' i, f (n, i)) =
        (fun n : ℕ => ((n : ℝ) + 1) * ‖ψ (n + 1)‖ ^ 2) :=
      funext (fun n => (hf n).tsum_eq)
    rw [he]
    exact (hasSum_number_succ ψ hψ).summable
  have hs : Summable f := (summable_prod_of_nonneg (fun p => sq_nonneg _)).mpr
    ⟨fun n => (hf n).summable, hrows⟩
  have hsum : HasSum f (numberMoment ψ) := by
    have he := hs.hasSum.prod_fiberwise hf
    exact he.unique (hasSum_number_succ ψ hψ) ▸ hs.hasSum
  have hswap : HasSum (fun p : I × ℕ => f p.swap) (numberMoment ψ) :=
    (Equiv.prodComm I ℕ).hasSum_iff.mpr hsum
  exact hswap.prod_fiberwise (fun i =>
    hasSum_norm_sq (annihilation (framePacket b i)
      ⟨ψ, finiteNumber_mem_annihilation (framePacket b i) ψ hψ⟩))

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonContinuumAnnihilationRead

import RecognitionPhysics.Derivation.Foundation.NativePhotonContinuumAnnihilationRead
import RecognitionPhysics.Derivation.Foundation.NativePhotonAnnihilationEnergy

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonContinuumEnergyRead

open MeasureTheory
open NativePhotonFreeField NativePhotonPhysicalField NativePhotonCreation
open NativePhotonTensorInsertion NativePhotonInsertionPairing NativePhotonRawContraction
open NativePhotonPhysicalProductDensity NativePhotonContinuumAnnihilationRead
open NativePhotonCoordinateEnergy NativePhotonWeightedInsertion NativePhotonAnnihilationEnergy
open NativePhotonFockOperators NativePhotonFockNumberBounds
open scoped InnerProductSpace ENNReal

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem insert_raw_sqrt {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ)
    (g : RawSector 1) (f : RawSector n) :
    insert n (sqrtCoordinateEnergy hCE 1 0 g) f =
      sqrtCoordinateEnergy hCE (n + 1) 0 (insert n g f) := by
  have hh : MeasurePreserving (fun k : Fin (n + 1) → NativePhotonDispersion.Momentum =>
      fun _ : Fin 1 => k 0)
      (NativePhotonMomentumMeasure.sectorMeasure (n + 1))
      (NativePhotonMomentumMeasure.sectorMeasure 1) :=
    oneMomentum_preserves.symm.comp
      (measurePreserving_fst.comp (headTail_preserves n))
  have hw := hh.quasiMeasurePreserving.ae (sqrtCoordinateEnergy_ae hCE 1 0 g)
  apply Lp.ext
  filter_upwards [insert_ae n (sqrtCoordinateEnergy hCE 1 0 g) f,
    insert_ae n g f, sqrtCoordinateEnergy_ae hCE (n + 1) 0 (insert n g f), hw]
    with k hi hf hs hw
  rw [hi, hs, hf, hw]
  simp only [map_smul, ContinuousLinearMap.smul_apply]

theorem adjoint_insert_raw_sqrt {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ)
    (g : RawSector 1) (F : RawSector (n + 1)) :
    (insertCLM n (sqrtCoordinateEnergy hCE 1 0 g)).adjoint F =
      (insertCLM n g).adjoint (sqrtCoordinateEnergy hCE (n + 1) 0 F) := by
  apply ext_inner_left ℂ
  intro f
  rw [(insertCLM n (sqrtCoordinateEnergy hCE 1 0 g)).adjoint_inner_right,
    (insertCLM n g).adjoint_inner_right, insertCLM_apply, insertCLM_apply,
    insert_raw_sqrt]
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (sqrtCoordinateEnergy_isSelfAdjoint hCE (n + 1) 0)) _ _

theorem adjoint_insert_sqrt_projection {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ)
    (g : RawSector 1) (F : Sector (n + 1)) :
    (insertCLM n (sqrtOnePhoton hCE
      ((physicalSubmodule 1).orthogonalProjection g) : RawSector 1)).adjoint
        (F : RawSector (n + 1)) =
      (insertCLM n (sqrtCoordinateEnergy hCE 1 0 g)).adjoint
        (F : RawSector (n + 1)) := by
  apply ext_inner_left ℂ
  intro f
  let w : Sector 1 :=
    ⟨(headInsertCLM n f).adjoint (F : RawSector (n + 1)),
      head_adjoint_insert_mem_physical n f F F.property⟩
  have hs (a d : RawSector 1) :
      inner ℂ (sqrtCoordinateEnergy hCE 1 0 a) d =
        inner ℂ a (sqrtCoordinateEnergy hCE 1 0 d) :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (sqrtCoordinateEnergy_isSelfAdjoint hCE 1 0)) a d
  have hp : inner ℂ ((physicalSubmodule 1).orthogonalProjection g : RawSector 1)
        (sqrtOnePhoton hCE w : RawSector 1) =
      inner ℂ g (sqrtOnePhoton hCE w : RawSector 1) :=
    Submodule.inner_orthogonalProjection_eq_of_mem_right (sqrtOnePhoton hCE w) g
  calc
    _ = inner ℂ (insert n (sqrtOnePhoton hCE
          ((physicalSubmodule 1).orthogonalProjection g)) f)
        (F : RawSector (n + 1)) :=
      (insertCLM n _).adjoint_inner_right f F
    _ = inner ℂ (sqrtOnePhoton hCE
          ((physicalSubmodule 1).orthogonalProjection g) : RawSector 1)
        (w : RawSector 1) := ((headInsertCLM n f).adjoint_inner_right _ F).symm
    _ = inner ℂ ((physicalSubmodule 1).orthogonalProjection g : RawSector 1)
        (sqrtOnePhoton hCE w : RawSector 1) := hs _ _
    _ = inner ℂ g (sqrtOnePhoton hCE w : RawSector 1) := hp
    _ = inner ℂ (sqrtCoordinateEnergy hCE 1 0 g) (w : RawSector 1) := (hs _ _).symm
    _ = inner ℂ (insert n (sqrtCoordinateEnergy hCE 1 0 g) f)
        (F : RawSector (n + 1)) := (headInsertCLM n f).adjoint_inner_right _ F
    _ = _ := ((insertCLM n _).adjoint_inner_right f F).symm

theorem annihilateSector_sqrt_frame_norm_sq {CE : ℝ} (hCE : 0 ≤ CE)
    {I : Type*} (n : ℕ) (b : HilbertBasis I ℂ (RawSector 1))
    (i : I) (F : Sector (n + 1)) :
    ‖annihilateSector n (sqrtOnePhoton hCE (framePacket b i)) F‖ ^ 2 =
      ((n : ℝ) + 1) * ‖(insertCLM n (b i)).adjoint
        (sqrtCoordinateEnergy hCE (n + 1) 0 (F : RawSector (n + 1)))‖ ^ 2 := by
  rw [annihilateSector_eq_raw, norm_smul, mul_pow]
  have hs : ‖(Real.sqrt (n + 1) : ℂ)‖ ^ 2 = (n : ℝ) + 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  rw [hs]
  change ((n : ℝ) + 1) *
      ‖(insertCLM n (sqrtOnePhoton hCE
        ((physicalSubmodule 1).orthogonalProjection (b i)) : RawSector 1)).adjoint
        (F : RawSector (n + 1))‖ ^ 2 = _
  rw [adjoint_insert_sqrt_projection, adjoint_insert_raw_sqrt]

theorem hasSum_annihilateSector_energy_frame {CE : ℝ} (hCE : 0 ≤ CE)
    {I : Type*} (n : ℕ) (b : HilbertBasis I ℂ (RawSector 1))
    (F : Sector (n + 1)) :
    HasSum (fun i => ‖annihilateSector n (sqrtOnePhoton hCE (framePacket b i)) F‖ ^ 2)
      (inner ℂ F (energy hCE (n + 1) F)).re := by
  have h := (hasSum_raw_adjoint_norm_sq n b
    (sqrtCoordinateEnergy hCE (n + 1) 0 (F : RawSector (n + 1)))).mul_left
      ((n : ℝ) + 1)
  rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by norm_cast,
    physical_energy_identity] at h
  simpa only [annihilateSector_sqrt_frame_norm_sq, Nat.cast_add, Nat.cast_one] using h

theorem hasSum_annihilation_energy_frame {CE : ℝ} (hCE : 0 ≤ CE)
    {I : Type*} (b : HilbertBasis I ℂ (RawSector 1))
    (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    HasSum (fun i => ‖annihilation (sqrtOnePhoton hCE (framePacket b i))
      ⟨ψ, finiteEnergy_mem_annihilation hCE (framePacket b i) ψ hψ⟩‖ ^ 2)
      (energyMoment hCE ψ) := by
  let f : ℕ × I → ℝ := fun p =>
    ‖annihilateSector p.1 (sqrtOnePhoton hCE (framePacket b p.2)) (ψ (p.1 + 1))‖ ^ 2
  have hf (n : ℕ) : HasSum (fun i => f (n, i))
      (inner ℂ (ψ (n + 1)) (energy hCE (n + 1) (ψ (n + 1)))).re :=
    hasSum_annihilateSector_energy_frame hCE n b (ψ (n + 1))
  have hrows : Summable (fun n => ∑' i, f (n, i)) := by
    have he : (fun n => ∑' i, f (n, i)) = (fun n : ℕ =>
        (inner ℂ (ψ (n + 1)) (energy hCE (n + 1) (ψ (n + 1)))).re) :=
      funext (fun n => (hf n).tsum_eq)
    rw [he]
    exact (hasSum_energy_succ hCE ψ hψ).summable
  have hs : Summable f := (summable_prod_of_nonneg (fun p => sq_nonneg _)).mpr
    ⟨fun n => (hf n).summable, hrows⟩
  have hsum : HasSum f (energyMoment hCE ψ) := by
    have he := hs.hasSum.prod_fiberwise hf
    exact he.unique (hasSum_energy_succ hCE ψ hψ) ▸ hs.hasSum
  have hswap : HasSum (fun p : I × ℕ => f p.swap) (energyMoment hCE ψ) :=
    (Equiv.prodComm I ℕ).hasSum_iff.mpr hsum
  exact hswap.prod_fiberwise (fun i =>
    hasSum_norm_sq (annihilation (sqrtOnePhoton hCE (framePacket b i))
      ⟨ψ, finiteEnergy_mem_annihilation hCE (framePacket b i) ψ hψ⟩))

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonContinuumEnergyRead

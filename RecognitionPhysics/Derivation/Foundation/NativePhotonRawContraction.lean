import RecognitionPhysics.Derivation.Foundation.NativePhotonCreation
import RecognitionPhysics.Derivation.Foundation.NativePhotonInsertionCosets
import RecognitionPhysics.Derivation.Foundation.NativePhotonOrthogonalSymmetrization
import RecognitionPhysics.Derivation.Foundation.NativePhotonAnnihilationPairing

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonRawContraction

open MeasureTheory
open NativePhotonDispersion NativePhotonMomentumMeasure NativePhotonFreeField
open NativePhotonTransverseSector NativePhotonPolarizationTensor
open NativePhotonTensorInsertion NativePhotonBosonicSector
open NativePhotonInsertionCosets NativePhotonOrthogonalSymmetrization
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section

def starRowMultiplier (n : ℕ) (j : Fin n) (a : Fin 3) :
    ScalarSector n →L[ℂ] ScalarSector n :=
  ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL
    (sectorMeasure n) ∞ 2 2) (star (rowWeight n j a))

theorem starRowMultiplier_ae (n : ℕ) (j : Fin n) (a : Fin 3) (f : ScalarSector n) :
    starRowMultiplier n j a f =ᵐ[sectorMeasure n]
      fun k => star (cubicRow n j a k) * f k := by
  change (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holder 2
    (star (rowWeight n j a)) f =ᵐ[sectorMeasure n] _
  filter_upwards [
    (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder
      (r := 2) (star (rowWeight n j a)) f,
    Lp.coeFn_star (rowWeight n j a), rowWeight_ae n j a] with k hm hs hw
  change (star (rowWeight n j a)) k = star (rowWeight n j a k) at hs
  simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, hs, hw] using hm

def coefficientInjection (n : ℕ) (p : Fin n → Fin 3) : ℂ →L[ℂ] Polarization n :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single p (1 : ℂ))

theorem coefficientInjection_apply (n : ℕ) (p : Fin n → Fin 3)
    (c : ℂ) (q : Fin n → Fin 3) :
    coefficientInjection n p c q = if q = p then c else 0 := by
  classical
  by_cases h : q = p <;>
    simp [coefficientInjection, EuclideanSpace.single_apply, PiLp.smul_apply, smul_eq_mul, h]

def coefficientInjectionLp (n : ℕ) (p : Fin n → Fin 3) :
    ScalarSector n →L[ℂ] RawSector n :=
  (coefficientInjection n p).compLpL 2 (sectorMeasure n)

theorem coefficientInjectionLp_ae (n : ℕ) (p : Fin n → Fin 3) (f : ScalarSector n) :
    coefficientInjectionLp n p f =ᵐ[sectorMeasure n]
      fun k => coefficientInjection n p (f k) := by
  exact (coefficientInjection n p).coeFn_compLpL f

def gramValue (n : ℕ) (j : Fin n)
    (k : Fin n → Momentum) (v : Polarization n) : Polarization n :=
  WithLp.toLp 2 fun p =>
    star (cubicRow n j (p j) k) * divergenceValue n j p k v

@[simp] theorem gramValue_apply (n : ℕ) (j : Fin n)
    (k : Fin n → Momentum) (v : Polarization n) (p : Fin n → Fin 3) :
    gramValue n j k v p =
      star (cubicRow n j (p j) k) * divergenceValue n j p k v := rfl

def gramTerm (n : ℕ) (j : Fin n) (p : Fin n → Fin 3) :
    RawSector n →L[ℂ] RawSector n :=
  (coefficientInjectionLp n p).comp
    ((starRowMultiplier n j (p j)).comp (contraction n j p))

def gram (n : ℕ) (j : Fin n) : RawSector n →L[ℂ] RawSector n :=
  ∑ p : Fin n → Fin 3, gramTerm n j p

theorem gramTerm_ae (n : ℕ) (j : Fin n) (p : Fin n → Fin 3) (f : RawSector n) :
    gramTerm n j p f =ᵐ[sectorMeasure n]
      fun k => coefficientInjection n p
        (star (cubicRow n j (p j) k) * divergenceValue n j p k (f k)) := by
  filter_upwards [coefficientInjectionLp_ae n p
      (starRowMultiplier n j (p j) (contraction n j p f)),
    starRowMultiplier_ae n j (p j) (contraction n j p f),
    contraction_ae n j p f] with k he hm hc
  change coefficientInjectionLp n p
    (starRowMultiplier n j (p j) (contraction n j p f)) k = _
  rw [he, hm, hc]

private theorem raw_sum_ae (n : ℕ) {ι : Type*} (f : ι → RawSector n) (s : Finset ι) :
    ((∑ i ∈ s, f i) : RawSector n) =ᵐ[sectorMeasure n] fun k => ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using
        (Lp.coeFn_zero (Polarization n) 2 (sectorMeasure n))
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (f i) (∑ a ∈ s, f a), ih] with k hadd hsum
      exact hadd.trans (congrArg (fun z : Polarization n => f i k + z) hsum)

theorem gram_ae (n : ℕ) (j : Fin n) (f : RawSector n) :
    gram n j f =ᵐ[sectorMeasure n] fun k => gramValue n j k (f k) := by
  classical
  have ht : ∀ᵐ k ∂sectorMeasure n, ∀ p : Fin n → Fin 3,
      gramTerm n j p f k = coefficientInjection n p
        (star (cubicRow n j (p j) k) * divergenceValue n j p k (f k)) :=
    ae_all_iff.mpr fun p => gramTerm_ae n j p f
  have hs := raw_sum_ae n (fun p => gramTerm n j p f) Finset.univ
  simp only [gram, ContinuousLinearMap.sum_apply]
  filter_upwards [hs, ht] with k hs ht
  rw [hs]
  ext q
  change coefficientMap n q (∑ p, gramTerm n j p f k) = _
  rw [map_sum]
  simp only [coefficientMap_apply]
  simp [ht, coefficientInjection_apply, gramValue_apply]

theorem divergenceValue_update_same (n : ℕ) (j : Fin n) (p : Fin n → Fin 3)
    (a : Fin 3) (k : Fin n → Momentum) (v : Polarization n) :
    divergenceValue n j (Function.update p j a) k v = divergenceValue n j p k v := by
  simp only [divergenceValue, Function.update_idem]

theorem gramValue_eq_zero_iff (n : ℕ) (j : Fin n)
    (k : Fin n → Momentum) (v : Polarization n) :
    gramValue n j k v = 0 ↔ ∀ p : Fin n → Fin 3, divergenceValue n j p k v = 0 := by
  classical
  constructor
  · intro hv p
    by_cases hd : ∀ a : Fin 3, cubicRow n j a k = 0
    · simp [divergenceValue, hd]
    · push_neg at hd
      obtain ⟨a, ha⟩ := hd
      have hp := congrArg (fun w : Polarization n => w (Function.update p j a)) hv
      simp only [gramValue_apply, PiLp.zero_apply,
        Function.update_self, divergenceValue_update_same] at hp
      exact (mul_eq_zero.mp hp).resolve_left (star_ne_zero.mpr ha)
  · intro hv
    ext p
    simp only [gramValue_apply, hv p, mul_zero, PiLp.zero_apply]

private def exchangeLabel (n : ℕ) (j : Fin n) :
    ((Fin n → Fin 3) × Fin 3) ≃ ((Fin n → Fin 3) × Fin 3) where
  toFun q := (Function.update q.1 j q.2, q.1 j)
  invFun q := (Function.update q.1 j q.2, q.1 j)
  left_inv q := by
    rcases q with ⟨p, a⟩
    simp only [Function.update_idem, Function.update_eq_self, Function.update_self]
  right_inv q := by
    rcases q with ⟨p, a⟩
    simp only [Function.update_idem, Function.update_eq_self, Function.update_self]

theorem gramValue_inner (n : ℕ) (j : Fin n)
    (k : Fin n → Momentum) (v w : Polarization n) :
    inner ℂ (gramValue n j k v) w = inner ℂ v (gramValue n j k w) := by
  classical
  simp only [PiLp.inner_apply, RCLike.inner_apply', gramValue_apply, divergenceValue,
    starRingEnd_apply, star_mul, star_star, star_sum, Finset.mul_sum, Finset.sum_mul]
  let L : ((Fin n → Fin 3) × Fin 3) → ℂ := fun q =>
    star (v (Function.update q.1 j q.2)) * star (cubicRow n j q.2 k) *
      cubicRow n j (q.1 j) k * w q.1
  let R : ((Fin n → Fin 3) × Fin 3) → ℂ := fun q =>
    star (v q.1) * (star (cubicRow n j (q.1 j) k) *
      (cubicRow n j q.2 k * w (Function.update q.1 j q.2)))
  change (∑ p, ∑ a, L (p, a)) = ∑ p, ∑ a, R (p, a)
  rw [← Fintype.sum_prod_type, ← Fintype.sum_prod_type]
  apply Fintype.sum_equiv (exchangeLabel n j)
  intro q
  rcases q with ⟨p, a⟩
  change star (v (Function.update p j a)) * star (cubicRow n j a k) *
      cubicRow n j (p j) k * w p =
    star (v (Function.update p j a)) *
      (star (cubicRow n j (Function.update p j a j) k) *
        (cubicRow n j (p j) k * w (Function.update (Function.update p j a) j (p j))))
  simp only [Function.update_self,
    Function.update_idem, Function.update_eq_self]
  ring

theorem gram_inner (n : ℕ) (j : Fin n) (f h : RawSector n) :
    inner ℂ (gram n j f) h = inner ℂ f (gram n j h) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [gram_ae n j f, gram_ae n j h] with k hf hh
  rw [hf, hh]
  exact gramValue_inner n j k (f k) (h k)

theorem gram_isSelfAdjoint (n : ℕ) (j : Fin n) : IsSelfAdjoint (gram n j) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f h
  exact gram_inner n j f h

theorem gram_eq_zero_iff (n : ℕ) (j : Fin n) (f : RawSector n) :
    gram n j f = 0 ↔ ∀ᵐ k ∂sectorMeasure n,
      ∀ p : Fin n → Fin 3, divergenceValue n j p k (f k) = 0 := by
  constructor
  · intro hf
    filter_upwards [gram_ae n j f,
      Lp.coeFn_zero (Polarization n) 2 (sectorMeasure n)] with k hk hz
    have hv : gramValue n j k (f k) = 0 := by
      simpa only [Pi.zero_apply] using hk.symm.trans (by simpa only [hf] using hz)
    exact (gramValue_eq_zero_iff n j k (f k)).mp hv
  · intro hf
    apply Lp.ext
    filter_upwards [gram_ae n j f, hf,
      Lp.coeFn_zero (Polarization n) 2 (sectorMeasure n)] with k hk hf hz
    exact hk.trans (((gramValue_eq_zero_iff n j k (f k)).mpr hf).trans hz.symm)

theorem gram_eq_zero_of_transverse (n : ℕ) (j : Fin n)
    (f : RawSector n) (hf : f ∈ transverseSubmodule n) : gram n j f = 0 := by
  apply (gram_eq_zero_iff n j f).mpr
  filter_upwards [(mem_transverseSubmodule_iff_ae n f).mp hf] with k hk
  exact hk j

theorem gram_insert (n : ℕ) (j : Fin n) (g : RawSector 1) (f : RawSector n) :
    gram (n + 1) j.succ (insert n g f) = insert n g (gram n j f) := by
  have ht : MeasurePreserving
      (fun k : Fin (n + 1) → Momentum => fun i : Fin n => k i.succ)
      (sectorMeasure (n + 1)) (sectorMeasure n) :=
    measurePreserving_snd.comp (headTail_preserves n)
  have hp := ht.quasiMeasurePreserving.ae (gram_ae n j f)
  apply Lp.ext
  filter_upwards [gram_ae (n + 1) j.succ (insert n g f), insert_ae n g f,
    insert_ae n g (gram n j f), hp] with k hK hi ho ht
  rw [hK, hi, ho, ht]
  ext p
  simp only [gramValue_apply, polarizationInsert_apply]
  rw [NativePhotonCreation.divergence_insert_succ]
  simp only [cubicRow]
  ring

theorem adjoint_insert_mem_transverse (n : ℕ) (g : RawSector 1)
    (F : RawSector (n + 1)) (hF : F ∈ transverseSubmodule (n + 1)) :
    (insertCLM n g).adjoint F ∈ transverseSubmodule n := by
  have hzero : ∀ j : Fin n, gram n j ((insertCLM n g).adjoint F) = 0 := by
    intro j
    have hbig := gram_eq_zero_of_transverse (n + 1) j.succ F hF
    apply ext_inner_left ℂ
    intro f
    calc
      inner ℂ f (gram n j ((insertCLM n g).adjoint F)) =
          inner ℂ (gram n j f) ((insertCLM n g).adjoint F) :=
        (gram_inner n j f ((insertCLM n g).adjoint F)).symm
      _ = inner ℂ (insert n g (gram n j f)) F :=
        (insertCLM n g).adjoint_inner_right (gram n j f) F
      _ = inner ℂ (gram (n + 1) j.succ (insert n g f)) F := by rw [gram_insert]
      _ = inner ℂ (insert n g f) (gram (n + 1) j.succ F) :=
        gram_inner (n + 1) j.succ (insert n g f) F
      _ = inner ℂ f (0 : RawSector n) := by rw [hbig, inner_zero_right, inner_zero_right]
  apply (mem_transverseSubmodule n _).mpr
  intro j p
  apply (contraction_eq_zero_iff n j p _).mpr
  filter_upwards [(gram_eq_zero_iff n j _).mp (hzero j)] with k hk
  exact hk p

theorem adjoint_insert_mem_symmetric (n : ℕ) (g : RawSector 1)
    (F : RawSector (n + 1)) (hF : F ∈ symmetricSubmodule (n + 1)) :
    (insertCLM n g).adjoint F ∈ symmetricSubmodule n := by
  intro σ
  apply ext_inner_left ℂ
  intro f
  calc
    inner ℂ f (permutation n σ ((insertCLM n g).adjoint F)) =
        inner ℂ (permutation n σ⁻¹ f) ((insertCLM n g).adjoint F) := by
      simpa only [inv_inv] using
        (permutation_inner n σ⁻¹ f ((insertCLM n g).adjoint F)).symm
    _ = inner ℂ (insert n g (permutation n σ⁻¹ f)) F :=
      (insertCLM n g).adjoint_inner_right (permutation n σ⁻¹ f) F
    _ = inner ℂ
        (permutation (n + 1) (tailPermutation n σ⁻¹) (insert n g f)) F := by
      rw [tailPermutation_insert]
    _ = inner ℂ (insert n g f)
        (permutation (n + 1) (tailPermutation n σ⁻¹)⁻¹ F) :=
      permutation_inner (n + 1) (tailPermutation n σ⁻¹) (insert n g f) F
    _ = inner ℂ (insert n g f) F := by rw [hF _]
    _ = inner ℂ f ((insertCLM n g).adjoint F) :=
      ((insertCLM n g).adjoint_inner_right f F).symm

theorem adjoint_insert_mem_physical (n : ℕ) (g : RawSector 1)
    (F : RawSector (n + 1))
    (hF : F ∈ NativePhotonPhysicalField.physicalSubmodule (n + 1)) :
    (insertCLM n g).adjoint F ∈ NativePhotonPhysicalField.physicalSubmodule n :=
  ⟨adjoint_insert_mem_symmetric n g F hF.1,
    adjoint_insert_mem_transverse n g F hF.2⟩

theorem annihilateSector_eq_raw (n : ℕ) (g : NativePhotonPhysicalField.Sector 1)
    (F : NativePhotonPhysicalField.Sector (n + 1)) :
    NativePhotonCreation.annihilateSector n g F =
      (Real.sqrt (n + 1) : ℂ) •
        (⟨(insertCLM n (g : RawSector 1)).adjoint (F : RawSector (n + 1)),
          adjoint_insert_mem_physical n g F F.property⟩ : NativePhotonPhysicalField.Sector n) := by
  apply ext_inner_left ℂ
  intro f
  rw [NativePhotonAnnihilationPairing.annihilateSector_inner, inner_smul_right]
  congr 1
  exact ((insertCLM n (g : RawSector 1)).adjoint_inner_right
    (f : RawSector n) (F : RawSector (n + 1))).symm

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonRawContraction

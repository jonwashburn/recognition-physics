import RecognitionPhysics.Derivation.Foundation.NativePhotonPolarizationTensor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonTensorInsertion

open MeasureTheory
open NativePhotonDispersion NativePhotonMomentumMeasure NativePhotonFreeField
open NativePhotonPolarizationTensor
open scoped ENNReal

noncomputable section

section ProductL2
variable {α β E F G : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {μ : Measure α} {ν : Measure β}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem l2_norm_sq_integral (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  simp only [inner_self_eq_norm_sq]

variable (B : E →L[ℂ] F →L[ℂ] G)
variable (hB : ∀ x y, ‖B x y‖ = ‖x‖ * ‖y‖)

include hB in
theorem productMemLp (g : Lp E 2 μ) (f : Lp F 2 ν) :
    MemLp (fun z : α × β => B (g z.1) (f z.2)) 2 (μ.prod ν) := by
  have hm : AEStronglyMeasurable (fun z : α × β => B (g z.1) (f z.2)) (μ.prod ν) :=
    B.aestronglyMeasurable_comp₂
      (Lp.stronglyMeasurable g).comp_fst.aestronglyMeasurable
      (Lp.stronglyMeasurable f).comp_snd.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  have hg : Integrable (fun x => ‖g x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have hf : Integrable (fun y => ‖f y‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  simpa only [hB, mul_pow] using hg.mul_prod hf

def productL2 (g : Lp E 2 μ) (f : Lp F 2 ν) : Lp G 2 (μ.prod ν) :=
  (productMemLp B hB g f).toLp (fun z : α × β => B (g z.1) (f z.2))

theorem productL2_ae (g : Lp E 2 μ) (f : Lp F 2 ν) :
    productL2 B hB g f =ᵐ[μ.prod ν] fun z => B (g z.1) (f z.2) :=
  (productMemLp B hB g f).coeFn_toLp

theorem productL2_norm (g : Lp E 2 μ) (f : Lp F 2 ν) :
    ‖productL2 B hB g f‖ = ‖g‖ * ‖f‖ := by
  have hsq : ‖productL2 B hB g f‖ ^ 2 = (‖g‖ * ‖f‖) ^ 2 := by
    calc
      ‖productL2 B hB g f‖ ^ 2 = ∫ z, ‖productL2 B hB g f z‖ ^ 2 ∂μ.prod ν :=
        l2_norm_sq_integral _
      _ = ∫ z : α × β, ‖g z.1‖ ^ 2 * ‖f z.2‖ ^ 2 ∂μ.prod ν := by
        apply integral_congr_ae
        filter_upwards [productL2_ae B hB g f] with z hz
        rw [hz, hB, mul_pow]
      _ = (∫ x, ‖g x‖ ^ 2 ∂μ) * (∫ y, ‖f y‖ ^ 2 ∂ν) :=
        integral_prod_mul (μ := μ) (ν := ν) (L := ℝ) (fun x => ‖g x‖ ^ 2) (fun y => ‖f y‖ ^ 2)
      _ = ‖g‖ ^ 2 * ‖f‖ ^ 2 := by
        rw [← l2_norm_sq_integral g, ← l2_norm_sq_integral f]
      _ = (‖g‖ * ‖f‖) ^ 2 := (mul_pow _ _ _).symm
  have hn := norm_nonneg (productL2 B hB g f)
  have hp := mul_nonneg (norm_nonneg g) (norm_nonneg f)
  nlinarith

theorem productL2_add_left (g₁ g₂ : Lp E 2 μ) (f : Lp F 2 ν) :
    productL2 B hB (g₁ + g₂) f = productL2 B hB g₁ f + productL2 B hB g₂ f := by
  have ha : ∀ᵐ z ∂μ.prod ν, (g₁ + g₂) z.1 = g₁ z.1 + g₂ z.1 :=
    (measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae (Lp.coeFn_add g₁ g₂)
  apply Lp.ext
  filter_upwards [productL2_ae B hB (g₁ + g₂) f, productL2_ae B hB g₁ f,
    productL2_ae B hB g₂ f, Lp.coeFn_add (productL2 B hB g₁ f) (productL2 B hB g₂ f), ha]
    with z hl h₁ h₂ hr ha
  simp only [hl, hr, Pi.add_apply, h₁, h₂, ha, map_add, ContinuousLinearMap.add_apply]

theorem productL2_smul_left (c : ℂ) (g : Lp E 2 μ) (f : Lp F 2 ν) :
    productL2 B hB (c • g) f = c • productL2 B hB g f := by
  have hs : ∀ᵐ z ∂μ.prod ν, (c • g) z.1 = c • g z.1 :=
    (measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae (Lp.coeFn_smul c g)
  apply Lp.ext
  filter_upwards [productL2_ae B hB (c • g) f, productL2_ae B hB g f,
    Lp.coeFn_smul c (productL2 B hB g f), hs] with z hl h₀ hr hs
  simp only [hl, hr, Pi.smul_apply, h₀, hs, map_smul, ContinuousLinearMap.smul_apply]

theorem productL2_add_right (g : Lp E 2 μ) (f₁ f₂ : Lp F 2 ν) :
    productL2 B hB g (f₁ + f₂) = productL2 B hB g f₁ + productL2 B hB g f₂ := by
  have ha : ∀ᵐ z ∂μ.prod ν, (f₁ + f₂) z.2 = f₁ z.2 + f₂ z.2 :=
    (measurePreserving_snd (μ := μ) (ν := ν)).quasiMeasurePreserving.ae (Lp.coeFn_add f₁ f₂)
  apply Lp.ext
  filter_upwards [productL2_ae B hB g (f₁ + f₂), productL2_ae B hB g f₁,
    productL2_ae B hB g f₂, Lp.coeFn_add (productL2 B hB g f₁) (productL2 B hB g f₂), ha]
    with z hl h₁ h₂ hr ha
  simp only [hl, hr, Pi.add_apply, h₁, h₂, ha, map_add]

theorem productL2_smul_right (c : ℂ) (g : Lp E 2 μ) (f : Lp F 2 ν) :
    productL2 B hB g (c • f) = c • productL2 B hB g f := by
  have hs : ∀ᵐ z ∂μ.prod ν, (c • f) z.2 = c • f z.2 :=
    (measurePreserving_snd (μ := μ) (ν := ν)).quasiMeasurePreserving.ae (Lp.coeFn_smul c f)
  apply Lp.ext
  filter_upwards [productL2_ae B hB g (c • f), productL2_ae B hB g f,
    Lp.coeFn_smul c (productL2 B hB g f), hs] with z hl h₀ hr hs
  simp only [hl, hr, Pi.smul_apply, h₀, hs, map_smul]
end ProductL2

def oneMomentum : (Fin 1 → Momentum) ≃ᵐ Momentum where
  toEquiv :=
    { toFun := fun k => k 0
      invFun := fun k _ => k
      left_inv := by
        intro k
        funext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        rfl
      right_inv := fun _ => rfl }
  measurable_toFun := measurable_pi_apply 0
  measurable_invFun := measurable_pi_iff.mpr fun _ => measurable_id

theorem oneMomentum_preserves :
    MeasurePreserving oneMomentum (sectorMeasure 1) momentumMeasure := by
  change MeasurePreserving (fun k : Fin 1 → Momentum => k 0)
    (Measure.pi fun _ : Fin 1 => momentumMeasure) momentumMeasure
  exact measurePreserving_funUnique momentumMeasure (Fin 1)

def onePhotonPullback : RawSector 1 →ₗᵢ[ℂ] Lp (Polarization 1) 2 momentumMeasure :=
  Lp.compMeasurePreservingₗᵢ ℂ oneMomentum.symm oneMomentum_preserves.symm

theorem onePhotonPullback_ae (g : RawSector 1) :
    onePhotonPullback g =ᵐ[momentumMeasure] fun k => g (fun _ : Fin 1 => k) := by
  change Lp.compMeasurePreserving oneMomentum.symm
    oneMomentum_preserves.symm g =ᵐ[momentumMeasure] _
  exact Lp.coeFn_compMeasurePreserving g oneMomentum_preserves.symm

theorem onePhotonPullback_norm (g : RawSector 1) : ‖onePhotonPullback g‖ = ‖g‖ :=
  onePhotonPullback.norm_map g

def headTail (n : ℕ) : (Fin (n + 1) → Momentum) ≃ᵐ Momentum × (Fin n → Momentum) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Momentum) 0

theorem headTail_apply (n : ℕ) (k : Fin (n + 1) → Momentum) :
    headTail n k = (k 0, fun i => k i.succ) := rfl

theorem headTail_preserves (n : ℕ) : MeasurePreserving (headTail n)
    (sectorMeasure (n + 1)) (momentumMeasure.prod (sectorMeasure n)) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => momentumMeasure) 0

def headTailPullback (n : ℕ) :
    Lp (Polarization (n + 1)) 2 (momentumMeasure.prod (sectorMeasure n)) →ₗᵢ[ℂ]
      RawSector (n + 1) :=
  Lp.compMeasurePreservingₗᵢ ℂ (headTail n) (headTail_preserves n)

theorem headTailPullback_ae (n : ℕ)
    (f : Lp (Polarization (n + 1)) 2 (momentumMeasure.prod (sectorMeasure n))) :
    headTailPullback n f =ᵐ[sectorMeasure (n + 1)] fun k => f (k 0, fun i => k i.succ) := by
  change Lp.compMeasurePreserving (headTail n) (headTail_preserves n) f
    =ᵐ[sectorMeasure (n + 1)] _
  exact Lp.coeFn_compMeasurePreserving f (headTail_preserves n)

def insert (n : ℕ) (g : RawSector 1) (f : RawSector n) : RawSector (n + 1) :=
  headTailPullback n (productL2 (polarizationInsert n) (polarizationInsert_norm n)
    (onePhotonPullback g) f)

theorem insert_ae (n : ℕ) (g : RawSector 1) (f : RawSector n) :
    insert n g f =ᵐ[sectorMeasure (n + 1)] fun k =>
      polarizationInsert n (g (fun _ : Fin 1 => k 0)) (f (fun i => k i.succ)) := by
  have hp := (headTail_preserves n).quasiMeasurePreserving.ae
    (productL2_ae (polarizationInsert n) (polarizationInsert_norm n) (onePhotonPullback g) f)
  have hhead : MeasurePreserving (fun k : Fin (n + 1) → Momentum => k 0)
      (sectorMeasure (n + 1)) momentumMeasure :=
    measurePreserving_fst.comp (headTail_preserves n)
  have hg := hhead.quasiMeasurePreserving.ae (onePhotonPullback_ae g)
  filter_upwards [headTailPullback_ae n
    (productL2 (polarizationInsert n) (polarizationInsert_norm n) (onePhotonPullback g) f), hp, hg]
    with k hi hp hg
  change headTailPullback n (productL2 (polarizationInsert n) (polarizationInsert_norm n)
    (onePhotonPullback g) f) k = _
  rw [hi]
  change productL2 (polarizationInsert n) (polarizationInsert_norm n)
    (onePhotonPullback g) f (headTail n k) = _
  rw [hp]
  change polarizationInsert n (onePhotonPullback g (k 0)) (f (fun i => k i.succ)) = _
  rw [hg]

theorem insert_coefficients_ae (n : ℕ) (g : RawSector 1) (f : RawSector n) :
    ∀ᵐ k ∂sectorMeasure (n + 1), ∀ p : Fin (n + 1) → Fin 3,
      insert n g f k p = g (fun _ : Fin 1 => k 0) (fun _ : Fin 1 => p 0) *
        f (fun i => k i.succ) (fun i => p i.succ) := by
  filter_upwards [insert_ae n g f] with k hk
  intro p
  rw [hk, polarizationInsert_apply]

theorem insert_norm (n : ℕ) (g : RawSector 1) (f : RawSector n) :
    ‖insert n g f‖ = ‖g‖ * ‖f‖ := by
  unfold insert
  rw [(headTailPullback n).norm_map, productL2_norm, onePhotonPullback_norm]

theorem insert_add_left (n : ℕ) (g₁ g₂ : RawSector 1) (f : RawSector n) :
    insert n (g₁ + g₂) f = insert n g₁ f + insert n g₂ f := by
  simp only [insert, map_add, productL2_add_left]

theorem insert_smul_left (n : ℕ) (c : ℂ) (g : RawSector 1) (f : RawSector n) :
    insert n (c • g) f = c • insert n g f := by
  simp only [insert, map_smul, productL2_smul_left]

theorem insert_add_right (n : ℕ) (g : RawSector 1) (f₁ f₂ : RawSector n) :
    insert n g (f₁ + f₂) = insert n g f₁ + insert n g f₂ := by
  simp only [insert, productL2_add_right, map_add]

theorem insert_smul_right (n : ℕ) (c : ℂ) (g : RawSector 1) (f : RawSector n) :
    insert n g (c • f) = c • insert n g f := by
  simp only [insert, productL2_smul_right, map_smul]

def insertLinear (n : ℕ) (g : RawSector 1) : RawSector n →ₗ[ℂ] RawSector (n + 1) where
  toFun := insert n g
  map_add' := insert_add_right n g
  map_smul' := fun c f => insert_smul_right n c g f

def insertCLM (n : ℕ) (g : RawSector 1) : RawSector n →L[ℂ] RawSector (n + 1) :=
  (insertLinear n g).mkContinuous ‖g‖ (fun f => (insert_norm n g f).le)

@[simp] theorem insertCLM_apply (n : ℕ) (g : RawSector 1) (f : RawSector n) :
    insertCLM n g f = insert n g f := rfl

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonTensorInsertion

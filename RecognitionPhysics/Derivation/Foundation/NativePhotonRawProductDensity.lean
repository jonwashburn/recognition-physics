import RecognitionPhysics.Derivation.Foundation.NativePhotonProductDensity
import RecognitionPhysics.Derivation.Foundation.NativePhotonTensorInsertion
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonRawProductDensity

open MeasureTheory Set
open NativePhotonDispersion NativePhotonMomentumMeasure NativePhotonFreeField
open NativePhotonPolarizationTensor NativePhotonTensorInsertion
open NativePhotonProductDensity
open scoped ENNReal

noncomputable section

section Product

variable {α β E F G : Type*}
variable [MeasurableSpace α] [MeasurableSpace β]
variable {μ : Measure α} {ν : Measure β}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable [NormedSpace ℝ G]

theorem productL2_indicatorConstLp
    (B : E →L[ℂ] F →L[ℂ] G)
    (hB : ∀ u v, ‖B u v‖ = ‖u‖ * ‖v‖)
    (s : Set α) (hs : MeasurableSet s)
    (t : Set β) (ht : MeasurableSet t)
    (u : E) (v : F) :
    productL2 B hB
        (indicatorConstLp 2 hs (measure_ne_top μ s) u)
        (indicatorConstLp 2 ht (measure_ne_top ν t) v) =
      indicatorConstLp 2 (hs.prod ht)
        (measure_ne_top (μ.prod ν) (s ×ˢ t)) (B u v) := by
  classical
  let g : Lp E 2 μ := indicatorConstLp 2 hs (measure_ne_top μ s) u
  let f : Lp F 2 ν := indicatorConstLp 2 ht (measure_ne_top ν t) v
  let r : Lp G 2 (μ.prod ν) :=
    indicatorConstLp 2 (hs.prod ht)
      (measure_ne_top (μ.prod ν) (s ×ˢ t)) (B u v)
  have hg : g =ᵐ[μ] s.indicator (fun _ => u) := indicatorConstLp_coeFn
  have hf : f =ᵐ[ν] t.indicator (fun _ => v) := indicatorConstLp_coeFn
  have hr : r =ᵐ[μ.prod ν] (s ×ˢ t).indicator (fun _ => B u v) :=
    indicatorConstLp_coeFn
  have hg' : ∀ᵐ z : α × β ∂μ.prod ν,
      g z.1 = s.indicator (fun _ => u) z.1 :=
    (measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae hg
  have hf' : ∀ᵐ z : α × β ∂μ.prod ν,
      f z.2 = t.indicator (fun _ => v) z.2 :=
    (measurePreserving_snd (μ := μ) (ν := ν)).quasiMeasurePreserving.ae hf
  change productL2 B hB g f = r
  apply Lp.ext
  filter_upwards [productL2_ae B hB g f, hg', hf', hr] with z hz hg hf hr
  rw [hz, hg, hf, hr]
  by_cases hs' : z.1 ∈ s <;> by_cases ht' : z.2 ∈ t <;>
    simp [Set.indicator, hs', ht']

theorem productL2_orthogonal_eq_zero
    (B : E →L[ℂ] F →L[ℂ] G)
    (hB : ∀ u v, ‖B u v‖ = ‖u‖ * ‖v‖)
    (htotal : ∀ w : G, (∀ u v, inner ℂ (B u v) w = 0) → w = 0)
    (W : Lp G 2 (μ.prod ν))
    (hW : ∀ (g : Lp E 2 μ) (f : Lp F 2 ν),
      inner ℂ (productL2 B hB g f) W = 0) : W = 0 := by
  have hrect : ∀ (s : Set α), MeasurableSet s →
      ∀ (t : Set β), MeasurableSet t → ∫ z in s ×ˢ t, W z ∂μ.prod ν = 0 := by
    intro s hs t ht
    apply htotal
    intro u v
    rw [← L2.inner_indicatorConstLp_eq_inner_setIntegral ℂ
      (hs.prod ht) (measure_ne_top (μ.prod ν) (s ×ˢ t)) (B u v) W]
    rw [← productL2_indicatorConstLp B hB s hs t ht u v]
    exact hW _ _
  have hWI : Integrable W (μ.prod ν) := by
    simpa only [integrableOn_univ] using
      (integrableOn_Lp_of_measure_ne_top W
        (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        (measure_ne_top (μ.prod ν) Set.univ))
  have hzero : W =ᵐ[μ.prod ν] 0 := ae_eq_zero_of_rectangles hWI hrect
  apply Lp.ext
  exact hzero.trans (Lp.coeFn_zero G 2 (μ.prod ν)).symm

end Product

section Pullback

variable {α β E : Type*}
variable [MeasurableSpace α] [MeasurableSpace β]
variable {μ : Measure α} {ν : Measure β}
variable [NormedAddCommGroup E]

theorem compMeasurePreserving_symm_comp
    (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) (f : Lp E 2 μ) :
    Lp.compMeasurePreserving e he
        (Lp.compMeasurePreserving e.symm he.symm f) = f := by
  have hi := he.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f he.symm)
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving e.symm he.symm f) he, hi] with x hout hin
  simp only [Function.comp_apply] at hout hin
  simpa only [e.symm_apply_apply] using hout.trans hin

end Pullback

theorem onePhotonPullback_surjective : Function.Surjective onePhotonPullback := by
  intro g
  refine ⟨Lp.compMeasurePreserving oneMomentum oneMomentum_preserves g, ?_⟩
  change Lp.compMeasurePreserving oneMomentum.symm oneMomentum_preserves.symm
    (Lp.compMeasurePreserving oneMomentum oneMomentum_preserves g) = g
  exact compMeasurePreserving_symm_comp oneMomentum.symm oneMomentum_preserves.symm g

theorem headTailPullback_surjective (n : ℕ) :
    Function.Surjective (headTailPullback n) := by
  intro F
  refine ⟨Lp.compMeasurePreserving (headTail n).symm (headTail_preserves n).symm F, ?_⟩
  change Lp.compMeasurePreserving (headTail n) (headTail_preserves n)
    (Lp.compMeasurePreserving (headTail n).symm (headTail_preserves n).symm F) = F
  exact compMeasurePreserving_symm_comp (headTail n) (headTail_preserves n) F

theorem polarizationInsert_single_split (n : ℕ) (p : Fin (n + 1) → Fin 3) :
    polarizationInsert n
        (EuclideanSpace.single ((labelSplit n p).1) (1 : ℂ))
        (EuclideanSpace.single ((labelSplit n p).2) (1 : ℂ)) =
      EuclideanSpace.single p (1 : ℂ) := by
  classical
  ext q
  simp only [polarizationInsert_apply, EuclideanSpace.single_apply]
  change
    (if (fun _ : Fin 1 => q 0) = (fun _ : Fin 1 => p 0) then (1 : ℂ) else 0) *
    (if (fun i : Fin n => q i.succ) = (fun i : Fin n => p i.succ) then (1 : ℂ) else 0) =
    if q = p then (1 : ℂ) else 0
  by_cases hq : q = p
  · subst q
    simp
  · by_cases hh : (fun _ : Fin 1 => q 0) = (fun _ : Fin 1 => p 0)
    · have ht : (fun i : Fin n => q i.succ) ≠ (fun i : Fin n => p i.succ) := by
        intro ht
        apply hq
        apply (labelSplit n).injective
        exact Prod.ext hh ht
      simp [hq, hh, ht]
    · simp [hq, hh]

theorem polarizationInsert_total (n : ℕ) (w : Polarization (n + 1))
    (hw : ∀ (u : Polarization 1) (v : Polarization n),
      inner ℂ (polarizationInsert n u v) w = 0) : w = 0 := by
  classical
  ext p
  have hp := hw
    (EuclideanSpace.single ((labelSplit n p).1) (1 : ℂ))
    (EuclideanSpace.single ((labelSplit n p).2) (1 : ℂ))
  rw [polarizationInsert_single_split] at hp
  simpa only [EuclideanSpace.inner_single_left, map_one, one_mul,
    PiLp.zero_apply] using hp

theorem insert_orthogonal_eq_zero (n : ℕ) (F : RawSector (n + 1))
    (hF : ∀ (g : RawSector 1) (f : RawSector n),
      inner ℂ (insert n g f) F = 0) : F = 0 := by
  obtain ⟨W, hW⟩ := headTailPullback_surjective n F
  have hWzero : W = 0 := by
    apply productL2_orthogonal_eq_zero
      (polarizationInsert n) (polarizationInsert_norm n) (polarizationInsert_total n)
    intro g f
    obtain ⟨g₀, hg₀⟩ := onePhotonPullback_surjective g
    have hi : headTailPullback n
        (productL2 (polarizationInsert n) (polarizationInsert_norm n) g f) =
        insert n g₀ f := by
      rw [← hg₀]
      rfl
    calc
      inner ℂ (productL2 (polarizationInsert n) (polarizationInsert_norm n) g f) W =
          inner ℂ (headTailPullback n
            (productL2 (polarizationInsert n) (polarizationInsert_norm n) g f))
            (headTailPullback n W) := ((headTailPullback n).inner_map_map _ _).symm
      _ = inner ℂ (insert n g₀ f) F := by rw [hi, hW]
      _ = 0 := hF g₀ f
  rw [hWzero, map_zero] at hW
  exact hW.symm

def insertedProducts (n : ℕ) : Set (RawSector (n + 1)) :=
  {F | ∃ (g : RawSector 1) (f : RawSector n), F = insert n g f}

theorem insertedProducts_span_dense (n : ℕ) :
    (Submodule.span ℂ (insertedProducts n)).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro F hF
  apply insert_orthogonal_eq_zero n F
  intro g f
  exact hF (insert n g f) (Submodule.subset_span ⟨g, f, rfl⟩)

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonRawProductDensity

import RecognitionPhysics.Derivation.ConstantsOfNature.NativePositiveSelfAdjointHeatLimit

noncomputable section
namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.NativeFullSourceEuclideanKernel

open Filter
open RecognitionPhysics.Derivation.Foundation
open RecognitionPhysics.Foundation.NativeSelfAdjointResolvent NativeSelfAdjointRegularization
open NativeSelfAdjointCommutation NativeSelfAdjointStrongApprox
open NativeSelfAdjointFlowLimit
open scoped Topology InnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E

theorem approximateHeat_resolvent (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (n : ℕ) (t r : ℝ) (hr : r ≠ 0) (x : E) :
    approximateHeat A hA n t (resolvent A hA r hr x) =
      resolvent A hA r hr (approximateHeat A hA n t x) := by
  have h := (commute_boundedHeat (resolvent A hA r hr) (approximation A hA n)
    (regularized_commute_resolvent A hA (scale n) r (ne_of_gt (scale_pos n)) hr).symm t).eq
  exact (congrArg (fun T : E →L[ℂ] E => T x) h).symm

theorem heat_resolvent (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) (ht : 0 ≤ t) (r : ℝ) (hr : r ≠ 0) (x : E) :
    heat A hA hp t (resolvent A hA r hr x) = resolvent A hA r hr (heat A hA hp t x) := by
  apply tendsto_nhds_unique (approximateHeat_tendsto A hA hp t ht (resolvent A hA r hr x))
  simpa only [approximateHeat_resolvent] using
    (resolvent A hA r hr).continuous.continuousAt.tendsto.comp
      (approximateHeat_tendsto A hA hp t ht x)

theorem heat_mem_domain (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) (ht : 0 ≤ t) (x : A.domain) :
    heat A hA hp t (x : E) ∈ A.domain := by
  have hx := resolvent_shift A hA 1 one_ne_zero x
  have he : heat A hA hp t (x : E) = resolvent A hA 1 one_ne_zero
      (heat A hA hp t (A x + (Complex.I * (1 : ℂ)) • (x : E))) := by
    calc
      _ = heat A hA hp t (resolvent A hA 1 one_ne_zero
          (A x + (Complex.I * (1 : ℂ)) • (x : E))) := congrArg _ hx.symm
      _ = _ := heat_resolvent A hA hp t ht 1 one_ne_zero _
  rw [he]
  exact resolvent_mem_domain A hA 1 one_ne_zero _

theorem heat_generator_commute (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) (ht : 0 ≤ t) (x : A.domain) :
    A ⟨heat A hA hp t (x : E), heat_mem_domain A hA hp t ht x⟩ = heat A hA hp t (A x) := by
  let y := A x + (Complex.I * (1 : ℂ)) • (x : E)
  have hr : resolvent A hA 1 one_ne_zero (heat A hA hp t y) = heat A hA hp t (x : E) := by
    rw [← heat_resolvent A hA hp t ht]
    exact congrArg (heat A hA hp t) (resolvent_shift A hA 1 one_ne_zero x)
  have he : inverseDomain A hA 1 one_ne_zero (heat A hA hp t y) =
      ⟨heat A hA hp t (x : E), heat_mem_domain A hA hp t ht x⟩ := Subtype.ext hr
  have hi := shift_resolvent A hA 1 one_ne_zero (heat A hA hp t y)
  rw [he, hr] at hi
  dsimp only [y] at hi
  rw [map_add, map_smul] at hi
  exact add_right_cancel hi

def oddExtension (f : ℝ → E) (x : E) (t : ℝ) : E :=
  if 0 ≤ t then f t else x + x - f (-t)

theorem oddExtension_derivative (f f' : ℝ → E) (x : E) (h0 : f 0 = x)
    (hf : ∀ t, HasDerivAt f (f' t) t) (t : ℝ) :
    HasDerivAt (oddExtension f x) (f' |t|) t := by
  have hl (s : ℝ) : HasDerivAt (fun u => x + x - f (-u)) (f' (-s)) s := by
    simpa only [neg_one_smul, zero_sub, neg_neg] using (hasDerivAt_const s (x + x)).sub
      ((hf (-s)).scomp s (hasDerivAt_id s).neg)
  rcases lt_trichotomy t 0 with ht | ht | ht
  · rw [abs_of_neg ht]
    apply (hl t).congr_of_eventuallyEq
    filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
    have hslt : s < 0 := hs
    simp only [oddExtension, if_neg (not_le.mpr hslt)]
  · subst t
    simp only [abs_zero]
    have hp : HasDerivWithinAt (oddExtension f x) (f' 0) (Set.Ici 0) 0 :=
      (hf 0).hasDerivWithinAt.congr_of_mem
        (fun s hs => by
          have hsle : 0 ≤ s := hs
          simp only [oddExtension, if_pos hsle]) (Set.mem_Ici.mpr (le_refl (0 : ℝ)))
    have hn : HasDerivWithinAt (oddExtension f x) (f' 0) (Set.Iic 0) 0 := by
      have hleft : HasDerivWithinAt (fun u => x + x - f (-u)) (f' 0) (Set.Iic 0) 0 := by
        simpa only [neg_zero] using (hl 0).hasDerivWithinAt (s := Set.Iic 0)
      apply hleft.congr_of_mem _ (Set.mem_Iic.mpr (le_refl (0 : ℝ)))
      intro s hs
      by_cases h : 0 ≤ s
      · have he : s = 0 := le_antisymm hs h
        subst s
        simp [oddExtension, h0]
      · simp [oddExtension, h]
    have hset : Set.Ici (0 : ℝ) ∪ Set.Iic 0 = Set.univ := by
      ext s
      simp only [Set.mem_union, Set.mem_Ici, Set.mem_Iic, Set.mem_univ, iff_true]
      exact le_total 0 s
    simpa only [hset, hasDerivWithinAt_univ] using hp.union hn
  · rw [abs_of_pos ht]
    apply (hf t).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    have hslt : 0 < s := hs
    simp only [oddExtension, if_pos hslt.le]

theorem approximateHeat_derivative_uniform (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (T : ℝ) (hT : 0 ≤ T) (x : A.domain) :
    TendstoUniformlyOn
      (fun n t => -approximateHeat A hA n |t| (approximation A hA n (x : E)))
      (fun t => -heat A hA hp |t| (A x)) atTop {t | |t| ≤ T} := by
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 (approximation_tendsto A hA x)
      (ε / 2) (by positivity),
    Metric.tendstoUniformlyOn_iff.1 (approximateHeat_uniform A hA hp T hT (A x))
      (ε / 2) (by positivity)] with n hn hm
  intro t ht
  rw [dist_neg_neg]
  have hd := dist_triangle (heat A hA hp |t| (A x))
    (approximateHeat A hA n |t| (A x))
    (approximateHeat A hA n |t| (approximation A hA n (x : E)))
  have hc := approximateHeat_dist_le A hA hp n |t| (abs_nonneg t)
    (A x) (approximation A hA n (x : E))
  rw [dist_comm (A x)] at hc
  have hh := hm |t| ⟨abs_nonneg t, ht⟩
  linarith

theorem oddHeat_derivative (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) (x : A.domain) :
    HasDerivAt (oddExtension (fun s => heat A hA hp s (x : E)) (x : E))
      (-heat A hA hp |t| (A x)) t := by
  have hs : IsOpen {s : ℝ | |s| < |t| + 1} := isOpen_lt continuous_abs continuous_const
  have hsub : {s : ℝ | |s| < |t| + 1} ⊆ {s : ℝ | |s| ≤ |t| + 1} := fun s h =>
    show |s| ≤ |t| + 1 from (show |s| < |t| + 1 from h).le
  apply hasDerivAt_of_tendstoUniformlyOn hs
    ((approximateHeat_derivative_uniform A hA hp (|t| + 1) (by positivity) x).mono hsub)
    (Eventually.of_forall fun n s _ =>
      oddExtension_derivative (fun u => approximateHeat A hA n u (x : E))
        (fun u => -approximateHeat A hA n u (approximation A hA n (x : E)))
        (x : E) (by simp [approximateHeat, boundedHeat_zero])
        (fun u => boundedHeat_generator_derivative _ u (x : E)) s)
    (fun s _ => by
      by_cases h : 0 ≤ s
      · simpa only [oddExtension, if_pos h] using approximateHeat_tendsto A hA hp s h (x : E)
      · have hn : 0 ≤ -s := (neg_pos.mpr (lt_of_not_ge h)).le
        simpa only [oddExtension, if_neg h] using
          tendsto_const_nhds.sub (approximateHeat_tendsto A hA hp (-s) hn (x : E)))
  change |t| < |t| + 1
  linarith

theorem heat_derivative_within (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) (ht : 0 ≤ t) (x : A.domain) :
    HasDerivWithinAt (fun s => heat A hA hp s (x : E))
      (-heat A hA hp t (A x)) (Set.Ici 0) t := by
  have h := (oddHeat_derivative A hA hp t x).hasDerivWithinAt (s := Set.Ici 0)
  rw [abs_of_nonneg ht] at h
  exact h.congr_of_mem (fun s hs => by
    have hsle : 0 ≤ s := hs
    simp only [oddExtension, if_pos hsle]) ht

theorem heat_derivative_zero (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (x : A.domain) :
    HasDerivWithinAt (fun t => heat A hA hp t (x : E)) (-A x) (Set.Ici 0) 0 := by
  simpa only [heat_zero] using heat_derivative_within A hA hp 0 le_rfl x

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.NativeFullSourceEuclideanKernel

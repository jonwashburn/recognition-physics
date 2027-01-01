import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeFiniteWeyl
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Order.Filter.AtTopBot.Interval
import Mathlib.MeasureTheory.Group.Measure

namespace RecognitionPhysics.Derivation.Quantum.RecognitionFirst.AxialFourierRefinement
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open Filter
set_option maxHeartbeats 400000
open NativeFiniteWeyl (shiftBy iterate_shiftBy)

section FiniteFourier
variable {N : ℕ} [NeZero N]

def wave (N : ℕ) [NeZero N] (k : ℤ) (z : ZMod N) : ℂ :=
  ZMod.stdAddChar ((k : ZMod N) * z)

def phase (N : ℕ) [NeZero N] (k : ℤ) (r : ℕ) : ℂ :=
  ZMod.stdAddChar (-((k : ZMod N) * (r : ZMod N)))

lemma sum_character (t : ZMod N) :
    (∑ x : ZMod N, ZMod.stdAddChar (t * x)) = if t = 0 then (N : ℂ) else 0 := by
  classical
  split_ifs with h
  · simp only [h, zero_mul, AddChar.map_zero_eq_one, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N h)

lemma wave_pairing (k l : ℤ) :
    (∑ z : ZMod N, conj (wave N k z) * wave N l z) =
      if (k : ZMod N) = (l : ZMod N) then (N : ℂ) else 0 := by
  classical
  calc
    _ = ∑ z : ZMod N, ZMod.stdAddChar (((l : ZMod N) - (k : ZMod N)) * z) := by
      apply Finset.sum_congr rfl
      intro z _
      simp only [wave, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    _ = _ := by rw [sum_character]; simp only [sub_eq_zero, eq_comm]

variable {ι : Type*} [Fintype ι]

def NoAlias (N : ℕ) (label : ι → ℤ) : Prop :=
  Function.Injective (fun i => (label i : ZMod N))

def synth (N : ℕ) [NeZero N] (label : ι → ℤ) (a : ι → ℂ) : ZMod N → ℂ :=
  fun z => ∑ i, a i * wave N (label i) z

def analyze (N : ℕ) [NeZero N] (label : ι → ℤ) (f : ZMod N → ℂ) : ι → ℂ :=
  fun i => (N : ℂ)⁻¹ * ∑ z, conj (wave N (label i) z) * f z

def weightedPairing (f g : ZMod N → ℂ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ z, conj (f z) * g z

def weightedEnergy (f : ZMod N → ℂ) : ℝ :=
  (∑ z, Complex.normSq (f z)) / (N : ℝ)

lemma analyze_synth (label : ι → ℤ) (hn : NoAlias N label) (a : ι → ℂ) :
    analyze N label (synth N label a) = a := by
  classical
  funext j
  calc
    _ = (N : ℂ)⁻¹ * ∑ i, a i *
        (∑ z : ZMod N, conj (wave N (label j) z) * wave N (label i) z) := by
      unfold analyze synth
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = a j := by
      simp only [wave_pairing, hn.eq_iff, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      field_simp [show (N : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne N)]

lemma synth_injective (label : ι → ℤ) (hn : NoAlias N label) :
    Function.Injective (synth N label) := by
  intro a b h
  have he := congrArg (analyze N label) h
  simpa only [analyze_synth label hn] using he

lemma weightedPairing_synth_left (label : ι → ℤ) (a : ι → ℂ)
    (f : ZMod N → ℂ) :
    weightedPairing (synth N label a) f = ∑ i, conj (a i) * analyze N label f i := by
  unfold weightedPairing synth analyze
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro z _
  ring

lemma synth_pairing (label : ι → ℤ) (hn : NoAlias N label) (a b : ι → ℂ) :
    weightedPairing (synth N label a) (synth N label b) = ∑ i, conj (a i) * b i := by
  rw [weightedPairing_synth_left, analyze_synth label hn]

lemma weightedEnergy_cast (f : ZMod N → ℂ) :
    (weightedEnergy f : ℂ) = weightedPairing f f := by
  unfold weightedEnergy weightedPairing
  push_cast
  simp only [Complex.normSq_eq_conj_mul_self, div_eq_mul_inv]
  ring

lemma synth_energy (label : ι → ℤ) (hn : NoAlias N label) (a : ι → ℂ) :
    weightedEnergy (synth N label a) = ∑ i, Complex.normSq (a i) := by
  apply Complex.ofReal_injective
  rw [weightedEnergy_cast, synth_pairing label hn]
  simp only [Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]

def modeGenerator (k : ℤ) : ℂ := -(2*(Real.pi : ℂ)*Complex.I)*(k : ℂ)

lemma shift_wave (k : ℤ) (r : ℕ) (z : ZMod N) :
    wave N k (z - r) = phase N k r * wave N k z := by
  simp only [wave, phase, ← AddChar.map_add_eq_mul]
  congr 1
  ring

lemma shift_synth (label : ι → ℤ) (a : ι → ℂ) (r : ℕ) :
    shiftBy (r : ZMod N) (synth N label a) =
      synth N label (fun i => phase N (label i) r * a i) := by
  funext z
  simp only [shiftBy, synth, shift_wave]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma phase_exp (k : ℤ) (r : ℕ) :
    phase N k r = Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * k * r / N) := by
  have hc : -((k : ZMod N) * (r : ZMod N)) = ((-(k * (r : ℤ)) : ℤ) : ZMod N) := by
    push_cast
    rfl
  rw [phase, hc, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

def extension (label : ι → ℤ) (a : ι → ℂ) (x : ℝ) : ℂ :=
  ∑ i, a i * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * label i * x)

lemma wave_sample (k : ℤ) (z : ZMod N) :
    wave N k z = Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * k * ((z.val : ℝ) / N)) := by
  have hc : (k : ZMod N) * z = ((k * (z.val : ℤ) : ℤ) : ZMod N) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [wave, hc, ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

lemma synth_sample (label : ι → ℤ) (a : ι → ℂ) (z : ZMod N) :
    synth N label a z = extension label a ((z.val : ℝ) / N) := by
  unfold synth extension
  simp only [wave_sample, Complex.ofReal_div, Complex.ofReal_natCast]

lemma extension_evolved (label : ι → ℤ) (a : ι → ℂ) (r : ℕ) (x : ℝ) :
    extension label (fun i => phase N (label i) r * a i) x =
      extension label a (x - (r : ℝ) / N) := by
  unfold extension
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [phase_exp]
  have he : 2 * (Real.pi : ℂ) * Complex.I * label i *
      ((x - (r : ℝ) / N : ℝ) : ℂ) =
      -(2 * (Real.pi : ℂ) * Complex.I) * label i * r / N +
        2 * (Real.pi : ℂ) * Complex.I * label i * x := by
    push_cast
    ring
  rw [he, Complex.exp_add]
  ring
end FiniteFourier

section Padding
variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

def pad (e : ι ↪ κ) (a : ι → ℂ) : κ → ℂ :=
  Function.extend e a (fun _ => 0)

@[simp] lemma pad_apply (e : ι ↪ κ) (a : ι → ℂ) (i : ι) : pad e a (e i) = a i :=
  e.injective.extend_apply a (fun _ => 0) i

lemma pad_off (e : ι ↪ κ) (a : ι → ℂ) (j : κ) (hj : ¬∃ i, e i = j) :
    pad e a j = 0 := Function.extend_apply' a (fun _ => 0) j hj

lemma pad_comp (e : ι ↪ κ) (f : κ ↪ μ) (a : ι → ℂ) :
    pad f (pad e a) = pad (e.trans f) a := by
  exact (e.injective.extend_comp f.injective a (fun _ => 0)).symm

lemma sum_pad {R : Type*} [AddCommMonoid R] (e : ι ↪ κ) (a : ι → ℂ)
    (q : ℂ → R) (hq : q 0 = 0) : (∑ j, q (pad e a j)) = ∑ i, q (a i) := by
  classical
  calc
    _ = ∑ j ∈ Finset.univ.map e, q (pad e a j) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have ho : ¬∃ i, e i = j := by
        rintro ⟨i, rfl⟩
        exact hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      rw [pad_off e a j ho, hq]
    _ = _ := by simp only [Finset.sum_map, pad_apply]

lemma pad_energy (e : ι ↪ κ) (a : ι → ℂ) :
    (∑ j, Complex.normSq (pad e a j)) = ∑ i, Complex.normSq (a i) :=
  sum_pad e a Complex.normSq (map_zero _)

variable {N M P : ℕ} [NeZero N] [NeZero M] [NeZero P]

def refine (label : ι → ℤ) (label' : κ → ℤ) (e : ι ↪ κ)
    (f : ZMod N → ℂ) : ZMod M → ℂ :=
  synth M label' (pad e (analyze N label f))

lemma refine_synth (label : ι → ℤ) (label' : κ → ℤ) (e : ι ↪ κ)
    (hn : NoAlias N label) (a : ι → ℂ) :
    refine (N := N) (M := M) label label' e (synth N label a) =
      synth M label' (pad e a) := by
  simp only [refine, analyze_synth label hn]

lemma refine_comp (label : ι → ℤ) (label' : κ → ℤ) (label'' : μ → ℤ)
    (e : ι ↪ κ) (f : κ ↪ μ) (hm : NoAlias M label') (x : ZMod N → ℂ) :
    refine (N := M) (M := P) label' label'' f
        (refine (N := N) (M := M) label label' e x) =
      refine (N := N) (M := P) label label'' (e.trans f) x := by
  simp only [refine, analyze_synth label' hm, pad_comp]

lemma refine_energy (label : ι → ℤ) (label' : κ → ℤ) (e : ι ↪ κ)
    (hn : NoAlias N label) (hm : NoAlias M label') (a : ι → ℂ) :
    weightedEnergy (refine (N := N) (M := M) label label' e (synth N label a)) =
      weightedEnergy (synth N label a) := by
  rw [refine_synth label label' e hn, synth_energy label' hm,
    synth_energy label hn, pad_energy]

lemma pad_diagonal (e : ι ↪ κ) (a : ι → ℂ) (d : ι → ℂ) (d' : κ → ℂ)
    (hd : ∀ i, d' (e i) = d i) :
    pad e (fun i => d i * a i) = fun j => d' j * pad e a j := by
  funext j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [pad_apply, pad_apply, hd]
  · rw [pad_off e _ j hj, pad_off e a j hj, mul_zero]

lemma refine_shift (label : ι → ℤ) (label' : κ → ℤ) (e : ι ↪ κ)
    (hn : NoAlias N label) (a : ι → ℂ) (r s : ℕ)
    (hp : ∀ i, phase M (label' (e i)) s = phase N (label i) r) :
    refine (N := N) (M := M) label label' e (shiftBy (r : ZMod N) (synth N label a)) =
      shiftBy (s : ZMod M) (refine (N := N) (M := M) label label' e (synth N label a)) := by
  rw [shift_synth, refine_synth label label' e hn, refine_synth label label' e hn,
    shift_synth, pad_diagonal e a (fun i => phase N (label i) r) (fun j => phase M (label' j) s) hp]
end Padding

section DivisibleMeshes
variable {N q : ℕ} [NeZero N] [NeZero q] [NeZero (q*N)]

lemma phase_refined (k : ℤ) (r : ℕ) :
    phase (q*N) k (q*r) = phase N k r := by
  rw [phase_exp, phase_exp]
  congr 1
  push_cast
  field_simp [show (q : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne q)]

lemma refine_macro_ticks {ι κ : Type*} [Fintype ι] [Fintype κ]
    (label : ι → ℤ) (label' : κ → ℤ) (e : ι ↪ κ)
    (he : ∀ i, label' (e i) = label i) (hn : NoAlias N label) (a : ι → ℂ) :
    refine (N := N) (M := q*N) label label' e
        (shiftBy (1 : ZMod N) (synth N label a)) =
      (shiftBy (1 : ZMod (q*N)))^[q]
        (refine (N := N) (M := q*N) label label' e (synth N label a)) := by
  rw [iterate_shiftBy]
  simp only [nsmul_eq_mul, mul_one]
  have hp : ∀ i, phase (q*N) (label' (e i)) q = phase N (label i) 1 := by
    intro i
    rw [he]
    simpa only [mul_one] using phase_refined (N := N) (q := q) (label i) 1
  simpa only [Nat.cast_one] using
    (refine_shift (N := N) (M := q*N) label label' e hn a 1 q hp)
end DivisibleMeshes

section ConcreteGrowingBands

def bandLabel (K : ℕ) (i : Fin (2*K+1)) : ℤ := (i.val : ℤ) - K

def bandInclude {K L : ℕ} (h : K ≤ L) : Fin (2*K+1) ↪ Fin (2*L+1) where
  toFun i := ⟨i.val + (L-K), by omega⟩
  inj' := by intro i j he; apply Fin.ext; have := congrArg Fin.val he; dsimp at this; omega

lemma bandInclude_label {K L : ℕ} (h : K ≤ L) (i : Fin (2*K+1)) :
    bandLabel L (bandInclude h i) = bandLabel K i := by
  change ((i.val + (L-K) : ℕ) : ℤ) - L = (i.val : ℤ) - K
  omega

lemma band_noAlias {N K : ℕ} (h : 2*K < N) : NoAlias N (bandLabel K) := by
  intro i j he
  have hc : (i.val : ZMod N) = (j.val : ZMod N) := by
    have hs : (i.val : ZMod N) - (K : ZMod N) = (j.val : ZMod N) - K := by
      simpa only [bandLabel, Int.cast_sub, Int.cast_natCast] using he
    exact sub_left_inj.mp hs
  have hv := congrArg ZMod.val hc
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  exact Fin.ext hv

def cutoff (r : ℕ) : ℕ := 2^r
def mesh (r : ℕ) : ℕ := 8 * (cutoff r)^3

lemma cutoff_pos (r : ℕ) : 0 < cutoff r := by unfold cutoff; positivity
instance mesh_neZero (r : ℕ) : NeZero (mesh r) := ⟨by
  have hk := cutoff_pos r
  unfold mesh
  positivity⟩

lemma cutoff_succ (r : ℕ) : cutoff (r+1) = 2 * cutoff r := by
  unfold cutoff
  rw [pow_succ]
  omega

lemma mesh_succ (r : ℕ) : mesh (r+1) = 8 * mesh r := by
  unfold mesh
  rw [cutoff_succ]
  ring

lemma cutoff_increases (r : ℕ) : cutoff r ≤ cutoff (r+1) := by
  rw [cutoff_succ]
  omega

lemma mesh_noAlias (r : ℕ) : NoAlias (mesh r) (bandLabel (cutoff r)) := by
  apply band_noAlias
  have hk := cutoff_pos r
  have hpow : cutoff r ≤ (cutoff r)^3 := le_self_pow (by omega) (by decide)
  unfold mesh
  omega

lemma growing_sampler_injective (r : ℕ) :
    Function.Injective (synth (mesh r) (bandLabel (cutoff r))) :=
  synth_injective _ (mesh_noAlias r)

lemma growing_energy (r : ℕ) (a : Fin (2*cutoff r+1) → ℂ) :
    weightedEnergy (synth (mesh r) (bandLabel (cutoff r)) a) =
      ∑ i, Complex.normSq (a i) := synth_energy _ (mesh_noAlias r) a
end ConcreteGrowingBands

section Generator

def differenceSymbol (h : ℝ) (z : ℂ) : ℂ := (Complex.exp ((h : ℂ)*z)-1)/(h : ℂ)

lemma phase_generator {N : ℕ} [NeZero N] (k : ℤ) :
    phase N k 1 = Complex.exp (((N : ℝ)⁻¹ : ℝ) * modeGenerator k) := by
  rw [phase_exp]
  unfold modeGenerator
  push_cast
  congr 1
  ring

lemma difference_synth {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (label : ι → ℤ) (a : ι → ℂ) :
    (fun x => (shiftBy (1 : ZMod N) (synth N label a) x-synth N label a x) /
      (((N : ℝ)⁻¹ : ℝ) : ℂ)) =
    synth N label (fun i => differenceSymbol ((N : ℝ)⁻¹) (modeGenerator (label i))*a i) := by
  rw [show (1 : ZMod N) = ((1 : ℕ) : ZMod N) from (Nat.cast_one).symm, shift_synth label a 1]
  funext x
  simp only [synth]
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [phase_generator]
  unfold differenceSymbol
  ring

lemma differenceSymbol_error (h : ℝ) (hh : 0 < h) (z : ℂ)
    (hz : h * ‖z‖ ≤ 1) : ‖differenceSymbol h z-z‖ ≤ h*‖z‖^2 := by
  have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hh)
  have hn : ‖(h : ℂ)‖ = h := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  have hrem := Complex.norm_exp_sub_one_sub_id_le
    (x := (h : ℂ)*z) (by simpa only [norm_mul, hn] using hz)
  have he : differenceSymbol h z-z =
      (Complex.exp ((h : ℂ)*z)-1-(h : ℂ)*z)/(h : ℂ) := by
    unfold differenceSymbol
    field_simp [hc]
  rw [he, norm_div, hn]
  calc
    _ ≤ ‖(h : ℂ)*z‖^2/h := div_le_div_of_nonneg_right hrem hh.le
    _ = h*‖z‖^2 := by rw [norm_mul, hn]; field_simp [ne_of_gt hh]

lemma coefficient_generator_error {ι : Type*} [Fintype ι]
    (h Ω : ℝ) (hh : 0 < h) (hΩ : 0 ≤ Ω) (hsmall : h*Ω ≤ 1)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ Ω) (a : ι → ℂ) :
    (∑ i, Complex.normSq ((differenceSymbol h (z i)-z i)*a i)) ≤
      (h*Ω^2)^2 * ∑ i, Complex.normSq (a i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi := differenceSymbol_error h hh (z i)
    ((mul_le_mul_of_nonneg_left (hz i) hh.le).trans hsmall)
  have hb : ‖differenceSymbol h (z i)-z i‖ ≤ h*Ω^2 :=
    hi.trans (mul_le_mul_of_nonneg_left
      (sq_le_sq₀ (norm_nonneg _) hΩ |>.2 (hz i)) hh.le)
  rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq (differenceSymbol h (z i)-z i)]
  exact mul_le_mul_of_nonneg_right
    ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hh.le (sq_nonneg Ω))).2 hb)
    (Complex.normSq_nonneg _)

lemma growing_error_factor (r : ℕ) :
    ((mesh r : ℝ)⁻¹) * (2*Real.pi*(cutoff r : ℝ))^2 =
      (Real.pi^2/2) * ((1/2 : ℝ)^r) := by
  have hk : (cutoff r : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (cutoff_pos r))
  unfold mesh cutoff at *
  push_cast
  rw [one_div_pow]
  field_simp
  ring

lemma growing_error_tends_zero :
    Tendsto (fun r : ℕ => ((mesh r : ℝ)⁻¹) *
      (2*Real.pi*(cutoff r : ℝ))^2) atTop (𝓝 0) := by
  simp_rw [growing_error_factor]
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)).const_mul
      (Real.pi^2/2)
lemma modeGenerator_norm (k : ℤ) : ‖modeGenerator k‖ = 2*Real.pi*|(k : ℝ)| := by
  have hk : ‖(k : ℂ)‖ = |(k : ℝ)| := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  simp only [modeGenerator, norm_mul, norm_neg, Complex.norm_I, mul_one, hk]
  norm_num [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]

lemma band_generator_bound (K : ℕ) (i : Fin (2*K+1)) :
    ‖modeGenerator (bandLabel K i)‖ ≤ 2*Real.pi*(K : ℝ) := by
  rw [modeGenerator_norm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hi : (i.val : ℝ) ≤ 2*(K : ℝ) := by
    exact_mod_cast (show i.val ≤ 2*K by omega)
  have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  simp only [bandLabel, Int.cast_sub, Int.cast_natCast]
  rw [abs_le]
  constructor <;> linarith

lemma growing_generator_error_tends_zero
    (a : ∀ r, Fin (2*cutoff r+1) → ℂ)
    (ha : ∀ r, (∑ i, Complex.normSq (a r i)) ≤ 1) :
    Tendsto (fun r => ∑ i, Complex.normSq
      ((differenceSymbol ((mesh r : ℝ)⁻¹) (modeGenerator (bandLabel (cutoff r) i)) -
        modeGenerator (bandLabel (cutoff r) i))*a r i)) atTop (𝓝 0) := by
  have hfactor := growing_error_tends_zero
  apply squeeze_zero'
    (Eventually.of_forall (fun r => Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)))
    ?_ (by simpa only [zero_pow (by decide : 2 ≠ 0)] using hfactor.pow 2)
  filter_upwards [hfactor.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with r hr
  have hh : 0 < (mesh r : ℝ)⁻¹ := by
    have hn : 0 < mesh r := Nat.pos_of_ne_zero (NeZero.ne _)
    positivity
  have hk : (1 : ℝ) ≤ cutoff r := by
    exact_mod_cast (show 1 ≤ cutoff r by have := cutoff_pos r; omega)
  have hΩ : 1 ≤ 2*Real.pi*(cutoff r : ℝ) := by
    have hb := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 2*Real.pi)
    nlinarith [Real.two_le_pi]
  have hsmall : (mesh r : ℝ)⁻¹ * (2*Real.pi*(cutoff r : ℝ)) ≤ 1 := by
    calc
      _ ≤ (mesh r : ℝ)⁻¹ * (2*Real.pi*(cutoff r : ℝ))^2 :=
        mul_le_mul_of_nonneg_left (by nlinarith : 2*Real.pi*(cutoff r : ℝ) ≤ (2*Real.pi*(cutoff r : ℝ))^2) hh.le
      _ ≤ 1 := hr
  have he := coefficient_generator_error ((mesh r : ℝ)⁻¹)
    (2*Real.pi*(cutoff r : ℝ)) hh (by positivity) hsmall
    (fun i => modeGenerator (bandLabel (cutoff r) i)) (band_generator_bound _) (a r)
  exact he.trans (by
    calc
      _ ≤ (((mesh r : ℝ)⁻¹)*(2*Real.pi*(cutoff r : ℝ))^2)^2*1 :=
        mul_le_mul_of_nonneg_left (ha r) (sq_nonneg _)
      _ = _ := mul_one _)

lemma generator_error_energy {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (label : ι → ℤ) (hn : NoAlias N label) (a : ι → ℂ) :
    weightedEnergy (fun x =>
      (shiftBy (1 : ZMod N) (synth N label a) x-synth N label a x) /
        (((N : ℝ)⁻¹ : ℝ) : ℂ) -
      synth N label (fun i => modeGenerator (label i)*a i) x) =
    ∑ i, Complex.normSq
      ((differenceSymbol ((N : ℝ)⁻¹) (modeGenerator (label i))-
        modeGenerator (label i))*a i) := by
  have hd := difference_synth (N := N) label a
  have he : (fun x =>
      (shiftBy (1 : ZMod N) (synth N label a) x-synth N label a x) /
        (((N : ℝ)⁻¹ : ℝ) : ℂ) -
      synth N label (fun i => modeGenerator (label i)*a i) x) =
      synth N label (fun i =>
        (differenceSymbol ((N : ℝ)⁻¹) (modeGenerator (label i))-
          modeGenerator (label i))*a i) := by
    funext x
    rw [congrFun hd x]
    simp only [synth, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he, synth_energy label hn]

lemma growing_grid_generator_error_tends_zero
    (a : ∀ r, Fin (2*cutoff r+1) → ℂ)
    (ha : ∀ r, (∑ i, Complex.normSq (a r i)) ≤ 1) :
    Tendsto (fun r => weightedEnergy (fun x =>
      (shiftBy (1 : ZMod (mesh r))
          (synth (mesh r) (bandLabel (cutoff r)) (a r)) x-
        synth (mesh r) (bandLabel (cutoff r)) (a r) x) /
          (((mesh r : ℝ)⁻¹ : ℝ) : ℂ) -
      synth (mesh r) (bandLabel (cutoff r))
        (fun i => modeGenerator (bandLabel (cutoff r) i)*a r i) x))
      atTop (𝓝 0) := by
  simp_rw [generator_error_energy _ (mesh_noAlias _)]
  exact growing_generator_error_tends_zero a ha

end Generator

section CircleCompletion
local instance unitPeriodPositive : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

abbrev CircleL2 := MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))

def l2Synth {ι : Type*} [Fintype ι] (label : ι → ℤ) (a : ι → ℂ) : CircleL2 :=
  ∑ i, a i • fourierLp (T := 1) 2 (label i)

lemma extension_eq_fourier {ι : Type*} [Fintype ι]
    (label : ι → ℤ) (a : ι → ℂ) (x : ℝ) :
    extension label a x = ∑ i, a i * fourier (T := 1) (label i) (x : AddCircle (1 : ℝ)) := by
  simp only [extension, fourier_coe_apply, Complex.ofReal_one, div_one]

lemma l2Synth_pairing {ι : Type*} [Fintype ι]
    (label : ι → ℤ) (hi : Function.Injective label) (a b : ι → ℂ) :
    inner ℂ (l2Synth label a) (l2Synth label b) = ∑ i, conj (a i)*b i :=
  ((orthonormal_fourier (T := 1)).comp label hi).inner_sum a b Finset.univ

lemma l2Synth_norm_sq {ι : Type*} [Fintype ι]
    (label : ι → ℤ) (hi : Function.Injective label) (a : ι → ℂ) :
    ‖l2Synth label a‖^2 = ∑ i, Complex.normSq (a i) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_pow, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]
  exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (l2Synth label a)).symm.trans
    (l2Synth_pairing label hi a a)

lemma finite_energy_eq_L2 {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (label : ι → ℤ) (hn : NoAlias N label) (a : ι → ℂ) :
    weightedEnergy (synth N label a) = ‖l2Synth label a‖^2 := by
  have hi : Function.Injective label := by
    intro i j hij
    exact hn (congrArg (fun k : ℤ => (k : ZMod N)) hij)
  rw [synth_energy label hn, l2Synth_norm_sq label hi]

lemma sum_band_eq_Icc {R : Type*} [AddCommMonoid R] (K : ℕ) (f : ℤ → R) :
    (∑ i : Fin (2*K+1), f (bandLabel K i)) =
      ∑ k ∈ Finset.Icc (-(K : ℤ)) K, f k := by
  classical
  apply Finset.sum_bij (fun i _ => bandLabel K i)
  · intro i _
    simp only [Finset.mem_Icc, bandLabel]
    have hi := i.isLt
    omega
  · intro i _ j _ hij
    apply Fin.ext
    dsimp [bandLabel] at hij
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    let i : Fin (2*K+1) := ⟨(k+K).toNat, by omega⟩
    refine ⟨i, Finset.mem_univ _, ?_⟩
    dsimp [bandLabel, i]
    omega
  · intro i _
    rfl

def fourierPartial (f : CircleL2) (K : ℕ) : CircleL2 :=
  ∑ k ∈ Finset.Icc (-(K : ℤ)) K, fourierCoeff f k • fourierLp (T := 1) 2 k

lemma partial_eq_l2Synth (f : CircleL2) (K : ℕ) :
    fourierPartial f K = l2Synth (bandLabel K) (fun i => fourierCoeff f (bandLabel K i)) :=
  (sum_band_eq_Icc K (fun k => fourierCoeff f k • fourierLp (T := 1) 2 k)).symm

lemma partial_tendsto (f : CircleL2) : Tendsto (fourierPartial f) atTop (𝓝 f) := by
  have hs := hasSum_fourier_series_L2 f
  exact (show Tendsto
    (fun s : Finset ℤ => ∑ k ∈ s, fourierCoeff f k • fourierLp (T := 1) 2 k)
    atTop (𝓝 f) from hs).comp Finset.tendsto_Icc_neg

lemma cutoff_tendsto : Tendsto cutoff atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2)

lemma growing_partial_tendsto (f : CircleL2) :
    Tendsto (fun r => fourierPartial f (cutoff r)) atTop (𝓝 f) :=
  (partial_tendsto f).comp cutoff_tendsto

def circleTranslate (t : AddCircle (1 : ℝ)) : CircleL2 →ₗᵢ[ℂ] CircleL2 :=
  MeasureTheory.Lp.compMeasurePreservingₗᵢ ℂ (fun x : AddCircle (1 : ℝ) => x + (-t))
    (MeasureTheory.measurePreserving_add_right AddCircle.haarAddCircle (-t))

lemma circleTranslate_fourier (t : AddCircle (1 : ℝ)) (k : ℤ) :
    circleTranslate t (fourierLp (T := 1) 2 k) =
      fourier (T := 1) k (-t) • fourierLp (T := 1) 2 k := by
  apply MeasureTheory.Lp.ext
  let hp := MeasureTheory.measurePreserving_add_right
    (AddCircle.haarAddCircle (T := 1)) (-t)
  have hshift := hp.quasiMeasurePreserving.ae_eq_comp (coeFn_fourierLp (T := 1) 2 k)
  filter_upwards [MeasureTheory.Lp.coeFn_compMeasurePreserving
      (fourierLp (T := 1) 2 k) hp, hshift,
    MeasureTheory.Lp.coeFn_smul (fourier (T := 1) k (-t)) (fourierLp (T := 1) 2 k),
    coeFn_fourierLp (T := 1) 2 k] with x hx hs hm hf
  change (MeasureTheory.Lp.compMeasurePreserving _ hp (fourierLp (T := 1) 2 k)) x = _
  rw [hx, hs, hm]
  simp only [Pi.smul_apply, smul_eq_mul, hf, Function.comp_apply]
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
  ring

lemma fourier_macro_phase {N : ℕ} [NeZero N] (r : ℕ) (k : ℤ) :
    fourier (T := 1) k (-(((r : ℝ)/N : ℝ) : AddCircle (1 : ℝ))) = phase N k r := by
  rw [← QuotientAddGroup.mk_neg, fourier_coe_apply, phase_exp]
  push_cast
  congr 1
  ring

lemma l2Synth_macro {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (label : ι → ℤ) (a : ι → ℂ) (r : ℕ) :
    circleTranslate (((r : ℝ)/N : ℝ) : AddCircle (1 : ℝ)) (l2Synth label a) =
      l2Synth label (fun i => phase N (label i) r*a i) := by
  simp only [l2Synth, map_sum, map_smul, circleTranslate_fourier,
    fourier_macro_phase, smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

lemma translated_partial_error (f : CircleL2) (r : ℕ) (t : AddCircle (1 : ℝ)) :
    dist (circleTranslate t (fourierPartial f (cutoff r))) (circleTranslate t f) =
      dist (fourierPartial f (cutoff r)) f := (circleTranslate t).isometry.dist_eq _ _

lemma translated_partial_error_tends_zero (f : CircleL2) (t : ℕ → AddCircle (1 : ℝ)) :
    Tendsto (fun r => dist (circleTranslate (t r) (fourierPartial f (cutoff r)))
      (circleTranslate (t r) f)) atTop (𝓝 0) := by
  simp_rw [translated_partial_error]
  simpa only [dist_self] using (growing_partial_tendsto f).dist (tendsto_const_nhds (x := f))

def realize {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (label : ι → ℤ) (f : ZMod N → ℂ) : CircleL2 :=
  l2Synth label (analyze N label f)

lemma realize_synth {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (label : ι → ℤ) (hn : NoAlias N label) (a : ι → ℂ) :
    realize label (synth N label a) = l2Synth label a := by
  simp only [realize, analyze_synth label hn]

lemma realize_shift_synth {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (label : ι → ℤ) (hn : NoAlias N label) (a : ι → ℂ) (m : ℕ) :
    realize label (shiftBy (m : ZMod N) (synth N label a)) =
      circleTranslate (((m : ℝ)/N : ℝ) : AddCircle (1 : ℝ)) (l2Synth label a) := by
  rw [shift_synth, realize_synth label hn, l2Synth_macro]

lemma finite_solution_error (f : CircleL2) (r m : ℕ) :
    dist
      (realize (bandLabel (cutoff r))
        ((shiftBy (1 : ZMod (mesh r)))^[m]
          (synth (mesh r) (bandLabel (cutoff r))
            (fun i => fourierCoeff f (bandLabel (cutoff r) i)))))
      (circleTranslate (((m : ℝ)/mesh r : ℝ) : AddCircle (1 : ℝ)) f) =
    dist (fourierPartial f (cutoff r)) f := by
  rw [iterate_shiftBy]
  simp only [nsmul_eq_mul, mul_one]
  rw [realize_shift_synth _ (mesh_noAlias r), ← partial_eq_l2Synth]
  exact translated_partial_error f r _

lemma finite_solution_error_tends_zero (f : CircleL2) (m : ℕ → ℕ) :
    Tendsto (fun r => dist
      (realize (bandLabel (cutoff r))
        ((shiftBy (1 : ZMod (mesh r)))^[m r]
          (synth (mesh r) (bandLabel (cutoff r))
            (fun i => fourierCoeff f (bandLabel (cutoff r) i)))))
      (circleTranslate (((m r : ℝ)/mesh r : ℝ) : AddCircle (1 : ℝ)) f)) atTop (𝓝 0) := by
  simp_rw [finite_solution_error]
  simpa only [dist_self] using (growing_partial_tendsto f).dist (tendsto_const_nhds (x := f))

end CircleCompletion

section ObservableContinuity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma observable_tendsto (A : H →L[ℂ] H) (u : ℕ → H) (v : H)
    (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => inner ℂ (u n) (A (u n))) atTop (𝓝 (inner ℂ v (A v))) :=
  hu.inner (A.continuous.tendsto v |>.comp hu)
end ObservableContinuity

section ConcreteObservables
local instance unitPeriodPositive' : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

lemma growing_translated_observable_tendsto (A : CircleL2 →L[ℂ] CircleL2)
    (f : CircleL2) (t : AddCircle (1 : ℝ)) :
    Tendsto (fun r => inner ℂ (circleTranslate t (fourierPartial f (cutoff r)))
      (A (circleTranslate t (fourierPartial f (cutoff r))))) atTop
      (𝓝 (inner ℂ (circleTranslate t f) (A (circleTranslate t f)))) :=
  observable_tendsto A _ _
    (((circleTranslate t).continuous.tendsto f).comp (growing_partial_tendsto f))
end ConcreteObservables

end
end RecognitionPhysics.Derivation.Quantum.RecognitionFirst.AxialFourierRefinement

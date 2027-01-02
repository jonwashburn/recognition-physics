import RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoMassDifferential

noncomputable section

namespace RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoMassCandidates

open RecognitionPhysics.ConstantsOfNature.NeutrinoReadout
open NeutrinoMassRange NeutrinoMassDifferential
open Filter Topology

abbrev Constraints (ι : Type) := ι → (SquaredSpectrum →ₗ[ℝ] ℝ) × ℝ

variable {ι : Type}

def region (f : Constraints ι) : Set SquaredSpectrum :=
  {s | (∀ i, 0 ≤ s i) ∧ ∀ k, (f k).2 ≤ (f k).1 s}

def pattern (f : Constraints ι) (s : SquaredSpectrum) : Set (Fin 3) × Set ι :=
  ({i | s i = 0}, {k | (f k).1 s = (f k).2})

def directions (f : Constraints ι) (s : SquaredSpectrum) : Submodule ℝ SquaredSpectrum := by
  let E : Set SquaredSpectrum := {d | (∀ i, s i = 0 → d i = 0) ∧ ∀ k, (f k).1 s = (f k).2 → (f k).1 d = 0}
  refine ⟨⟨⟨E, ?_⟩, ⟨fun _ _ => rfl, fun k _ => map_zero (f k).1⟩⟩, ?_⟩
  · intro a b ha hb
    exact ⟨fun i hi => by rw [Pi.add_apply, ha.1 i hi, hb.1 i hi, add_zero],
      fun k hk => by rw [map_add, ha.2 k hk, hb.2 k hk, add_zero]⟩
  · intro a b hb
    exact ⟨fun i hi => by rw [Pi.smul_apply, hb.1 i hi, smul_zero],
      fun k hk => by rw [map_smul, hb.2 k hk, smul_zero]⟩

/-- On a given face this test uses a basis of the homogeneous equality system. -/
def Candidate (f : Constraints ι) (s : SquaredSpectrum) : Prop :=
  s ∈ region f ∧ ∀ j, slope s ((Module.finBasis ℝ (directions f s)) j).val = 0

theorem candidate_annihilates {f : Constraints ι} {s d : SquaredSpectrum}
    (hs : Candidate f s) (hd : d ∈ directions f s) : slope s d = 0 := by
  have he : (slope s).comp (directions f s).subtype = 0 :=
    (Module.finBasis ℝ (directions f s)).ext (fun j => hs.2 j)
  exact DFunLike.congr_fun he ⟨d, hd⟩

theorem candidate_strict {f : Constraints ι} {s t : SquaredSpectrum}
    (hs : Candidate f s) (ht : t ∈ region f)
    (he : pattern f s = pattern f t) (hn : s ≠ t) : massSum t < massSum s := by
  have hz (i : Fin 3) (hi : s i = 0) : t i = 0 := by
    change i ∈ (pattern f t).1
    rw [← he]
    exact hi
  have hd : t - s ∈ directions f s := by
    constructor
    · exact fun i hi => sub_eq_zero.mpr ((hz i hi).trans hi.symm)
    · intro k hk
      have htight : (f k).1 t = (f k).2 := by
        change k ∈ (pattern f t).2
        rw [← he]
        exact hk
      rw [map_sub, htight, hk, sub_self]
  exact sub_neg.mp ((strict_support hs.1.1 ht.1 hz hn).trans_eq (candidate_annihilates hs hd))

theorem pattern_injective (f : Constraints ι) : Set.InjOn (pattern f) {s | Candidate f s} := by
  intro s hs t ht he
  by_contra hn
  exact (candidate_strict hs ht.1 he hn).not_ge
    (candidate_strict ht hs.1 he.symm (Ne.symm hn)).le

theorem candidates_finite [Finite ι] (f : Constraints ι) : {s | Candidate f s}.Finite :=
  Set.Finite.of_finite_image (Set.toFinite _) (pattern_injective f)

theorem inequality_near {x y b : ℝ} (hx : b ≤ x) (hy : x = b → y = 0) :
    ∀ᶠ r : ℝ in 𝓝 0, b ≤ x + r * y := by
  rcases hx.eq_or_lt with h | h
  · exact Eventually.of_forall fun r => by simp [hy h.symm, h]
  · have hc : ContinuousAt (fun r : ℝ => x + r * y) 0 := by fun_prop
    have he : ∀ᶠ r : ℝ in 𝓝 0, b < x + r * y :=
      hc (Ioi_mem_nhds (by simpa using h))
    exact he.mono fun _ hr => hr.le

theorem line_feasible [Finite ι] {f : Constraints ι} {s d : SquaredSpectrum}
    (hs : s ∈ region f) (hd : d ∈ directions f s) :
    ∀ᶠ r : ℝ in 𝓝 0, s + r • d ∈ region f := by
  refine Eventually.and (eventually_all.mpr fun i => inequality_near (hs.1 i) (hd.1 i))
    (eventually_all.mpr fun k => ?_)
  simpa only [map_add, map_smul, smul_eq_mul] using inequality_near (hs.2 k) (hd.2 k)

theorem extrema_are_candidates [Finite ι] {f : Constraints ι} {s : SquaredSpectrum}
    (hs : s ∈ region f) (he : IsMinOn massSum (region f) s ∨ IsMaxOn massSum (region f) s) :
    Candidate f s := by
  refine ⟨hs, ?_⟩
  intro j
  let d := (Module.finBasis ℝ (directions f s)) j
  have hd := along_line s d.val d.property.1
  have hf := line_feasible hs d.property
  rcases he with h | h
  · have hmin : IsLocalMin (fun r : ℝ => massSum (s + r • d.val)) 0 := by
      filter_upwards [hf] with r hr
      simpa only [zero_smul, add_zero] using (show massSum s ≤ massSum (s + r • d.val) from h hr)
    exact hmin.hasDerivAt_eq_zero hd
  · have hmax : IsLocalMax (fun r : ℝ => massSum (s + r • d.val)) 0 := by
      filter_upwards [hf] with r hr
      simpa only [zero_smul, add_zero] using (show massSum (s + r • d.val) ≤ massSum s from h hr)
    exact hmax.hasDerivAt_eq_zero hd

end RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoMassCandidates

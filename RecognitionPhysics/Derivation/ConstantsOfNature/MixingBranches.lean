import RecognitionPhysics.Derivation.ConstantsOfNature.MixingRephasing

/-! # Mixing coordinates and their rephasing classes

The principal phase convention includes π and excludes its negative.
The outer face has a joint restriction even though each of the remaining
coordinates separately ranges over its entire domain.
-/


namespace RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing

open ParameterObservables Real
open scoped Real ComplexConjugate
noncomputable section


def reversePhase (t : ℝ) := if t = π then π else -t

theorem reverse_trig (t : ℝ) :
    cos (reversePhase t) = cos t ∧ sin (reversePhase t) = -sin t := by
  by_cases h : t = π <;> simp [reversePhase,h]

theorem reverse_phase {t : ℝ} (h : Phase t) : Phase (reversePhase t) := by
  by_cases e : t = π
  · simpa [reversePhase,e] using phase_pi
  rw [reversePhase,if_neg e]
  exact ⟨neg_lt_neg (lt_of_le_of_ne h.2 e),by linarith [h.1]⟩

def reversed (m : Mixing) := pack (m 0) (m 1) (m 2) (reversePhase (m 3))

def conjugated (u : Entries) : Entries := ⟨conj u.e1,conj u.e2,conj u.e3,conj u.mu1,conj u.mu3⟩

theorem displayed_reversed (m : Mixing) : displayed (reversed m) = conjugated (displayed m) := by
  simp [-Complex.ofReal_cos,-Complex.ofReal_sin,displayed,reversed,pack,entries,conjugated,
    (reverse_trig (m 3)).1,(reverse_trig (m 3)).2,sub_eq_add_neg]

theorem sample_reversed (m : Mixing) :
    sample (reversed m) = withJ (sample m) (-(sample m).j) := by
  have s := sample_pack (m 0) (m 1) (m 2) (m 3)
  rw [pack_slots] at s
  rw [reversed,sample_pack,s,(reverse_trig (m 3)).1,(reverse_trig (m 3)).2]
  simp [withJ]

theorem matches_reversed {r : Reading} {m : Mixing} (h : Matches r m) :
    Matches (withJ r (-r.j)) (reversed m) := by
  exact ⟨⟨h.1.1,h.1.2.1,h.1.2.2.1,reverse_phase h.1.2.2.2⟩,by rw [sample_reversed,h.2]⟩

theorem same_orbit_iff (m : Mixing) :
    Related (displayed m) (displayed (reversed m)) ↔ (sample m).j = 0 := by
  rw [← sample_iff_related,sample_reversed]
  constructor
  · intro h
    have e : (sample m).j = -(sample m).j := congrArg Reading.j h
    linarith
  intro h
  apply reading_eq <;> simp [withJ,h]

theorem moduli_orbits {r : Reading} {m : Mixing} (h : Matches r m) (n : Mixing) :
    ModulusFit r n ↔ Chart n ∧
      (Related (displayed n) (displayed m) ∨ Related (displayed n) (displayed (reversed m))) := by
  rw [← sample_iff_related, ← sample_iff_related, sample_reversed, h.2,
    modulus_fiber ((feasible_iff _).mp ⟨m,h⟩)]
  unfold Matches
  tauto

/-- This test ignores the unused signed field of the input. -/
theorem two_orbits_iff (r : Reading) :
    (∃ m n, ModulusFit r m ∧ ModulusFit r n ∧ ¬ Related (displayed m) (displayed n)) ↔
      Bounds r ∧ horizontal r ^ 2 < 4 * product r := by
  constructor
  · rintro ⟨m,n,⟨a,hm⟩,⟨b,hn⟩,ne⟩
    have f := (feasible_iff _).mp ⟨m,hm⟩
    have ab : b ≠ a := by
      intro e
      apply ne
      rw [← sample_iff_related,hm.2,hn.2,e]
    have s : b = -a := ((compatible_signs f b).mp ((feasible_iff _).mp ⟨n,hn⟩)).resolve_left ab
    have nz : a ≠ 0 := by intro e; apply ab; rw [s,e,neg_zero]
    rcases (completion_test r a).mp f with ⟨g,k⟩ | ⟨_,z⟩
    · have p := sub_pos.mpr g.2.1
      have w : 2 * (1 - r.e3) * a ≠ 0 := mul_ne_zero (by positivity) nz
      exact ⟨g,by linarith [sq_pos_of_ne_zero w]⟩
    exact absurd z nz
  rintro ⟨b,p⟩
  obtain ⟨m,a,h⟩ := (modulus_possible r).mpr (Or.inl ⟨b,p.le⟩)
  refine ⟨m,reversed m,⟨a,h⟩,⟨-a,matches_reversed h⟩,?_⟩
  rw [same_orbit_iff,h.2]
  change a ≠ 0
  intro e
  rcases (completion_test r a).mp ((feasible_iff _).mp ⟨m,h⟩) with ⟨_,k⟩ | ⟨g,_⟩
  · rw [e,mul_zero,zero_pow (by decide),add_zero] at k
    exact p.ne k
  exact b.2.1.ne g.1

theorem singular_zero {r : Reading} (f : Feasible r) (n : ¬ Identifying r) : r.j = 0 := by
  rcases f with ⟨b,k⟩ | e
  · have np : ¬ 0 < product r := fun h => n ⟨b,k,h⟩
    have d := sub_pos.mpr b.2.1
    by_contra nz
    have w : 2 * (1 - r.e3) * r.j ≠ 0 := mul_ne_zero (by positivity) nz
    unfold Equation vertical at k
    linarith [sq_pos_of_ne_zero w, sq_nonneg (horizontal r)]
  exact e.2.2.2.1

theorem singular_fiber {r : Reading} (f : Feasible r) (n : ¬ Identifying r)
    (b : r.e3 < 1) (m : Mixing) :
    Matches r m ↔ ∃ t, Phase t ∧ m = anglesWith r t := by
  have form {w : Mixing} (h : Matches r w) : w = anglesWith r (w 3) := by
    obtain ⟨c,d,e⟩ := recover_angles h b
    rw [anglesWith,c,d,e,pack_slots]
  constructor
  · intro h
    exact ⟨m 3,h.1.2.2.2,form h⟩
  rintro ⟨t,ht,rfl⟩
  obtain ⟨w,h,rfl⟩ := singular_phases f n ht
  rwa [← form h]

theorem edge_match {r : Reading} (e : Edge r) (x z t : ℝ) :
    Matches r (pack x (π/2) z t) ↔ Angle x ∧ Angle z ∧ Phase t ∧
      center x (π/2) z + 2 * arm x (π/2) z * cos t = r.mu1 := by
  constructor
  · intro h
    exact ⟨h.1.1,h.1.2.2.1,h.1.2.2.2,(slots h).2.2.2.1.symm⟩
  rintro ⟨a,b,c,d⟩
  refine ⟨⟨a,⟨show 0 ≤ π/2 by positivity,le_rfl⟩,b,c⟩,?_⟩
  rw [sample_pack]
  apply reading_eq <;> simp [strength,d,e.1,e.2.1,e.2.2.1,e.2.2.2.1]

theorem edge_limits (x z : ℝ) :
    center x (π/2) z - 2 * arm x (π/2) z = sin (x-z)^2 ∧
    center x (π/2) z + 2 * arm x (π/2) z = sin (x+z)^2 := by
  simp only [center,arm,sin_pi_div_two,sin_add,sin_sub]
  constructor <;> ring

theorem edge_arm {x z : ℝ} (a : Angle x) (b : Angle z) : 0 ≤ 2 * arm x (π/2) z := by
  rw [arm,sin_pi_div_two,mul_one]
  exact mul_nonneg (by norm_num) (mul_nonneg
    (mul_nonneg (sin_nonneg_angle a) (cos_nonneg_angle b))
    (mul_nonneg (cos_nonneg_angle a) (sin_nonneg_angle b)))

theorem edge_possible {r : Reading} (e : Edge r) {x z : ℝ} (a : Angle x) (b : Angle z) :
    (∃ t, Matches r (pack x (π/2) z t)) ↔ sin (x-z)^2 ≤ r.mu1 ∧ r.mu1 ≤ sin (x+z)^2 := by
  rw [← (edge_limits x z).1,← (edge_limits x z).2]
  have h := edge_arm a b
  constructor
  · rintro ⟨t,ht⟩
    have k := ((edge_match e x z t).mp ht).2.2.2
    constructor
    · linarith [mul_le_mul_of_nonneg_left (neg_one_le_cos t) h]
    linarith [mul_le_mul_of_nonneg_left (cos_le_one t) h]
  rintro ⟨l,u⟩
  rcases h.eq_or_lt with k | k
  · exact ⟨0,(edge_match e x z 0).mpr ⟨a,b,phase_zero,by rw [← k]; linarith⟩⟩
  let c := (r.mu1 - center x (π/2) z) / (2 * arm x (π/2) z)
  have cl : -1 ≤ c := (le_div_iff₀ k).mpr (by linarith)
  have cu : c ≤ 1 := (div_le_iff₀ k).mpr (by linarith)
  refine ⟨arccos c,(edge_match e x z _).mpr ⟨a,b,⟨?_,arccos_le_pi c⟩,?_⟩⟩
  · exact lt_of_lt_of_le (neg_lt_zero.mpr pi_pos) (arccos_nonneg c)
  rw [cos_arccos cl cu,show c = (r.mu1 - center x (π/2) z) / (2 * arm x (π/2) z) from rfl,
    mul_div_cancel₀ _ (ne_of_gt k)]
  ring

theorem principal_cos {t c : ℝ} (p : Phase t) (l : -1 ≤ c) (u : c ≤ 1) :
    cos t = c ↔ t = arccos c ∨ t = -arccos c := by
  constructor
  · rintro rfl
    rcases le_total 0 t with h | h
    · exact Or.inl (arccos_cos h p.2).symm
    have k := arccos_cos (neg_nonneg.mpr h) (show -t ≤ π by linarith [p.1])
    rw [cos_neg] at k
    exact Or.inr (by linarith)
  rintro (rfl | rfl) <;> simp [cos_arccos l u]

/-- If the two angles are supplied and possible, one or both signs
of the inverse cosine fit unless the interference coefficient vanishes.
Membership in Phase excludes the duplicate representative at negative π. -/
theorem edge_phases {r : Reading} (e : Edge r) {x z t : ℝ} (a : Angle x) (b : Angle z)
    (g : ∃ s, Matches r (pack x (π/2) z s)) (p : Phase t) :
    Matches r (pack x (π/2) z t) ↔ 2 * arm x (π/2) z = 0 ∨
      t = arccos ((r.mu1 - center x (π/2) z) / (2 * arm x (π/2) z)) ∨
      t = -arccos ((r.mu1 - center x (π/2) z) / (2 * arm x (π/2) z)) := by
  obtain ⟨s,hs⟩ := g
  have w := ((edge_match e x z s).mp hs).2.2.2
  rw [edge_match e,← w]
  simp only [a,b,p,true_and,add_right_inj,add_sub_cancel_left]
  by_cases k : 2 * arm x (π/2) z = 0
  · simp [k]
  rw [mul_div_cancel_left₀ _ k,or_iff_right k,
    ← principal_cos p (neg_one_le_cos s) (cos_le_one s)]
  exact ⟨mul_left_cancel₀ k,congrArg (fun c => 2 * arm x (π/2) z * c)⟩

/-- Each projection covers its interval. The two angles cannot generally
be specified together. -/
theorem edge_projections {r : Reading} (e : Edge r) {x : ℝ} (a : Angle x) :
    ∃ z t, Matches r (pack x (π/2) z t) ∧ Matches r (pack z (π/2) x t) := by
  let v := angleOf r.mu1
  have h : Angle v := angleOf_angle _
  have k : sin v ^ 2 = r.mu1 := angleOf_square e.2.2.2.2
  rcases le_total x v with d | d
  · have b : Angle (v-x) := ⟨sub_nonneg.mpr d,by linarith [a.1,h.2]⟩
    refine ⟨v-x,0,(edge_match e ..).mpr ⟨a,b,phase_zero,?_⟩,
      (edge_match e ..).mpr ⟨b,a,phase_zero,?_⟩⟩
    · rw [cos_zero,mul_one,(edge_limits ..).2,show x + (v-x) = v by ring, k]
    rw [cos_zero,mul_one,(edge_limits ..).2,sub_add_cancel, k]
  have b : Angle (x-v) := ⟨sub_nonneg.mpr d,by linarith [a.2,h.1]⟩
  refine ⟨x-v,π,(edge_match e ..).mpr ⟨a,b,phase_pi,?_⟩,
    (edge_match e ..).mpr ⟨b,a,phase_pi,?_⟩⟩
  · rw [cos_pi,mul_neg_one,← sub_eq_add_neg,(edge_limits ..).1,sub_sub_cancel,k]
  rw [cos_pi,mul_neg_one,← sub_eq_add_neg,(edge_limits ..).1,
    show x-v-x = -v by ring,sin_neg,neg_sq,k]


end
end RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing

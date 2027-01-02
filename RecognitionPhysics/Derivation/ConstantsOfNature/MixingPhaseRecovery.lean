import RecognitionPhysics.Derivation.ConstantsOfNature.MixingComponents

namespace RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing

open ParameterObservables Real
open scoped Real ComplexConjugate
noncomputable section

theorem reading_eq {r s : Reading} (a : r.e3 = s.e3) (b : r.e2 = s.e2)
    (c : r.mu3 = s.mu3) (d : r.mu1 = s.mu1) (e : r.j = s.j) : r = s := by
  cases r
  cases s
  exact Reading.mk.injEq .. |>.mpr ⟨a,b,c,d,e⟩

theorem match_of_components {r : Reading} {t : ℝ} (b : Bounds r)
    (ht : Phase t) (h : (residual r).re = size r * cos t)
    (j : (residual r).im = size r * sin t) : Matches r (anglesWith r t) := by
  refine ⟨anglesWith_chart r ht, ?_⟩
  unfold anglesWith
  rw [sample_pack]
  obtain ⟨a,c,x,z⟩ := angles_squared b
  refine reading_eq a x z ?_ j.symm
  change center _ _ _ + 2 * arm _ _ _ * cos t = r.mu1
  apply mul_left_cancel₀ (ne_of_gt (sub_pos.mpr b.2.1))
  change (1 - r.e3) * (r.mu1 - center (xOf r) (yOf r) (zOf r)) / 2 =
      cos (yOf r)^2 * arm (xOf r) (yOf r) (zOf r) * cos t at h
  rw [c] at h
  linear_combination -2 * h

theorem reconstruction {r : Reading} (b : Bounds r) (h : Circle r) :
    Matches r (reconstruct r) := by
  have c := Complex.norm_mul_cos_arg (residual r)
  have s := Complex.norm_mul_sin_arg (residual r)
  unfold Circle at h
  rw [h] at c s
  exact match_of_components b ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩ c.symm s.symm

theorem arg_components {p t : ℝ} {w : ℂ} (hp : 0 < p) (ht : Phase t)
    (a : w.re = p * cos t) (b : w.im = p * sin t) : w.arg = t := by
  have he : w = ↑p * (Complex.cos ↑t + Complex.sin ↑t * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    · simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] using a
    · simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, mul_one] using b
  rw [he]
  exact Complex.arg_mul_cos_add_sin_mul_I hp ht

theorem identify {r : Reading} {m : Mixing} (b : Bounds r)
    (hp : 0 < size r) (h : Matches r m) : m = reconstruct r := by
  obtain ⟨a,c,d⟩ := recover_angles h b.2.1
  obtain ⟨u,v⟩ := polar_components h b.2.1
  have e := arg_components hp h.1.2.2.2 u v
  unfold reconstruct anglesWith
  rw [a,c,d,e,pack_slots]

end
end RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing

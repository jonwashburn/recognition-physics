import RecognitionPhysics.Derivation.Constants.AlphaPrecisionOffset

namespace RecognitionPhysics.Derivation.Constants.AlphaConventions

open Filter AlphaFormulaResiduals
open scoped Real
noncomputable section

open AlphaHigherOrder (delta_1)
open AlphaSeriesFreedom (any_limit_after_prefix)

/-- Both targets refer to limits from one and the same sequence of corrections. -/
def FitsBoth (d : ℕ → ℝ) (a b u v : ℝ) : Prop :=
  ∃ x y, Tendsto (precision d) atTop (nhds x) ∧ Tendsto (spectral d) atTop (nhds y) ∧
    |x-a| ≤ u ∧ |y-b| ≤ v

theorem necessary {d : ℕ → ℝ} (hd : d 1 = delta_1) {a b u v : ℝ}
    (h : FitsBoth d a b u v) :
    |separation - (a-b)| ≤ u + v := by
  obtain ⟨x,y,hp,hs,hx,hy⟩ := h
  have e := ((joint_limit_iff d 0 0 x y).mp ⟨hp,hs⟩).2
  rw [hd] at e
  change x-y = separation at e
  rw [← e, show x-y-(a-b) = (x-a)-(y-b) by ring]
  exact le_trans (abs_sub _ _) (add_le_add hx hy)

/-- Intersection of the two target windows after translating the second. -/
theorem windows_overlap {a b u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : |separation - (a-b)| ≤ u + v) :
    ∃ x : ℝ, |x-a| ≤ u ∧ |x-separation-b| ≤ v := by
  obtain ⟨hl,hr⟩ := abs_le.mp h
  refine ⟨max (a-u) (b+separation-v),?_⟩
  have l := le_max_left (a-u) (b+separation-v)
  have r := le_max_right (a-u) (b+separation-v)
  have t : max (a-u) (b+separation-v) ≤ a+u := max_le (by linarith) (by linarith)
  have s : max (a-u) (b+separation-v) ≤ b+separation+v := max_le (by linarith) (by linarith)
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

/-- Necessity is sufficient after every fixed positive prefix for unrestricted tails. -/
theorem joint_windows {p : ℕ → ℝ} (h1 : p 1 = delta_1) {n : ℕ} (hn : 1 ≤ n)
    {a b u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∃ d : ℕ → ℝ, (∀ j ≤ n, d j = p j) ∧ FitsBoth d a b u v) ↔
      |separation - (a-b)| ≤ u + v := by
  constructor
  · rintro ⟨d,e,h⟩
    exact necessary ((e 1 hn).trans h1) h
  · intro h
    obtain ⟨x,hx,hy⟩ := windows_overlap hu hv h
    obtain ⟨d,e,_,_,hp⟩ := any_limit_after_prefix p hn x
    have hs := spectral_limit (d := d) hp
    rw [e 1 hn,h1] at hs
    exact ⟨d,e,x,x-separation,hp,hs,hx,hy⟩

end
end RecognitionPhysics.Derivation.Constants.AlphaConventions

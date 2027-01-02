import RecognitionPhysics.Derivation.ConstantsOfNature.MixingPolynomial

namespace RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing

open ParameterObservables Real
open scoped Real ComplexConjugate
noncomputable section

theorem feasible_iff (r : Reading) : (∃ m, Matches r m) ↔ Feasible r := by
  rw [possible]
  unfold Feasible Consistent
  exact or_congr (and_congr_right fun b => circle_iff b) Iff.rfl

theorem regular_iff (r : Reading) : Regular r ↔ Identifying r := by
  exact and_congr_right fun b => and_congr (circle_iff b) (product_pos b).symm

theorem identifying_iff (r : Reading) : (∃! m, Matches r m) ↔ Identifying r :=
  (unique r).trans (regular_iff r)

theorem singular_phases {r : Reading} (f : Feasible r) (n : ¬ Identifying r)
    {t : ℝ} (ht : Phase t) : ∃ m, Matches r m ∧ m 3 = t :=
  all_phases ((possible r).mp ((feasible_iff r).mpr f)) (mt (regular_iff r).mp n) ht

def Interior (m : Mixing) : Prop :=
  m 0 ∈ Set.Ioo 0 (π/2) ∧ m 1 ∈ Set.Ioo 0 (π/2) ∧ m 2 ∈ Set.Ioo 0 (π/2)

theorem fit_identifying {r : Reading} {m : Mixing} (h : Matches r m) :
    Identifying r ↔ Interior m := by
  have pr := strength_iff h.1.1 h.1.2.1 h.1.2.2.1
  rw [← regular_iff]
  have le : r.e3 ≤ 1 := (slots h).1.trans_le (sin_sq_le_one _)
  rcases le.eq_or_lt with e | lt
  · have k := on_outer_face h e
    exact ⟨fun a => False.elim (a.1.2.1.ne e), fun i => False.elim (i.2.1.2.ne k)⟩
  obtain ⟨a,b,c⟩ := recover_angles h lt
  unfold Regular size
  rw [a,b,c,and_iff_right (bounds_of_match h lt), and_iff_right (circle_of_match h lt)]
  exact pr

theorem interior_injective {m n : Mixing} (h : Chart m) (k : Chart n) (i : Interior m)
    (e : sample m = sample n) : m = n := by
  have f : Matches (sample n) m := ⟨h,e⟩
  exact ((identifying_iff _).mpr ((fit_identifying f).mpr i)).unique f ⟨k,rfl⟩

end
end RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing

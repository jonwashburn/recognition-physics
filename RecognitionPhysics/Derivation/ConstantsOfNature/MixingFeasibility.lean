import RecognitionPhysics.Derivation.ConstantsOfNature.MixingOuterFace

namespace RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing

open ParameterObservables Real
open scoped Real ComplexConjugate
noncomputable section

theorem phase_zero : Phase 0 := ⟨neg_lt_zero.mpr pi_pos, pi_pos.le⟩

theorem phase_pi : Phase π := ⟨by linarith [pi_pos],le_rfl⟩

theorem possible (r : Reading) : (∃ m, Matches r m) ↔ Consistent r := by
  constructor
  · rintro ⟨m,h⟩
    have le : r.e3 ≤ 1 := (slots h).1.trans_le (sin_sq_le_one _)
    rcases le.eq_or_lt with e | lt
    · exact Or.inr (edge_of_match h e)
    · exact Or.inl ⟨bounds_of_match h lt,circle_of_match h lt⟩
  · rintro (⟨b,c⟩ | e)
    · exact ⟨_,reconstruction b c⟩
    · exact ⟨_,edge_family e phase_zero⟩

theorem zero_family {r : Reading} (b : Bounds r) (c : Circle r) (z : size r = 0)
    {t : ℝ} (ht : Phase t) : Matches r (anglesWith r t) := by
  have h := norm_eq_zero.mp (Eq.trans c z)
  apply match_of_components b ht <;> rw [h,z,zero_mul] <;> rfl

/-- Whenever compatible readings fail the regular test, every principal phase fits. -/
theorem all_phases {r : Reading} (h : Consistent r) (n : ¬ Regular r)
    {t : ℝ} (ht : Phase t) : ∃ m, Matches r m ∧ m 3 = t := by
  rcases h with ⟨b,c⟩ | e
  · have z := le_antisymm (not_lt.mp (fun p => n ⟨b,c,p⟩)) (size_nonneg r)
    exact ⟨_, zero_family b c z ht, rfl⟩
  · exact ⟨_, edge_family e ht, rfl⟩

theorem distinct_solutions {r : Reading} (h : Consistent r) (n : ¬ Regular r) :
    ∃ m k, Matches r m ∧ Matches r k ∧ m 3 ≠ k 3 := by
  obtain ⟨m,hm,a⟩ := all_phases h n phase_zero
  obtain ⟨k,hk,b⟩ := all_phases h n phase_pi
  exact ⟨m,k,hm,hk,by rw [a,b]; exact pi_pos.ne⟩

theorem unique (r : Reading) : (∃! m, Matches r m) ↔ Regular r := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨m,k,hm,hk,d⟩ := distinct_solutions ((possible r).mp h.exists) hn
    exact d (congrFun (h.unique hm hk) 3)
  · rintro ⟨b,c,p⟩
    exact ⟨_, reconstruction b c, fun _ h => identify b p h⟩

theorem match_iff {r : Reading} (h : Regular r) (m : Mixing) :
    Matches r m ↔ m = reconstruct r := by
  refine ⟨identify h.1 h.2.2, ?_⟩
  rintro rfl
  exact reconstruction h.1 h.2.1

end
end RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing

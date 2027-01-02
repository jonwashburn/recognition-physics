import RecognitionPhysics.Derivation.ConstantsOfNature.MixingUnsignedData

namespace RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing

open ParameterObservables
open scoped Real ComplexConjugate
noncomputable section

theorem modulus_fiber {r : Reading} (f : Feasible r) (m : Mixing) :
    ModulusFit r m ↔ Matches r m ∨ Matches (withJ r (-r.j)) m := by
  constructor
  · rintro ⟨a,h⟩
    have s := (compatible_signs f a).mp ((feasible_iff _).mp ⟨m,h⟩)
    rcases s with h1 | h2
    · rw [h1] at h
      exact Or.inl h
    · rw [h2] at h
      exact Or.inr h
  · exact fun h => h.elim (fun a => ⟨r.j,a⟩) (fun b => ⟨-r.j,b⟩)

theorem opposite_identifying {r : Reading} (h : Identifying r) :
    Identifying (withJ r (-r.j)) := by
  have e := h.2.1
  unfold Equation vertical at e
  refine ⟨h.1,?_,h.2.2⟩
  change horizontal r ^ 2 + (2 * (1-r.e3) * -r.j)^2 = 4 * product r
  rw [mul_neg, neg_sq, e]

/-- Both directions are constructive reconstructions, with at most two candidates. -/
theorem modulus_inverse {r : Reading} (h : Identifying r) (m : Mixing) :
    ModulusFit r m ↔ m = reconstruct r ∨ m = reconstruct (withJ r (-r.j)) := by
  have f : Feasible r := Or.inl ⟨h.1,h.2.1⟩
  rw [modulus_fiber f, match_iff ((regular_iff _).mpr h),
    match_iff ((regular_iff _).mpr (opposite_identifying h))]

theorem opposite_distinct {r : Reading} (h : Identifying r) (nz : r.j ≠ 0) :
    reconstruct r 3 ≠ reconstruct (withJ r (-r.j)) 3 := by
  intro e
  have a := (match_iff ((regular_iff _).mpr h) _).mpr rfl
  have b := (match_iff ((regular_iff _).mpr (opposite_identifying h)) _).mpr rfl
  have k : reconstruct r = reconstruct (withJ r (-r.j)) := by
    change anglesWith r (reconstruct r 3) = _
    rw [e]
    rfl
  have eq := congrArg Reading.j (a.2.symm.trans ((congrArg sample k).trans b.2))
  change r.j = -r.j at eq
  exact nz (by linarith only [eq])

/-- Squared moduli identify the full tuple precisely when their own data
force zero signed interference and the interference amplitude is positive. -/
theorem modulus_unique (r : Reading) :
    (∃! m, ModulusFit r m) ↔ Bounds r ∧ horizontal r ^ 2 = 4 * product r ∧
      0 < product r := by
  have z : Identifying (withJ r 0) ↔
      Bounds r ∧ horizontal r ^ 2 = 4 * product r ∧ 0 < product r := by
    simp only [Identifying, Equation, vertical, withJ, mul_zero,
      zero_pow (by decide : 2 ≠ 0), add_zero]
    exact Iff.rfl
  rw [← z]
  constructor
  · intro h
    obtain ⟨m,a,u⟩ := h.exists
    have i : Identifying (withJ r a) :=
      (identifying_iff _).mp ⟨m,u,fun k v => h.unique ⟨a,v⟩ ⟨a,u⟩⟩
    have s : a = 0 := by
      by_contra n
      have p := (modulus_inverse i _).mpr (Or.inl rfl)
      have q := (modulus_inverse i _).mpr (Or.inr rfl)
      exact opposite_distinct i n (congrFun (h.unique p q) 3)
    rw [s] at i
    exact i
  · intro h
    have e : (ModulusFit r) = (fun m => m = reconstruct (withJ r 0)) := by
      funext m
      apply propext
      change ModulusFit (withJ r 0) m ↔ _
      rw [modulus_inverse h]
      simp only [withJ,neg_zero,or_self]
    rw [e]
    exact ⟨_,rfl,fun _ h0 => h0⟩

end
end RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing

import RecognitionPhysics.Derivation.ConstantsOfNature.MixingMassRow
import RecognitionPhysics.Derivation.ConstantsOfNature.MixingTableSelection
import RecognitionPhysics.Derivation.ConstantsOfNature.MixingSignAmbiguity

namespace RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing

open ParameterObservables
open scoped Real ComplexConjugate
noncomputable section

variable {I B : Type} {E : Type*} [Fintype B] {q : Readings I B E}
variable {x : ConstantsReadout} {r : Reading}

/-- For the product model a mixing witness can replace just this block. -/
theorem varying_mix (hx : q.admitted x) {m : Mixing} (h : q.mix m) :
    ∃ y, q.admitted y ∧ y.sm = x.sm ∧ spectrum y = spectrum x ∧ tagged y = tagged x ∧
      mixing y = m := by
  refine ⟨assemble x.sm (spectrum x) m (tagged x),?_,rfl,spectrum_assemble ..,rfl,
    mixing_assemble ..⟩
  exact completed hx.1 hx.2.1 h hx.2.2.2

/-- In a compatible singular table every phase occurs, with all the
other blocks, the five readings and their weighted mass data unchanged. -/
theorem table_singular (hx : q.admitted x) (hm : ∀ m, q.mix m ↔ Matches r m)
    (n : ¬ Identifying r) {t : ℝ} (ht : Phase t) :
    ∃ y, q.admitted y ∧ y.sm = x.sm ∧ spectrum y = spectrum x ∧ tagged y = tagged x ∧
      sample (mixing y) = sample (mixing x) ∧
      massData (electronWeights (sample (mixing y))) (spectrum y) =
        massData (electronWeights (sample (mixing x))) (spectrum x) ∧
      mixing y 3 = t := by
  have u := (hm _).mp hx.2.2.1
  obtain ⟨m,v,e⟩ := singular_phases ((feasible_iff r).mp ⟨_,u⟩) n ht
  obtain ⟨y,hy,p,s,b,k⟩ := varying_mix hx ((hm m).mpr v)
  have a : sample (mixing y) = sample (mixing x) := by rw [k,v.2,u.2]
  exact ⟨y,hy,p,s,b,a,by rw [s,a],by rw [k,e]⟩

/-- Both signs fit the full table with the same values in its other blocks,
even with the weighted endpoint row from the common moduli. -/
theorem table_opposites (hx : q.admitted x) (hm : ∀ m, q.mix m ↔ ModulusFit r m)
    (i : Identifying r) (nz : r.j ≠ 0) :
    ∃ y z, q.admitted y ∧ q.admitted z ∧ y.sm = z.sm ∧ spectrum y = spectrum z ∧
      tagged y = tagged z ∧ sample (mixing y) = r ∧
      sample (mixing z) = withJ r (-r.j) ∧
      massData (electronWeights (sample (mixing y))) (spectrum y) =
        massData (electronWeights (sample (mixing z))) (spectrum z) ∧
      mixing y 3 ≠ mixing z 3 := by
  have a := (match_iff ((regular_iff _).mpr i) _).mpr rfl
  have b := (match_iff ((regular_iff _).mpr (opposite_identifying i)) _).mpr rfl
  obtain ⟨y,hy,p,s,u,e⟩ := varying_mix hx ((hm _).mpr ⟨r.j,a⟩)
  obtain ⟨z,hz,q0,w,v,k⟩ := varying_mix hx ((hm _).mpr ⟨-r.j,b⟩)
  refine ⟨y,z,hy,hz,p.trans q0.symm,s.trans w.symm,u.trans v.symm,?_,?_,?_,?_⟩
  · rw [e,a.2]
  · rw [k,b.2]
  · rw [e,k,a.2,b.2,s,w]
    rfl
  · rw [e,k]
    exact opposite_distinct i nz

end
end RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing

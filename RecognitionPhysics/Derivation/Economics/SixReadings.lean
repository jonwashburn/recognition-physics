import RecognitionPhysics.Derivation.Economics.Attainable

/-!
# Six readings compare all future action lists

Consider the order on physical states given by inclusion of feasible
action lists. For a vector of real readings we use the order in which all
coordinates must increase weakly. A scalar encoding with some other
comparison rule is outside this question.
-/

namespace RecognitionPhysics.Derivation.Economics.SixReadings

open RecognitionPhysics.Economics.Foundation.ResourceDynamics
open ResourceTests ResourceOrder SharedResource

def LeOptions (s t : PhysicalState) : Prop := ∀ as, Feasible s as → Feasible t as

def FullComparison {ι : Type*} (f : PhysicalState → ι → ℝ) : Prop :=
  ∀ s t, LeOptions s t ↔ ∀ i, f s i ≤ f t i

def pair : Fin 6 ≃ Person × Fin 3 := (finProdFinEquiv (m := 2) (n := 3)).symm

def entry (x : Stock) (j : Fin 3) : ℕ :=
  if j = 0 then x.ready else if j = 1 then x.stored else min x.raw x.effort

def counts (s : PhysicalState) (i : Fin 6) : ℕ :=
  entry (s.stock (pair i).1) (pair i).2

def supply (w : Fin 6 → ℕ) (i : Person) : Stock where
  ready := w (pair.symm (i,0))
  stored := w (pair.symm (i,1))
  raw := w (pair.symm (i,2))
  effort := w (pair.symm (i,2))
  spent := 0
  consumed := 0

def state (w : Fin 6 → ℕ) : PhysicalState := ⟨supply w 0,supply w 1⟩

theorem read (s : PhysicalState) (i : Person) (j : Fin 3) :
    counts s (pair.symm (i,j)) = entry (s.stock i) j := by
  simp only [counts,Equiv.apply_symm_apply]

theorem reads_all (w : Fin 6 → ℕ) : counts (state w) = w := by
  have hs (i : Person) : (state w).stock i = supply w i := by fin_cases i <;> rfl
  funext k
  obtain ⟨⟨i,j⟩,rfl⟩ := pair.symm.surjective k
  rw [read,hs]
  fin_cases j <;> simp [entry,supply]

theorem ordered (s t : PhysicalState) :
    LeOptions s t ↔ ∀ k, counts s k ≤ counts t k := by
  rw [LeOptions,← included_iff]
  constructor
  · intro h k
    have hi (i : Person) : Below (s.stock i) (t.stock i) := by
      fin_cases i
      · exact h.1
      · exact h.2
    obtain ⟨⟨i,j⟩,rfl⟩ := pair.symm.surjective k
    rw [read,read]
    fin_cases j
    · exact (hi i).1
    · exact (hi i).2.1
    · exact (hi i).2.2
  · intro h
    have hi (i : Person) (j : Fin 3) : entry (s.stock i) j ≤ entry (t.stock i) j := by
      rw [← read,← read]
      exact h _
    have hj (i : Person) : Below (s.stock i) (t.stock i) :=
      ⟨hi i 0,hi i 1,hi i 2⟩
    exact ⟨hj 0,hj 1⟩

theorem sufficient : FullComparison (fun s i => (counts s i : ℝ)) := by
  intro s t
  simp only [ordered,Nat.cast_le]

def one (j : Fin 6) := state fun i => if i = j then 1 else 0

def others (j : Fin 6) := state fun i => if i = j then 0 else 1

theorem separates (j : Fin 6) : ¬ LeOptions (one j) (others j) := by
  intro h
  have := (ordered _ _).mp h j
  simp [one,others,reads_all] at this

theorem cross {i j : Fin 6} (h : i ≠ j) : LeOptions (one i) (others j) := by
  apply (ordered _ _).mpr
  intro k
  simp only [one,others,reads_all]
  by_cases hk : k = i
  · simp [hk,h]
  · simp [hk]

theorem lower {ι : Type*} [Fintype ι] {f : PhysicalState → ι → ℝ}
    (hf : FullComparison f) : 6 ≤ Fintype.card ι := by
  have witness (i : Fin 6) : ∃ k, f (others i) k < f (one i) k := by
    have h := mt (hf (one i) (others i)).mpr (separates i)
    push Not at h
    exact h
  choose k hk using witness
  have inj : Function.Injective k := by
    intro i j he
    by_contra h
    have h₁ := (hf _ _).mp (cross h) (k i)
    have h₂ := (hf _ _).mp (cross (Ne.symm h)) (k j)
    have h₃ := hk i
    rw [he] at h₁ h₃
    exact (not_lt_of_ge h₂) (h₃.trans (h₁.trans_lt (hk j)))
  simpa using Fintype.card_le_of_injective k inj

theorem minimum : IsLeast {n : ℕ | ∃ f : PhysicalState → Fin n → ℝ, FullComparison f} 6 := by
  refine ⟨⟨_,sufficient⟩,?_⟩
  rintro n ⟨f,hf⟩
  simpa using lower hf

end RecognitionPhysics.Derivation.Economics.SixReadings

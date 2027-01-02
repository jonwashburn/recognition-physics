import RecognitionPhysics.Derivation.Foundation.PairPrecision

/-!
# Exact uncertainty for relative log flows

The error is a bound on the difference of readings, with at least one
orientation available for each unordered pair. With equal total flow,
the extreme relative log discrepancy cannot exceed the value attained
on just two bonds.
-/

namespace RecognitionPhysics.Derivation.Foundation.ConservingReadings

open RecognitionPhysics.Ethics
open Cost BondConservation BondLedger Harm

noncomputable section

def Within (actor : AgentId) (t ε : ℝ) (L M : BondLedger) : Prop :=
  ∀ a ∈ L.bonds, ∀ b ∈ L.bonds, a ≠ b →
    |reading actor t L a b - reading actor t M a b| ≤ ε ∨
    |reading actor t L b a - reading actor t M b a| ≤ ε

theorem separated {actor : AgentId} {t ε : ℝ} (ht : 0 < t) (he : 0 ≤ ε)
    {L M : BondLedger} (hs : L.bonds = M.bonds)
    (near : Within actor t ε L M) {a b : BondId}
    (ha : a ∈ L.bonds) (hb : b ∈ L.bonds)
    (pa : 0 ≤ discrepancy L M a) (nb : discrepancy L M b ≤ 0) :
    separation t (discrepancy L M a - discrepancy L M b) ≤ ε := by
  by_cases h : a = b
  · simpa [separation, h] using he
  rcases near a ha b hb h with f | r
  · exact (straddling actor ht hs ha hb h pa nb).trans ((le_abs_self _).trans f)
  · have p : 0 ≤ discrepancy M L b := by unfold discrepancy at *; linarith
    have n : discrepancy M L a ≤ 0 := by unfold discrepancy at *; linarith
    have eq : discrepancy L M a - discrepancy L M b =
        discrepancy M L b - discrepancy M L a := by unfold discrepancy; ring
    rw [eq]
    rw [abs_sub_comm] at r
    exact (straddling actor ht hs.symm (hs ▸ hb) (hs ▸ ha) (Ne.symm h) p n).trans
      ((le_abs_self _).trans r)

theorem relative_bound {actor : AgentId} {t ε : ℝ} (ht : 0 < t) (he : 0 ≤ ε)
    {L M : BondLedger} (hs : L.bonds = M.bonds) (mass : total L = total M)
    (near : Within actor t ε L M) {i j : BondId}
    (hi : i ∈ L.bonds) (hj : j ∈ L.bonds) :
    separation t |discrepancy L M i - discrepancy L M j| ≤ ε := by
  have non : L.bonds.Nonempty := ⟨i,hi⟩
  obtain ⟨a,ha,upper⟩ := Finset.exists_max_image L.bonds (discrepancy L M) non
  obtain ⟨b,hb,lower⟩ := Finset.exists_min_image L.bonds (discrepancy L M) non
  have zero : (∑ k ∈ L.bonds, discrepancy L M k) = 0 := by
    unfold total at mass
    rw [← hs] at mass
    unfold discrepancy
    rw [Finset.sum_sub_distrib, mass, sub_self]
  have pa : 0 ≤ discrepancy L M a := by
    by_contra! bad
    have neg : (∑ k ∈ L.bonds, discrepancy L M k) < 0 :=
      Finset.sum_neg (fun k hk => (upper k hk).trans_lt bad) non
    exact neg.ne zero
  have nb : discrepancy L M b ≤ 0 := by
    by_contra! bad
    have pos : 0 < ∑ k ∈ L.bonds, discrepancy L M k :=
      Finset.sum_pos (fun k hk => bad.trans_le (lower k hk)) non
    exact pos.ne zero.symm
  have w : |discrepancy L M i - discrepancy L M j| ≤
      discrepancy L M a - discrepancy L M b := by
    rw [abs_le]
    constructor <;> linarith [upper i hi,lower i hi,upper j hj,lower j hj]
  refine le_trans ?_ (separated ht he hs near ha hb pa nb)
  exact mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.mpr (by linarith))
    (mul_nonneg (by norm_num) (Real.sinh_nonneg_iff.mpr (by linarith)))

def examplePair (t w : ℝ) : BondLedger :=
  assign (reciprocalPair 1 1 zero_lt_one zero_lt_one)
    (fun i => if i = 0 then w / 4 - t / 2 else -(w / 4 - t / 2))

theorem pair_total (t w : ℝ) : total (examplePair t w) = 0 := by
  simp [examplePair,total_assign,reciprocalPair]

theorem pair_diff (t w : ℝ) :
    discrepancy (examplePair t w) (examplePair t (-w)) 0 -
      discrepancy (examplePair t w) (examplePair t (-w)) 1 = w := by
  simp [discrepancy,examplePair,flow_assign]
  ring

theorem exact_reading (actor : AgentId) (t w : ℝ) :
    reading actor t (examplePair t w) 0 1 -
      reading actor t (examplePair t (-w)) 0 1 = separation t w := by
  have zero (v : ℝ) : 0 ∈ (examplePair t v).bonds := by
    change (0 : BondId) ∈ ({0,1} : Finset BondId)
    simp
  have one (v : ℝ) : 1 ∈ (examplePair t v).bonds := by
    change (1 : BondId) ∈ ({0,1} : Finset BondId)
    simp
  rw [reading_eq actor t (zero w) (one w) zero_ne_one,
      reading_eq actor t (zero (-w)) (one (-w)) zero_ne_one]
  simp [examplePair,flow_assign,centered,separation,neg_div]
  ring

theorem possible_iff (actor : AgentId) {t ε w : ℝ} (ht : 0 < t) (he : 0 ≤ ε)
    (hw : 0 ≤ w) :
    (∃ L M : BondLedger, L.bonds = M.bonds ∧ total L = total M ∧
      Within actor t ε L M ∧ ∃ i ∈ L.bonds, ∃ j ∈ L.bonds,
        |discrepancy L M i - discrepancy L M j| = w) ↔ separation t w ≤ ε := by
  constructor
  · rintro ⟨L,M,hs,mass,near,i,hi,j,hj,rfl⟩
    exact relative_bound ht he hs mass near hi hj
  · intro bound
    have e : |reading actor t (examplePair t w) 0 1 -
        reading actor t (examplePair t (-w)) 0 1| ≤ ε := by
      have nn : 0 ≤ separation t w := mul_nonneg
        (mul_nonneg (by norm_num) (Real.sinh_nonneg_iff.mpr (by linarith)))
        (Real.sinh_nonneg_iff.mpr (by linarith))
      rwa [exact_reading,abs_of_nonneg nn]
    refine ⟨examplePair t w,examplePair t (-w),rfl,
      (pair_total t w).trans (pair_total t (-w)).symm,?_,0,?_,1,?_,?_⟩
    · intro a ha b hb h
      change a ∈ ({0,1} : Finset BondId) at ha
      change b ∈ ({0,1} : Finset BondId) at hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (h rfl).elim
      · exact Or.inl e
      · exact Or.inr e
      · exact (h rfl).elim
    · change (0 : BondId) ∈ ({0,1} : Finset BondId)
      simp
    · change (1 : BondId) ∈ ({0,1} : Finset BondId)
      simp
    · rw [pair_diff, abs_of_nonneg hw]

end
end RecognitionPhysics.Derivation.Foundation.ConservingReadings

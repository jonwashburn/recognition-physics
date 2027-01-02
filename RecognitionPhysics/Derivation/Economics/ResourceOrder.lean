import RecognitionPhysics.Derivation.Economics.ResourceTests

/-!
# The complete comparison of two stocks by action opportunities

Increasing the three observable counts cannot remove an executable action
list. Production consumes one unit from each of two inputs. Their smaller
quantity thus suffices even when the larger quantity is unknown.
-/

namespace RecognitionPhysics.Derivation.Economics.ResourceOrder

open RecognitionPhysics.Economics.Foundation.ResourceDynamics
open ResourceTests

def Below (x y : Stock) : Prop :=
  x.ready ≤ y.ready ∧ x.stored ≤ y.stored ∧ min x.raw x.effort ≤ min y.raw y.effort

def Included (s t : PhysicalState) : Prop :=
  Below s.alice t.alice ∧ Below s.bob t.bob

variable {x y z : Stock} {s t u : PhysicalState} {a : LocalAction}

theorem local_match (h : LocalStep a x y) (hz : Below x z) :
    ∃ w, LocalStep a z w ∧ Below y w := by
  obtain ⟨p,f,q,c,e,k⟩ := z
  cases h with
  | produce =>
      simp only [Below] at hz
      cases p with
      | zero => omega
      | succ p =>
          cases e with
          | zero => omega
          | succ e =>
              refine ⟨_,.produce p f q c e k,?_⟩
              simp only [Below]
              omega
  | store =>
      simp only [Below] at hz
      cases f with
      | zero => omega
      | succ f =>
          refine ⟨_,.store p f q c e k,?_⟩
          simp only [Below]
          omega
  | retrieve =>
      simp only [Below] at hz
      cases q with
      | zero => omega
      | succ q =>
          refine ⟨_,.retrieve p f q c e k,?_⟩
          simp only [Below]
          omega
  | consume =>
      simp only [Below] at hz
      cases f with
      | zero => omega
      | succ f =>
          refine ⟨_,.consume p f q c e k,?_⟩
          simp only [Below]
          omega
  | wait => exact ⟨_,.wait _,hz⟩

theorem receives (h : Below x y) :
    Below {x with ready := x.ready + 1} {y with ready := y.ready + 1} :=
  ⟨Nat.succ_le_succ h.1,h.2⟩

theorem step_match {a : Action} (h : PhysicalStep a s t) (hz : Included s u) :
    ∃ v, PhysicalStep a u v ∧ Included t v := by
  obtain ⟨x,y⟩ := u
  cases h with
  | alice b ha =>
      obtain ⟨w,hw,le⟩ := local_match ha hz.1
      exact ⟨_,.alice y hw,le,hz.2⟩
  | bob b hb =>
      obtain ⟨w,hw,le⟩ := local_match hb hz.2
      exact ⟨_,.bob x hw,hz.1,le⟩
  | toBob actor =>
      obtain ⟨p,f,q,c,e,k⟩ := x
      have hx := hz.1
      simp only [Below] at hx
      cases f with
      | zero => omega
      | succ f =>
          refine ⟨_,.toBob actor p f q c e k y,?_,receives hz.2⟩
          simp only [Below]
          omega
  | toAlice actor =>
      obtain ⟨p,f,q,c,e,k⟩ := y
      have hy := hz.2
      simp only [Below] at hy
      cases f with
      | zero => omega
      | succ f =>
          refine ⟨_,.toAlice actor p f q c e k x,receives hz.1,?_⟩
          simp only [Below]
          omega

theorem execution_match {as : List Action} (h : Execution s as t) (hz : Included s u) :
    ∃ v, Execution u as v ∧ Included t v := by
  induction h generalizing u with
  | nil => exact ⟨_,.nil _,hz⟩
  | cons ha _ ih =>
      obtain ⟨v,hv,h1⟩ := step_match ha hz
      obtain ⟨w,hw,h2⟩ := ih h1
      exact ⟨_,.cons hv hw,h2⟩

theorem included_iff : Included s t ↔ ∀ as, Feasible s as → Feasible t as := by
  constructor
  · rintro h as ⟨u,hu⟩
    obtain ⟨v,hv,_⟩ := execution_match hu h
    exact ⟨v,hv⟩
  · intro h
    have hi (i : Person) : Below (s.stock i) (t.stock i) :=
      ⟨necessary h i .serve,necessary h i .fetch,necessary h i .make⟩
    exact ⟨hi 0,hi 1⟩

theorem comparison : (∀ as, Feasible s as ↔ Feasible t as) ↔ Agree s t := by
  refine ⟨recover,fun h => ?_⟩
  have hx := same_iff.mp h.1
  have hy := same_iff.mp h.2
  have hi : Included s t ∧ Included t s := by
    simp only [Included,Below]
    omega
  exact fun as => ⟨included_iff.mp hi.1 as,included_iff.mp hi.2 as⟩

end RecognitionPhysics.Derivation.Economics.ResourceOrder

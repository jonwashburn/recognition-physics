import RecognitionPhysics.Derivation.Foundation.MaximalForcing.RealityClosure

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace MaximalForcing

universe u

def ClaimUniverse.extend (U : ClaimUniverse.{u}) (C0 : RealityClaim U.Realization) :
    ClaimUniverse.{u} where
  Realization := U.Realization
  admissibility := U.admissibility
  claims := insert C0 U.claims

@[simp] theorem extend_realization (U : ClaimUniverse.{u}) (C0 : RealityClaim U.Realization) :
    (U.extend C0).Realization = U.Realization := rfl

@[simp] theorem extend_admissibility (U : ClaimUniverse.{u}) (C0 : RealityClaim U.Realization) :
    (U.extend C0).admissibility = U.admissibility := rfl

@[simp] theorem extend_claims (U : ClaimUniverse.{u}) (C0 : RealityClaim U.Realization) :
    (U.extend C0).claims = insert C0 U.claims := rfl

theorem mem_extend_self {P : Primitive} (U : ClaimUniverse.{u})
    (C0 : RealityClaim U.Realization) : InClosure P (U.extend C0) C0 :=
  Set.mem_insert _ _

theorem mem_extend_of_mem {P : Primitive} {U : ClaimUniverse.{u}}
    {C0 C : RealityClaim U.Realization} (h : InClosure P U C) :
    InClosure P (U.extend C0) C :=
  Set.mem_insert_of_mem _ h

def ClaimClassification.toExtend {U : ClaimUniverse.{u}}
    {C0 C : RealityClaim U.Realization}
    (h : ClaimClassification U C) : ClaimClassification (U.extend C0) C := by
  rcases h with hf | hw | hs
  · exact ClaimClassification.forced hf
  · refine ClaimClassification.independent
      { yes_model := hw.yes_model, no_model := hw.no_model,
        yes_admissible := hw.yes_admissible, no_admissible := hw.no_admissible,
        yes_holds := hw.yes_holds, no_fails := hw.no_fails }
  · exact ClaimClassification.selected hs

def MaximalClosureCert.extendClassified {P : Primitive} {U : ClaimUniverse.{u}}
    (cert : MaximalClosureCert P U) {C0 : RealityClaim U.Realization}
    (h0 : ClaimClassification U C0) :
    MaximalClosureCert P (U.extend C0) where
  classifies := by
    intro C hC
    rcases Set.mem_insert_iff.mp hC with h | h
    · rw [h]; exact h0.toExtend
    · exact (cert.classifies C h).toExtend

def MaximalClosureCert.extendForced {P : Primitive} {U : ClaimUniverse.{u}}
    (cert : MaximalClosureCert P U) {C0 : RealityClaim U.Realization}
    (hC0 : Forced U.admissibility.admissible C0) :
    MaximalClosureCert P (U.extend C0) :=
  cert.extendClassified (ClaimClassification.forced hC0)

def MaximalClosureCert.extendIndependent {P : Primitive} {U : ClaimUniverse.{u}}
    (cert : MaximalClosureCert P U) {C0 : RealityClaim U.Realization}
    (W : IndependenceWitness U C0) :
    MaximalClosureCert P (U.extend C0) :=
  cert.extendClassified (ClaimClassification.independent W)

def MaximalClosureCert.extendSelected {P : Primitive} {U : ClaimUniverse.{u}}
    (cert : MaximalClosureCert P U) {C0 : RealityClaim U.Realization}
    (hS : Selected U.admissibility.admissible C0) :
    MaximalClosureCert P (U.extend C0) :=
  cert.extendClassified (ClaimClassification.selected hS)

theorem extend_preserves_trichotomy {P : Primitive} {U : ClaimUniverse.{u}}
    (cert : MaximalClosureCert P U) {C0 : RealityClaim U.Realization}
    (hC0 : Forced U.admissibility.admissible C0)
    (C : RealityClaim U.Realization) (hC : InClosure P (U.extend C0) C) :
    Forced (U.extend C0).admissibility.admissible C ∨
    Independent (U.extend C0).admissibility.admissible C ∨
    Selected (U.extend C0).admissibility.admissible C :=
  maximal_forcing_closure_trichotomy (cert.extendForced hC0) C hC

theorem forced_invariant_absorbed {P : Primitive} {U : ClaimUniverse.{u}}
    (cert : MaximalClosureCert P U) {C0 : RealityClaim U.Realization}
    (hC0 : Forced U.admissibility.admissible C0) :
    (Nonempty (MaximalClosureCert P (U.extend C0))) ∧
    Forced (U.extend C0).admissibility.admissible C0 :=
  ⟨⟨cert.extendForced hC0⟩, hC0⟩

theorem register_saturated_under_classification {P : Primitive} {U : ClaimUniverse.{u}}
    (cert : MaximalClosureCert P U) {C0 : RealityClaim U.Realization}
    (h0 : ClaimClassification U C0) :
    Nonempty (MaximalClosureCert P (U.extend C0)) :=
  ⟨cert.extendClassified h0⟩

end MaximalForcing
end Foundation
end RecognitionPhysics.Derivation

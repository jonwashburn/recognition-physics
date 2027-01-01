import Mathlib
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.PRCMinimalField
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.DeltaReal

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace FRSCarrier

inductive FRSExpr where
  | rat : ℚ → FRSExpr
  | phi : FRSExpr
  | pi : FRSExpr
  | e : FRSExpr
  | alphaInv : FRSExpr
  | neg : FRSExpr → FRSExpr
  | add : FRSExpr → FRSExpr → FRSExpr
  | mul : FRSExpr → FRSExpr → FRSExpr
  | inv : FRSExpr → FRSExpr
  deriving DecidableEq, Repr

noncomputable def eval : FRSExpr → ℝ
  | .rat q => (q : ℝ)
  | .phi => Real.goldenRatio
  | .pi => Real.pi
  | .e => Real.exp 1
  | .alphaInv => MinimalField.alphaInv
  | .neg a => -(eval a)
  | .add a b => eval a + eval b
  | .mul a b => eval a * eval b
  | .inv a => (eval a)⁻¹

theorem eval_mem (ex : FRSExpr) : eval ex ∈ MinimalField.rsField := by
  induction ex with
  | rat q => exact SubfieldClass.ratCast_mem MinimalField.rsField q
  | phi => simpa [eval] using MinimalField.rsField_mem_phi
  | pi => simpa [eval] using MinimalField.rsField_mem_pi
  | e => simpa [eval] using MinimalField.rsField_mem_e
  | alphaInv => simpa [eval] using MinimalField.rsField_mem_alphaInv
  | neg a ih => simpa [eval] using neg_mem ih
  | add a b iha ihb => simpa [eval] using add_mem iha ihb
  | mul a b iha ihb => simpa [eval] using mul_mem iha ihb
  | inv a ih => simpa [eval] using inv_mem ih

theorem rat_is_term (q : ℚ) : eval (FRSExpr.rat q) = (q : ℝ) := rfl
theorem phi_is_term : eval FRSExpr.phi = Real.goldenRatio := rfl
theorem pi_is_term : eval FRSExpr.pi = Real.pi := rfl
theorem e_is_term : eval FRSExpr.e = Real.exp 1 := rfl
theorem alphaInv_is_term : eval FRSExpr.alphaInv = MinimalField.alphaInv := rfl

noncomputable def carrierValues : Set ℝ := Set.range eval

theorem carrierValues_subset : carrierValues ⊆ (MinimalField.rsField : Set ℝ) := by
  rintro x ⟨ex, rfl⟩
  exact eval_mem ex

theorem carrierValues_countable : carrierValues.Countable :=
  (MinimalField.rsField_countable).mono carrierValues_subset

theorem carrierValues_proper : carrierValues ≠ Set.univ := by
  intro h
  exact Cardinal.not_countable_real (h ▸ carrierValues_countable)

theorem has_protocol_display (ex : FRSExpr) :
    ∃ x : DeltaReal.Protocol, x.value = eval ex :=
  DeltaReal.Protocol.value_surjective (eval ex)

theorem frs_carrier :
    (∀ ex : FRSExpr, eval ex ∈ MinimalField.rsField)
      ∧ eval FRSExpr.phi = Real.goldenRatio
      ∧ eval FRSExpr.pi = Real.pi
      ∧ eval FRSExpr.e = Real.exp 1
      ∧ eval FRSExpr.alphaInv = MinimalField.alphaInv
      ∧ carrierValues.Countable
      ∧ carrierValues ≠ Set.univ
      ∧ (∀ ex : FRSExpr, ∃ x : DeltaReal.Protocol, x.value = eval ex) :=
  ⟨eval_mem, phi_is_term, pi_is_term, e_is_term, alphaInv_is_term,
    carrierValues_countable, carrierValues_proper, has_protocol_display⟩

end FRSCarrier
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation

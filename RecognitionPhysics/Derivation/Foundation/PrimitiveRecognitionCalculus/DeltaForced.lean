import Mathlib
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Omniscience

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace Forced

universe u v

def DeltaForced (X : Type u) : Prop := Nonempty (X ↪ ℕ)

def PhysicallyReal (X : Type u) : Prop := DeltaForced X

@[simp] theorem physicallyReal_iff_deltaForced (X : Type u) :
    PhysicallyReal X ↔ DeltaForced X := Iff.rfl

def intToNat : ℤ → ℕ
  | (Int.ofNat k) => 2 * k
  | (Int.negSucc k) => 2 * k + 1

theorem intToNat_inj : Function.Injective intToNat := by
  intro a b h
  cases a with
  | ofNat ka => cases b with
    | ofNat kb => have hk : ka = kb := by have : 2 * ka = 2 * kb := h; omega
                  rw [hk]
    | negSucc kb => exfalso; have : 2 * ka = 2 * kb + 1 := h; omega
  | negSucc ka => cases b with
    | ofNat kb => exfalso; have : 2 * ka + 1 = 2 * kb := h; omega
    | negSucc kb => have hk : ka = kb := by have : 2 * ka + 1 = 2 * kb + 1 := h; omega
                    rw [hk]

def dpair (a b : ℕ) : ℕ := if a < b then b * b + a else a * a + a + b

theorem dpair_inj2 {a b c d : ℕ} (h : dpair a b = dpair c d) : a = c ∧ b = d := by
  rcases Nat.lt_or_ge a b with hab | hab <;> rcases Nat.lt_or_ge c d with hcd | hcd
  ·
    rw [dpair, if_pos hab, dpair, if_pos hcd] at h
    rcases Nat.lt_trichotomy b d with hbd | hbd | hbd
    · exfalso
      have e : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by ring
      have m : (b + 1) * (b + 1) ≤ d * d := Nat.mul_le_mul (by omega) (by omega)
      omega
    · subst hbd; exact ⟨by omega, rfl⟩
    · exfalso
      have e : (d + 1) * (d + 1) = d * d + 2 * d + 1 := by ring
      have m : (d + 1) * (d + 1) ≤ b * b := Nat.mul_le_mul (by omega) (by omega)
      omega
  ·
    exfalso
    rw [dpair, if_pos hab, dpair, if_neg (Nat.not_lt.mpr hcd)] at h
    rcases Nat.lt_trichotomy b c with hbc | hbc | hbc
    · have e : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by ring
      have m : (b + 1) * (b + 1) ≤ c * c := Nat.mul_le_mul (by omega) (by omega)
      omega
    · subst hbc; omega
    · have e : (c + 1) * (c + 1) = c * c + 2 * c + 1 := by ring
      have m : (c + 1) * (c + 1) ≤ b * b := Nat.mul_le_mul (by omega) (by omega)
      omega
  ·
    exfalso
    rw [dpair, if_neg (Nat.not_lt.mpr hab), dpair, if_pos hcd] at h
    rcases Nat.lt_trichotomy a d with had | had | had
    · have e : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by ring
      have m : (a + 1) * (a + 1) ≤ d * d := Nat.mul_le_mul (by omega) (by omega)
      omega
    · subst had; omega
    · have e : (d + 1) * (d + 1) = d * d + 2 * d + 1 := by ring
      have m : (d + 1) * (d + 1) ≤ a * a := Nat.mul_le_mul (by omega) (by omega)
      omega
  ·
    rw [dpair, if_neg (Nat.not_lt.mpr hab), dpair, if_neg (Nat.not_lt.mpr hcd)] at h
    rcases Nat.lt_trichotomy a c with hac | hac | hac
    · exfalso
      have e : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by ring
      have m : (a + 1) * (a + 1) ≤ c * c := Nat.mul_le_mul (by omega) (by omega)
      omega
    · subst hac; exact ⟨rfl, by omega⟩
    · exfalso
      have e : (c + 1) * (c + 1) = c * c + 2 * c + 1 := by ring
      have m : (c + 1) * (c + 1) ≤ a * a := Nat.mul_le_mul (by omega) (by omega)
      omega

theorem rat_eq_of {a b : ℚ} (hn : a.num = b.num) (hd : a.den = b.den) : a = b := by
  obtain ⟨na, da, dnza, reda⟩ := a
  obtain ⟨nb, db, dnzb, redb⟩ := b
  simp only at hn hd
  subst hn; subst hd; rfl

def ratToNat (q : ℚ) : ℕ := dpair (intToNat q.num) q.den

theorem ratToNat_inj : Function.Injective ratToNat := by
  intro a b h
  have h2 : dpair (intToNat a.num) a.den = dpair (intToNat b.num) b.den := h
  obtain ⟨hn, hd⟩ := dpair_inj2 h2
  exact rat_eq_of (intToNat_inj hn) hd

theorem deltaForced_nat : DeltaForced ℕ := ⟨Function.Embedding.refl ℕ⟩

theorem deltaForced_int : DeltaForced ℤ := ⟨⟨intToNat, intToNat_inj⟩⟩

theorem deltaForced_rat : DeltaForced ℚ := ⟨⟨ratToNat, ratToNat_inj⟩⟩

theorem countable_of_deltaForced {X : Type u} (h : DeltaForced X) : Countable X := by
  obtain ⟨e⟩ := h
  exact e.injective.countable

theorem not_deltaForced_real : ¬ DeltaForced ℝ := by
  intro h
  have hc : Countable ℝ := countable_of_deltaForced h
  have hle : Cardinal.mk ℝ ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr hc
  rw [Cardinal.mk_real] at hle
  exact absurd hle (not_le.mpr Cardinal.aleph0_lt_continuum)

theorem forcedTower :
    PhysicallyReal ℕ ∧ PhysicallyReal ℤ ∧ PhysicallyReal ℚ :=
  ⟨deltaForced_nat, deltaForced_int, deltaForced_rat⟩

theorem demarcation :
    PhysicallyReal ℕ ∧ PhysicallyReal ℤ ∧ PhysicallyReal ℚ ∧ ¬ PhysicallyReal ℝ :=
  ⟨deltaForced_nat, deltaForced_int, deltaForced_rat, not_deltaForced_real⟩

theorem deltaForced_iff_countable (X : Type u) : DeltaForced X ↔ Countable X := by
  constructor
  · exact countable_of_deltaForced
  · intro h
    obtain ⟨f, hf⟩ := h.exists_injective_nat'
    exact ⟨⟨f, hf⟩⟩

theorem deltaForced_prod {X : Type u} {Y : Type v}
    (hX : DeltaForced X) (hY : DeltaForced Y) : DeltaForced (X × Y) := by
  have : Countable X := countable_of_deltaForced hX
  have : Countable Y := countable_of_deltaForced hY
  exact (deltaForced_iff_countable _).mpr inferInstance

theorem deltaForced_subtype {X : Type u} (hX : DeltaForced X) (p : X → Prop) :
    DeltaForced {x // p x} := by
  have : Countable X := countable_of_deltaForced hX
  exact (deltaForced_iff_countable _).mpr inferInstance

theorem deltaForced_sum {X : Type u} {Y : Type v}
    (hX : DeltaForced X) (hY : DeltaForced Y) : DeltaForced (X ⊕ Y) := by
  have : Countable X := countable_of_deltaForced hX
  have : Countable Y := countable_of_deltaForced hY
  exact (deltaForced_iff_countable _).mpr inferInstance

end Forced
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation

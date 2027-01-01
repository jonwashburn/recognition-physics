import RecognitionPhysics.Derivation.Foundation.HylleraasTrial

namespace RecognitionPhysics.Derivation.Foundation.HylleraasCertificate

open HylleraasPolyList HPoly HylleraasTrial VariationalGround AtomicForms

def P1 : HPoly := [⟨1, 0, 0, 0⟩]

def P3 : HPoly := [⟨1, 0, 0, 0⟩, ⟨145893/500000, 0, 0, 1⟩, ⟨26163/200000, 0, 2, 0⟩]

def P13 : HPoly :=
  [⟨1, 0, 0, 0⟩, ⟨49431/125000, 0, 0, 1⟩, ⟨-1762/15625, 0, 0, 2⟩, ⟨14319/1000000, 0, 0, 3⟩,
   ⟨129941/1000000, 0, 2, 0⟩, ⟨-6949/250000, 0, 2, 1⟩, ⟨-163/8000, 1, 0, 0⟩,
   ⟨14263/200000, 1, 0, 1⟩, ⟨451/1000000, 1, 0, 2⟩, ⟨37211/1000000, 1, 2, 0⟩,
   ⟨13861/500000, 2, 0, 0⟩, ⟨-11/10000, 2, 0, 1⟩, ⟨-67/100000, 3, 0, 0⟩]

def ζ13 : ℚ := 3811/1000

theorem planted_1s2 : energyQ P1 (27/8) = -729/256 * normQ P1 (27/8) := by decide +kernel

theorem planted_norm_1s2 : 0 < normQ P1 (27/8) := by decide +kernel

theorem three_lo : -2902433/1000000 * normQ P3 (36321/10000) ≤ energyQ P3 (36321/10000) := by
  decide +kernel

theorem three_hi : energyQ P3 (36321/10000) ≤ -2902431/1000000 * normQ P3 (36321/10000) := by
  decide +kernel

theorem norm13_pos : 0 < normQ P13 ζ13 := by decide +kernel

theorem cert13 : energyQ P13 ζ13 ≤ -29036/10000 * normQ P13 ζ13 := by decide +kernel

theorem cert13_reject : ¬ energyQ P13 ζ13 ≤ -29037/10000 * normQ P13 ζ13 := by decide +kernel

theorem const13 : constQ P13 ≠ 0 := by decide +kernel

theorem quotient13 : energyQ P13 ζ13 / normQ P13 ζ13 ≤ -29036/10000 :=
  (div_le_iff₀ norm13_pos).mpr cert13

theorem helium_ground_le_13 (hb : BoundedBelow (heliumProblem (1 / 2) 1 2)) :
    groundEnergy (heliumProblem (1 / 2) 1 2) ≤ -29036/10000 := by
  refine (ground_le_trial P13 ζ13 (by norm_num [ζ13]) const13 hb).trans ?_
  exact_mod_cast quotient13

end RecognitionPhysics.Derivation.Foundation.HylleraasCertificate

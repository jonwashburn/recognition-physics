import RecognitionPhysics.Derivation.Foundation.HylleraasTrial

namespace RecognitionPhysics.Derivation.Foundation.HeliumHamPoly

open HylleraasPolyList HPoly HylleraasTrial HylleraasSix AtomicForms

def wL1 : HPoly := [⟨1/2, 2, 0, 1⟩, ⟨-1/2, 0, 2, 1⟩]

def wL3 : HPoly := [⟨1, 2, 0, 0⟩, ⟨-1, 0, 2, 0⟩]

def lapPoly (P : HPoly) (ζ : ℚ) : HPoly :=
  mul wL1 (qS (qS P ζ) ζ ++ dt (dt P) ++ du (du P)) ++ mul [⟨2, 1, 0, 1⟩] (qS P ζ) ++
    mul [⟨-2, 0, 1, 1⟩] (dt P) ++ mul wL3 (du P) ++ mul wK2 (qS (du P) ζ) ++
    mul wK3 (dt (du P))

def potPoly : HPoly := [⟨-2, 1, 0, 1⟩, ⟨1/4, 2, 0, 0⟩, ⟨-1/4, 0, 2, 0⟩]

def hamPoly (P : HPoly) (ζ : ℚ) : HPoly := smul (-1/2) (lapPoly P ζ) ++ mul potPoly P

noncomputable section

def Hpsi (P : HPoly) (ζ : ℚ) (x : ℝ × ℝ × ℝ) : ℝ :=
  Ef ζ x.1 x.2.1 * ev (hamPoly P ζ) x.1 x.2.1 x.2.2 / (x.1 * x.2.1 * x.2.2)

def HPhi (P : HPoly) (ζ : ℚ) (z : Space 6) : ℝ := Hpsi P ζ (r1 z, r2 z, r12 z)

def Vc (z : Space 6) : ℝ := -2 / r1 z - 2 / r2 z + 1 / r12 z

def axisLine (F : Space 6 → ℝ) (z : Space 6) (i : Fin 6) (t : ℝ) : ℝ :=
  F (z + t • EuclideanSpace.single i (1 : ℝ))

end

def T1 : HPoly := [⟨1, 0, 0, 0⟩]

def T3 : HPoly := [⟨1, 0, 0, 0⟩, ⟨145893/500000, 0, 0, 1⟩, ⟨26163/200000, 0, 2, 0⟩]

def T4 : HPoly := [⟨1, 0, 0, 0⟩, ⟨-1/7, 1, 0, 0⟩, ⟨2/5, 0, 0, 1⟩, ⟨1/9, 0, 2, 1⟩]

theorem green_T1 : momQ (27/8) (mul T1 (hamPoly T1 (27/8))) = energyQ T1 (27/8) := by
  decide +kernel

theorem green_T3 :
    momQ (36321/10000) (mul T3 (hamPoly T3 (36321/10000))) = energyQ T3 (36321/10000) := by
  decide +kernel

theorem green_T4 : momQ (7/2) (mul T4 (hamPoly T4 (7/2))) = energyQ T4 (7/2) := by
  decide +kernel

theorem green_reject :
    momQ (7/2) (mul T4 (smul (-1/2) (lapPoly T4 (7/2)) ++ mul (smul (-1) potPoly) T4)) ≠
      energyQ T4 (7/2) := by
  decide +kernel

end RecognitionPhysics.Derivation.Foundation.HeliumHamPoly

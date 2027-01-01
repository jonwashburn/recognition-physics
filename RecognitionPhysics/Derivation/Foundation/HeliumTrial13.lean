import RecognitionPhysics.Derivation.Foundation.HylleraasPolyAlg

/-!
# A fixed polynomial trial

Seven exact rational contributions make up the kinetic term. The
two final comparisons place this trial between two neighboring
thresholds. They concern the trial, not a lower bound for the ground state.
-/

namespace RecognitionPhysics.Derivation.Foundation.HeliumTrial13

open HylleraasPolyAlg

def listN (P : PolyL) : PolyL := mul (mul P P) [((1 : ℚ) / 4, 2, 0, 1), ((-1 : ℚ) / 4, 0, 2, 1)]
def listV1 (P : PolyL) : PolyL := mul (mul P P) [((1 : ℚ) / 2, 1, 0, 1), ((-1 : ℚ) / 2, 0, 1, 1)]
def listV2 (P : PolyL) : PolyL := mul (mul P P) [((1 : ℚ) / 2, 1, 0, 1), ((1 : ℚ) / 2, 0, 1, 1)]
def listVee (P : PolyL) : PolyL := mul (mul P P) [((1 : ℚ) / 4, 2, 0, 0), ((-1 : ℚ) / 4, 0, 2, 0)]
def Qs (P : PolyL) (ζ : ℚ) : PolyL := dS P ++ smul (-ζ / 2) P
def listK (P : PolyL) (ζ : ℚ) : PolyL :=
  mul (mul (Qs P ζ) (Qs P ζ) ++ mul (dT P) (dT P) ++ mul (dU P) (dU P))
      [((1 : ℚ) / 2, 2, 0, 1), ((-1 : ℚ) / 2, 0, 2, 1)] ++
    mul (mul (Qs P ζ) (dU P)) [((1 : ℚ), 1, 0, 2), ((-1 : ℚ), 1, 2, 0)] ++
    mul (mul (dT P) (dU P)) [((1 : ℚ), 2, 1, 0), ((-1 : ℚ), 0, 1, 2)]

def num (P : PolyL) (ζ E : ℚ) : ℚ :=
  integQ (listK P ζ) ζ / 2 - 2 * integQ (listV1 P) ζ - 2 * integQ (listV2 P) ζ +
    integQ (listVee P) ζ + E * integQ (listN P) ζ

def zeta13 : ℚ := 381 / 100

def P13 : PolyL := [((1 : ℚ) / 1, 0, 0, 0), ((39536491 : ℚ) / 100000000, 0, 0, 1), ((-11271477 : ℚ) / 100000000, 0, 0, 2), ((357459 : ℚ) / 25000000, 0, 0, 3), ((259907 : ℚ) / 2000000, 0, 2, 0), ((-693871 : ℚ) / 25000000, 0, 2, 1), ((-520667 : ℚ) / 25000000, 1, 0, 0), ((444973 : ℚ) / 6250000, 1, 0, 1), ((48337 : ℚ) / 100000000, 1, 0, 2), ((11593 : ℚ) / 312500, 1, 2, 0), ((1386113 : ℚ) / 50000000, 2, 0, 0), ((-114021 : ℚ) / 100000000, 2, 0, 1), ((-67891 : ℚ) / 100000000, 3, 0, 0)]

def zeta3 : ℚ := 454 / 125

def P3 : PolyL := [((1 : ℚ), 0, 0, 0), ((583419 : ℚ) / 2000000, 0, 0, 1),
  ((6540947 : ℚ) / 50000000, 0, 2, 0)]

private theorem multiply_left_sum (p q r : PolyL) :
    mul (p ++ q) r = mul p r ++ mul q r := by
  simp only [mul, List.flatMap_append]

private theorem integral_sum (p q : PolyL) (t : ℚ) :
    integQ (p ++ q) t = integQ p t + integQ q t := by
  simp only [integQ, List.map_append, List.sum_append]

private theorem kinetic_part_1 :
    integQ (mul (mul (dS P13) (dS P13 ++ smul (-zeta13 / 2) P13))
      [((1 : ℚ) / 2, 2, 0, 1), ((-1 : ℚ) / 2, 0, 2, 1)]) zeta13 =
    -45242405714338944479036393 / 8951942012518168701436361250 := by decide +kernel

private theorem kinetic_part_2 :
    integQ (mul (mul (smul (-zeta13 / 2) P13) (dS P13 ++ smul (-zeta13 / 2) P13))
      [((1 : ℚ) / 2, 2, 0, 1), ((-1 : ℚ) / 2, 0, 2, 1)]) zeta13 =
    413785640918129326254685343 / 4475971006259084350718180625 := by decide +kernel

private theorem kinetic_part_3 :
    integQ (mul (mul (dT P13) (dT P13))
      [((1 : ℚ) / 2, 2, 0, 1), ((-1 : ℚ) / 2, 0, 2, 1)]) zeta13 =
    9723329550650975360000 / 21484660830043604883447267 := by decide +kernel

private theorem kinetic_part_4 :
    integQ (mul (mul (dU P13) (dU P13))
      [((1 : ℚ) / 2, 2, 0, 1), ((-1 : ℚ) / 2, 0, 2, 1)]) zeta13 =
    13571154842036456118366634 / 13427913018777253052154541875 := by decide +kernel

private theorem kinetic_part_5 :
    integQ (mul (mul (dS P13) (dU P13))
      [((1 : ℚ), 1, 0, 2), ((-1 : ℚ), 1, 2, 0)]) zeta13 =
    176340384843555951708938 / 298398067083938956714545375 := by decide +kernel

private theorem kinetic_part_6 :
    integQ (mul (mul (smul (-zeta13 / 2) P13) (dU P13))
      [((1 : ℚ), 1, 0, 2), ((-1 : ℚ), 1, 2, 0)]) zeta13 =
    -51508889540067070871637344 / 4475971006259084350718180625 := by decide +kernel

private theorem kinetic_part_7 :
    integQ (mul (mul (dT P13) (dU P13))
      [((1 : ℚ), 2, 1, 0), ((-1 : ℚ), 0, 1, 2)]) zeta13 =
    7029206745259145005208 / 21484660830043604883447267 := by decide +kernel

theorem kinetic_sum :
    integQ (listK P13 zeta13) zeta13 = 2101886905815237297208226503 / 26855826037554506104309083750 := by
  simp only [listK, Qs, multiply_left_sum, integral_sum]
  rw [kinetic_part_1, kinetic_part_2, kinetic_part_3, kinetic_part_4, kinetic_part_5, kinetic_part_6, kinetic_part_7]
  decide +kernel

theorem integral_V1 :
    integQ (listV1 P13) zeta13 =
    1552124784592383163275466684 / 68213798135388445504945072725 := by decide +kernel

theorem integral_V2 :
    integQ (listV2 P13) zeta13 =
    1552124784592383163275466684 / 68213798135388445504945072725 := by decide +kernel

theorem integral_Vee :
    integQ (listVee P13) zeta13 =
    193267661210277907443175067 / 15158621807864099001098905050 := by decide +kernel

private theorem integral_N :
    integQ (listN P13) zeta13 =
    42031680963593776512680811344 / 3118734850749959728486088724987 := by decide +kernel

/-- Splitting the kinetic sum permits each rational calculation to be checked
separately. The resulting energy inequality uses all seven contributions. -/
theorem trial_numerator (E : ℚ) :
    num P13 zeta13 E =
      (-9886660342733076674641226947 / 252643696797734983351648417500) + E * (42031680963593776512680811344 / 3118734850749959728486088724987) := by
  unfold num
  rw [kinetic_sum, integral_V1, integral_V2, integral_Vee, integral_N]
  ring

theorem norm13_pos : 0 < integQ (listN P13) zeta13 := by
  rw [integral_N]
  decide +kernel

theorem cert : num P13 zeta13 (29036 / 10000) ≤ 0 := by
  rw [trial_numerator]
  decide +kernel

theorem planted_negative : 0 < num P13 zeta13 (29037 / 10000) := by
  rw [trial_numerator]
  decide +kernel

theorem norm3_pos : 0 < integQ (listN P3) zeta3 := by decide +kernel

theorem gate_lo : num P3 zeta3 (290243 / 100000) ≤ 0 := by decide +kernel

theorem gate_hi : 0 ≤ num P3 zeta3 (290244 / 100000) := by decide +kernel

end RecognitionPhysics.Derivation.Foundation.HeliumTrial13

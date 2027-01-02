import RecognitionPhysics.Derivation.Foundation.Pauli.DirectTerms

namespace RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.SharedIdentity08
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def terms00 : List BlockInt := [(6 : ℤ) • basis_0000, (-12 : ℤ) • basis_0001, (18 : ℤ) • basis_0002, (-9 : ℤ) • basis_0003, (-9 : ℤ) • basis_0004, (-6 : ℤ) • basis_0005, (12 : ℤ) • basis_0006, (3 : ℤ) • basis_0007, (3 : ℤ) • basis_0008, (-3 : ℤ) • basis_0010, (18 : ℤ) • basis_0014, (-9 : ℤ) • basis_0015, (-12 : ℤ) • basis_0016, (6 : ℤ) • basis_0017, (-9 : ℤ) • basis_0018, (-6 : ℤ) • basis_0019, (12 : ℤ) • basis_0020, (3 : ℤ) • basis_0021, (6 : ℤ) • basis_0022, (-6 : ℤ) • basis_0023, (3 : ℤ) • basis_0024, (-3 : ℤ) • basis_0025, (100 : ℤ) • basis_0026, (3 : ℤ) • basis_0028, (-30 : ℤ) • basis_0041, (3 : ℤ) • basis_0052, (-10 : ℤ) • basis_0055, (-9 : ℤ) • basis_0072, (-9 : ℤ) • basis_0075, (9 : ℤ) • basis_0077, (-36 : ℤ) • basis_0078, (9 : ℤ) • basis_0079]
def chunk00 (s : Fin 4) (i j : Fin 16) : ℤ := terms00.sum s i j
def terms01 : List BlockInt := [(-72 : ℤ) • basis_0080, (18 : ℤ) • basis_0087, (-6 : ℤ) • basis_0097, (3 : ℤ) • basis_0098, (-3 : ℤ) • basis_0099, (3 : ℤ) • basis_0104, (-3 : ℤ) • basis_0108, (-6 : ℤ) • basis_0116, (3 : ℤ) • basis_0117, (3 : ℤ) • basis_0119, (-24 : ℤ) • basis_0121, (6 : ℤ) • basis_0122, (6 : ℤ) • basis_0123, (-12 : ℤ) • basis_0124, (-6 : ℤ) • basis_0125, (6 : ℤ) • basis_0126, (12 : ℤ) • basis_0128, (6 : ℤ) • basis_0129, (6 : ℤ) • basis_0132, (-3 : ℤ) • basis_0134, (-6 : ℤ) • basis_0138, (-24 : ℤ) • basis_0140, (6 : ℤ) • basis_0141, (3 : ℤ) • basis_0144, (-3 : ℤ) • basis_0145, (9 : ℤ) • basis_0148, (-12 : ℤ) • basis_0149, (-6 : ℤ) • basis_0150, (6 : ℤ) • basis_0151, (-3 : ℤ) • basis_0152, (3 : ℤ) • basis_0153, (-12 : ℤ) • basis_0154]
def chunk01 (s : Fin 4) (i j : Fin 16) : ℤ := terms01.sum s i j
def terms02 : List BlockInt := [(9 : ℤ) • basis_0158, (-3 : ℤ) • basis_0164, (-12 : ℤ) • basis_0167, (30 : ℤ) • basis_0168, (9 : ℤ) • basis_0170, (-12 : ℤ) • basis_0171, (9 : ℤ) • basis_0172, (-3 : ℤ) • basis_0174, (3 : ℤ) • basis_0177, (-6 : ℤ) • basis_0178, (3 : ℤ) • basis_0180, (-6 : ℤ) • basis_0181, (-3 : ℤ) • basis_0184, (6 : ℤ) • basis_0185, (6 : ℤ) • basis_0186, (-6 : ℤ) • basis_0197, (-24 : ℤ) • basis_0202, (6 : ℤ) • basis_0203, (9 : ℤ) • basis_0204, (-12 : ℤ) • basis_0205, (-6 : ℤ) • basis_0206, (6 : ℤ) • basis_0207, (-3 : ℤ) • basis_0208, (-3 : ℤ) • basis_0210, (12 : ℤ) • basis_0212, (6 : ℤ) • basis_0213, (9 : ℤ) • basis_0214, (-3 : ℤ) • basis_0215, (-3 : ℤ) • basis_0216, (-3 : ℤ) • basis_0218, (-6 : ℤ) • basis_0220]
def chunk02 (s : Fin 4) (i j : Fin 16) : ℤ := terms02.sum s i j
def total (s : Fin 4) (i j : Fin 16) : ℤ := chunk00 s i j + chunk01 s i j + chunk02 s i j
theorem terms_eq_chunks : terms_central_first.map (fun t => t.1 • basis t.2) = terms00 ++ terms01 ++ terms02 := by
  rw [direct_terms_central_first]
  rfl
theorem source_sum_eq_total (s : Fin 4) (i j : Fin 16) :
    ((terms_central_first.map (fun t => t.1 • basis t.2)).sum) s i j = total s i j := by
  rw [terms_eq_chunks]
  simp only [List.sum_append, Pi.add_apply]
  rfl
end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.SharedIdentity08

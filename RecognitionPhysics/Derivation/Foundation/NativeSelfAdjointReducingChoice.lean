import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointBoundedIntertwiner

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointReducingChoice
open LinearPMap NativeSelfAdjointFlowGroup RecognitionPhysics.Foundation.NativeSelfAdjointResolvent
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 16000

variable (D : Submodule ℂ E) (A B : D →ₗ[ℂ] E) (P : E →L[ℂ] E)
variable (hP : ∀ x : D, P (x : E) ∈ D)

def projectDomain : D →ₗ[ℂ] D where
  toFun x := ⟨P (x : E), hP x⟩
  map_add' x y := Subtype.ext (P.map_add (x : E) (y : E))
  map_smul' c x := Subtype.ext (P.map_smul c (x : E))

def choice : E →ₗ.[ℂ] E where
  domain := D
  toFun := A.comp (projectDomain D P hP) +
    B.comp (LinearMap.id - projectDomain D P hP)

theorem choice_apply (x : D) :
    choice D A B P hP x = A (projectDomain D P hP x) +
      B (x - projectDomain D P hP x) := rfl

variable (hPP : ∀ x, P (P x) = P x)
variable (hPs : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y))
variable (hAP : ∀ x : D, A (projectDomain D P hP x) = P (A x))
variable (hBP : ∀ x : D, B (projectDomain D P hP x) = P (B x))

include hPP in
theorem projectDomain_square (x : D) :
    projectDomain D P hP (projectDomain D P hP x) = projectDomain D P hP x :=
  Subtype.ext (hPP (x : E))

include hPP hAP in
theorem choice_project (x : D) :
    choice D A B P hP (projectDomain D P hP x) = P (A x) := by
  rw [choice_apply, projectDomain_square D P hP hPP, sub_self, _root_.map_zero, add_zero,
    hAP]

include hPP hBP in
theorem choice_complement (x : D) :
    choice D A B P hP (x - projectDomain D P hP x) = B x - P (B x) := by
  have hz : projectDomain D P hP (x - projectDomain D P hP x) = 0 := by
    rw [_root_.map_sub, projectDomain_square D P hP hPP, sub_self]
  rw [choice_apply, hz, _root_.map_zero, sub_zero, zero_add, _root_.map_sub, hBP]

include hPs hAP hBP in
theorem choice_symmetric
    (hA : IsSelfAdjoint (⟨D, A⟩ : E →ₗ.[ℂ] E))
    (hB : IsSelfAdjoint (⟨D, B⟩ : E →ₗ.[ℂ] E)) :
    (choice D A B P hP).IsFormalAdjoint (choice D A B P hP) := by
  change ∀ x y : D, inner ℂ (choice D A B P hP x) (y : E) =
    inner ℂ (x : E) (choice D A B P hP y)
  intro x y
  have ha := symmetric (⟨D, A⟩ : E →ₗ.[ℂ] E) hA (projectDomain D P hP x) y
  have hb := symmetric (⟨D, B⟩ : E →ₗ.[ℂ] E) hB
    (x - projectDomain D P hP x) y
  change inner ℂ (A (projectDomain D P hP x)) (y : E) =
    inner ℂ (P (x : E)) (A y) at ha
  change inner ℂ (B (x - projectDomain D P hP x)) (y : E) =
    inner ℂ ((x : E) - P (x : E)) (B y) at hb
  rw [choice_apply, choice_apply, inner_add_left, inner_add_right, ha, hb,
    hPs, inner_sub_left, hPs, _root_.map_sub, hAP, hBP, inner_sub_right]

include hPP hPs hAP hBP in
theorem choice_adjoint_value
    (hA : IsSelfAdjoint (⟨D, A⟩ : E →ₗ.[ℂ] E))
    (hB : IsSelfAdjoint (⟨D, B⟩ : E →ₗ.[ℂ] E))
    (u : (choice D A B P hP)†.domain) :
    ∃ hu : (u : E) ∈ D, choice D A B P hP ⟨(u : E), hu⟩ =
      (choice D A B P hP)† u := by
  let T := choice D A B P hP
  let f := T† u
  have hd : Dense (T.domain : Set E) := hA.dense_domain
  have hp : ∀ v : D, inner ℂ (P f) (v : E) = inner ℂ (P (u : E)) (A v) := by
    intro v
    have h := LinearPMap.adjoint_isFormalAdjoint hd u (projectDomain D P hP v)
    change inner ℂ f (P (v : E)) =
      inner ℂ (u : E) (choice D A B P hP (projectDomain D P hP v)) at h
    rw [choice_project D A B P hP hPP hAP] at h
    simpa only [hPs] using h
  have hq : ∀ v : D, inner ℂ (f - P f) (v : E) =
      inner ℂ ((u : E) - P (u : E)) (B v) := by
    intro v
    have h := LinearPMap.adjoint_isFormalAdjoint hd u (v - projectDomain D P hP v)
    change inner ℂ f ((v : E) - P (v : E)) =
      inner ℂ (u : E) (choice D A B P hP (v - projectDomain D P hP v)) at h
    rw [choice_complement D A B P hP hPP hBP, inner_sub_right] at h
    simpa only [inner_sub_left, inner_sub_right, hPs] using h
  obtain ⟨hpD, hpA⟩ := value_of_pairing (⟨D, A⟩ : E →ₗ.[ℂ] E) hA
    (P (u : E)) (P f) hp
  obtain ⟨hqD, hqB⟩ := value_of_pairing (⟨D, B⟩ : E →ₗ.[ℂ] E) hB
    ((u : E) - P (u : E)) (f - P f) hq
  have hu : (u : E) ∈ D := by
    have h := D.add_mem hpD hqD
    have he : P (u : E) + ((u : E) - P (u : E)) = (u : E) := by abel
    rwa [he] at h
  refine ⟨hu, ?_⟩
  change A ⟨P (u : E), _⟩ + B ⟨(u : E) - P (u : E), _⟩ = f
  change A ⟨P (u : E), hpD⟩ = P f at hpA
  change B ⟨(u : E) - P (u : E), hqD⟩ = f - P f at hqB
  rw [hpA, hqB]
  abel

include hPP hPs hAP hBP in
theorem choice_isSelfAdjoint
    (hA : IsSelfAdjoint (⟨D, A⟩ : E →ₗ.[ℂ] E))
    (hB : IsSelfAdjoint (⟨D, B⟩ : E →ₗ.[ℂ] E)) :
    IsSelfAdjoint (choice D A B P hP) := by
  let T := choice D A B P hP
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply le_antisymm
  · refine ⟨?_, ?_⟩
    · intro x hx
      exact (choice_adjoint_value D A B P hP hPP hPs hAP hBP hA hB ⟨x, hx⟩).choose
    · intro u v huv
      obtain ⟨hu, he⟩ := choice_adjoint_value D A B P hP hPP hPs hAP hBP hA hB u
      have hv : (⟨(u : E), hu⟩ : T.domain) = v := Subtype.ext huv
      exact he.symm.trans (congrArg T hv)
  · exact (choice_symmetric D A B P hP hPs hAP hBP hA hB).le_adjoint hA.dense_domain

include hPP hPs hAP hBP in
theorem choice_flow
    (hA : IsSelfAdjoint (⟨D, A⟩ : E →ₗ.[ℂ] E))
    (hB : IsSelfAdjoint (⟨D, B⟩ : E →ₗ.[ℂ] E)) (t : ℝ) (x : E) :
    unitaryFlow (choice D A B P hP)
      (choice_isSelfAdjoint D A B P hP hPP hPs hAP hBP hA hB) t x =
      P (unitaryFlow (⟨D, A⟩ : E →ₗ.[ℂ] E) hA t x) +
      (unitaryFlow (⟨D, B⟩ : E →ₗ.[ℂ] E) hB t x -
        P (unitaryFlow (⟨D, B⟩ : E →ₗ.[ℂ] E) hB t x)) := by
  let T := choice D A B P hP
  let hT := choice_isSelfAdjoint D A B P hP hPP hPs hAP hBP hA hB
  have hp := NativeSelfAdjointBoundedIntertwiner.unitaryFlow_intertwines
    T (⟨D, A⟩ : E →ₗ.[ℂ] E) hT hA P hP
    (choice_project D A B P hP hPP hAP) t x
  let Q : E →L[ℂ] E := ContinuousLinearMap.id ℂ E - P
  have hQD : ∀ v : D, Q (v : E) ∈ D := fun v => D.sub_mem v.property (hP v)
  have hQ : ∀ v : D, T ⟨Q (v : E), hQD v⟩ = Q (B v) := by
    intro v
    exact choice_complement D A B P hP hPP hBP v
  have hq := NativeSelfAdjointBoundedIntertwiner.unitaryFlow_intertwines
    T (⟨D, B⟩ : E →ₗ.[ℂ] E) hT hB Q hQD hQ t x
  have hx : x = P x + Q x := by change x = P x + (x - P x); abel
  calc
    _ = unitaryFlow T hT t (P x + Q x) := congrArg (unitaryFlow T hT t) hx
    _ = _ := by rw [_root_.map_add, hp, hq]; rfl

end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointReducingChoice

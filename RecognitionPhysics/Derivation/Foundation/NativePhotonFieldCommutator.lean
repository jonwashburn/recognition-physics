import RecognitionPhysics.Derivation.Foundation.NativePhotonCanonicalRelation
import RecognitionPhysics.Derivation.Foundation.NativePhotonCreationCommutation
import RecognitionPhysics.Derivation.Foundation.NativePhotonFockEnergyBounds

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonFieldCommutator

open NativePhotonPhysicalField NativePhotonCreation NativePhotonCanonicalRelation
open NativePhotonCreationCommutation NativePhotonFockEnergyBounds
open NativePhotonSourceForm NativePhotonWeightedInsertion NativePhotonAnnihilationEnergy
open scoped InnerProductSpace

noncomputable section

theorem annihilateSector_comp_commute (n : ℕ) (g h : Sector 1) :
    (annihilateSector n g).comp (annihilateSector (n + 1) h) =
      (annihilateSector n h).comp (annihilateSector (n + 1) g) := by
  have he := congrArg ContinuousLinearMap.adjoint (createSector_comp_commute n h g)
  simpa only [ContinuousLinearMap.adjoint_comp, annihilateSector] using he

theorem annihilateSector_commute (n : ℕ) (g h : Sector 1) (f : Sector (n + 2)) :
    annihilateSector n g (annihilateSector (n + 1) h f) =
      annihilateSector n h (annihilateSector (n + 1) g f) :=
  congrArg (fun T : Sector (n + 2) →L[ℂ] Sector n => T f)
    (annihilateSector_comp_commute n g h)

def fieldCoordinate (g : Sector 1) (ψ : (n : ℕ) → Sector n) : (n : ℕ) → Sector n
  | 0 => annihilateSector 0 g (ψ 1)
  | n + 1 => createSector n g (ψ n) + annihilateSector (n + 1) g (ψ (n + 2))

theorem fieldCoordinate_commutator (g h : Sector 1) (ψ : (n : ℕ) → Sector n)
    (n : ℕ) :
    fieldCoordinate g (fieldCoordinate h ψ) n -
      fieldCoordinate h (fieldCoordinate g ψ) n =
      (inner ℂ g h - inner ℂ h g) • ψ n := by
  rw [sub_smul]
  cases n with
  | zero =>
      simp only [fieldCoordinate, map_add, annihilate_create_zero]
      rw [annihilateSector_commute 0 g h]
      abel
  | succ n =>
      cases n with
      | zero =>
          simp only [fieldCoordinate, map_add, annihilate_create_succ]
          rw [annihilateSector_commute 1 g h]
          abel
      | succ n =>
          simp only [fieldCoordinate, map_add, annihilate_create_succ]
          rw [createSector_commute n g h, annihilateSector_commute (n + 2) g h]
          abel

theorem sourceFieldValue_coordinate {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1)
    (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) (n : ℕ) :
    sourceFieldValue hCE z ψ hψ n = fieldCoordinate (energy hCE 1 z) ψ n := by
  simp only [sourceFieldValue, lp.coeFn_add, Pi.add_apply]
  cases n with
  | zero => simp only [NativePhotonFockOperators.creation_apply_zero,
      NativePhotonFockOperators.annihilation_apply, fieldCoordinate, zero_add]
  | succ n => rfl

theorem sourceFieldValue_commutator {CE : ℝ} (hCE : 0 ≤ CE) (z w : Sector 1)
    (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ)
    (hz : HasFiniteEnergy hCE (sourceFieldValue hCE z ψ hψ))
    (hw : HasFiniteEnergy hCE (sourceFieldValue hCE w ψ hψ)) :
    sourceFieldValue hCE z (sourceFieldValue hCE w ψ hψ) hw -
      sourceFieldValue hCE w (sourceFieldValue hCE z ψ hψ) hz =
      (inner ℂ (energy hCE 1 z) (energy hCE 1 w) -
        inner ℂ (energy hCE 1 w) (energy hCE 1 z)) • ψ := by
  apply lp.ext
  funext n
  change sourceFieldValue hCE z (sourceFieldValue hCE w ψ hψ) hw n -
    sourceFieldValue hCE w (sourceFieldValue hCE z ψ hψ) hz n = _
  rw [sourceFieldValue_coordinate, sourceFieldValue_coordinate]
  have hz' : (sourceFieldValue hCE z ψ hψ : (n : ℕ) → Sector n) =
      fieldCoordinate (energy hCE 1 z) ψ := by
    funext j
    exact sourceFieldValue_coordinate hCE z ψ hψ j
  have hw' : (sourceFieldValue hCE w ψ hψ : (n : ℕ) → Sector n) =
      fieldCoordinate (energy hCE 1 w) ψ := by
    funext j
    exact sourceFieldValue_coordinate hCE w ψ hψ j
  rw [hz', hw']
  exact fieldCoordinate_commutator _ _ _ n

theorem finiteSupport_hasFiniteEnergy {CE : ℝ} (hCE : 0 ≤ CE) (ψ : Carrier)
    (N : ℕ) (hN : ∀ n, N ≤ n → ψ n = 0) : HasFiniteEnergy hCE ψ := by
  apply summable_of_ne_finset_zero (s := Finset.range N)
  intro n hn
  have hn' : N ≤ n := Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hn)
  simp only [hN n hn', map_zero, inner_zero_left, Complex.zero_re]

theorem sourceFieldValue_finiteSupport {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1)
    (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ)
    (N : ℕ) (hN : ∀ n, N ≤ n → ψ n = 0) :
    ∀ n, N + 1 ≤ n → sourceFieldValue hCE z ψ hψ n = 0 := by
  intro n hn
  rw [sourceFieldValue_coordinate]
  cases n with
  | zero => omega
  | succ n =>
      have hn0 : N ≤ n := by omega
      have hn2 : N ≤ n + 2 := by omega
      simp only [fieldCoordinate, hN n hn0, hN (n + 2) hn2,
        map_zero, add_zero]

theorem sourceFieldValue_finiteEnergy_of_finiteSupport {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : Carrier) (N : ℕ) (hN : ∀ n, N ≤ n → ψ n = 0) :
    HasFiniteEnergy hCE
      (sourceFieldValue hCE z ψ (finiteSupport_hasFiniteEnergy hCE ψ N hN)) :=
  finiteSupport_hasFiniteEnergy hCE _ (N + 1)
    (sourceFieldValue_finiteSupport hCE z ψ _ N hN)

theorem sourceFieldValue_commutator_finiteSupport {CE : ℝ} (hCE : 0 ≤ CE)
    (z w : Sector 1) (ψ : Carrier) (N : ℕ) (hN : ∀ n, N ≤ n → ψ n = 0) :
    let hψ := finiteSupport_hasFiniteEnergy hCE ψ N hN
    sourceFieldValue hCE z (sourceFieldValue hCE w ψ hψ)
        (sourceFieldValue_finiteEnergy_of_finiteSupport hCE w ψ N hN) -
      sourceFieldValue hCE w (sourceFieldValue hCE z ψ hψ)
        (sourceFieldValue_finiteEnergy_of_finiteSupport hCE z ψ N hN) =
      (inner ℂ (energy hCE 1 z) (energy hCE 1 w) -
        inner ℂ (energy hCE 1 w) (energy hCE 1 z)) • ψ := by
  exact sourceFieldValue_commutator hCE z w ψ _ _ _

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonFieldCommutator

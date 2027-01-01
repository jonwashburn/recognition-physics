import RecognitionPhysics.Derivation.Foundation.NativePhotonRawProductDensity
import RecognitionPhysics.Derivation.Foundation.NativePhotonRawContraction
import RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalVacuum

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalProductDensity

open MeasureTheory
open NativePhotonDispersion NativePhotonMomentumMeasure NativePhotonFreeField
open NativePhotonTransverseSector (mem_transverseSubmodule_iff_ae cubicRow)
open NativePhotonPolarizationTensor (polarizationInsert_apply)
open NativePhotonTensorInsertion
open NativePhotonBosonicSector (permutation_one)
open NativePhotonSymmetrization NativePhotonOrthogonalSymmetrization
open NativePhotonCreation NativePhotonRawContraction NativePhotonRawProductDensity
open NativePhotonPhysicalField
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section

local instance (n : ℕ) : NormedSpace ℂ (RawSector n) := inferInstance
local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance

def headInsertLinear (n : ℕ) (f : RawSector n) :
    RawSector 1 →ₗ[ℂ] RawSector (n + 1) where
  toFun g := insert n g f
  map_add' g h := insert_add_left n g h f
  map_smul' c g := insert_smul_left n c g f

def headInsertCLM (n : ℕ) (f : RawSector n) :
    RawSector 1 →L[ℂ] RawSector (n + 1) :=
  (headInsertLinear n f).mkContinuous ‖f‖ (fun g => by
    change ‖insert n g f‖ ≤ ‖f‖ * ‖g‖
    rw [insert_norm, mul_comm])

@[simp] theorem headInsertCLM_apply (n : ℕ) (f : RawSector n)
    (g : RawSector 1) : headInsertCLM n f g = insert n g f := rfl

theorem gram_insert_head (n : ℕ) (g : RawSector 1) (f : RawSector n) :
    gram (n + 1) 0 (insert n g f) = insert n (gram 1 0 g) f := by
  have hh : MeasurePreserving
      (fun k : Fin (n + 1) → Momentum => fun _ : Fin 1 => k 0)
      (sectorMeasure (n + 1)) (sectorMeasure 1) :=
    oneMomentum_preserves.symm.comp
      (measurePreserving_fst.comp (headTail_preserves n))
  have hp := hh.quasiMeasurePreserving.ae (gram_ae 1 0 g)
  apply Lp.ext
  filter_upwards [gram_ae (n + 1) 0 (insert n g f), insert_ae n g f,
    insert_ae n (gram 1 0 g) f, hp] with k hK hi ho hg
  rw [hK, hi, ho, hg]
  ext p
  simp only [gramValue_apply, polarizationInsert_apply]
  rw [divergence_insert_zero]
  simp only [cubicRow]
  ring

theorem head_adjoint_insert_mem_physical (n : ℕ) (f : RawSector n)
    (F : RawSector (n + 1)) (hF : F ∈ physicalSubmodule (n + 1)) :
    (headInsertCLM n f).adjoint F ∈ physicalSubmodule 1 := by
  have hbig : gram (n + 1) 0 F = 0 :=
    gram_eq_zero_of_transverse (n + 1) 0 F hF.2
  have hz : gram 1 0 ((headInsertCLM n f).adjoint F) = 0 := by
    apply ext_inner_left ℂ
    intro g
    calc
      inner ℂ g (gram 1 0 ((headInsertCLM n f).adjoint F)) =
          inner ℂ (gram 1 0 g) ((headInsertCLM n f).adjoint F) :=
        (gram_inner 1 0 g ((headInsertCLM n f).adjoint F)).symm
      _ = inner ℂ (insert n (gram 1 0 g) f) F :=
        (headInsertCLM n f).adjoint_inner_right (gram 1 0 g) F
      _ = inner ℂ (gram (n + 1) 0 (insert n g f)) F := by
        rw [gram_insert_head]
      _ = inner ℂ (insert n g f) (gram (n + 1) 0 F) :=
        gram_inner (n + 1) 0 (insert n g f) F
      _ = inner ℂ g (0 : RawSector 1) := by
        rw [hbig, inner_zero_right, inner_zero_right]
  constructor
  · intro σ
    have hs : σ = 1 := Subsingleton.elim _ _
    rw [hs, permutation_one]
  · apply (mem_transverseSubmodule_iff_ae 1 _).mpr
    filter_upwards [(gram_eq_zero_iff 1 0 _).mp hz] with k hk
    intro j p
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact hk p

theorem physicalInsert_orthogonal_eq_zero (n : ℕ) (F : Sector (n + 1))
    (hF : ∀ (g : Sector 1) (f : Sector n),
      inner ℂ (physicalInsert n g f) F = 0) : F = 0 := by
  have htail (g : Sector 1) (f : RawSector n) :
      inner ℂ (insert n (g : RawSector 1) f) (F : RawSector (n + 1)) = 0 := by
    let w : Sector n :=
      ⟨(insertCLM n (g : RawSector 1)).adjoint (F : RawSector (n + 1)),
        adjoint_insert_mem_physical n g F F.property⟩
    have hw : w = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      have ht := hF g w
      change inner ℂ (symmetrizer (n + 1) (insert n g w))
        (F : RawSector (n + 1)) = 0 at ht
      rw [inner_symmetrizer_of_symmetric (n + 1) _ _ F.property.1] at ht
      change inner ℂ (w : RawSector n) (w : RawSector n) = 0
      exact ((insertCLM n (g : RawSector 1)).adjoint_inner_right
        (w : RawSector n) (F : RawSector (n + 1))).trans ht
    have hraw : (insertCLM n (g : RawSector 1)).adjoint
        (F : RawSector (n + 1)) = 0 := congrArg Subtype.val hw
    calc
      inner ℂ (insert n (g : RawSector 1) f) (F : RawSector (n + 1)) =
          inner ℂ f ((insertCLM n (g : RawSector 1)).adjoint
            (F : RawSector (n + 1))) :=
        ((insertCLM n (g : RawSector 1)).adjoint_inner_right f
          (F : RawSector (n + 1))).symm
      _ = 0 := by rw [hraw, inner_zero_right]
  apply Subtype.ext
  apply insert_orthogonal_eq_zero n (F : RawSector (n + 1))
  intro g f
  let w : Sector 1 :=
    ⟨(headInsertCLM n f).adjoint (F : RawSector (n + 1)),
      head_adjoint_insert_mem_physical n f F F.property⟩
  have hw : w = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    change inner ℂ (w : RawSector 1) (w : RawSector 1) = 0
    exact ((headInsertCLM n f).adjoint_inner_right
      (w : RawSector 1) (F : RawSector (n + 1))).trans (htail w f)
  have hraw : (headInsertCLM n f).adjoint (F : RawSector (n + 1)) = 0 :=
    congrArg Subtype.val hw
  calc
    inner ℂ (insert n g f) (F : RawSector (n + 1)) =
        inner ℂ g ((headInsertCLM n f).adjoint (F : RawSector (n + 1))) :=
      ((headInsertCLM n f).adjoint_inner_right g
        (F : RawSector (n + 1))).symm
    _ = 0 := by rw [hraw, inner_zero_right]

theorem physicalInsertedProducts_span_dense (n : ℕ) :
    (Submodule.span ℂ
      {F : Sector (n + 1) | ∃ (g : Sector 1) (f : Sector n),
        F = physicalInsert n g f}).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro F hF
  apply physicalInsert_orthogonal_eq_zero n F
  intro g f
  exact hF _ (Submodule.subset_span ⟨g, f, rfl⟩)

theorem createSector_orthogonal_eq_zero (n : ℕ) (F : Sector (n + 1))
    (hF : ∀ (g : Sector 1) (f : Sector n),
      inner ℂ (createSector n g f) F = 0) : F = 0 := by
  apply physicalInsert_orthogonal_eq_zero n F
  intro g f
  have hs : (Real.sqrt (n + 1) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr
      (by positivity : (0 : ℝ) < n + 1)))
  have h := hF g f
  change inner ℂ ((Real.sqrt (n + 1) : ℂ) • physicalInsert n g f) F = 0 at h
  rw [inner_smul_left, starRingEnd_apply] at h
  exact (mul_eq_zero.mp h).resolve_left (star_ne_zero.mpr hs)

def creatorProduct : (n : ℕ) → (Fin n → Sector 1) → Sector n
  | 0, _ => NativePhotonPhysicalVacuum.vacuumSector
  | n + 1, g => createSector n (g 0)
      (creatorProduct n (fun i => g i.succ))

theorem creatorProduct_orthogonal_eq_zero (n : ℕ) :
    ∀ F : Sector n,
      (∀ g : Fin n → Sector 1, inner ℂ (creatorProduct n g) F = 0) → F = 0 := by
  induction n with
  | zero =>
      intro F hF
      have h0 : inner ℂ NativePhotonPhysicalVacuum.vacuumSector F = 0 :=
        hF (fun i => Fin.elim0 i)
      apply ext_inner_left ℂ
      intro f
      obtain ⟨c, rfl⟩ := NativePhotonPhysicalVacuum.zeroSector_eq_smul f
      rw [inner_smul_left, h0, mul_zero, inner_zero_right]
  | succ n ih =>
      intro F hF
      apply createSector_orthogonal_eq_zero n F
      intro g f
      have hw : annihilateSector n g F = 0 := by
        apply ih
        intro t
        have ht : inner ℂ (createSector n g (creatorProduct n t)) F = 0 := by
          simpa only [creatorProduct, Fin.cons_zero, Fin.cons_succ] using
            hF (Fin.cons g t)
        exact (annihilateSector_adjoint n g (creatorProduct n t) F).symm.trans ht
      rw [annihilateSector_adjoint, hw, inner_zero_right]

theorem creatorProducts_span_dense (n : ℕ) :
    (Submodule.span ℂ (Set.range (creatorProduct n))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro F hF
  apply creatorProduct_orthogonal_eq_zero n F
  intro g
  exact hF _ (Submodule.subset_span ⟨g, rfl⟩)

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalProductDensity

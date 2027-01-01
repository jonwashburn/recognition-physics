import Mathlib
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.BondFlux

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

noncomputable section

variable {G V : Type*} [AddCommGroup G] [AddCommGroup V] [Module ℂ V]

def bondSymbol (s : V →ₗ[ℂ] V) (h : G → V →ₗ[ℂ] V) (L : List G) (e : G → ℂ) : V →ₗ[ℂ] V :=
  s - (L.map (fun b => e b • h b)).sum

omit [AddCommGroup G] in
theorem list_linear_sum_apply (h : G → V →ₗ[ℂ] V) (L : List G) (e : G → ℂ) (q : V) :
    (L.map (fun b => e b • h b)).sum q = (L.map (fun b => e b • h b q)).sum := by
  induction L with
  | nil => simp
  | cons b L ih => simp [ih]

omit [AddCommGroup G] in
theorem bondSymbol_apply (s : V →ₗ[ℂ] V) (h : G → V →ₗ[ℂ] V) (L : List G) (e : G → ℂ) (q : V) :
    bondSymbol s h L e q = s q - (L.map (fun b => e b • h b q)).sum := by
  unfold bondSymbol
  rw [LinearMap.sub_apply, list_linear_sum_apply]

theorem bondLaw_planeWave (s : V →ₗ[ℂ] V) (h : G → V →ₗ[ℂ] V) (L : List G) (e : G → ℂ)
    (he : ∀ x y, e (x + y) = e x * e y) (q : V) (x : G) :
    bondLaw (⇑s) (fun b => ⇑(h b)) L (fun y => e y • q) x = e x • bondSymbol s h L e q := by
  rw [bondSymbol_apply]
  unfold bondLaw
  simp only [map_smul, he, mul_smul, smul_sub, List.smul_sum, List.map_map, Function.comp_def]

def dualWave (e : G → ℂ) (ℓ : V →ₗ[ℂ] ℂ) (x : G) : V →+ ℂ := ((e x)⁻¹ • ℓ).toAddMonoidHom

theorem bondDual_dualWave (s : V →ₗ[ℂ] V) (h : G → V →ₗ[ℂ] V) (L : List G) (e : G → ℂ)
    (he : ∀ x y, e (x + y) = e x * e y) (he0 : ∀ x, e x ≠ 0) (ℓ : V →ₗ[ℂ] ℂ) (x : G) (v : V) :
    bondDual (⇑s) (fun b => ⇑(h b)) L (dualWave e ℓ) x v = (e x)⁻¹ * ℓ (bondSymbol s h L e v) := by
  have hinv : ∀ b, (e (x - b))⁻¹ = (e x)⁻¹ * e b := by
    intro b
    have h1 : e x = e (x - b) * e b := by rw [← he, sub_add_cancel]
    rw [h1]
    field_simp [he0 (x - b), he0 b]
  unfold bondDual dualWave
  simp only [LinearMap.toAddMonoidHom_coe, LinearMap.smul_apply, smul_eq_mul, hinv, bondSymbol_apply, map_sub,
    map_list_sum, List.map_map, Function.comp_def, map_smul]
  rw [mul_sub, ← List.sum_map_mul_left]
  congr 1
  congr 1
  exact List.map_congr_left (fun b _ => by ring)

theorem dual_exists [FiniteDimensional ℂ V] (s : V →ₗ[ℂ] V) (h : G → V →ₗ[ℂ] V) (L : List G) (e : G → ℂ)
    (he : ∀ x y, e (x + y) = e x * e y) (he0 : ∀ x, e x ≠ 0) (q : V) (hq : q ≠ 0)
    (hsol : ∀ x, bondLaw (⇑s) (fun b => ⇑(h b)) L (fun y => e y • q) x = 0) :
    ∃ ℓ : V →ₗ[ℂ] ℂ, ℓ ≠ 0 ∧ ∀ x v, bondDual (⇑s) (fun b => ⇑(h b)) L (dualWave e ℓ) x v = 0 := by
  have hT : bondSymbol s h L e q = 0 := by
    have h0 := hsol 0
    rw [bondLaw_planeWave s h L e he] at h0
    exact (smul_eq_zero.mp h0).resolve_left (he0 0)
  have hni : ¬ Function.Injective (bondSymbol s h L e) := by
    intro hinj
    exact hq (hinj (show bondSymbol s h L e q = bondSymbol s h L e 0 by rw [hT, map_zero]))
  have hns : LinearMap.range (bondSymbol s h L e) < ⊤ := by
    rw [lt_top_iff_ne_top, Ne, LinearMap.range_eq_top]
    exact fun hs => hni (LinearMap.injective_iff_surjective.mpr hs)
  obtain ⟨ℓ, hℓ0, hℓ⟩ := Submodule.exists_le_ker_of_lt_top _ hns
  refine ⟨ℓ, hℓ0, fun x v => ?_⟩
  rw [bondDual_dualWave s h L e he he0]
  have hz : ℓ (bondSymbol s h L e v) = 0 := LinearMap.mem_ker.mp (hℓ (LinearMap.mem_range_self _ v))
  rw [hz, mul_zero]

omit [AddCommGroup G] [AddCommGroup V] [Module ℂ V] in
theorem list_sum_map_sub' (L : List G) (f g : G → ℂ) :
    (L.map (fun b => f b - g b)).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

omit [AddCommGroup G] in

theorem two_wave_ward (s : V →ₗ[ℂ] V) (h : G → V →ₗ[ℂ] V) (L : List G) (e e' : G → ℂ) (q : V) (ℓ : V →ₗ[ℂ] ℂ)
    (hq : bondSymbol s h L e q = 0) (hℓ : ∀ v, ℓ (bondSymbol s h L e' v) = 0) :
    (L.map (fun b => (e b - e' b) * ℓ (h b q))).sum = 0 := by
  have h1 := hℓ q
  have h2 : ℓ (bondSymbol s h L e q) = 0 := by rw [hq, map_zero]
  rw [bondSymbol_apply, map_sub, map_list_sum, List.map_map] at h1 h2
  simp only [Function.comp_def, map_smul, smul_eq_mul] at h1 h2
  simp only [sub_mul]
  rw [list_sum_map_sub']
  linear_combination h1 - h2

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

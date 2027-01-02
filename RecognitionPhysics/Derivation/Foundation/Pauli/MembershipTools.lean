import Mathlib

namespace RecognitionPhysics.Derivation.Foundation.NativeFiniteReadAlgebraTools

open Matrix
open scoped BigOperators
noncomputable section

theorem normalized_integer_product_mem {R A : Type*} [Ring R] [Ring A] [Algebra ℂ A]
    (S : Subalgebra ℂ A) (f : R →+* A) (d : ℤ) (B G C : R)
    (hd : d ≠ 0) (he : d • B = G * C) (hG : f G ∈ S) (hC : f C ∈ S) :
    f B ∈ S := by
  have hmap : (d : ℂ) • f B = f G * f C := by
    simpa only [map_zsmul, map_mul, Int.cast_smul_eq_zsmul] using congrArg f he
  have hm := S.mul_mem hG hC
  rw [← hmap] at hm
  have hn : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have hs := S.smul_mem hm (d : ℂ)⁻¹
  simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using hs

theorem integer_list_certificate_mem {R A J : Type*} [Ring R] [Ring A] [Algebra ℂ A]
    (S : Subalgebra ℂ A) (f : R →+* A) (basis : J → R) (terms : List (ℤ × J))
    (denominator : ℤ) (target : R)
    (hbasis : ∀ j, f (basis j) ∈ S) (hden : denominator ≠ 0)
    (hidentity : denominator • target = (terms.map (fun t => t.1 • basis t.2)).sum) :
    f target ∈ S := by
  have hm : (terms.map (fun t => (t.1 : ℂ) • f (basis t.2))).sum ∈ S := by
    apply S.list_sum_mem
    intro a ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    exact S.smul_mem (hbasis t.2) _
  have he : (denominator : ℂ) • f target =
      (terms.map (fun t => (t.1 : ℂ) • f (basis t.2))).sum := by
    simpa only [map_zsmul, map_list_sum, List.map_map, Function.comp_def,
      Int.cast_smul_eq_zsmul] using congrArg f hidentity
  rw [← he] at hm
  have hn : (denominator : ℂ) ≠ 0 := by exact_mod_cast hden
  have hs := S.smul_mem hm (denominator : ℂ)⁻¹
  simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using hs

end
end RecognitionPhysics.Derivation.Foundation.NativeFiniteReadAlgebraTools

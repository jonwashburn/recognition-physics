import Mathlib

namespace RecognitionPhysics.Unification.NativeGaugeCocycleRigidity

variable {G X H : Type*} [Group G] [Group H]

def fixedPointHom (F : G → X → X) (U : G → X → H)
    (hone : ∀ x, U 1 x = 1)
    (hmul : ∀ g h x, U (g*h) x = U g (F h x) * U h x)
    (x : X) (hfixed : ∀ g, F g x = x) : G →* H where
  toFun g := U g x
  map_one' := hone x
  map_mul' g h := by rw [hmul, hfixed]

theorem fixedPointHom_apply (F : G → X → X) (U : G → X → H)
    (hone : ∀ x, U 1 x = 1)
    (hmul : ∀ g h x, U (g*h) x = U g (F h x) * U h x)
    (x : X) (hfixed : ∀ g, F g x = x) (g : G) :
    fixedPointHom F U hone hmul x hfixed g = U g x := rfl

theorem commuting_hom_kills_commutator (f : G →* H)
    (hc : ∀ g h, Commute (f g) (f h)) : commutator G ≤ f.ker := by
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro z ⟨g,h,rfl⟩
  change f ⁅g,h⁆ = 1
  rw [map_commutatorElement]
  exact (hc g h).commutator_eq

theorem perfect_cocycle_trivial (hperfect : commutator G = ⊤)
    (F : G → X → X) (U : G → X → H)
    (hone : ∀ x, U 1 x = 1)
    (hmul : ∀ g h x, U (g*h) x = U g (F h x) * U h x)
    (x : X) (hfixed : ∀ g, F g x = x)
    (hc : ∀ g h, Commute (U g x) (U h x)) (g : G) : U g x = 1 := by
  have hk := commuting_hom_kills_commutator
    (fixedPointHom F U hone hmul x hfixed) hc
  rw [hperfect] at hk
  exact hk (Subgroup.mem_top g)

section Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem diagonal_units_commute (a b : (Matrix I I ℂ)ˣ)
    (ha : ∃ d, (a : Matrix I I ℂ) = Matrix.diagonal d)
    (hb : ∃ d, (b : Matrix I I ℂ) = Matrix.diagonal d) : Commute a b := by
  obtain ⟨d,hd⟩ := ha
  obtain ⟨e,he⟩ := hb
  apply Units.ext
  change (a : Matrix I I ℂ) * b = (b : Matrix I I ℂ) * a
  rw [hd,he]
  simp [Matrix.diagonal_mul_diagonal, mul_comm]

theorem perfect_diagonal_cocycle_trivial (hperfect : commutator G = ⊤)
    (F : G → X → X) (U : G → X → (Matrix I I ℂ)ˣ)
    (hone : ∀ x, U 1 x = 1)
    (hmul : ∀ g h x, U (g*h) x = U g (F h x) * U h x)
    (x : X) (hfixed : ∀ g, F g x = x)
    (hdiag : ∀ g, ∃ d, (U g x : Matrix I I ℂ) = Matrix.diagonal d)
    (g : G) : U g x = 1 := by
  exact perfect_cocycle_trivial hperfect F U hone hmul x hfixed
    (fun a b => diagonal_units_commute (U a x) (U b x) (hdiag a) (hdiag b)) g
end Matrix

end RecognitionPhysics.Unification.NativeGaugeCocycleRigidity

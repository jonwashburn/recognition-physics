import Mathlib

/-!
# Quasi-static Maxwell equations on an oriented mesh

The equations specify compatible fields and sources. The coboundary and Hodge
operations are inputs. The sign of the pointwise energy requires the Hodge
positivity condition in dimension four.
-/

namespace RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC

/-- Oriented k-simplex (abstract id). -/
structure Simplex (α : Type) (k : Nat) where
  id     : α
  orient : Bool

/-- Discrete k-form: value per oriented k-simplex. -/
@[simp] def DForm (α : Type) (k : Nat) := Simplex α k → ℝ

/-- Coboundary operator interface on the mesh. -/
class HasCoboundary (α : Type) where
  d : ∀ {k : Nat}, DForm α k → DForm α (k+1)
  d_zero : ∀ {k}, d (fun (_ : Simplex α k) => 0) = (fun _ => 0)

/-- Hodge star interface (metric/constitutive).
    Exposes linearity, an involution law `⋆⋆ = σ(k) · id`, and a pointwise
    positive-semidefinite (nonnegative) 4D two-form condition `star2_psd`
    (which allows any nonnegative 4D star, including Riemannian `σ k = (-1)^(k*(4-k))`,
    and is incompatible with a nondegenerate 4D Lorentzian `⋆⋆ = -id` involution
    on a nonempty mesh). -/
class HasHodge (α : Type) where
  n : Nat
  star : ∀ {k : Nat}, DForm α k → DForm α (n - k)
  star_add : ∀ {k} (x y : DForm α k), star (fun s => x s + y s) = (fun s => star x s + star y s)
  star_zero : ∀ {k}, star (fun (_ : Simplex α k) => 0) = (fun _ => 0)
  star_smul : ∀ {k} (c : ℝ) (x : DForm α k), star (fun s => c * x s) = (fun s => c * (star x s))
  signature : Nat → ℝ
  star_star : ∀ {k} (h : n - (n - k) = k) (x : DForm α k),
    h ▸ (star (star x)) = (fun s => signature k * x s)
  /-- Positivity is required when the star acts on two-forms in dimension four. -/
  star2_psd : ∀ (h : n - 2 = 2) (x : DForm α 2) (s : Simplex α 2),
    0 ≤ x s * (h ▸ (star x)) s

/-- Sources (charge and current). -/
structure Sources (α : Type) where
  ρ : DForm α 0
  J : DForm α 1

variable {α : Type}

/-- Source equations use the indicated degree equalities in dimension three.
The electric and magnetic fields and fluxes are supplied independently. -/
structure Equations (α : Type) [HasCoboundary α] [inst : HasHodge α] where
  E : DForm α 1
  H : DForm α 1
  B : DForm α 2
  D : DForm α 2
  src : Sources α
  /-- Faraday QS: curl E = 0 (no time-varying B in quasistatic limit) -/
  faraday_qs : HasCoboundary.d E = fun _ => 0
  /-- Ampere QS: d H = star J (requires n-1=2 for form-degree alignment) -/
  ampere_qs  : ∀ (hn : inst.n - 1 = 2),
    HasCoboundary.d H = cast (congrArg (DForm α) hn) (HasHodge.star src.J)
  /-- Gauss E: d D = star rho (requires n-0=3 for form-degree alignment) -/
  gauss_e    : ∀ (hn : inst.n - 0 = 3),
    HasCoboundary.d D = cast (congrArg (DForm α) hn) (HasHodge.star src.ρ)
  /-- Gauss M: div B = 0 (no magnetic monopoles) -/
  gauss_m    : HasCoboundary.d B = fun _ => 0

/-- Pointwise Hodge energy density for 2-forms: ω · (⋆ω) on each 2-simplex.
    Requires n = 4 (spacetime dimension). -/
def energy2 (ω : DForm α 2) [inst : HasHodge α] (h : inst.n - 2 = 2) : DForm α 2 :=
  fun s => ω s * (h ▸ (HasHodge.star (k:=2) ω)) s

/-- The sign follows from the explicit pointwise condition in the Hodge data. -/
theorem energy2_nonneg_pointwise [inst : HasHodge α] (h : inst.n - 2 = 2)
    (ω : DForm α 2) : ∀ s, 0 ≤ energy2 ω h s :=
  HasHodge.star2_psd h ω

/-- PEC boundary descriptor (edges where tangential E vanishes). -/
structure PEC (β : Type) where
  boundary1 : Set (Simplex β 1)

end RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC

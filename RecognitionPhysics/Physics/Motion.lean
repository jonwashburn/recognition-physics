import Mathlib

/-!
# Symmetries of a four-state ledger law

A bond joins a site to one of 24 neighbours. In quaternion coordinates these
displacements are the eight signed basis vectors and the sixteen vectors with
coordinates independently chosen from ±1/2. Each site has a left and a right field.
The two fields use conjugate coefficients for motion along the same bond.

For real parameters `m` and `r`, `law4_sym` transports a solution under
`X ↦ a X b*` when the unit quaternions `a` and `b` permute the bonds by this
map. Every pair of bonds has this property. Conjugation exchanges the fields
in `law4_refl`. The separate theorem `hop_unique` characterizes the coefficient
of a single hop from its equivariance on all triples of bonds. Its real scale
can be zero. The law leaves the two parameters and the physical interpretation
of the quaternion field values unspecified.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RecognitionPhysics.Physics.Motion

open Quaternion

/-! ## The 24 bonds in doubled integer coordinates -/

abbrev V4 := Fin 4 → ℤ

/-- Each doubled debit is a signed axis vector `±2 e_a`. -/
def frameD : List V4 :=
  [![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2],
   ![-2, 0, 0, 0], ![0, -2, 0, 0], ![0, 0, -2, 0], ![0, 0, 0, -2]]

/-- The eight doubled credits have one or three negative coordinates. -/
def frameC : List V4 :=
  [![-1, 1, 1, 1], ![1, -1, 1, 1], ![1, 1, -1, 1], ![1, 1, 1, -1],
   ![1, -1, -1, -1], ![-1, 1, -1, -1], ![-1, -1, 1, -1], ![-1, -1, -1, 1]]

/-- The unit and its reverse `±𝟙`, then the six equal-time cube edges (two minus signs). -/
def frameU : List V4 :=
  [![1, 1, 1, 1], ![-1, -1, -1, -1], ![1, 1, -1, -1], ![-1, -1, 1, 1],
   ![1, -1, 1, -1], ![-1, 1, -1, 1], ![1, -1, -1, 1], ![-1, 1, 1, -1]]

/-- **The 24 bonds of the two-column chart.** -/
def bonds24 : List V4 := frameD ++ frameC ++ frameU

theorem bonds24_length : bonds24.length = 24 := by decide

theorem bonds24_nodup : bonds24.Nodup := by decide

/-- Squared length (doubled coordinates). -/
def nsq (m : V4) : ℤ := m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2

/-- **All 24 have squared length 4 doubled, i.e. length 1 in posting coordinates.** -/
theorem bonds24_norm : ∀ m ∈ bonds24, nsq m = 4 := by decide

/-! ## Doubled integer quaternions -/

/-- Hamilton product of doubled vectors: `hm (2x) (2y) = 4 (x y)` (no division). -/
def hm (x y : V4) : V4 :=
  ![x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3,
    x 0 * y 1 + x 1 * y 0 + x 2 * y 3 - x 3 * y 2,
    x 0 * y 2 - x 1 * y 3 + x 2 * y 0 + x 3 * y 1,
    x 0 * y 3 + x 1 * y 2 - x 2 * y 1 + x 3 * y 0]

/-- The conjugate. -/
def cj (x : V4) : V4 := ![x 0, -x 1, -x 2, -x 3]

/-- Twice a vector. -/
def dbl (z : V4) : V4 := fun i => 2 * z i

/-- The quaternion `1`, doubled. -/
def one2 : V4 := ![2, 0, 0, 0]

set_option maxHeartbeats 3000000 in
/-- All 576 products land in the bond set after rescaling. -/
theorem mul_closed : ∀ x ∈ bonds24, ∀ y ∈ bonds24, ∃ z ∈ bonds24, hm x y = dbl z := by decide

/-- **Closed under conjugation.** -/
theorem conj_closed : ∀ x ∈ bonds24, cj x ∈ bonds24 := by decide

/-- `1` is the debit on account 0: the first entry of the debit frame. -/
theorem one2_debit : frameD.head? = some one2 ∧ one2 ∈ bonds24 := by decide

/-! ## Real quaternion representation -/

noncomputable section

/-- A doubled vector read as a real quaternion: `m ↦ (m₀ + m₁ i + m₂ j + m₃ k)/2`. -/
def toQ (m : V4) : ℍ[ℝ] := QuaternionAlgebra.mk ((m 0 : ℝ) / 2) ((m 1 : ℝ) / 2) ((m 2 : ℝ) / 2) ((m 3 : ℝ) / 2)

theorem toQ_hm (x y : V4) : toQ (hm x y) = (2 : ℝ) • (toQ x * toQ y) := by
  ext <;> simp [toQ, hm, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem toQ_cj (x : V4) : toQ (cj x) = star (toQ x) := by
  ext <;> simp [toQ, cj] <;> ring

theorem toQ_dbl (z : V4) : toQ (dbl z) = (2 : ℝ) • toQ z := by
  ext <;> simp [toQ, dbl] <;> ring

theorem toQ_one2 : toQ one2 = 1 := by
  ext <;> simp [toQ, one2]

theorem toQ_injective : Function.Injective toQ := by
  intro x y h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [toQ] at h0 h1 h2 h3
  have e0 : x 0 = y 0 := by exact_mod_cast (by linarith : (x 0 : ℝ) = y 0)
  have e1 : x 1 = y 1 := by exact_mod_cast (by linarith : (x 1 : ℝ) = y 1)
  have e2 : x 2 = y 2 := by exact_mod_cast (by linarith : (x 2 : ℝ) = y 2)
  have e3 : x 3 = y 3 := by exact_mod_cast (by linarith : (x 3 : ℝ) = y 3)
  funext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3

theorem normSq_toQ (m : V4) : normSq (toQ m) = (nsq m : ℝ) / 4 := by
  rw [normSq_def']
  simp only [toQ, nsq]
  push_cast
  ring

/-- **The 24 bonds as quaternions.** -/
def bondsQ : List ℍ[ℝ] := bonds24.map toQ

theorem bondsQ_length : bondsQ.length = 24 := by
  simp [bondsQ, bonds24_length]

theorem bondsQ_nodup : bondsQ.Nodup := bonds24_nodup.map toQ_injective

theorem mem_bondsQ (a : ℍ[ℝ]) : a ∈ bondsQ ↔ ∃ x ∈ bonds24, toQ x = a := by
  simp [bondsQ]

/-- **In posting coordinates the identity `1` is a bond: the debit on account 0.** -/
theorem one_mem_bondsQ : (1 : ℍ[ℝ]) ∈ bondsQ :=
  (mem_bondsQ 1).2 ⟨one2, one2_debit.2, toQ_one2⟩

theorem bondsQ_mul_mem (a b : ℍ[ℝ]) (ha : a ∈ bondsQ) (hb : b ∈ bondsQ) : a * b ∈ bondsQ := by
  obtain ⟨x, hx, rfl⟩ := (mem_bondsQ a).1 ha
  obtain ⟨y, hy, rfl⟩ := (mem_bondsQ b).1 hb
  obtain ⟨z, hz, hxy⟩ := mul_closed x hx y hy
  have h : (2 : ℝ) • (toQ x * toQ y) = (2 : ℝ) • toQ z := by rw [← toQ_hm, hxy, toQ_dbl]
  have h' : toQ x * toQ y = toQ z := smul_right_injective _ (two_ne_zero) h
  exact (mem_bondsQ _).2 ⟨z, hz, h'.symm⟩

theorem bondsQ_star_mem (a : ℍ[ℝ]) (ha : a ∈ bondsQ) : star a ∈ bondsQ := by
  obtain ⟨x, hx, rfl⟩ := (mem_bondsQ a).1 ha
  exact (mem_bondsQ _).2 ⟨cj x, conj_closed x hx, toQ_cj x⟩

theorem bondsQ_normSq (a : ℍ[ℝ]) (ha : a ∈ bondsQ) : normSq a = 1 := by
  obtain ⟨x, hx, rfl⟩ := (mem_bondsQ a).1 ha
  rw [normSq_toQ, bonds24_norm x hx]
  norm_num

/-- **The conjugate of a bond is its inverse.** -/
theorem bondsQ_star_mul (a : ℍ[ℝ]) (ha : a ∈ bondsQ) : star a * a = 1 := by
  rw [star_mul_self, bondsQ_normSq a ha]
  simp

theorem bondsQ_mul_star (a : ℍ[ℝ]) (ha : a ∈ bondsQ) : a * star a = 1 := by
  rw [self_mul_star, bondsQ_normSq a ha]
  simp

/-! ## Reindexing the bond sum -/

/-- A map that is injective and sends a duplicate-free list into itself permutes it. -/
theorem perm_of_maps {α : Type*} (l : List α) (f : α → α) (hl : l.Nodup) (hf : Function.Injective f)
    (hm : ∀ x ∈ l, f x ∈ l) : (l.map f).Perm l := by
  have hsub : (l.map f).Subperm l := (hl.map hf).subperm (fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact hm x hx)
  exact hsub.perm_of_length_le (by simp)

theorem star_perm : (bondsQ.map (fun b => star b)).Perm bondsQ :=
  perm_of_maps bondsQ _ bondsQ_nodup (fun x y h => by simpa using congrArg star h)
    (fun x hx => bondsQ_star_mem x hx)

/-- Reindexing a sum over the bonds by a permutation of them. -/
theorem sum_reindex {M : Type*} [AddCommMonoid M] (l : List ℍ[ℝ]) (f : ℍ[ℝ] → ℍ[ℝ])
    (hp : (l.map f).Perm l) (F : ℍ[ℝ] → M) : (l.map F).sum = (l.map (fun x => F (f x))).sum := by
  rw [← (hp.map F).sum_eq, List.map_map]
  rfl

/-- **The two-state law** (the bond is the hop): `(D ψ)(X) = Σ_b b · ψ(X + b)`. -/
def Dop (ψ : ℍ[ℝ] → ℍ[ℝ]) (X : ℍ[ℝ]) : ℍ[ℝ] := (bondsQ.map (fun b => b * ψ (X + b))).sum

/-- **Its mirror**: `(D' ψ)(X) = Σ_b b* · ψ(X + b)`. -/
def DopM (ψ : ℍ[ℝ] → ℍ[ℝ]) (X : ℍ[ℝ]) : ℍ[ℝ] := (bondsQ.map (fun b => star b * ψ (X + b))).sum

/-! ## The scalar operator and the four-state law on `ℍ[ℝ]` -/

/-- `(W u)(X) = Σ_b (u(X) − u(X + b))`. -/
def Wop (u : ℍ[ℝ] → ℍ[ℝ]) (X : ℍ[ℝ]) : ℍ[ℝ] := (bondsQ.map (fun c => u X - u (X + c))).sum

/-- **The four-state law** (real `m`, `r`; signs both `+`). -/
def Law4 (m r : ℝ) (ψL ψR : ℍ[ℝ] → ℍ[ℝ]) : Prop :=
  ∀ X, Dop ψL X + ((m : ℍ[ℝ]) * ψR X + (r : ℍ[ℝ]) * Wop ψR X) = 0 ∧
    DopM ψR X + ((m : ℍ[ℝ]) * ψL X + (r : ℍ[ℝ]) * Wop ψL X) = 0

/-! ## Two-sided maps and the reflection -/

theorem twosided_perm (a b : ℍ[ℝ]) (ha : a ∈ bondsQ) (hb : b ∈ bondsQ) :
    (bondsQ.map (fun c => a * c * star b)).Perm bondsQ := by
  refine perm_of_maps bondsQ _ bondsQ_nodup (fun x y h => ?_)
    (fun x hx => bondsQ_mul_mem _ _ (bondsQ_mul_mem a x ha hx) (bondsQ_star_mem b hb))
  have h' : star a * (a * x * star b) * b = star a * (a * y * star b) * b := by rw [h]
  have e : ∀ z : ℍ[ℝ], star a * (a * z * star b) * b = (star a * a) * z * (star b * b) := by
    intro z
    noncomm_ring
  rw [e, e, bondsQ_star_mul a ha, bondsQ_star_mul b hb, one_mul, one_mul, mul_one, mul_one] at h'
  exact h'

theorem cancel_two (a b c : ℍ[ℝ]) (ha : star a * a = 1) (hb : star b * b = 1) :
    star a * (a * c * star b) * b = c := by
  have e : star a * (a * c * star b) * b = (star a * a) * c * (star b * b) := by noncomm_ring
  rw [e, ha, hb, one_mul, mul_one]

/-- **`D (b ψ ∘ T⁻¹) = a · (D ψ) ∘ T⁻¹`**, `T X = a X b*`. -/
theorem sym_D (a b : ℍ[ℝ]) (ha : star a * a = 1) (hb : star b * b = 1)
    (hp : (bondsQ.map (fun c => a * c * star b)).Perm bondsQ) (ψ : ℍ[ℝ] → ℍ[ℝ]) (Y : ℍ[ℝ]) :
    Dop (fun Z => b * ψ (star a * Z * b)) Y = a * Dop ψ (star a * Y * b) := by
  simp only [Dop]
  rw [sum_reindex bondsQ (fun c => a * c * star b) hp (fun c => c * (b * ψ (star a * (Y + c) * b))),
    ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro c _
  have e1 : star a * (Y + a * c * star b) * b = star a * Y * b + c := by
    rw [mul_add, add_mul, cancel_two a b c ha hb]
  have e2 : a * c * star b * (b * ψ (star a * Y * b + c)) = a * c * (star b * b) * ψ (star a * Y * b + c) := by
    noncomm_ring
  rw [e1, e2, hb, mul_one, mul_assoc]

/-- **`D' (a ψ ∘ T⁻¹) = b · (D' ψ) ∘ T⁻¹`.** -/
theorem sym_DM (a b : ℍ[ℝ]) (ha : star a * a = 1) (hb : star b * b = 1)
    (hp : (bondsQ.map (fun c => a * c * star b)).Perm bondsQ) (ψ : ℍ[ℝ] → ℍ[ℝ]) (Y : ℍ[ℝ]) :
    DopM (fun Z => a * ψ (star a * Z * b)) Y = b * DopM ψ (star a * Y * b) := by
  simp only [DopM]
  rw [sum_reindex bondsQ (fun c => a * c * star b) hp (fun c => star c * (a * ψ (star a * (Y + c) * b))),
    ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro c _
  have e1 : star a * (Y + a * c * star b) * b = star a * Y * b + c := by
    rw [mul_add, add_mul, cancel_two a b c ha hb]
  have e2 : star (a * c * star b) * (a * ψ (star a * Y * b + c)) =
      b * star c * (star a * a) * ψ (star a * Y * b + c) := by
    rw [star_mul, star_mul, star_star]
    noncomm_ring
  rw [e1, e2, ha, mul_one, mul_assoc]

/-- `W` commutes with `T` and with a constant left factor. -/
theorem sym_W (a b N : ℍ[ℝ]) (ha : star a * a = 1) (hb : star b * b = 1)
    (hp : (bondsQ.map (fun c => a * c * star b)).Perm bondsQ) (u : ℍ[ℝ] → ℍ[ℝ]) (Y : ℍ[ℝ]) :
    Wop (fun Z => N * u (star a * Z * b)) Y = N * Wop u (star a * Y * b) := by
  simp only [Wop]
  rw [sum_reindex bondsQ (fun c => a * c * star b) hp
      (fun c => N * u (star a * Y * b) - N * u (star a * (Y + c) * b)), ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro c _
  rw [mul_add, add_mul, cancel_two a b c ha hb, mul_sub]

/-- **The reflection swaps `D` and `D'`.** -/
theorem refl_D (ψ : ℍ[ℝ] → ℍ[ℝ]) (Y : ℍ[ℝ]) : Dop (fun Z => ψ (star Z)) Y = DopM ψ (star Y) := by
  simp only [Dop, DopM]
  rw [sum_reindex bondsQ (fun c => star c) star_perm (fun c => c * ψ (star (Y + c)))]
  congr 1
  apply List.map_congr_left
  intro c _
  rw [star_add, star_star]

theorem refl_DM (ψ : ℍ[ℝ] → ℍ[ℝ]) (Y : ℍ[ℝ]) : DopM (fun Z => ψ (star Z)) Y = Dop ψ (star Y) := by
  simp only [Dop, DopM]
  rw [sum_reindex bondsQ (fun c => star c) star_perm (fun c => star c * ψ (star (Y + c)))]
  congr 1
  apply List.map_congr_left
  intro c _
  rw [star_add, star_star]

theorem refl_W (u : ℍ[ℝ] → ℍ[ℝ]) (Y : ℍ[ℝ]) : Wop (fun Z => u (star Z)) Y = Wop u (star Y) := by
  simp only [Wop]
  rw [sum_reindex bondsQ (fun c => star c) star_perm (fun c => u (star Y) - u (star (Y + c)))]
  congr 1
  apply List.map_congr_left
  intro c _
  rw [star_add, star_star]

set_option maxHeartbeats 400000 in
theorem factor_left (a A B C : ℍ[ℝ]) (m r : ℝ) :
    a * A + ((m : ℍ[ℝ]) * (a * B) + (r : ℍ[ℝ]) * (a * C)) = a * (A + ((m : ℍ[ℝ]) * B + (r : ℍ[ℝ]) * C)) := by
  ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

/-- **`(ψ_L, ψ_R) ↦ (b ψ_L ∘ T⁻¹, a ψ_R ∘ T⁻¹)` carries the four-state law to itself.** -/
theorem law4_sym (m r : ℝ) (a b : ℍ[ℝ]) (ha : star a * a = 1) (hb : star b * b = 1)
    (hp : (bondsQ.map (fun c => a * c * star b)).Perm bondsQ) (ψL ψR : ℍ[ℝ] → ℍ[ℝ]) (h : Law4 m r ψL ψR) :
    Law4 m r (fun Z => b * ψL (star a * Z * b)) (fun Z => a * ψR (star a * Z * b)) := by
  intro Y
  obtain ⟨h1, h2⟩ := h (star a * Y * b)
  constructor
  · rw [sym_D a b ha hb hp, sym_W a b a ha hb hp]
    show a * Dop ψL (star a * Y * b) + ((m : ℍ[ℝ]) * (a * ψR (star a * Y * b)) +
      (r : ℍ[ℝ]) * (a * Wop ψR (star a * Y * b))) = 0
    rw [factor_left, h1, mul_zero]
  · rw [sym_DM a b ha hb hp, sym_W a b b ha hb hp]
    show b * DopM ψR (star a * Y * b) + ((m : ℍ[ℝ]) * (b * ψL (star a * Y * b)) +
      (r : ℍ[ℝ]) * (b * Wop ψL (star a * Y * b))) = 0
    rw [factor_left, h2, mul_zero]

/-- Conjugation preserves the four-state law when the two fields exchange roles. -/
theorem law4_refl (m r : ℝ) (ψL ψR : ℍ[ℝ] → ℍ[ℝ]) (h : Law4 m r ψL ψR) :
    Law4 m r (fun Z => ψR (star Z)) (fun Z => ψL (star Z)) := by
  intro Y
  obtain ⟨h1, h2⟩ := h (star Y)
  constructor
  · rw [refl_D, refl_W]
    exact h2
  · rw [refl_DM, refl_W]
    exact h1

/-- Any two bonds supply the unit and permutation hypotheses of `law4_sym`. -/
theorem law4_sym_bonds (m r : ℝ) (a b : ℍ[ℝ]) (ha : a ∈ bondsQ) (hb : b ∈ bondsQ) (ψL ψR : ℍ[ℝ] → ℍ[ℝ])
    (h : Law4 m r ψL ψR) :
    Law4 m r (fun Z => b * ψL (star a * Z * b)) (fun Z => a * ψR (star a * Z * b)) :=
  law4_sym m r a b (bondsQ_star_mul a ha) (bondsQ_star_mul b hb) (twosided_perm a b ha hb) ψL ψR h

/-! ## Equivariance determines the hop up to a real factor -/

/-- The equivariance condition (`ψ ↦ b ψ`, factor `a`). -/
def HopEquivariant (h : ℍ[ℝ] → ℍ[ℝ]) : Prop :=
  ∀ a ∈ bondsQ, ∀ b ∈ bondsQ, ∀ c ∈ bondsQ, h (a * c * star b) * b = a * h c

theorem iQ_mem : toQ ![0, 2, 0, 0] ∈ bondsQ := (mem_bondsQ _).2 ⟨![0, 2, 0, 0], by decide, rfl⟩

theorem jQ_mem : toQ ![0, 0, 2, 0] ∈ bondsQ := (mem_bondsQ _).2 ⟨![0, 0, 2, 0], by decide, rfl⟩

/-- **A quaternion commuting with `i` and `j` is real.** -/
theorem commutes_ij_real (q : ℍ[ℝ]) (hi : q * toQ ![0, 2, 0, 0] = toQ ![0, 2, 0, 0] * q)
    (hj : q * toQ ![0, 0, 2, 0] = toQ ![0, 0, 2, 0] * q) : q = ((q.re : ℝ) : ℍ[ℝ]) := by
  have i3 := congrArg QuaternionAlgebra.imJ hi
  have i4 := congrArg QuaternionAlgebra.imK hi
  have j2 := congrArg QuaternionAlgebra.imK hj
  simp [toQ, Quaternion.imJ_mul, Quaternion.imK_mul] at i3 i4 j2
  ext
  · simp
  · simp
    linarith
  · simp
    linarith
  · simp
    linarith

theorem one_conj (a : ℍ[ℝ]) (ha : a ∈ bondsQ) : a * 1 * star a = 1 := by
  rw [mul_one, bondsQ_mul_star a ha]

/-- A hop is equivariant exactly when it scales every bond by the same real number.
Its values away from the 24 bonds are unrestricted. -/
theorem hop_unique (h : ℍ[ℝ] → ℍ[ℝ]) :
    HopEquivariant h ↔ ∃ l : ℝ, ∀ c ∈ bondsQ, h c = (l : ℍ[ℝ]) * c := by
  constructor
  · intro H
    have hcomm : ∀ a ∈ bondsQ, h 1 * a = a * h 1 := by
      intro a ha
      have := H a ha a ha 1 one_mem_bondsQ
      rwa [one_conj a ha] at this
    have hreal := commutes_ij_real (h 1) (hcomm _ iQ_mem) (hcomm _ jQ_mem)
    refine ⟨(h 1).re, fun c hc => ?_⟩
    have := H c hc 1 one_mem_bondsQ 1 one_mem_bondsQ
    rw [mul_one, star_one, mul_one, mul_one] at this
    rw [this, hreal, Quaternion.coe_commutes]
    simp
  · rintro ⟨l, hl⟩ a ha b hb c hc
    rw [hl _ (bondsQ_mul_mem _ _ (bondsQ_mul_mem a c ha hc) (bondsQ_star_mem b hb)), hl c hc]
    have e : (l : ℍ[ℝ]) * (a * c * star b) * b = (l : ℍ[ℝ]) * (a * c) * (star b * b) := by noncomm_ring
    rw [e, bondsQ_star_mul b hb, mul_one, ← mul_assoc, ← mul_assoc, Quaternion.coe_commutes]

end

end RecognitionPhysics.Physics.Motion

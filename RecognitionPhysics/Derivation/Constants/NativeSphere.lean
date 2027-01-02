import RecognitionPhysics.Derivation.Constants.ExitBalance

/-!
# The origin and first shell of the native radius-two ball

These counts use exactly the three-coordinate distance of the public kernel.
The second shell need not be transitive under signed permutations.
-/

namespace RecognitionPhysics.Derivation.Constants.NativeSphere
noncomputable section
open AlphaGenesis.FiniteBalanceKernel

abbrev Point := Fin 3 → ℤ

abbrev Site := {p : Point // l1Distance p (0 : Point) ≤ 2}

def origin : Site := ⟨0, by simp [l1Distance]⟩

def sites : Fintype Site := by
  have bound (p : Site) (k : Fin 3) : Int.natAbs (p.val k) ≤ 2 := by
    have h := p.property
    simp [l1Distance] at h
    exact (Finset.single_le_sum (f := fun i => Int.natAbs (p.val i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans h
  let enc : Site → (Fin 3 → Fin 5) :=
    fun p k => ⟨(p.val k + 2).toNat, by have := bound p k; omega⟩
  refine Fintype.ofInjective enc ?_
  intro p q he
  ext k
  have h := congrArg Fin.val (congrFun he k)
  dsimp [enc] at h
  have hp := bound p k
  have hq := bound q k
  omega

attribute [local instance] sites

def directions : Finset Point :=
  {![1,0,0], ![-1,0,0], ![0,1,0], ![0,-1,0], ![0,0,1], ![0,0,-1]}

theorem directions_six : directions.card = 6 := by decide

theorem adjacent (p q : Point) : l1Distance p q = 1 ↔ q - p ∈ directions := by
  simp [directions, funext_iff, Fin.forall_fin_succ, l1Distance, Fin.sum_univ_three]
  omega

def shell (p : Site) : Finset Site :=
  Finset.univ.filter (fun q => l1Distance p.val q.val = 1)

theorem mem (p q : Site) : q ∈ shell p ↔ l1Distance p.val q.val = 1 := by
  simp [shell]

theorem symmetric (p q : Point) : l1Distance p q = l1Distance q p := by
  apply Finset.sum_congr rfl
  intro i _
  omega

theorem inner_six (p : Site) (hp : l1Distance p.val (0 : Point) ≤ 1) : (shell p).card = 6 := by
  let f : Site ↪ Point := ⟨fun q => q.val - p.val, fun _ _ h => Subtype.ext (sub_left_inj.mp h)⟩
  have e : (shell p).map f = directions := by
    ext u
    rw [Finset.mem_map]
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact (adjacent _ _).mp ((mem p q).mp hq)
    · intro hu
      have h : l1Distance p.val (u + p.val) = 1 :=
        (adjacent _ _).mpr (by rwa [add_sub_cancel_right])
      have ht : l1Distance (u + p.val) (0 : Point) ≤ 2 := by
        simp [l1Distance, Fin.sum_univ_three] at hp h ⊢
        omega
      exact ⟨⟨u + p.val, ht⟩, (mem _ _).mpr h, add_sub_cancel_right _ _⟩
  rw [← Finset.card_map (f := f), e, directions_six]

theorem shell_one : (shell origin).card = 6 := inner_six origin (by simp [origin, l1Distance])

theorem origin_away : origin ∉ shell origin := by
  simp [mem, l1Distance]

theorem shell_five (e : Site) (he : e ∈ shell origin) :
    origin ∈ shell e ∧ ((shell e).erase origin).card = 5 := by
  have h : l1Distance e.val (0 : Point) = 1 := (symmetric _ _).trans ((mem _ _).mp he)
  have hm : origin ∈ shell e := (mem _ _).mpr h
  exact ⟨hm, by rw [Finset.card_erase_of_mem hm, inner_six e h.le]⟩

theorem no_triangle (e q : Site) (he : e ∈ shell origin) (hq : q ∈ shell e) :
    q ∉ shell origin := by
  intro h
  simp [mem, origin, l1Distance, Fin.sum_univ_three] at h he hq
  omega

def links (p q : Site) : ℝ := if l1Distance p.val q.val = 1 then 1 else 0

theorem native : NativeL1CarrierAdjacencySpec links := ⟨2, Equiv.refl Site, fun _ _ => rfl⟩

theorem total (f : Site → ℝ) (p : Site) :
    ∑ q, links p q * f q = ∑ q ∈ shell p, f q := by
  simp [links, shell, Finset.sum_filter]

def profile (x y : ℝ) (q : Site) : ℝ :=
  if q = origin then 1 else if q ∈ shell origin then x else y

theorem on_first (x y : ℝ) (e : Site) (he : e ∈ shell origin) : profile x y e = x := by
  have h : e ≠ origin := fun eq => origin_away (eq ▸ he)
  simp [profile, he, h]

theorem at_center (x y : ℝ) : ∑ q, links origin q * profile x y q = 6 * x := by
  rw [total, Finset.sum_congr (s₂ := shell origin) (g := fun _ => x)
    rfl (fun e he => on_first x y e he)]
  simp [shell_one]

theorem at_neighbor (x y : ℝ) (e : Site) (he : e ∈ shell origin) :
    ∑ q, links e q * profile x y q = 5 * y + 1 := by
  obtain ⟨hm,hc⟩ := shell_five e he
  rw [total, ← Finset.sum_erase_add _ _ hm]
  have hs : (∑ q ∈ (shell e).erase origin, profile x y q) =
      ∑ _q ∈ (shell e).erase origin, y := by
    refine Finset.sum_congr rfl ?_
    intro q h
    obtain ⟨hn,hq⟩ := Finset.mem_erase.mp h
    simp [profile, hn, no_triangle e q he hq]
  rw [hs, Finset.sum_const, hc]
  simp [profile]

def realizing (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : Data (S := Site) := by
  have hf (q : Site) : 0 < profile x y q := by
    unfold profile
    split_ifs <;> positivity
  have ha (p q : Site) : 0 ≤ links p q := by
    unfold links
    split <;> norm_num
  exact {
    adj := links
    g := profile x y
    w := fun p => profile x y p * (profile x y p + ∑ q, links p q * profile x y q)
    adj_nonneg := ha
    adj_symm := fun p q => by unfold links; rw [symmetric p.val q.val]
    adj_diag_zero := fun p => by simp [links, l1Distance]
    w_pos := fun p => mul_pos (hf p) (add_pos_of_pos_of_nonneg (hf p)
      (Finset.sum_nonneg (fun q _ => mul_nonneg (ha p q) (hf q).le)))
    g_pos := hf
    balance := fun _ => rfl }

end
end RecognitionPhysics.Derivation.Constants.NativeSphere

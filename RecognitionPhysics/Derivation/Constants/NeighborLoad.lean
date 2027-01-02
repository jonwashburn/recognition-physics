import RecognitionPhysics.Derivation.Constants.EdgeLoad

/-!
# Weights and the two neighborhoods of the lattice ball

Normalize every balancing factor by the central factor. A point
at distance two has all its neighbors at distance one.
-/

namespace RecognitionPhysics.Derivation.Constants.NeighborLoad
noncomputable section
open AlphaGenesis.FiniteBalanceKernel AlphaGenesis.AlphaFiniteBalanceBridgeProbe
open NativeSphere
attribute [local instance] sites

def level (d : Data (S := Site)) (q : Site) : ℝ := d.g q / d.g origin

def near (d : Data (S := Site)) (q : Site) : ℝ :=
  ∑ j ∈ shell q, level d j

variable (d : Data (S := Site))

theorem level_pos (q : Site) : 0 < level d q := div_pos (d.g_pos q) (d.g_pos _)

theorem at_origin : level d origin = 1 := div_self (d.g_pos _).ne'

theorem two_steps {e q : Site} (he : e ∈ shell origin)
    (hq : q ∈ (shell e).erase origin) : l1Distance q.val (0 : Point) = 2 := by
  obtain ⟨h,hm⟩ := Finset.mem_erase.mp hq
  have hn := no_triangle e q he hm
  have hz : l1Distance q.val (0 : Point) ≠ 0 := by
    intro h0
    apply h
    ext i
    simp [l1Distance, Fin.sum_univ_three] at h0
    change q.val i = 0
    fin_cases i <;> simp only [Fin.reduceFinMk] <;> omega
  have hs := q.property
  have hd : l1Distance q.val (0 : Point) ≠ 1 := by
    intro h1
    apply hn
    rw [mem, symmetric]
    exact h1
  omega

theorem return_subset {q : Site} (hq : l1Distance q.val (0 : Point) = 2) :
    shell q ⊆ shell origin := by
  intro p hp
  have hu := p.property
  simp [mem, origin, l1Distance, Fin.sum_univ_three] at hp hu hq ⊢
  omega

theorem smaller {q : Site} (hq : l1Distance q.val (0 : Point) = 2) :
    near d q ≤ near d origin :=
  Finset.sum_le_sum_of_subset_of_nonneg (return_subset hq)
    (fun i _ _ => (level_pos d i).le)

theorem residual :
    1 - vacuumExitRate d origin = d.g origin ^ 2 / d.w origin := by
  letI : Nonempty Site := ⟨origin⟩
  rw [vacuumExitRate_eq_balanceHold, sub_sub_cancel]

theorem ratio (ha : d.adj = links) (q : Site) :
    d.w q / d.w origin = (1 - vacuumExitRate d origin) *
      level d q * (level d q + near d q) := by
  have hg := d.g_pos origin
  have hw := d.w_pos origin
  have h := d.balance q
  rw [ha, total] at h
  rw [residual, ← h]
  unfold near level
  rw [← Finset.sum_div]
  field_simp

theorem center (ha : d.adj = links) :
    (1 - vacuumExitRate d origin) * near d origin = vacuumExitRate d origin := by
  have h := ratio d ha origin
  rw [div_self (d.w_pos _).ne', at_origin] at h
  linarith

theorem sum_beyond (e : Site) (he : e ∈ shell origin) :
    near d e = 1 + ∑ q ∈ (shell e).erase origin, level d q := by
  unfold near
  rw [← Finset.sum_erase_add _ _ (shell_five e he).1, at_origin, add_comm]

theorem large :
    ∃ e ∈ shell origin, near d origin ≤ 6 * level d e := by
  obtain ⟨e,he,hm⟩ := Finset.exists_max_image (shell origin) (level d)
    (Finset.card_pos.mp (by rw [shell_one]; decide))
  refine ⟨e, he, ?_⟩
  unfold near
  apply le_trans (Finset.sum_le_sum (g := fun _ => level d e) hm)
  simp [shell_one]

theorem small (e : Site) (he : e ∈ shell origin) :
    ∃ q ∈ (shell e).erase origin,
      5 * level d q ≤ ∑ p ∈ (shell e).erase origin, level d p := by
  obtain ⟨q,hq,hm⟩ := Finset.exists_min_image ((shell e).erase origin) (level d)
    (Finset.card_pos.mp (by rw [(shell_five e he).2]; decide))
  refine ⟨q, hq, ?_⟩
  apply le_trans _ (Finset.sum_le_sum (f := fun _ => level d q) hm)
  simp [(shell_five e he).2]

end
end RecognitionPhysics.Derivation.Constants.NeighborLoad


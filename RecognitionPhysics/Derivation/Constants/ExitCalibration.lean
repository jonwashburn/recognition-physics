import RecognitionPhysics.Derivation.Constants.NativeSphere

/-!
# Exit calibration on the native nearest-neighbor ball

All six central edges are isotropic with the same weight ratio.
The remaining weights may vary. Once the entire weight function is
specified this construction does not give a second solution for those data.
-/

namespace RecognitionPhysics.Derivation.Constants.ExitCalibration
noncomputable section
open AlphaGenesis.FiniteBalanceKernel AlphaGenesis.AlphaFiniteBalanceBridgeProbe
open AlphaGenesis.AlphaCorrectionCorrespondenceProbe
open NativeSphere ExitBalance LoopRateCalibration ExternalAnchors
attribute [local instance] sites

def AtRate (d : Data (S := Site)) (r : ℝ) : Prop :=
  d.adj = links ∧ vacuumExitRate d origin = r ∧
    ∀ e ∈ shell origin, d.w origin = phi * d.w e ∧ transition d origin e = r / 6

theorem necessary (d : Data (S := Site)) (r : ℝ) (h : AtRate d r) :
    0 < r ∧ r < 1 ∧ 0 < required r := by
  obtain ⟨ha,hr,hfirst⟩ := h
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < (shell origin).card by rw [shell_one]; decide)
  obtain ⟨hw,hi⟩ := hfirst e he
  rw [← hr] at hi ⊢
  have hed : d.adj origin e = 1 := by simp [ha, links, (mem _ _).mp he]
  obtain ⟨hl,hu⟩ := unit_exit d origin e hed hi
  refine ⟨hl, hu, ?_⟩
  rw [← beyond_eq d origin e hed hw hi]
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < ((shell e).erase origin).card by rw [(shell_five e he).2]; decide)
  obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hq
  exact outward_positive d origin e ⟨q, hn, by simp [ha, links, (mem _ _).mp hm]⟩

theorem sufficient (r : ℝ) (hr : 0 < r) (hu : r < 1) (ht : 0 < required r) :
    ∃ d : Data (S := Site), AtRate d r := by
  let x := r / (6 * (1 - r))
  let y := required r / 5
  have hg := sub_pos.mpr hu
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  let d := realizing x y hx hy
  have ho : profile x y origin = 1 := by simp [profile]
  have hw : d.w origin = 1 / (1 - r) := by
    change profile x y origin * (profile x y origin + ∑ q, links origin q * profile x y q) = _
    rw [at_center, ho]
    unfold x
    field_simp
    ring
  refine ⟨d, rfl, ?_, ?_⟩
  · letI : Nonempty Site := ⟨origin⟩
    rw [vacuumExitRate_eq_balanceHold, hw]
    change 1 - profile x y origin ^ 2 / _ = _
    rw [ho]
    field_simp
    ring
  · intro e he
    have hed : d.adj origin e = 1 := by change links origin e = _; simp [links, (mem _ _).mp he]
    constructor
    · rw [hw]
      change _ = phi * (profile x y e * (profile x y e + ∑ q, links e q * profile x y q))
      rw [at_neighbor x y e he, on_first x y e he]
      have hh : x + (5 * y + 1) = 6 / (phi * r) := by unfold x y required; ring
      rw [hh]
      have hp := phi_pos
      unfold x
      field_simp
    · rw [forward d origin e hed, hw]
      change profile x y origin * profile x y e / _ = _
      rw [ho, on_first x y e he]
      unfold x
      field_simp

theorem attainable_iff (r : ℝ) :
    (∃ d : Data (S := Site), NativeL1CarrierAdjacencySpec d.adj ∧ AtRate d r) ↔
      0 < r ∧ r < 1 ∧ 0 < required r := by
  constructor
  · rintro ⟨d, _, h⟩
    exact necessary d r h
  · rintro ⟨hr, hu, ht⟩
    obtain ⟨d, h⟩ := sufficient r hr hu ht
    exact ⟨d, by rw [h.1]; exact NativeSphere.native, h⟩

theorem fit_load {r : ℝ} (hr : 0 ≤ r) (hf : Fits r) :
    2.005643 < required r ∧ required r < 2.005645 := by
  obtain ⟨hl,hu⟩ := fit_requires hr hf
  obtain ⟨pl,pu⟩ := PhiLadder.phi_bracket_tight
  constructor
  · apply lt_trans _ (required_decreases (by linarith) hu (by norm_num))
    unfold required
    have hx := div_lt_div_of_pos_left (by norm_num : (0:ℝ) < 6)
      (mul_pos phi_pos (by norm_num : (0:ℝ) < 0.879140472))
      (mul_lt_mul_of_pos_right pu (by norm_num))
    norm_num at hx ⊢
    linarith
  · apply lt_trans (required_decreases (by norm_num) hl (by linarith))
    unfold required
    have hx := div_lt_div_of_pos_left (by norm_num : (0:ℝ) < 6)
      (by norm_num : (0:ℝ) < 1.6180339887498948 * 0.879140408)
      (mul_lt_mul_of_pos_right pl (by norm_num))
    norm_num at hx ⊢
    linarith

theorem first_shell_test {S : Type*} [Fintype S] [DecidableEq S]
    (d : Data (S := S)) (v e : S) (he : d.adj v e = 1)
    (hw : d.w v = phi * d.w e)
    (hi : transition d v e = vacuumExitRate d v / 6)
    (hf : Fits (vacuumExitRate d v)) :
    2.005643 < beyond d v e ∧ beyond d v e < 2.005645 := by
  rw [beyond_eq d v e he hw hi]
  exact fit_load (unit_exit d v e he hi).1.le hf

theorem fit_available {r : ℝ} (hr : 0 ≤ r) (hf : Fits r) :
    ∃ d : Data (S := Site), AtRate d r := by
  obtain ⟨hl,hu⟩ := fit_requires hr hf
  exact sufficient r (by linarith) (by linarith) (by linarith [(fit_load hr hf).1])

theorem fit_and_miss :
    (∃ d : Data (S := Site), AtRate d (vacuumExitRate d origin) ∧
      loopDressedLatticeInverse (vacuumExitRate d origin) = alpha_inv_CODATA) ∧
    (∃ d : Data (S := Site), AtRate d (vacuumExitRate d origin) ∧
      ¬ Fits (vacuumExitRate d origin)) := by
  obtain ⟨r,hl,hu,h⟩ := measured_root
  have ht := (h r (by linarith)).mpr rfl
  have hf : Fits r := (fits_iff r).mpr (by rw [ht]; norm_num [alpha_inv_CODATA])
  have hr : 0 ≤ r := by linarith
  constructor
  · obtain ⟨d,hd⟩ := fit_available hr hf
    exact ⟨d, by rw [hd.2.1]; exact hd, by rw [hd.2.1,ht]⟩
  · have hp : 0 < required (1 / 2) :=
      lt_trans (by linarith [(fit_load hr hf).1])
        (required_decreases (by norm_num) (by linarith : (1:ℝ) / 2 < r) (by linarith))
    obtain ⟨d,hd⟩ := sufficient _ (by norm_num) (by norm_num) hp
    refine ⟨d, by rw [hd.2.1]; exact hd, ?_⟩
    rw [hd.2.1]
    intro hfit
    linarith [(fit_requires (by norm_num) hfit).1]

end
end RecognitionPhysics.Derivation.Constants.ExitCalibration

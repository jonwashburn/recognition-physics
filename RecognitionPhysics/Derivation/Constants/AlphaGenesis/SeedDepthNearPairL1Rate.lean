import Mathlib
import RecognitionPhysics.Derivation.Constants.AlphaGenesis.SeedDepthNearPairRate

namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.SeedDepthNearPairL1Rate

open RecognitionPhysics.Derivation.Constants.AlphaGenesis.SeedSeam
open RecognitionPhysics.Derivation.Constants.AlphaGenesis.SeedDepthNearPairRate

private theorem map_sum_le_of_forall_mem {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp))
      (ih fun x hx => h x (by simp [hx]))

private theorem sum_map_const_mul (l : List ℕ) (c : ℕ) :
    (l.map (fun n => c * n)).sum = c * l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem seedDepth_near_pair_l1_rate {step : Edge → Edge → Prop}
    (hsymm : ∀ e ∈ edgeList, ∀ f ∈ edgeList, step e f → step f e)
    {eps : ℕ} {d₁ d₂ δ₁ δ₂ : Edge → ℕ}
    (hd₁ : IsSeedDepthNear step eps d₁)
    (hd₂ : IsSeedDepthNear step eps d₂)
    (hδ₁ : IsSeedDepth step δ₁)
    (hδ₂ : IsSeedDepth step δ₂) :
    (edgeList.map (fun e => Nat.dist (d₁ e) (d₂ e))).sum ≤
      eps * (edgeList.map δ₁).sum := by
  have hpt := seedDepth_near_pair_rate hsymm hd₁ hd₂ hδ₁ hδ₂
  have hmap :
      (edgeList.map (fun e => Nat.dist (d₁ e) (d₂ e))).sum ≤
        (edgeList.map (fun e => eps * δ₁ e)).sum :=
    map_sum_le_of_forall_mem edgeList _ _ hpt
  have hrewrite :
      edgeList.map (fun e => eps * δ₁ e) =
        (edgeList.map δ₁).map (fun n => eps * n) := by
    simp [List.map_map, Function.comp]
  have hfactor :
      (edgeList.map (fun e => eps * δ₁ e)).sum = eps * (edgeList.map δ₁).sum := by
    rw [hrewrite, sum_map_const_mul]
  calc
    (edgeList.map (fun e => Nat.dist (d₁ e) (d₂ e))).sum
        ≤ (edgeList.map (fun e => eps * δ₁ e)).sum := hmap
    _ = eps * (edgeList.map δ₁).sum := hfactor

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.SeedDepthNearPairL1Rate

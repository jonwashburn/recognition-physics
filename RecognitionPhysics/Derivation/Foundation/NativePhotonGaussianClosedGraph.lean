import RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianEmbedding
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Sequences

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianClosedGraph

open MeasureTheory Filter NativePhotonPhysicalField NativePhotonGaussianEmbedding
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.GaussianExponentialKernel
open scoped Topology

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

section Multiplication

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def multiplicationGraph (w : ℝ → ℂ) : Submodule ℂ (Lp E 2 standardGaussian × Lp E 2 standardGaussian) where
  carrier := {p | p.2 =ᵐ[standardGaussian] fun x => w x • p.1 x}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero (E := E) (p := 2) (μ := standardGaussian)] with x hx
    change (0 : Lp E 2 standardGaussian) x = w x • (0 : Lp E 2 standardGaussian) x
    rw [hx]
    simp
  add_mem' := by
    intro p q hp hq
    change (p.2 + q.2) =ᵐ[standardGaussian] fun x => w x • (p.1 + q.1) x
    filter_upwards [hp, hq, Lp.coeFn_add p.1 q.1, Lp.coeFn_add p.2 q.2]
      with x hp hq h1 h2
    rw [h2, Pi.add_apply, hp, hq, h1, Pi.add_apply, smul_add]
  smul_mem' := by
    intro c p hp
    change (c • p.2) =ᵐ[standardGaussian] fun x => w x • (c • p.1) x
    filter_upwards [hp, Lp.coeFn_smul c p.1, Lp.coeFn_smul c p.2] with x hp h1 h2
    rw [h2, Pi.smul_apply, hp, h1, Pi.smul_apply, smul_comm]

theorem multiplicationGraph_isClosed (w : ℝ → ℂ) :
    IsClosed (multiplicationGraph (E := E) w : Set (Lp E 2 standardGaussian × Lp E 2 standardGaussian)) := by
  apply IsSeqClosed.isClosed
  intro f p hf ht
  obtain ⟨ns, hns, h1⟩ :=
    (tendstoInMeasure_of_tendsto_Lp ht.fst_nhds).exists_seq_tendsto_ae
  obtain ⟨ms, hms, h2⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (ht.snd_nhds.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂standardGaussian, ∀ n : ℕ, (f n).2 x = w x • (f n).1 x :=
    ae_all_iff.mpr hf
  change p.2 =ᵐ[standardGaussian] fun x => w x • p.1 x
  filter_upwards [h1, h2, hall] with x h1 h2 hx
  have hm := (h1.comp hms.tendsto_atTop).const_smul (w x)
  have he : (fun n : ℕ => (f (ns (ms n))).2 x) =
      fun n : ℕ => w x • (f (ns (ms n))).1 x := funext (fun n => hx _)
  simp only [Function.comp_def] at h2 hm
  rw [he] at h2
  exact tendsto_nhds_unique h2 hm

end Multiplication

def embeddedGraph (E : Carrier →L[ℂ] GaussianCarrier) (w : ℝ → ℂ) :
    Submodule ℂ (Carrier × Carrier) :=
  (multiplicationGraph w).comap (E.prodMap E).toLinearMap

theorem embeddedGraph_isClosed (E : Carrier →L[ℂ] GaussianCarrier) (w : ℝ → ℂ) :
    IsClosed (embeddedGraph E w : Set (Carrier × Carrier)) :=
  (multiplicationGraph_isClosed w).preimage (E.prodMap E).continuous

theorem embeddedGraph_mem_of_tendsto (E : Carrier →L[ℂ] GaussianCarrier) (w : ℝ → ℂ)
    (ψ η : ℕ → Carrier) (ψ₀ η₀ : Carrier)
    (hψ : Tendsto ψ atTop (𝓝 ψ₀)) (hη : Tendsto η atTop (𝓝 η₀))
    (h : ∀ n, E (η n) =ᵐ[standardGaussian] fun x => w x • E (ψ n) x) :
    E η₀ =ᵐ[standardGaussian] fun x => w x • E ψ₀ x := by
  exact (embeddedGraph_isClosed E w).mem_of_tendsto (hψ.prodMk_nhds hη)
    (Eventually.of_forall h)

end RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianClosedGraph

import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeCommonUnitaryProductLimit
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Lie.OfAssociative

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeCommonClosedControlLie
open Filter NormedSpace NativeCommonUnitaryProductLimit
open scoped Topology
variable {D : Type*} [CStarAlgebra D] [Nontrivial D]
variable (G : Submonoid D) (hG : IsClosed (G : Set D))

def generators : Submodule ℝ D where
  carrier := {X | X ∈ skewAdjoint D ∧ ∀ t : ℝ, exp ℝ (t • X) ∈ G}
  zero_mem' := ⟨zero_mem _, by intro t; simpa using G.one_mem⟩
  add_mem' := by
    rintro X Y ⟨hX,hGX⟩ ⟨hY,hGY⟩
    refine ⟨add_mem hX hY, fun t => ?_⟩
    apply hG.mem_of_tendsto (skew_exponential_product_limit hX hY t)
    exact Filter.Eventually.of_forall fun n => G.pow_mem (G.mul_mem (hGX _) (hGY _)) _
  smul_mem' := by
    rintro c X ⟨hX,hGX⟩
    refine ⟨skewAdjoint.smul_mem c hX, fun t => ?_⟩
    simpa only [smul_smul] using hGX (t*c)

theorem mem_generators {X : D} : X ∈ generators G hG ↔
    X ∈ skewAdjoint D ∧ ∀ t : ℝ, exp ℝ (t • X) ∈ G := Iff.rfl

theorem exponential_conjugation {U : D} (hU : U ∈ unitary D) (X : D) (s : ℝ) :
    exp ℝ (s • (U*X*star U)) = U*exp ℝ (s • X)*star U := by
  let u : Dˣ :=
    { val := U
      inv := star U
      val_inv := (Unitary.mem_iff.mp hU).2
      inv_val := (Unitary.mem_iff.mp hU).1 }
  have he : s • (U*X*star U) = U*(s • X)*star U := by
    simp only [smul_mul_assoc,mul_smul_comm]
  rw [he]
  exact exp_units_conj ℝ u (s • X)

theorem conjugate_mem {U X : D} (hU : U ∈ unitary D) (hUG : U ∈ G)
    (hUsG : star U ∈ G) (hX : X ∈ generators G hG) :
    U*X*star U ∈ generators G hG := by
  refine ⟨skewAdjoint.conjugate hX.1 U, fun t => ?_⟩
  rw [exponential_conjugation hU]
  exact G.mul_mem (G.mul_mem hUG (hX.2 t)) hUsG

theorem derivative_mem {L : Submodule ℝ D} (hL : IsClosed (L : Set D))
    {f : ℝ → D} {X : D} (hf : HasDerivAt f X 0) (hm : ∀ t, f t ∈ L) : X ∈ L := by
  apply hL.mem_of_tendsto hf.tendsto_slope_zero
  exact Filter.Eventually.of_forall fun t => L.smul_mem _ (L.sub_mem (hm _) (hm _))

variable [FiniteDimensional ℝ D]

theorem bracket_mem {X Y : D} (hX : X ∈ generators G hG)
    (hY : Y ∈ generators G hG) : X*Y-Y*X ∈ generators G hG := by
  have hexp : HasDerivAt (fun s : ℝ => exp ℝ (s • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const X (0:ℝ)
  have hexpn : HasDerivAt (fun s : ℝ => exp ℝ (s • (-X))) (-X) 0 := by
    simpa using hasDerivAt_exp_smul_const (-X) (0:ℝ)
  have hd : HasDerivAt (fun s : ℝ => exp ℝ (s • X)*Y*exp ℝ (s • (-X)))
      (X*Y-Y*X) 0 := by
    simpa [sub_eq_add_neg] using (hexp.mul_const Y).mul hexpn
  apply derivative_mem (generators G hG).closed_of_finiteDimensional hd
  intro s
  have hstar : star (exp ℝ (s • X)) = exp ℝ (s • (-X)) := by
    rw [star_exp]
    simp only [star_smul,star_trivial,skewAdjoint.mem_iff.mp hX.1]
  rw [← hstar]
  apply conjugate_mem G hG (exp_mem_unitary_of_mem_skewAdjoint ℝ (skewAdjoint.smul_mem s hX.1))
    (hX.2 s) _ hY
  rw [hstar, smul_neg, ← neg_smul]
  exact hX.2 (-s)

def lie : LieSubalgebra ℝ D :=
  { generators G hG with
    lie_mem' := by
      intro X Y hX hY
      exact bracket_mem G hG hX hY }

end RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeCommonClosedControlLie

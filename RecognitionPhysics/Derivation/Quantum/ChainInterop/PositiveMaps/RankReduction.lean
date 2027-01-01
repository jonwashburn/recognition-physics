import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.RankOneSubtraction

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

def operatorRank {B : Type*} [Fintype B] [DecidableEq B] (A : Operator B) : ℕ :=
  Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin A))

theorem operatorRank_le_of_kernel {B : Type*} [Fintype B] [DecidableEq B]
    {A C : Operator B} (h : ∀ x, A *ᵥ x = 0 → C *ᵥ x = 0) :
    operatorRank C ≤ operatorRank A := by
  have hk : LinearMap.ker (Matrix.toEuclideanLin A) ≤
      LinearMap.ker (Matrix.toEuclideanLin C) := by
    intro x hx
    have ha : A *ᵥ WithLp.ofLp x = 0 := by
      simpa only [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp,
        WithLp.ofLp_zero] using congrArg WithLp.ofLp hx
    change Matrix.toEuclideanLin C x = 0
    simpa only [Matrix.toEuclideanLin_apply, WithLp.toLp_zero] using
      congrArg (WithLp.toLp 2) (h _ ha)
  have hd := Submodule.finrank_mono hk
  have ha := (Matrix.toEuclideanLin A).finrank_range_add_finrank_ker
  have hc := (Matrix.toEuclideanLin C).finrank_range_add_finrank_ker
  change operatorRank A + _ = _ at ha
  change operatorRank C + _ = _ at hc
  omega

theorem operatorRank_lt_of_kernel {B : Type*} [Fintype B] [DecidableEq B]
    {A C : Operator B} (h : ∀ x, A *ᵥ x = 0 → C *ᵥ x = 0)
    (w : B → ℂ) (hcw : C *ᵥ w = 0) (haw : A *ᵥ w ≠ 0) :
    operatorRank C < operatorRank A := by
  have hk : LinearMap.ker (Matrix.toEuclideanLin A) <
      LinearMap.ker (Matrix.toEuclideanLin C) := by
    apply lt_of_le_of_ne
    · intro x hx
      have ha : A *ᵥ WithLp.ofLp x = 0 := by
        simpa only [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp,
          WithLp.ofLp_zero] using congrArg WithLp.ofLp hx
      change Matrix.toEuclideanLin C x = 0
      simpa only [Matrix.toEuclideanLin_apply, WithLp.toLp_zero] using
        congrArg (WithLp.toLp 2) (h _ ha)
    · intro he
      have hm : WithLp.toLp 2 w ∈ LinearMap.ker (Matrix.toEuclideanLin C) := by
        change Matrix.toEuclideanLin C (WithLp.toLp 2 w) = 0
        simp only [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, hcw,
          WithLp.toLp_zero]
      rw [← he] at hm
      apply haw
      simpa only [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp,
        WithLp.ofLp_zero] using congrArg WithLp.ofLp hm
  have hd := Submodule.finrank_lt_finrank_of_lt hk
  have ha := (Matrix.toEuclideanLin A).finrank_range_add_finrank_ker
  have hc := (Matrix.toEuclideanLin C).finrank_range_add_finrank_ker
  change operatorRank A + _ = _ at ha
  change operatorRank C + _ = _ at hc
  omega

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps

import RecognitionPhysics.Derivation.Foundation.AtomicForms

namespace RecognitionPhysics.Derivation.Foundation.HylleraasKinetic

open AtomicForms

noncomputable section

theorem hasDerivAt_sqrt3 (a b c α β γ : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t : ℝ => Real.sqrt ((a + t * α) ^ 2 + (b + t * β) ^ 2 + (c + t * γ) ^ 2))
      ((a * α + b * β + c * γ) / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) 0 := by
  have hin : HasDerivAt (fun t : ℝ => (a + t * α) ^ 2 + (b + t * β) ^ 2 + (c + t * γ) ^ 2)
      (2 * (a * α + b * β + c * γ)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => a + t * α) α 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const α).const_add a
    have h2 : HasDerivAt (fun t : ℝ => b + t * β) β 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const β).const_add b
    have h3 : HasDerivAt (fun t : ℝ => c + t * γ) γ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const γ).const_add c
    have := ((h1.pow 2).add (h2.pow 2)).add (h3.pow 2)
    convert this using 1
    simp
    ring
  have hne : (a + 0 * α) ^ 2 + (b + 0 * β) ^ 2 + (c + 0 * γ) ^ 2 ≠ 0 := by
    simp only [zero_mul, add_zero]; exact h.ne'
  have := hin.sqrt hne
  convert this using 1
  simp only [zero_mul, add_zero]
  have hs : Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  field_simp

abbrev e (j : Fin 6) : Space 6 := EuclideanSpace.single j 1

theorem coord_line (z : Space 6) (j i : Fin 6) (t : ℝ) :
    (z + t • e j) i = z i + t * (if i = j then 1 else 0) := by
  simp [EuclideanSpace.single_apply, eq_comm]

theorem coord_diff (i : Fin 6) (z : Space 6) : DifferentiableAt ℝ (fun w : Space 6 => w i) z :=
  (EuclideanSpace.proj i : Space 6 →L[ℝ] ℝ).differentiableAt

theorem differentiableAt_phi (ψ : ℝ × ℝ × ℝ → ℝ) (L : ℝ × ℝ × ℝ →L[ℝ] ℝ) (z : Space 6)
    (hS1 : 0 < z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) (hS2 : 0 < z 3 ^ 2 + z 4 ^ 2 + z 5 ^ 2)
    (hS3 : 0 < (z 0 - z 3) ^ 2 + (z 1 - z 4) ^ 2 + (z 2 - z 5) ^ 2)
    (hψ : HasFDerivAt ψ L (r1 z, r2 z, r12 z)) :
    DifferentiableAt ℝ (fun w => ψ (r1 w, r2 w, r12 w)) z := by
  have hc := fun i => coord_diff i z
  have d1 : DifferentiableAt ℝ r1 z :=
    ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)).sqrt hS1.ne'
  have d2 : DifferentiableAt ℝ r2 z :=
    ((((hc 3).pow 2).add ((hc 4).pow 2)).add ((hc 5).pow 2)).sqrt hS2.ne'
  have d3 : DifferentiableAt ℝ r12 z :=
    (((((hc 0).sub (hc 3)).pow 2).add (((hc 1).sub (hc 4)).pow 2)).add
      (((hc 2).sub (hc 5)).pow 2)).sqrt hS3.ne'
  exact hψ.differentiableAt.comp z (d1.prodMk (d2.prodMk d3))

theorem kineticDensity_hylleraas (ψ : ℝ × ℝ × ℝ → ℝ) (L : ℝ × ℝ × ℝ →L[ℝ] ℝ) (z : Space 6)
    (h1 : 0 < r1 z) (h2 : 0 < r2 z) (h3 : 0 < r12 z)
    (hψ : HasFDerivAt ψ L (r1 z, r2 z, r12 z)) :
    kineticDensity (fun w => ψ (r1 w, r2 w, r12 w)) z =
      L (1, 0, 0) ^ 2 + L (0, 1, 0) ^ 2 + 2 * L (0, 0, 1) ^ 2 +
        L (1, 0, 0) * L (0, 0, 1) * (r1 z ^ 2 - r2 z ^ 2 + r12 z ^ 2) / (r1 z * r12 z) +
        L (0, 1, 0) * L (0, 0, 1) * (r2 z ^ 2 - r1 z ^ 2 + r12 z ^ 2) / (r2 z * r12 z) := by
  set R1 := r1 z
  set R2 := r2 z
  set U := r12 z
  set D1 := L (1, 0, 0)
  set D2 := L (0, 1, 0)
  set D3 := L (0, 0, 1)
  have hS1 : 0 < z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
    have : R1 = Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) := rfl
    rw [this] at h1; exact Real.sqrt_pos.mp h1
  have hS2 : 0 < z 3 ^ 2 + z 4 ^ 2 + z 5 ^ 2 := by
    have : R2 = Real.sqrt (z 3 ^ 2 + z 4 ^ 2 + z 5 ^ 2) := rfl
    rw [this] at h2; exact Real.sqrt_pos.mp h2
  have hS3 : 0 < (z 0 - z 3) ^ 2 + (z 1 - z 4) ^ 2 + (z 2 - z 5) ^ 2 := by
    have : U = Real.sqrt ((z 0 - z 3) ^ 2 + (z 1 - z 4) ^ 2 + (z 2 - z 5) ^ 2) := rfl
    rw [this] at h3; exact Real.sqrt_pos.mp h3

  have hdir : ∀ j : Fin 6, fderiv ℝ (fun w => ψ (r1 w, r2 w, r12 w)) z (e j) =
      D1 * ((z 0 * (if (0 : Fin 6) = j then 1 else 0) + z 1 * (if (1 : Fin 6) = j then 1 else 0) +
          z 2 * (if (2 : Fin 6) = j then 1 else 0)) / R1) +
      D2 * ((z 3 * (if (3 : Fin 6) = j then 1 else 0) + z 4 * (if (4 : Fin 6) = j then 1 else 0) +
          z 5 * (if (5 : Fin 6) = j then 1 else 0)) / R2) +
      D3 * (((z 0 - z 3) * ((if (0 : Fin 6) = j then 1 else 0) - (if (3 : Fin 6) = j then 1 else 0)) +
          (z 1 - z 4) * ((if (1 : Fin 6) = j then 1 else 0) - (if (4 : Fin 6) = j then 1 else 0)) +
          (z 2 - z 5) * ((if (2 : Fin 6) = j then 1 else 0) - (if (5 : Fin 6) = j then 1 else 0))) / U) := by
    intro j
    set δ : Fin 6 → ℝ := fun i => if i = j then 1 else 0 with hδ
    have g1 := hasDerivAt_sqrt3 (z 0) (z 1) (z 2) (δ 0) (δ 1) (δ 2) hS1
    have g2 := hasDerivAt_sqrt3 (z 3) (z 4) (z 5) (δ 3) (δ 4) (δ 5) hS2
    have g3 := hasDerivAt_sqrt3 (z 0 - z 3) (z 1 - z 4) (z 2 - z 5)
      (δ 0 - δ 3) (δ 1 - δ 4) (δ 2 - δ 5) hS3
    have c1 : HasDerivAt (fun t : ℝ => r1 (z + t • e j))
        ((z 0 * δ 0 + z 1 * δ 1 + z 2 * δ 2) / R1) 0 :=
      g1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
        simp only [r1, coord_line, hδ])
    have c2 : HasDerivAt (fun t : ℝ => r2 (z + t • e j))
        ((z 3 * δ 3 + z 4 * δ 4 + z 5 * δ 5) / R2) 0 :=
      g2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
        simp only [r2, coord_line, hδ])
    have c3 : HasDerivAt (fun t : ℝ => r12 (z + t • e j))
        (((z 0 - z 3) * (δ 0 - δ 3) + (z 1 - z 4) * (δ 1 - δ 4) + (z 2 - z 5) * (δ 2 - δ 5)) / U) 0 :=
      g3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
        simp only [r12, coord_line, hδ]
        congr 1
        ring)
    have hcurve := c1.prodMk (c2.prodMk c3)
    have hz : z + (0 : ℝ) • e j = z := by simp
    have hψ' : HasFDerivAt ψ L (r1 (z + (0 : ℝ) • e j), r2 (z + (0 : ℝ) • e j),
        r12 (z + (0 : ℝ) • e j)) := by rw [hz]; exact hψ
    have hcomp := hψ'.comp_hasDerivAt (0 : ℝ) hcurve
    have hline : HasDerivAt (fun t : ℝ => ψ (r1 (z + t • e j), r2 (z + t • e j), r12 (z + t • e j)))
        (fderiv ℝ (fun w => ψ (r1 w, r2 w, r12 w)) z (e j)) 0 := by
      exact (differentiableAt_phi ψ L z hS1 hS2 hS3 hψ).hasFDerivAt.hasLineDerivAt (e j)
    rw [hline.unique hcomp]
    have hlin : ∀ a b c : ℝ, L (a, b, c) = a * D1 + b * D2 + c * D3 := by
      intro a b c
      have : ((a, b, c) : ℝ × ℝ × ℝ) = a • (1, 0, 0) + b • (0, 1, 0) + c • (0, 0, 1) := by
        ext <;> simp
      rw [this, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul]
    rw [hlin]
    simp only [hδ]
    ring
  have hR1 : R1 ≠ 0 := h1.ne'
  have hR2 : R2 ≠ 0 := h2.ne'
  have hU : U ≠ 0 := h3.ne'
  set A := D1 / R1 with hA
  set B := D2 / R2 with hB
  set C := D3 / U with hC
  have d0 : fderiv ℝ (fun w => ψ (r1 w, r2 w, r12 w)) z (e 0) = A * z 0 + C * (z 0 - z 3) := by
    rw [hdir 0, hA, hC]; simp; ring
  have d1 : fderiv ℝ (fun w => ψ (r1 w, r2 w, r12 w)) z (e 1) = A * z 1 + C * (z 1 - z 4) := by
    rw [hdir 1, hA, hC]; simp; ring
  have d2 : fderiv ℝ (fun w => ψ (r1 w, r2 w, r12 w)) z (e 2) = A * z 2 + C * (z 2 - z 5) := by
    rw [hdir 2, hA, hC]; simp; ring
  have d3 : fderiv ℝ (fun w => ψ (r1 w, r2 w, r12 w)) z (e 3) = B * z 3 - C * (z 0 - z 3) := by
    rw [hdir 3, hB, hC]; simp; ring
  have d4 : fderiv ℝ (fun w => ψ (r1 w, r2 w, r12 w)) z (e 4) = B * z 4 - C * (z 1 - z 4) := by
    rw [hdir 4, hB, hC]; simp; ring
  have d5 : fderiv ℝ (fun w => ψ (r1 w, r2 w, r12 w)) z (e 5) = B * z 5 - C * (z 2 - z 5) := by
    rw [hdir 5, hB, hC]; simp; ring
  have hsq1 : R1 ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := Real.sq_sqrt hS1.le
  have hsq2 : R2 ^ 2 = z 3 ^ 2 + z 4 ^ 2 + z 5 ^ 2 := Real.sq_sqrt hS2.le
  have hsq3 : U ^ 2 = (z 0 - z 3) ^ 2 + (z 1 - z 4) ^ 2 + (z 2 - z 5) ^ 2 := Real.sq_sqrt hS3.le
  have hx1 : D1 * D3 * (R1 ^ 2 - R2 ^ 2 + U ^ 2) / (R1 * U) = A * C * (R1 ^ 2 - R2 ^ 2 + U ^ 2) := by
    rw [hA, hC]; ring
  have hx2 : D2 * D3 * (R2 ^ 2 - R1 ^ 2 + U ^ 2) / (R2 * U) = B * C * (R2 ^ 2 - R1 ^ 2 + U ^ 2) := by
    rw [hB, hC]; ring
  have hD1 : D1 = A * R1 := by rw [hA]; field_simp
  have hD2 : D2 = B * R2 := by rw [hB]; field_simp
  have hD3 : D3 = C * U := by rw [hC]; field_simp
  unfold kineticDensity
  rw [Fin.sum_univ_six]
  rw [d0, d1, d2, d3, d4, d5, hx1, hx2, hD1, hD2, hD3]
  linear_combination (-(A ^ 2 + A * C - B * C)) * hsq1 + (-(B ^ 2 - A * C + B * C)) * hsq2 +
    (-(2 * C ^ 2 + A * C + B * C)) * hsq3

end

end RecognitionPhysics.Derivation.Foundation.HylleraasKinetic

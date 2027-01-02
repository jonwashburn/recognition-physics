import RecognitionPhysics.Derivation.Foundation.Pauli.ProductPivots

/-!
# The 1,024 original products form a basis

The echelon witnesses belong to the complex span of the supplied products.
They span the space by independence and dimension.  The original list also
has exactly 1,024 members, so those products themselves form a basis.
-/

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.Pauli
open NativeRetainedPauliCertificate
open ProductCertificate

theorem product_span_eq_top :
    Submodule.span ℂ (Set.range fun i => complexify (basis i)) = ⊤ := by
  apply top_unique
  exact span_top productSpan (fun i => all_rows i.val i.isLt (Nat.zero_le _) i.isLt)

theorem product_linearIndependent :
    LinearIndependent ℂ (fun i => complexify (basis i)) :=
  linearIndependent_of_top_le_span_of_card_eq_finrank
    (by rw [product_span_eq_top]) (by rw [Fintype.card_fin, complexBlocks_finrank])

/-- The complex basis in the order of the original product table. -/
def productBasis : Module.Basis (Fin 1024) ℂ ComplexBlocks :=
  Module.Basis.mk product_linearIndependent (by rw [product_span_eq_top])

theorem productBasis_apply (i : Fin 1024) :
    productBasis i = complexify (basis i) :=
  Module.Basis.mk_apply product_linearIndependent (by rw [product_span_eq_top]) i

theorem product_expansion (M : ComplexBlocks) :
    (∑ i, productBasis.repr M i • complexify (basis i)) = M := by
  simpa only [productBasis_apply] using productBasis.sum_repr M

theorem product_expansion_unique (M : ComplexBlocks) :
    ∃! c : Fin 1024 → ℂ, (∑ i, c i • complexify (basis i)) = M := by
  refine ⟨fun i => productBasis.repr M i, product_expansion M, ?_⟩
  intro c h
  funext i
  have he : (∑ j, (c j - productBasis.repr M j) • complexify (basis j)) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, product_expansion, h, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp product_linearIndependent
    (fun j => c j - productBasis.repr M j) he i)

end RecognitionPhysics.Derivation.Foundation.Pauli

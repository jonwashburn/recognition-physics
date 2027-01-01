import RecognitionPhysics.Derivation.Quantum.HistoryInductiveLimit

namespace RecognitionPhysics.Derivation.Quantum.HistoryInductiveLimit
noncomputable section

variable (H : ℕ → Type*) [∀ n, NormedAddCommGroup (H n)]
  [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)]
  (V : ∀ n, H n →ₗᵢ[ℂ] H (n + 1)) (m : ℕ)

abbrev Tail (n : ℕ) := H (m + n)

def tailPosting (n : ℕ) : Tail H m n →ₗᵢ[ℂ] Tail H m (n + 1) := V (m + n)

theorem tail_dense : DenseRange (fun z : Σ n, Tail H m n => stage H V (m + z.1) z.2) := by
  apply (stage_dense H V).mono
  rintro _ ⟨⟨n, x⟩, rfl⟩
  exact ⟨⟨n, advance H V (Nat.le_add_left n m) x⟩,
    stage_advance H V (Nat.le_add_left n m) x⟩

def tailEquiv : Carrier (Tail H m) (tailPosting H V m) ≃ₗᵢ[ℂ] Carrier H V :=
  Classical.choose (uniqueMinimalRealization (Tail H m) (tailPosting H V m)
    (fun n => stage H V (m + n))
    (fun n x => stage_compatible H V (m + n) x) (tail_dense H V m))

theorem tailEquiv_stage (n : ℕ) (x : Tail H m n) :
    tailEquiv H V m (stage (Tail H m) (tailPosting H V m) n x) = stage H V (m + n) x :=
  (Classical.choose_spec (uniqueMinimalRealization (Tail H m) (tailPosting H V m)
    (fun n => stage H V (m + n))
    (fun n x => stage_compatible H V (m + n) x) (tail_dense H V m))).1 n x

end
end RecognitionPhysics.Derivation.Quantum.HistoryInductiveLimit

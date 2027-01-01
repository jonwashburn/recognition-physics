import Mathlib

/-!
# Unitary changes of coordinates on directed graphs

Reverse traversal uses the adjoint. The criterion compares all closed walks
at a base vertex under one common conjugation. It requires one invertible
path product to each vertex in the first assignment. Individual edges may
be singular.
-/

open Matrix

namespace RecognitionPhysics.Exchange.Walks

noncomputable section

variable {α ι n : Type*} [Fintype n] [DecidableEq n]

/-- Vertices have type `α`. Each edge index in `ι` has a source and target. -/
structure Graph (α ι : Type*) where
  src : ι → α
  dst : ι → α

/-- A finite walk may traverse an edge in either direction. -/
inductive Walk (L : Graph α ι) : α → α → Type _
  | here (a : α) : Walk L a a
  | along {a : α} (i : ι) (p : Walk L a (L.src i)) : Walk L a (L.dst i)
  | back {a : α} (i : ι) (p : Walk L a (L.dst i)) : Walk L a (L.src i)

namespace Walk

variable {L : Graph α ι}

/-- First `p`, then `q`. -/
def andThen {a b : α} (p : Walk L a b) : {c : α} → Walk L b c → Walk L a c
  | _, here _ => p
  | _, along i q => along i (p.andThen q)
  | _, back i q => back i (p.andThen q)

/-- Reverse the order and direction of all steps. -/
def rev {a : α} : {b : α} → Walk L a b → Walk L b a
  | _, here _ => here _
  | _, along i p => (back i (here _)).andThen p.rev
  | _, back i p => (along i (here _)).andThen p.rev

/-- The first step contributes the rightmost factor. -/
def product (A : ι → Matrix n n ℂ) {a : α} : {b : α} → Walk L a b → Matrix n n ℂ
  | _, here _ => 1
  | _, along i p => A i * p.product A
  | _, back i p => (A i)ᴴ * p.product A

theorem product_andThen (A : ι → Matrix n n ℂ) {a b c : α} (p : Walk L a b) (q : Walk L b c) :
    (p.andThen q).product A = q.product A * p.product A := by
  induction q with
  | here => simp [andThen, product]
  | along i q ih => simp [andThen, product, ih, Matrix.mul_assoc]
  | back i q ih => simp [andThen, product, ih, Matrix.mul_assoc]

theorem product_rev (A : ι → Matrix n n ℂ) {a b : α} (p : Walk L a b) :
    p.rev.product A = (p.product A)ᴴ := by
  induction p with
  | here => simp [rev, product]
  | along i p ih => simp [rev, product_andThen, product, ih, Matrix.conjTranspose_mul]
  | back i p ih => simp [rev, product_andThen, product, ih, Matrix.conjTranspose_mul]

end Walk

/-- A change of coordinates acts at the target on the left and at the source on the right. -/
def changeCoordinates (L : Graph α ι) (k : α → Matrix n n ℂ) (A : ι → Matrix n n ℂ) : ι → Matrix n n ℂ :=
  fun i => k (L.dst i) * A i * (k (L.src i))ᴴ

/-- A unitary matrix at every vertex. -/
def UnitaryAtVertices (k : α → Matrix n n ℂ) : Prop := ∀ a, (k a)ᴴ * k a = 1

/-- One choice per vertex relates the assignments on every edge. -/
def Equivalent (L : Graph α ι) (A A' : ι → Matrix n n ℂ) : Prop :=
  ∃ k : α → Matrix n n ℂ, UnitaryAtVertices k ∧ A' = changeCoordinates L k A

/-- The changes at intermediate vertices cancel. -/
theorem product_changeCoordinates {L : Graph α ι} {k : α → Matrix n n ℂ} (hk : UnitaryAtVertices k)
    (A : ι → Matrix n n ℂ) {a b : α} (p : Walk L a b) :
    p.product (changeCoordinates L k A) = k b * p.product A * (k a)ᴴ := by
  induction p with
  | here => simp [Walk.product, Matrix.mul_eq_one_comm.mp (hk _)]
  | along i p ih =>
    rw [Walk.product, ih, changeCoordinates, Walk.product]
    calc _ = k (L.dst i) * A i * ((k (L.src i))ᴴ * k (L.src i)) * p.product A * (k a)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hk]; simp only [Matrix.mul_assoc, Matrix.one_mul]
  | back i p ih =>
    rw [Walk.product, ih, changeCoordinates, Walk.product, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    calc _ = k (L.src i) * (A i)ᴴ * ((k (L.dst i))ᴴ * k (L.dst i)) * p.product A * (k a)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hk]; simp only [Matrix.mul_assoc, Matrix.one_mul]

/-- Vertexwise unitary equivalence is equivalent to simultaneous unitary
conjugacy of all closed walk products based at `o`. -/
theorem equivalent_iff_closedWalks (L : Graph α ι) (o : α) {A : ι → Matrix n n ℂ}
    (hconn : ∀ a, ∃ p : Walk L o a, IsUnit (p.product A)) (A' : ι → Matrix n n ℂ) :
    Equivalent L A A' ↔
      ∃ U : Matrix n n ℂ, Uᴴ * U = 1 ∧ ∀ c : Walk L o o, c.product A' = U * c.product A * Uᴴ := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k o, hk o, fun c => product_changeCoordinates hk A c⟩
  · rintro ⟨U, hU, hloop⟩
    choose p hp using hconn
    have hdet : ∀ a, IsUnit ((p a).product A).det := fun a => (Matrix.isUnit_iff_isUnit_det _).mp (hp a)
    have hdetH : ∀ a, IsUnit ((p a).product A)ᴴ.det := fun a => by
      rw [Matrix.det_conjTranspose]; exact (hdet a).star
    -- A walk followed by its reverse determines the Gram matrix.
    have hW : ∀ a, ((p a).product A')ᴴ * (p a).product A' = U * (((p a).product A)ᴴ * (p a).product A) * Uᴴ := by
      intro a
      have h := hloop ((p a).andThen (p a).rev)
      rwa [Walk.product_andThen, Walk.product_andThen, Walk.product_rev, Walk.product_rev] at h
    -- Transport the unitary at the base to each vertex.
    let K : α → Matrix n n ℂ := fun a => (p a).product A' * U * ((p a).product A)⁻¹
    have hKW : ∀ a, K a * (p a).product A = (p a).product A' * U := fun a => by
      simp only [K]; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hdet a), Matrix.mul_one]
    have hWK : ∀ a, ((p a).product A)ᴴ * (K a)ᴴ = Uᴴ * ((p a).product A')ᴴ := fun a => by
      rw [← Matrix.conjTranspose_mul, hKW, Matrix.conjTranspose_mul]
    have hcancelL : ∀ a (X Y : Matrix n n ℂ), ((p a).product A)ᴴ * X = ((p a).product A)ᴴ * Y → X = Y := by
      intro a X Y h
      have := congrArg (fun Z => (((p a).product A)ᴴ)⁻¹ * Z) h
      simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hdetH a), Matrix.one_mul] using this
    have hcancelR : ∀ a (X Y : Matrix n n ℂ), X * (p a).product A = Y * (p a).product A → X = Y := by
      intro a X Y h
      have := congrArg (fun Z => Z * ((p a).product A)⁻¹) h
      simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hdet a), Matrix.mul_one] using this
    have hK : UnitaryAtVertices K := by
      intro a
      apply hcancelL a
      apply hcancelR a
      calc ((p a).product A)ᴴ * ((K a)ᴴ * K a) * (p a).product A
          = (((p a).product A)ᴴ * (K a)ᴴ) * (K a * (p a).product A) := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (((p a).product A')ᴴ * (p a).product A') * U := by rw [hWK, hKW]; simp only [Matrix.mul_assoc]
        _ = (Uᴴ * U) * (((p a).product A)ᴴ * (p a).product A) * (Uᴴ * U) := by
            rw [hW]; simp only [Matrix.mul_assoc]
        _ = ((p a).product A)ᴴ * 1 * (p a).product A := by rw [hU, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
    refine ⟨K, hK, ?_⟩
    funext i
    let s := L.src i
    let d := L.dst i
    have hKs : (K s)ᴴ * K s = 1 := hK s
    have hKd : K d * (K d)ᴴ = 1 := Matrix.mul_eq_one_comm.mp (hK d)
    -- Go to the source, traverse the edge, and return from the target.
    have h := hloop ((Walk.along i (p s)).andThen (p d).rev)
    rw [Walk.product_andThen, Walk.product_andThen, Walk.product_rev, Walk.product_rev] at h
    simp only [Walk.product] at h
    have hmid : (K d)ᴴ * A' i * K s = A i := by
      apply hcancelL d
      apply hcancelR s
      calc ((p d).product A)ᴴ * ((K d)ᴴ * A' i * K s) * (p s).product A
          = (((p d).product A)ᴴ * (K d)ᴴ) * A' i * (K s * (p s).product A) := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (((p d).product A')ᴴ * (A' i * (p s).product A')) * U := by
            rw [hWK, hKW]; simp only [Matrix.mul_assoc]
        _ = (Uᴴ * U) * (((p d).product A)ᴴ * (A i * (p s).product A)) * (Uᴴ * U) := by
            rw [h]; simp only [Matrix.mul_assoc]
        _ = ((p d).product A)ᴴ * A i * (p s).product A := by
            rw [hU, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    show A' i = K d * A i * (K s)ᴴ
    have hKs' : K s * (K s)ᴴ = 1 := Matrix.mul_eq_one_comm.mp hKs
    calc A' i = (K d * (K d)ᴴ) * A' i * (K s * (K s)ᴴ) := by rw [hKd, hKs', Matrix.one_mul, Matrix.mul_one]
      _ = K d * ((K d)ᴴ * A' i * K s) * (K s)ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hmid]

end

end RecognitionPhysics.Exchange.Walks

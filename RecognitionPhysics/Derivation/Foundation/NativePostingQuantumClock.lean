import Mathlib

namespace RecognitionPhysics.Derivation.Foundation.NativePostingQuantumClock

section OperatorAlgebra
variable {R : Type*} [Ring R]

def encode (n x : R) : R × R := (n*x, (1-n)*x)

def exchange (r l : R) (x : R × R) : R × R := (l*x.2, r*x.1)

def clockSource (n h r l b g : R) (x : R × R) : R × R :=
  ((h+b*n)*x.1+l*x.2, (h+b*n+g)*x.2+r*x.1)

def effective (n h r l b g : R) : R := h+l+r+(b-g)*n+g

theorem decode_encode (n x : R) : (encode n x).1+(encode n x).2=x := by
  simp only [encode]
  noncomm_ring

theorem encode_injective (n : R) : Function.Injective (encode n) := by
  intro x y h
  have hs := congrArg (fun p : R × R => p.1+p.2) h
  simpa only [decode_encode] using hs

theorem exchange_intertwines (n r l x : R)
    (hnr : n*r=0) (hrn : r*n=r) (hnl : n*l=l) (hln : l*n=0) :
    exchange r l (encode n x)=encode n ((r+l)*x) := by
  apply Prod.ext
  · simp only [exchange, encode, ← mul_assoc, mul_sub, sub_mul, mul_add,
      add_mul, one_mul, hln, hnr, hnl, zero_mul, zero_add, sub_zero]
  · simp only [exchange, encode, ← mul_assoc, mul_sub, sub_mul, mul_add,
      add_mul, one_mul, hrn, hnr, hnl, zero_mul, sub_zero]
    noncomm_ring

theorem clock_source_intertwines (n h r l b g x : R)
    (hn : n*n=n) (hnh : n*h=h*n)
    (hnr : n*r=0) (hrn : r*n=r) (hnl : n*l=l) (hln : l*n=0)
    (hnb : n*b=b*n) (hng : n*g=g*n) :
    clockSource n h r l b g (encode n x)=encode n (effective n h r l b g*x) := by
  have hbn : (b*n)*n=b*n := by rw [mul_assoc, hn]
  have hgn : (g*n)*n=g*n := by rw [mul_assoc, hn]
  have hnbn : n*(b*n)=b*n := by rw [← mul_assoc, hnb, hbn]
  have hngn : n*(g*n)=g*n := by rw [← mul_assoc, hng, hgn]
  have htop : (h+b*n)*n+l*(1-n)=n*effective n h r l b g := by
    unfold effective
    simp only [add_mul, mul_add, sub_mul, mul_sub, mul_one,
      hbn, hln, hnh, hnl, hnr, hnbn, hngn, hng]
    noncomm_ring
  have hbot : (h+b*n+g)*(1-n)+r*n=(1-n)*effective n h r l b g := by
    unfold effective
    simp only [add_mul, mul_add, sub_mul, mul_sub, mul_one, one_mul,
      hbn, hrn, hnh, hnl, hnr, hnbn, hngn, hng]
    noncomm_ring
  apply Prod.ext
  · change (h+b*n)*(n*x)+l*((1-n)*x)=n*(effective n h r l b g*x)
    simpa only [add_mul, mul_assoc] using congrArg (fun a : R => a*x) htop
  · change (h+b*n+g)*((1-n)*x)+r*(n*x)=(1-n)*(effective n h r l b g*x)
    simpa only [add_mul, mul_assoc] using congrArg (fun a : R => a*x) hbot

theorem resonant_intertwines (n h r l g x : R)
    (hn : n*n=n) (hnh : n*h=h*n)
    (hnr : n*r=0) (hrn : r*n=r) (hnl : n*l=l) (hln : l*n=0)
    (hng : n*g=g*n) :
    clockSource n h r l g g (encode n x)=encode n ((h+l+r+g)*x) := by
  simpa only [effective, sub_self, zero_mul, add_zero] using
    clock_source_intertwines n h r l g g x hn hnh hnr hrn hnl hln hng hng

theorem writer_intertwines (n w x : R) (hnw : n*w=w*n) :
    (w*(encode n x).1, w*(encode n x).2)=encode n (w*x) := by
  apply Prod.ext
  · simp only [encode, ← mul_assoc, hnw]
  · simp only [encode, ← mul_assoc, mul_sub, sub_mul, one_mul, hnw]

end OperatorAlgebra

section PhysicalScalars

theorem exchange_energy_balance (b ε I : ℝ) :
    ε*I+b*(-I)=(ε-b)*I := by ring

theorem nonzero_exchange_selects_resonance {b ε I : ℝ} (hI : I ≠ 0) :
    ε*I+b*(-I)=0 ↔ b=ε := by
  rw [exchange_energy_balance, mul_eq_zero]
  simp only [hI, or_false, sub_eq_zero, eq_comm]

theorem finite_time_error_budget {err t b ε h δ : ℝ}
    (hh : 0 < h) (hδ : |b-ε| ≤ δ)
    (hD : err ≤ |t| * |b-ε| / h) : err ≤ |t| * δ / h := by
  exact hD.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hδ (abs_nonneg t)) hh.le)

theorem resonance_unit_covariance (u b ε : ℝ) :
    u*b-u*ε=u*(b-ε) := by ring

theorem error_unit_covariance {u v h : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hh : h ≠ 0) (t b ε : ℝ) :
    |v*t| * |u*b-u*ε| / (u*v*h) = |t| * |b-ε| / h := by
  rw [resonance_unit_covariance, abs_mul, abs_mul, abs_of_pos hu, abs_of_pos hv]
  field_simp [hu.ne', hv.ne', hh]

end PhysicalScalars
end RecognitionPhysics.Derivation.Foundation.NativePostingQuantumClock

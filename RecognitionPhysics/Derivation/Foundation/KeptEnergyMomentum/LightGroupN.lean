import Mathlib
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.LightScales

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open Filter Topology Finset

noncomputable section

def lgRd (a0 a1 a2 b d0 d1 d2 db : ℝ) : ℝ :=
  -12*a0*a1*a2*db - 12*a0*a1*b*d2 - 8*a0*a1*d2 + 8*a0*a1*db - 12*a0*a2*b*d1 - 8*a0*a2*d1 + 8*a0*a2*db + 8*a0*b*d1 + 8*a0*b*d2 + 2*a0*d1 + 2*a0*d2 - 2*a0*db - 12*a1*a2*b*d0 - 8*a1*a2*d0 + 8*a1*a2*db + 8*a1*b*d0 + 8*a1*b*d2 + 2*a1*d0 + 2*a1*d2 - 2*a1*db + 8*a2*b*d0 + 8*a2*b*d1 + 2*a2*d0 + 2*a2*d1 - 2*a2*db - 2*b*d0 - 2*b*d1 - 2*b*d2 - 5*d0 - 5*d1 - 5*d2 + 5*db

def lgP4d (a0 a1 a2 b d0 d1 d2 db : ℝ) : ℝ :=
  -a0*a1*a2*db - a0*a1*b*d2 - a0*a1*d2 + a0*a1*db - a0*a2*b*d1 - a0*a2*d1 + a0*a2*db + a0*b*d1 + a0*b*d2 + a0*d1 + a0*d2 - a0*db - a1*a2*b*d0 - a1*a2*d0 + a1*a2*db + a1*b*d0 + a1*b*d2 + a1*d0 + a1*d2 - a1*db + a2*b*d0 + a2*b*d1 + a2*d0 + a2*d1 - a2*db - b*d0 - b*d1 - b*d2 - d0 - d1 - d2 + db

def lgNd (a0 a1 a2 b d0 d1 d2 db : ℝ) : ℝ :=
  2 * ltR a0 a1 a2 b * lgRd a0 a1 a2 b d0 d1 d2 db - 64 * lgP4d a0 a1 a2 b d0 d1 d2 db

def lgF3 (n0 n1 n2 r0 r1 r2 rb p0 p1 p2 pb : ℝ) : ℝ :=
  25*n0*p0*r0 - 23*n0*p0*r1 - 23*n0*p0*r2 + 23*n0*p0*rb - 23*n1*p1*r0 + 25*n1*p1*r1 - 23*n1*p1*r2 + 23*n1*p1*rb - 23*n2*p2*r0 - 23*n2*p2*r1 + 25*n2*p2*r2 + 23*n2*p2*rb + 23*pb*r0 + 23*pb*r1 + 23*pb*r2 + 25*pb*rb

def lgF5 (n0 n1 n2 r0 r1 r2 rb p0 p1 p2 pb : ℝ) : ℝ :=
  -20*n0*p0*r0*r1 - 20*n0*p0*r0*r2 + 20*n0*p0*r0*rb - 10*n0*p0*r1^2 + 66*n0*p0*r1*r2 - 66*n0*p0*r1*rb - 10*n0*p0*r2^2 - 66*n0*p0*r2*rb - 10*n0*p0*rb^2 - 10*n1*p1*r0^2 - 20*n1*p1*r0*r1 + 66*n1*p1*r0*r2 - 66*n1*p1*r0*rb - 20*n1*p1*r1*r2 + 20*n1*p1*r1*rb - 10*n1*p1*r2^2 - 66*n1*p1*r2*rb - 10*n1*p1*rb^2 - 10*n2*p2*r0^2 + 66*n2*p2*r0*r1 - 20*n2*p2*r0*r2 - 66*n2*p2*r0*rb - 10*n2*p2*r1^2 - 20*n2*p2*r1*r2 - 66*n2*p2*r1*rb + 20*n2*p2*r2*rb - 10*n2*p2*rb^2 + 10*pb*r0^2 - 66*pb*r0*r1 - 66*pb*r0*r2 - 20*pb*r0*rb + 10*pb*r1^2 - 66*pb*r1*r2 - 20*pb*r1*rb + 10*pb*r2^2 - 20*pb*r2*rb

def lgF7a (s n0 n1 n2 r0 r1 r2 rb p0 p1 p2 pb : ℝ) : ℝ :=
  144*n0*p0*r0*r1^2*r2^2*rb^2*s^8 + 64*n0*p0*r0*r1^2*rb^2*s^4 + 4*n0*p0*r0*r1^2 - 192*n0*p0*r0*r1*r2^2*rb^2*s^6 - 32*n0*p0*r0*r2*rb^2*s^2 - 88*n0*p0*r0*r2*rb + 88*n0*p0*r1*r2^2*rb^2*s^4 + 44*n0*p0*r1*r2^2 - 108*n0*p0*r1*r2*rb^2*s^2 - 44*n0*p0*r1*r2*rb - 96*n1*p1*r0^2*r2^2*rb^2*s^6 - 16*n1*p1*r0^2*r2^2*s^2 - 176*n1*p1*r0*r1*r2^2*rb*s^4 + 176*n1*p1*r0*r1*r2*rb^2*s^4 + 108*n1*p1*r0*r2^2*rb*s^2 + 44*n1*p1*r0*r2^2 + 64*n1*p1*r1*r2^2*rb^2*s^4 + 32*n1*p1*r1*r2^2*rb*s^2 + 4*n1*p1*r1*r2^2 - 32*n1*p1*r1*r2*rb^2*s^2 - 44*n1*p1*r2^2*rb + 192*n2*p2*r0^2*r1^2*r2*rb*s^6 - 88*n2*p2*r0^2*r1^2*rb*s^4 - 16*n2*p2*r0^2*rb^2*s^2 - 192*n2*p2*r0*r1^2*r2*rb^2*s^6 + 88*n2*p2*r0*r1^2*rb^2*s^4 + 44*n2*p2*r0*r1^2 - 32*n2*p2*r1*r2*rb^2*s^2 - 88*n2*p2*r1*r2*rb + 4*n2*p2*r2*rb^2 + 144*pb*r0^2*r1^2*r2^2*rb*s^8 + 96*pb*r0^2*r1^2*r2^2*s^6 - 44*pb*r0^2*r2 - 44*pb*r0*r1^2 - 216*pb*r0*r1*r2*rb*s^2 + 88*pb*r0*r1*rb - 32*pb*r0*r2^2*rb*s^2 + 64*pb*r1^2*r2^2*rb*s^4 - 32*pb*r1^2*r2*rb*s^2 + 4*pb*r2^2*rb

def lgF7b (s n0 n1 n2 r0 r1 r2 rb p0 p1 p2 pb : ℝ) : ℝ :=
  -192*n0*p0*r0*r1^2*r2*rb^2*s^6 + 32*n0*p0*r0*r1^2*rb*s^2 - 32*n0*p0*r0*r1*r2^2*s^2 + 216*n0*p0*r0*r1*r2*rb*s^2 + 88*n0*p0*r0*r1*r2 + 64*n0*p0*r0*r2^2*rb^2*s^4 + 4*n0*p0*r0*r2^2 - 16*n0*p0*r1^2*r2^2*s^2 + 88*n0*p0*r1^2*r2*rb^2*s^4 - 44*n0*p0*r1^2*rb + 44*n0*p0*r1*rb^2 + 144*n1*p1*r0^2*r1*r2^2*rb^2*s^8 - 176*n1*p1*r0^2*r1*r2*rb*s^4 + 108*n1*p1*r0^2*r2*rb*s^2 - 16*n1*p1*r0^2*rb^2*s^2 - 32*n1*p1*r0*r1*r2^2*s^2 - 88*n1*p1*r0*r1*rb - 108*n1*p1*r0*r2*rb^2*s^2 - 44*n1*p1*r0*r2*rb + 44*n1*p1*r0*rb^2 + 4*n1*p1*r1*rb^2 + 64*n2*p2*r0^2*r1^2*r2*s^4 - 96*n2*p2*r0^2*r1^2*rb^2*s^6 - 192*n2*p2*r0^2*r1*r2*rb^2*s^6 + 88*n2*p2*r0^2*r1*rb^2*s^4 + 32*n2*p2*r0^2*r2*rb*s^2 - 44*n2*p2*r0^2*rb - 32*n2*p2*r0*r1^2*r2*s^2 + 176*n2*p2*r0*r1*r2*rb^2*s^4 + 44*n2*p2*r0*rb^2 - 16*n2*p2*r1^2*rb^2*s^2 + 16*pb*r0^2*r1^2*s^2 - 32*pb*r0^2*r1*rb*s^2 - 192*pb*r0*r1^2*r2^2*rb*s^6 - 88*pb*r0*r1^2*r2^2*s^4 + 176*pb*r0*r1*r2^2*rb*s^4 + 108*pb*r0*r1*r2^2*s^2 - 44*pb*r0*r2^2 + 88*pb*r0*r2*rb - 44*pb*r1^2*r2

def lgF7c (s n0 n1 n2 r0 r1 r2 rb p0 p1 p2 pb : ℝ) : ℝ :=
  192*n0*p0*r0*r1^2*r2^2*rb*s^6 - 176*n0*p0*r0*r1*r2^2*rb*s^4 - 32*n0*p0*r0*r1*rb^2*s^2 + 32*n0*p0*r0*r2^2*rb*s^2 + 4*n0*p0*r0*rb^2 - 88*n0*p0*r1^2*r2^2*rb*s^4 + 44*n0*p0*r1^2*r2 - 16*n0*p0*r1^2*rb^2*s^2 + 108*n0*p0*r1*r2^2*rb*s^2 - 44*n0*p0*r2^2*rb + 64*n1*p1*r0^2*r1*r2^2*s^4 + 44*n1*p1*r0^2*r2 - 192*n1*p1*r0*r1*r2^2*rb^2*s^6 + 216*n1*p1*r0*r1*r2*rb*s^2 + 88*n1*p1*r0*r1*r2 - 32*n1*p1*r0*r1*rb^2*s^2 + 88*n1*p1*r0*r2^2*rb^2*s^4 - 88*n1*p1*r1*r2*rb - 16*n1*p1*r2^2*rb^2*s^2 + 144*n2*p2*r0^2*r1^2*r2*rb^2*s^8 + 44*n2*p2*r0^2*r1 + 64*n2*p2*r0^2*r2*rb^2*s^4 + 4*n2*p2*r0^2*r2 - 176*n2*p2*r0*r1^2*r2*rb*s^4 + 108*n2*p2*r0*r1^2*rb*s^2 - 108*n2*p2*r0*r1*rb^2*s^2 - 44*n2*p2*r0*r1*rb - 32*n2*p2*r0*r2*rb^2*s^2 + 32*n2*p2*r1^2*r2*rb*s^2 - 44*n2*p2*r1^2*rb + 64*pb*r0^2*r1^2*rb*s^4 - 192*pb*r0^2*r1*r2^2*rb*s^6 - 88*pb*r0^2*r1*r2^2*s^4 - 44*pb*r0^2*r1 + 16*pb*r0^2*r2^2*s^2 + 4*pb*r0^2*rb + 176*pb*r0*r1^2*r2*rb*s^4 + 108*pb*r0*r1^2*r2*s^2 - 32*pb*r1*r2^2*rb*s^2 + 88*pb*r1*r2*rb

def lgF7d (s n0 n1 n2 r0 r1 r2 rb p0 p1 p2 pb : ℝ) : ℝ :=
  64*n0*p0*r0*r1^2*r2^2*s^4 - 176*n0*p0*r0*r1^2*r2*rb*s^4 - 32*n0*p0*r0*r1^2*r2*s^2 + 176*n0*p0*r0*r1*r2*rb^2*s^4 - 88*n0*p0*r0*r1*rb - 96*n0*p0*r1^2*r2^2*rb^2*s^6 + 108*n0*p0*r1^2*r2*rb*s^2 - 16*n0*p0*r2^2*rb^2*s^2 + 44*n0*p0*r2*rb^2 + 192*n1*p1*r0^2*r1*r2^2*rb*s^6 - 192*n1*p1*r0^2*r1*r2*rb^2*s^6 - 32*n1*p1*r0^2*r1*r2*s^2 + 64*n1*p1*r0^2*r1*rb^2*s^4 + 32*n1*p1*r0^2*r1*rb*s^2 + 4*n1*p1*r0^2*r1 - 88*n1*p1*r0^2*r2^2*rb*s^4 + 88*n1*p1*r0^2*r2*rb^2*s^4 - 44*n1*p1*r0^2*rb + 44*n1*p1*r2*rb^2 - 16*n2*p2*r0^2*r1^2*s^2 - 176*n2*p2*r0^2*r1*r2*rb*s^4 - 32*n2*p2*r0^2*r1*r2*s^2 + 108*n2*p2*r0^2*r1*rb*s^2 + 216*n2*p2*r0*r1*r2*rb*s^2 + 88*n2*p2*r0*r1*r2 - 88*n2*p2*r0*r2*rb + 64*n2*p2*r1^2*r2*rb^2*s^4 + 4*n2*p2*r1^2*r2 + 44*n2*p2*r1*rb^2 - 192*pb*r0^2*r1^2*r2*rb*s^6 - 88*pb*r0^2*r1^2*r2*s^4 + 176*pb*r0^2*r1*r2*rb*s^4 + 108*pb*r0^2*r1*r2*s^2 + 64*pb*r0^2*r2^2*rb*s^4 - 32*pb*r0^2*r2*rb*s^2 - 32*pb*r0*r1^2*rb*s^2 - 44*pb*r0*r1*r2 + 16*pb*r1^2*r2^2*s^2 + 4*pb*r1^2*rb - 44*pb*r1*r2^2

def lgF7 (s n0 n1 n2 r0 r1 r2 rb p0 p1 p2 pb : ℝ) : ℝ :=
  lgF7a s n0 n1 n2 r0 r1 r2 rb p0 p1 p2 pb + lgF7b s n0 n1 n2 r0 r1 r2 rb p0 p1 p2 pb + lgF7c s n0 n1 n2 r0 r1 r2 rb p0 p1 p2 pb + lgF7d s n0 n1 n2 r0 r1 r2 rb p0 p1 p2 pb

def lgE5 (s n0 n1 n2 r0 r1 r2 rb t0 t1 t2 tb p0 p1 p2 pb q0 q1 q2 qb g0 g1 g2 gb : ℝ) : ℝ :=
  72 * (n0 * g0 + n1 * g1 + n2 * g2 - gb) + lgF3 n0 n1 n2 t0 t1 t2 tb n0 n1 n2 1 +
    lgF3 n0 n1 n2 (n0 ^ 2 / 4) (n1 ^ 2 / 4) (n2 ^ 2 / 4) (1 / 4) q0 q1 q2 qb + s ^ 2 * lgF3 n0 n1 n2 t0 t1 t2 tb q0 q1 q2 qb +
    lgF5 n0 n1 n2 r0 r1 r2 rb p0 p1 p2 pb + s ^ 2 * lgF7 s n0 n1 n2 r0 r1 r2 rb p0 p1 p2 pb

theorem lg_alg (s n0 n1 n2 x0 x1 x2 xb d0 d1 d2 db r0 r1 r2 rb t0 t1 t2 tb p0 p1 p2 pb q0 q1 q2 qb g0 g1 g2 gb : ℝ)
    (hn : n0 ^ 2 + n1 ^ 2 + n2 ^ 2 = 1)
    (hx0 : x0 = s ^ 2 * r0) (hx1 : x1 = s ^ 2 * r1) (hx2 : x2 = s ^ 2 * r2) (hxb : xb = s ^ 2 * rb)
    (hd0 : d0 = n0 / 2 * (s * p0)) (hd1 : d1 = n1 / 2 * (s * p1)) (hd2 : d2 = n2 / 2 * (s * p2)) (hdb : db = s * pb / 2)
    (hr0 : r0 = n0 ^ 2 / 4 + s ^ 2 * t0) (hr1 : r1 = n1 ^ 2 / 4 + s ^ 2 * t1) (hr2 : r2 = n2 ^ 2 / 4 + s ^ 2 * t2)
    (hrb : rb = 1 / 4 + s ^ 2 * tb)
    (hp0 : p0 = n0 + s ^ 2 * q0) (hp1 : p1 = n1 + s ^ 2 * q1) (hp2 : p2 = n2 + s ^ 2 * q2) (hpb : pb = 1 + s ^ 2 * qb)
    (hq0 : q0 = -n0 ^ 3 / 6 + s ^ 2 * g0) (hq1 : q1 = -n1 ^ 3 / 6 + s ^ 2 * g1) (hq2 : q2 = -n2 ^ 3 / 6 + s ^ 2 * g2)
    (hqb : qb = 1 / 6 + s ^ 2 * gb) :
    lgNd x0 x1 x2 xb d0 d1 d2 db = s ^ 5 * lgE5 s n0 n1 n2 r0 r1 r2 rb t0 t1 t2 tb p0 p1 p2 pb q0 q1 q2 qb g0 g1 g2 gb := by
  subst hx0 hx1 hx2 hxb hd0 hd1 hd2 hdb
  unfold lgNd lgRd lgP4d ltR lgE5 lgF3 lgF5 lgF7 lgF7a lgF7b lgF7c lgF7d
  linear_combination (25*n0*p0*s^3 - 23*n1*p1*s^3 - 23*n2*p2*s^3 + 23*pb*s^3) * hr0 +
    (-23*n0*p0*s^3 + 25*n1*p1*s^3 - 23*n2*p2*s^3 + 23*pb*s^3) * hr1 +
    (-23*n0*p0*s^3 - 23*n1*p1*s^3 + 25*n2*p2*s^3 + 23*pb*s^3) * hr2 +
    (23*n0*p0*s^3 + 23*n1*p1*s^3 + 23*n2*p2*s^3 + 25*pb*s^3) * hrb +
    (25*n0^3*s^3/4 - 23*n0*n1^2*s^3/4 - 23*n0*n2^2*s^3/4 + 25*n0*s^5*t0 - 23*n0*s^5*t1 - 23*n0*s^5*t2 + 23*n0*s^5*tb + 23*n0*s^3/4 + 72*n0*s) * hp0 +
    (-23*n0^2*n1*s^3/4 + 25*n1^3*s^3/4 - 23*n1*n2^2*s^3/4 - 23*n1*s^5*t0 + 25*n1*s^5*t1 - 23*n1*s^5*t2 + 23*n1*s^5*tb + 23*n1*s^3/4 + 72*n1*s) * hp1 +
    (-23*n0^2*n2*s^3/4 - 23*n1^2*n2*s^3/4 + 25*n2^3*s^3/4 - 23*n2*s^5*t0 - 23*n2*s^5*t1 + 25*n2*s^5*t2 + 23*n2*s^5*tb + 23*n2*s^3/4 + 72*n2*s) * hp2 +
    (23*n0^2*s^3/4 + 23*n1^2*s^3/4 + 23*n2^2*s^3/4 + 23*s^5*t0 + 23*s^5*t1 + 23*s^5*t2 + 25*s^5*tb + 25*s^3/4 - 72*s) * hpb +
    (72*n0*s^3) * hq0 +
    (72*n1*s^3) * hq1 +
    (72*n2*s^3) * hq2 +
    (-72*s^3) * hqb +
    (-23*n0^2*s^3/4 - 23*n1^2*s^3/4 - 23*n2^2*s^3/4 + 23*s^3/4 + 72*s) * hn

theorem lg_val (n0 n1 n2 : ℝ) (hn : n0 ^ 2 + n1 ^ 2 + n2 ^ 2 = 1) :
    lgE5 0 n0 n1 n2 (n0 ^ 2 / 4) (n1 ^ 2 / 4) (n2 ^ 2 / 4) (1 / 4) (-n0 ^ 4 / 48) (-n1 ^ 4 / 48) (-n2 ^ 4 / 48) (1 / 48)
      n0 n1 n2 1 (-n0 ^ 3 / 6) (-n1 ^ 3 / 6) (-n2 ^ 3 / 6) (1 / 6) (n0 ^ 5 / 120) (n1 ^ 5 / 120) (n2 ^ 5 / 120) (1 / 120) =
      6 * (-3 / 5 * (1 - (n0 ^ 6 + n1 ^ 6 + n2 ^ 6))) := by
  unfold lgE5 lgF3 lgF5
  linear_combination (-73*n0^4/16 + 33*n0^2*n1^2/8 + 33*n0^2*n2^2/8 - 33*n0^2/8 - 73*n1^4/16 + 33*n1^2*n2^2/8 - 33*n1^2/8 - 73*n2^4/16 - 33*n2^2/8 - 73/16) * hn

theorem lg_sincTerm_antitone (x : ℝ) (hx : x ^ 2 ≤ 1) :
    Antitone (fun n : ℕ => (x ^ 2) ^ n / ((2 * n + 1).factorial : ℝ)) := by
  refine antitone_nat_of_succ_le (fun n => ?_)
  have hf : ((2 * (n + 1) + 1).factorial : ℝ) = ((2 * n + 3) * (2 * n + 2) : ℝ) * ((2 * n + 1).factorial : ℝ) := by
    rw [show 2 * (n + 1) + 1 = (2 * n + 1 + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  rw [hf, pow_succ]
  have h0 : 0 ≤ (x ^ 2) ^ n := by positivity
  have hF : 0 < ((2 * n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hk : (1 : ℝ) ≤ (2 * n + 3) * (2 * n + 2) := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [div_le_div_iff₀ (by positivity) hF]
  have hxK : x ^ 2 ≤ (2 * n + 3) * (2 * n + 2) := le_trans hx hk
  have := mul_le_mul_of_nonneg_left hxK (mul_nonneg h0 hF.le)
  nlinarith [this]

theorem lg_sin_bound (x : ℝ) (hx : x ^ 2 ≤ 1) :
    |Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120)| ≤ |x| ^ 7 / 5040 := by
  rcases eq_or_ne x 0 with h0 | h0
  · subst h0
    simp
  have hs := (Real.hasSum_sin x).div_const x
  have hl : Tendsto (fun N => ∑ i ∈ range N, (-1 : ℝ) ^ i * ((x ^ 2) ^ i / ((2 * i + 1).factorial : ℝ))) atTop
      (𝓝 (Real.sin x / x)) := by
    have := hs.tendsto_sum_nat
    refine this.congr (fun N => Finset.sum_congr rfl (fun i _ => ?_))
    rw [show x ^ (2 * i + 1) = (x ^ 2) ^ i * x by rw [pow_succ, pow_mul]]
    field_simp
  have h1 := (lg_sincTerm_antitone x hx).alternating_series_le_tendsto hl 2
  have h2 := (lg_sincTerm_antitone x hx).tendsto_le_alternating_series hl 1
  have e1 : ∑ i ∈ range (2 * 2), (-1 : ℝ) ^ i * ((x ^ 2) ^ i / ((2 * i + 1).factorial : ℝ)) =
      1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring
  have e2 : ∑ i ∈ range (2 * 1 + 1), (-1 : ℝ) ^ i * ((x ^ 2) ^ i / ((2 * i + 1).factorial : ℝ)) =
      1 - x ^ 2 / 6 + x ^ 4 / 120 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring
  rw [e1] at h1
  rw [e2] at h2
  have hsx : Real.sin x = x * (Real.sin x / x) := by field_simp
  have key : Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120) = x * (Real.sin x / x - (1 - x ^ 2 / 6 + x ^ 4 / 120)) := by
    rw [mul_sub, ← hsx]
    ring
  have hb : |Real.sin x / x - (1 - x ^ 2 / 6 + x ^ 4 / 120)| ≤ x ^ 6 / 5040 := by
    rw [abs_le]
    constructor <;> linarith
  rw [key, abs_mul]
  have h6 : x ^ 6 = |x| ^ 6 := by rw [show x ^ 6 = (x ^ 2) ^ 3 by ring, ← sq_abs]; ring
  rw [h6] at hb
  calc |x| * |Real.sin x / x - (1 - x ^ 2 / 6 + x ^ 4 / 120)| ≤ |x| * (|x| ^ 6 / 5040) :=
        mul_le_mul_of_nonneg_left hb (abs_nonneg x)
    _ = |x| ^ 7 / 5040 := by ring

theorem lg_sinh_bound (x : ℝ) (hx : |x| ≤ 1) :
    |Real.sinh x - (x + x ^ 3 / 6 + x ^ 5 / 120)| ≤ |x| ^ 7 / 4410 := by
  have h1 := Real.exp_bound hx (n := 7) (by norm_num)
  have h2 := Real.exp_bound (x := -x) (by rwa [abs_neg]) (n := 7) (by norm_num)
  rw [abs_neg] at h2
  have e : (∑ i ∈ range 7, x ^ i / (i.factorial : ℝ) - ∑ i ∈ range 7, (-x) ^ i / (i.factorial : ℝ)) / 2 =
      x + x ^ 3 / 6 + x ^ 5 / 120 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring
  have hK : ((Nat.succ 7 : ℕ) : ℝ) / (((Nat.factorial 7 : ℕ) : ℝ) * ((7 : ℕ) : ℝ)) = 1 / 4410 := by
    norm_num [Nat.factorial]
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 h2
  push_cast at a1 a2 hK
  rw [hK] at a1 a2
  rw [Real.sinh_eq, ← e, abs_le]
  constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2]

theorem lg_sq_lim {f : ℝ → ℝ} {L K : ℝ} (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), |f s - L| ≤ s ^ 2 * K) :
    Tendsto f (𝓝[>] 0) (𝓝 L) := by
  have hlo : Tendsto (fun s : ℝ => L - s ^ 2 * K) (𝓝[>] 0) (𝓝 L) := by
    have hc : Continuous (fun s : ℝ => L - s ^ 2 * K) := by fun_prop
    refine bd_lim_eq ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    simp
  have hhi : Tendsto (fun s : ℝ => L + s ^ 2 * K) (𝓝[>] 0) (𝓝 L) := by
    have hc : Continuous (fun s : ℝ => L + s ^ 2 * K) := by fun_prop
    refine bd_lim_eq ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [h] with s hs
    linarith [(abs_le.1 hs).1]
  · filter_upwards [h] with s hs
    linarith [(abs_le.1 hs).2]

theorem lg_g_lim (c : ℝ) :
    Tendsto (fun s : ℝ => (Real.sin (s * c) - s * c + s ^ 3 * c ^ 3 / 6) / s ^ 5) (𝓝[>] 0) (𝓝 (c ^ 5 / 120)) := by
  have hy : ∀ᶠ s in 𝓝[>] (0 : ℝ), (s * c) ^ 2 ≤ 1 := by
    have h : Continuous (fun s : ℝ => (s * c) ^ 2) := by fun_prop
    have h0 : (fun s : ℝ => (s * c) ^ 2) 0 < 1 := by simp
    exact nhdsWithin_le_nhds ((h.tendsto 0).eventually (eventually_le_nhds h0))
  refine lg_sq_lim (K := |c| ^ 7 / 5040) ?_
  filter_upwards [hy, self_mem_nhdsWithin] with s hy hs
  have hs0 : 0 < s := hs
  have hs5 : 0 < s ^ 5 := by positivity
  have hb := lg_sin_bound (s * c) hy
  have key : (Real.sin (s * c) - s * c + s ^ 3 * c ^ 3 / 6) / s ^ 5 - c ^ 5 / 120 =
      (Real.sin (s * c) - (s * c - (s * c) ^ 3 / 6 + (s * c) ^ 5 / 120)) / s ^ 5 := by
    field_simp
    ring
  rw [key, abs_div, abs_of_pos hs5, div_le_iff₀ hs5]
  have e : |s * c| ^ 7 = s ^ 7 * |c| ^ 7 := by rw [abs_mul, abs_of_pos hs0, mul_pow]
  rw [e] at hb
  calc |Real.sin (s * c) - (s * c - (s * c) ^ 3 / 6 + (s * c) ^ 5 / 120)| ≤ s ^ 7 * |c| ^ 7 / 5040 := hb
    _ = s ^ 2 * (|c| ^ 7 / 5040) * s ^ 5 := by ring

theorem lg_gb_lim : Tendsto (fun s : ℝ => (Real.sinh s - s - s ^ 3 / 6) / s ^ 5) (𝓝[>] 0) (𝓝 (1 / 120)) := by
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT (by norm_num)
  refine lg_sq_lim (K := 1 / 4410) ?_
  filter_upwards [h1] with s hs
  have hs0 : 0 < s := hs.1
  have hs5 : 0 < s ^ 5 := by positivity
  have hb := lg_sinh_bound s (by rw [abs_of_pos hs0]; exact hs.2)
  have key : (Real.sinh s - s - s ^ 3 / 6) / s ^ 5 - 1 / 120 = (Real.sinh s - (s + s ^ 3 / 6 + s ^ 5 / 120)) / s ^ 5 := by
    field_simp
    ring
  rw [key, abs_div, abs_of_pos hs5, div_le_iff₀ hs5]
  rw [abs_of_pos hs0] at hb
  calc |Real.sinh s - (s + s ^ 3 / 6 + s ^ 5 / 120)| ≤ s ^ 7 / 4410 := hb
    _ = s ^ 2 * (1 / 4410) * s ^ 5 := by ring

theorem lg_q_lim (c : ℝ) : Tendsto (fun s : ℝ => (Real.sin (s * c) - s * c) / s ^ 3) (𝓝[>] 0) (𝓝 (-c ^ 3 / 6)) := by
  have L := (lt_s2.mul (lg_g_lim c)).const_add (-c ^ 3 / 6)
  refine bd_lim_eq (L.congr' ?_) (by ring)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := ne_of_gt (Set.mem_Ioi.1 hs)
  field_simp
  ring

theorem lg_p_lim (c : ℝ) : Tendsto (fun s : ℝ => Real.sin (s * c) / s) (𝓝[>] 0) (𝓝 c) := by
  have L := (lt_s2.mul (lg_q_lim c)).const_add c
  refine bd_lim_eq (L.congr' ?_) (by ring)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := ne_of_gt (Set.mem_Ioi.1 hs)
  field_simp
  ring

theorem lg_qb_lim : Tendsto (fun s : ℝ => (Real.sinh s - s) / s ^ 3) (𝓝[>] 0) (𝓝 (1 / 6)) := by
  have L := (lt_s2.mul lg_gb_lim).const_add (1 / 6)
  refine bd_lim_eq (L.congr' ?_) (by ring)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := ne_of_gt (Set.mem_Ioi.1 hs)
  field_simp
  ring

theorem lg_pb_lim : Tendsto (fun s : ℝ => Real.sinh s / s) (𝓝[>] 0) (𝓝 1) := by
  have L := (lt_s2.mul lg_qb_lim).const_add 1
  refine bd_lim_eq (L.congr' ?_) (by ring)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := ne_of_gt (Set.mem_Ioi.1 hs)
  field_simp
  ring

theorem lg_lim8 {f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2))
    {g0 g1 g2 g3 g4 g5 g6 g7 : ℝ → ℝ} {x0 x1 x2 x3 x4 x5 x6 x7 : ℝ} (h0 : Tendsto g0 (𝓝[>] 0) (𝓝 x0)) (h1 : Tendsto g1 (𝓝[>] 0) (𝓝 x1)) (h2 : Tendsto g2 (𝓝[>] 0) (𝓝 x2)) (h3 : Tendsto g3 (𝓝[>] 0) (𝓝 x3)) (h4 : Tendsto g4 (𝓝[>] 0) (𝓝 x4)) (h5 : Tendsto g5 (𝓝[>] 0) (𝓝 x5)) (h6 : Tendsto g6 (𝓝[>] 0) (𝓝 x6)) (h7 : Tendsto g7 (𝓝[>] 0) (𝓝 x7)) :
    Tendsto (fun s => f (g0 s) (g1 s) (g2 s) (g3 s) (g4 s) (g5 s) (g6 s) (g7 s)) (𝓝[>] 0) (𝓝 (f x0 x1 x2 x3 x4 x5 x6 x7)) :=
  (hf.tendsto (x0, x1, x2, x3, x4, x5, x6, x7)).comp (h0.prodMk_nhds (h1.prodMk_nhds (h2.prodMk_nhds (h3.prodMk_nhds (h4.prodMk_nhds (h5.prodMk_nhds (h6.prodMk_nhds h7)))))))

theorem lg_lim9 {f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2))
    {g0 g1 g2 g3 g4 g5 g6 g7 g8 : ℝ → ℝ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℝ} (h0 : Tendsto g0 (𝓝[>] 0) (𝓝 x0)) (h1 : Tendsto g1 (𝓝[>] 0) (𝓝 x1)) (h2 : Tendsto g2 (𝓝[>] 0) (𝓝 x2)) (h3 : Tendsto g3 (𝓝[>] 0) (𝓝 x3)) (h4 : Tendsto g4 (𝓝[>] 0) (𝓝 x4)) (h5 : Tendsto g5 (𝓝[>] 0) (𝓝 x5)) (h6 : Tendsto g6 (𝓝[>] 0) (𝓝 x6)) (h7 : Tendsto g7 (𝓝[>] 0) (𝓝 x7)) (h8 : Tendsto g8 (𝓝[>] 0) (𝓝 x8)) :
    Tendsto (fun s => f (g0 s) (g1 s) (g2 s) (g3 s) (g4 s) (g5 s) (g6 s) (g7 s) (g8 s)) (𝓝[>] 0) (𝓝 (f x0 x1 x2 x3 x4 x5 x6 x7 x8)) :=
  (hf.tendsto (x0, x1, x2, x3, x4, x5, x6, x7, x8)).comp (h0.prodMk_nhds (h1.prodMk_nhds (h2.prodMk_nhds (h3.prodMk_nhds (h4.prodMk_nhds (h5.prodMk_nhds (h6.prodMk_nhds (h7.prodMk_nhds h8))))))))

theorem lg_F5_cont (n0 n1 n2 : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      lgF5 n0 n1 n2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2) := by
  unfold lgF5
  fun_prop

theorem lg_F7_cont (n0 n1 n2 : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      lgF7 p.1 n0 n1 n2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2) := by
  unfold lgF7 lgF7a lgF7b lgF7c lgF7d
  fun_prop

theorem lg_F3_cont (n0 n1 n2 : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      lgF3 n0 n1 n2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2) := by
  unfold lgF3
  fun_prop

theorem lg_E5_lim (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    Tendsto (fun s : ℝ => lgE5 s (n 0) (n 1) (n 2) (ltAl (n 0) s / s ^ 2) (ltAl (n 1) s / s ^ 2) (ltAl (n 2) s / s ^ 2) (ltBe s / s ^ 2) ((ltAl (n 0) s - s ^ 2 * n 0 ^ 2 / 4) / s ^ 4) ((ltAl (n 1) s - s ^ 2 * n 1 ^ 2 / 4) / s ^ 4) ((ltAl (n 2) s - s ^ 2 * n 2 ^ 2 / 4) / s ^ 4) ((ltBe s - s ^ 2 / 4) / s ^ 4) (Real.sin (s * n 0) / s) (Real.sin (s * n 1) / s) (Real.sin (s * n 2) / s) (Real.sinh s / s) ((Real.sin (s * n 0) - s * n 0) / s ^ 3) ((Real.sin (s * n 1) - s * n 1) / s ^ 3) ((Real.sin (s * n 2) - s * n 2) / s ^ 3) ((Real.sinh s - s) / s ^ 3) ((Real.sin (s * n 0) - s * n 0 + s ^ 3 * n 0 ^ 3 / 6) / s ^ 5) ((Real.sin (s * n 1) - s * n 1 + s ^ 3 * n 1 ^ 3 / 6) / s ^ 5) ((Real.sin (s * n 2) - s * n 2 + s ^ 3 * n 2 ^ 3 / 6) / s ^ 5) ((Real.sinh s - s - s ^ 3 / 6) / s ^ 5)) (𝓝[>] 0)
      (𝓝 (6 * (-3 / 5 * (1 - (n 0 ^ 6 + n 1 ^ 6 + n 2 ^ 6))))) := by
  have hs : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hc1 : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds
  have hn0 : Tendsto (fun _ : ℝ => n 0) (𝓝[>] 0) (𝓝 (n 0)) := tendsto_const_nhds
  have hn1 : Tendsto (fun _ : ℝ => n 1) (𝓝[>] 0) (𝓝 (n 1)) := tendsto_const_nhds
  have hn2 : Tendsto (fun _ : ℝ => n 2) (𝓝[>] 0) (𝓝 (n 2)) := tendsto_const_nhds
  have hx0 : Tendsto (fun _ : ℝ => n 0 ^ 2 / 4) (𝓝[>] 0) (𝓝 (n 0 ^ 2 / 4)) := tendsto_const_nhds
  have hx1 : Tendsto (fun _ : ℝ => n 1 ^ 2 / 4) (𝓝[>] 0) (𝓝 (n 1 ^ 2 / 4)) := tendsto_const_nhds
  have hx2 : Tendsto (fun _ : ℝ => n 2 ^ 2 / 4) (𝓝[>] 0) (𝓝 (n 2 ^ 2 / 4)) := tendsto_const_nhds
  have hxb : Tendsto (fun _ : ℝ => (1 : ℝ) / 4) (𝓝[>] 0) (𝓝 (1 / 4)) := tendsto_const_nhds
  have P1 := (((((lg_g_lim (n 0)).const_mul (n 0)).add ((lg_g_lim (n 1)).const_mul (n 1))).add
    ((lg_g_lim (n 2)).const_mul (n 2))).sub lg_gb_lim).const_mul 72
  have P2 := lg_lim8 (lg_F3_cont (n 0) (n 1) (n 2)) (lt_t_lim (n 0)) (lt_t_lim (n 1)) (lt_t_lim (n 2)) lt_tb_lim
    hn0 hn1 hn2 hc1
  have P3 := lg_lim8 (lg_F3_cont (n 0) (n 1) (n 2)) hx0 hx1 hx2 hxb
    (lg_q_lim (n 0)) (lg_q_lim (n 1)) (lg_q_lim (n 2)) lg_qb_lim
  have P4 := lt_s2.mul (lg_lim8 (lg_F3_cont (n 0) (n 1) (n 2)) (lt_t_lim (n 0)) (lt_t_lim (n 1)) (lt_t_lim (n 2))
    lt_tb_lim (lg_q_lim (n 0)) (lg_q_lim (n 1)) (lg_q_lim (n 2)) lg_qb_lim)
  have P5 := lg_lim8 (lg_F5_cont (n 0) (n 1) (n 2)) (lt_r_lim (n 0)) (lt_r_lim (n 1)) (lt_r_lim (n 2)) lt_rb_lim
    (lg_p_lim (n 0)) (lg_p_lim (n 1)) (lg_p_lim (n 2)) lg_pb_lim
  have P6 := lt_s2.mul (lg_lim9 (f := fun s r0 r1 r2 rb p0 p1 p2 pb => lgF7 s (n 0) (n 1) (n 2) r0 r1 r2 rb p0 p1 p2 pb)
    (lg_F7_cont (n 0) (n 1) (n 2)) hs (lt_r_lim (n 0)) (lt_r_lim (n 1)) (lt_r_lim (n 2))
    lt_rb_lim (lg_p_lim (n 0)) (lg_p_lim (n 1)) (lg_p_lim (n 2)) lg_pb_lim)
  have L := ((((P1.add P2).add P3).add P4).add P5).add P6
  refine bd_lim_eq (L.congr' (Eventually.of_forall (fun s => ?_))) ?_
  · unfold lgE5
    rfl
  · rw [← lg_val (n 0) (n 1) (n 2) hn]
    unfold lgE5
    ring

theorem lg_Nd_lim (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    Tendsto (fun s : ℝ => lgNd (ltAl (n 0) s) (ltAl (n 1) s) (ltAl (n 2) s) (ltBe s) (n 0 / 2 * Real.sin (s * n 0)) (n 1 / 2 * Real.sin (s * n 1)) (n 2 / 2 * Real.sin (s * n 2)) (Real.sinh s / 2) / s ^ 5) (𝓝[>] 0)
      (𝓝 (6 * (-3 / 5 * (1 - (n 0 ^ 6 + n 1 ^ 6 + n 2 ^ 6))))) := by
  refine (lg_E5_lim n hn).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := ne_of_gt (Set.mem_Ioi.1 hs)
  have key := lg_alg s (n 0) (n 1) (n 2) (ltAl (n 0) s) (ltAl (n 1) s) (ltAl (n 2) s) (ltBe s)
    (n 0 / 2 * Real.sin (s * n 0)) (n 1 / 2 * Real.sin (s * n 1)) (n 2 / 2 * Real.sin (s * n 2)) (Real.sinh s / 2)
    (ltAl (n 0) s / s ^ 2) (ltAl (n 1) s / s ^ 2) (ltAl (n 2) s / s ^ 2) (ltBe s / s ^ 2)
    ((ltAl (n 0) s - s ^ 2 * n 0 ^ 2 / 4) / s ^ 4) ((ltAl (n 1) s - s ^ 2 * n 1 ^ 2 / 4) / s ^ 4) ((ltAl (n 2) s - s ^ 2 * n 2 ^ 2 / 4) / s ^ 4) ((ltBe s - s ^ 2 / 4) / s ^ 4)
    (Real.sin (s * n 0) / s) (Real.sin (s * n 1) / s) (Real.sin (s * n 2) / s) (Real.sinh s / s)
    ((Real.sin (s * n 0) - s * n 0) / s ^ 3) ((Real.sin (s * n 1) - s * n 1) / s ^ 3) ((Real.sin (s * n 2) - s * n 2) / s ^ 3) ((Real.sinh s - s) / s ^ 3)
    ((Real.sin (s * n 0) - s * n 0 + s ^ 3 * n 0 ^ 3 / 6) / s ^ 5) ((Real.sin (s * n 1) - s * n 1 + s ^ 3 * n 1 ^ 3 / 6) / s ^ 5) ((Real.sin (s * n 2) - s * n 2 + s ^ 3 * n 2 ^ 3 / 6) / s ^ 5) ((Real.sinh s - s - s ^ 3 / 6) / s ^ 5) hn
    (by field_simp) (by field_simp) (by field_simp) (by field_simp)
    (by field_simp) (by field_simp) (by field_simp) (by field_simp)
    (by field_simp; ring) (by field_simp; ring) (by field_simp; ring) (by field_simp; ring)
    (by field_simp; ring) (by field_simp; ring) (by field_simp; ring) (by field_simp; ring)
    (by field_simp; ring) (by field_simp; ring) (by field_simp; ring) (by field_simp; ring)
  rw [key, mul_div_cancel_left₀ _ (pow_ne_zero 5 hs0)]

theorem lg_al_deriv (c s : ℝ) : HasDerivAt (fun x => ltAl c x) (c / 2 * Real.sin (s * c)) s := by
  have h1 : HasDerivAt (fun x : ℝ => x * c / 2) (c / 2) s := (hasDerivAt_mul_const c).div_const 2
  have hc := h1.cos
  have h := (hc.mul hc).const_sub 1
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall (fun x => ?_))
  · have e := Real.sin_two_mul (s * c / 2)
    rw [show 2 * (s * c / 2) = s * c by ring] at e
    rw [e]
    ring
  · simp only [ltAl, Pi.mul_apply]
    ring

theorem lg_be_deriv (s : ℝ) : HasDerivAt ltBe (Real.sinh s / 2) s := by
  have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) s := (hasDerivAt_id' s).div_const 2
  have hc := h1.cosh
  have h := (hc.mul hc).sub_const 1
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall (fun x => ?_))
  · have e := Real.sinh_two_mul (s / 2)
    rw [show 2 * (s / 2) = s by ring] at e
    rw [e]
    ring
  · simp only [ltBe, Pi.mul_apply]
    ring

theorem lg_R_deriv {f0 f1 f2 fb : ℝ → ℝ} {d0 d1 d2 db s : ℝ} (h0 : HasDerivAt f0 d0 s) (h1 : HasDerivAt f1 d1 s)
    (h2 : HasDerivAt f2 d2 s) (hb : HasDerivAt fb db s) :
    HasDerivAt (fun x => ltR (f0 x) (f1 x) (f2 x) (fb x)) (lgRd (f0 s) (f1 s) (f2 s) (fb s) d0 d1 d2 db) s := by
  have h := (((((((((((((((((((h0.mul h1).mul h2).mul hb).const_mul (-12 : ℝ)).add
      (((h0.mul h1).mul h2).const_mul (-8 : ℝ))).add
      (((h0.mul h1).mul hb).const_mul (8 : ℝ))).add
      ((h0.mul h1).const_mul (2 : ℝ))).add
      (((h0.mul h2).mul hb).const_mul (8 : ℝ))).add
      ((h0.mul h2).const_mul (2 : ℝ))).add
      ((h0.mul hb).const_mul (-2 : ℝ))).add
      (h0.const_mul (-5 : ℝ))).add
      (((h1.mul h2).mul hb).const_mul (8 : ℝ))).add
      ((h1.mul h2).const_mul (2 : ℝ))).add
      ((h1.mul hb).const_mul (-2 : ℝ))).add
      (h1.const_mul (-5 : ℝ))).add
      ((h2.mul hb).const_mul (-2 : ℝ))).add
      (h2.const_mul (-5 : ℝ))).add
      (hb.const_mul (5 : ℝ))).add
      (hasDerivAt_const s (-8 : ℝ)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall (fun x => ?_))
  · simp only [lgRd, Pi.mul_apply]
    ring
  · simp only [ltR, Pi.mul_apply, Pi.add_apply]
    ring

theorem lg_P4_deriv {f0 f1 f2 fb : ℝ → ℝ} {d0 d1 d2 db s : ℝ} (h0 : HasDerivAt f0 d0 s) (h1 : HasDerivAt f1 d1 s)
    (h2 : HasDerivAt f2 d2 s) (hb : HasDerivAt fb db s) :
    HasDerivAt (fun x => (1 - f0 x) * (1 - f1 x) * (1 - f2 x) * (1 + fb x))
      (lgP4d (f0 s) (f1 s) (f2 s) (fb s) d0 d1 d2 db) s := by
  have h := (((h0.const_sub 1).mul (h1.const_sub 1)).mul (h2.const_sub 1)).mul (hb.const_add 1)
  refine h.congr_deriv ?_
  simp only [lgP4d, Pi.mul_apply]
  ring

theorem lg_N_deriv {f0 f1 f2 fb : ℝ → ℝ} {d0 d1 d2 db s : ℝ} (h0 : HasDerivAt f0 d0 s) (h1 : HasDerivAt f1 d1 s)
    (h2 : HasDerivAt f2 d2 s) (hb : HasDerivAt fb db s) :
    HasDerivAt (fun x => ltN (f0 x) (f1 x) (f2 x) (fb x)) (lgNd (f0 s) (f1 s) (f2 s) (fb s) d0 d1 d2 db) s := by
  have hR := lg_R_deriv h0 h1 h2 hb
  have hP := lg_P4_deriv h0 h1 h2 hb
  have h := (hR.mul hR).sub (hP.const_mul 64)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall (fun x => ?_))
  · unfold lgNd
    ring
  · simp only [ltN, Pi.mul_apply, Pi.sub_apply]
    ring

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

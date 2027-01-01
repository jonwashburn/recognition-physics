import RecognitionPhysics.Derivation.Foundation.HylleraasPolyIntegral

namespace RecognitionPhysics.Derivation.Foundation.HylleraasPolyAlg

open MeasureTheory Set Real HylleraasMoments HylleraasPolyIntegral

noncomputable section

abbrev Mono := ℚ × ℕ × ℕ × ℕ

abbrev PolyL := List Mono

def evm (m : Mono) (s t u : ℝ) : ℝ := (m.1 : ℝ) * s ^ m.2.1 * t ^ m.2.2.1 * u ^ m.2.2.2

def ev (p : PolyL) (s t u : ℝ) : ℝ := (p.map fun m => evm m s t u).sum

theorem ev_nil (s t u : ℝ) : ev [] s t u = 0 := rfl

theorem ev_cons (m : Mono) (p : PolyL) (s t u : ℝ) : ev (m :: p) s t u = evm m s t u + ev p s t u := by
  simp [ev]

theorem ev_append (p q : PolyL) (s t u : ℝ) : ev (p ++ q) s t u = ev p s t u + ev q s t u := by
  simp [ev]

def mulm (m n : Mono) : Mono := (m.1 * n.1, m.2.1 + n.2.1, m.2.2.1 + n.2.2.1, m.2.2.2 + n.2.2.2)

theorem evm_mulm (m n : Mono) (s t u : ℝ) : evm (mulm m n) s t u = evm m s t u * evm n s t u := by
  simp only [evm, mulm]; push_cast; ring

def mul (p q : PolyL) : PolyL := p.flatMap fun m => q.map fun n => mulm m n

theorem ev_mul (p q : PolyL) (s t u : ℝ) : ev (mul p q) s t u = ev p s t u * ev q s t u := by
  induction p with
  | nil => simp [mul, ev]
  | cons m p ih =>
    have hm : ev (q.map fun n => mulm m n) s t u = evm m s t u * ev q s t u := by
      simp only [ev, List.map_map]
      rw [← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro n _
      simp [Function.comp, evm_mulm]
    have : mul (m :: p) q = (q.map fun n => mulm m n) ++ mul p q := by simp [mul]
    rw [this, ev_append, hm, ih, ev_cons]
    ring

def smul (c : ℚ) (p : PolyL) : PolyL := p.map fun m => (c * m.1, m.2)

theorem ev_smul (c : ℚ) (p : PolyL) (s t u : ℝ) : ev (smul c p) s t u = c * ev p s t u := by
  simp only [ev, smul, List.map_map]
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro m _
  simp [Function.comp, evm]; ring

def dS (p : PolyL) : PolyL := p.map fun m => (m.1 * m.2.1, m.2.1 - 1, m.2.2.1, m.2.2.2)
def dT (p : PolyL) : PolyL := p.map fun m => (m.1 * m.2.2.1, m.2.1, m.2.2.1 - 1, m.2.2.2)
def dU (p : PolyL) : PolyL := p.map fun m => (m.1 * m.2.2.2, m.2.1, m.2.2.1, m.2.2.2 - 1)

theorem hasDerivAt_evm_s (m : Mono) (s t u : ℝ) :
    HasDerivAt (fun x => evm m x t u) (evm (m.1 * m.2.1, m.2.1 - 1, m.2.2.1, m.2.2.2) s t u) s := by
  have h0 := ((hasDerivAt_pow m.2.1 s).const_mul (m.1 : ℝ)).mul_const (t ^ m.2.2.1 * u ^ m.2.2.2)
  have hf : (fun x => evm m x t u) = fun y => (m.1 : ℝ) * y ^ m.2.1 * (t ^ m.2.2.1 * u ^ m.2.2.2) := by
    funext x; simp only [evm]; ring
  have hv : evm (m.1 * m.2.1, m.2.1 - 1, m.2.2.1, m.2.2.2) s t u =
      (m.1 : ℝ) * ((m.2.1 : ℝ) * s ^ (m.2.1 - 1)) * (t ^ m.2.2.1 * u ^ m.2.2.2) := by
    simp only [evm]; push_cast; ring
  rw [hf, hv]; exact h0

theorem hasDerivAt_evm_t (m : Mono) (s t u : ℝ) :
    HasDerivAt (fun x => evm m s x u) (evm (m.1 * m.2.2.1, m.2.1, m.2.2.1 - 1, m.2.2.2) s t u) t := by
  have h0 := ((hasDerivAt_pow m.2.2.1 t).const_mul ((m.1 : ℝ) * s ^ m.2.1)).mul_const (u ^ m.2.2.2)
  have hf : (fun x => evm m s x u) = fun y => (m.1 : ℝ) * s ^ m.2.1 * y ^ m.2.2.1 * u ^ m.2.2.2 := by
    funext x; simp only [evm]
  have hv : evm (m.1 * m.2.2.1, m.2.1, m.2.2.1 - 1, m.2.2.2) s t u =
      (m.1 : ℝ) * s ^ m.2.1 * ((m.2.2.1 : ℝ) * t ^ (m.2.2.1 - 1)) * u ^ m.2.2.2 := by
    simp only [evm]; push_cast; ring
  rw [hf, hv]; exact h0

theorem hasDerivAt_evm_u (m : Mono) (s t u : ℝ) :
    HasDerivAt (fun x => evm m s t x) (evm (m.1 * m.2.2.2, m.2.1, m.2.2.1, m.2.2.2 - 1) s t u) u := by
  have h0 := (hasDerivAt_pow m.2.2.2 u).const_mul ((m.1 : ℝ) * s ^ m.2.1 * t ^ m.2.2.1)
  have hf : (fun x => evm m s t x) = fun y => (m.1 : ℝ) * s ^ m.2.1 * t ^ m.2.2.1 * y ^ m.2.2.2 := by
    funext x; simp only [evm]
  have hv : evm (m.1 * m.2.2.2, m.2.1, m.2.2.1, m.2.2.2 - 1) s t u =
      (m.1 : ℝ) * s ^ m.2.1 * t ^ m.2.2.1 * ((m.2.2.2 : ℝ) * u ^ (m.2.2.2 - 1)) := by
    simp only [evm]; push_cast; ring
  rw [hf, hv]; exact h0

theorem hasDerivAt_ev_s (p : PolyL) (s t u : ℝ) :
    HasDerivAt (fun x => ev p x t u) (ev (dS p) s t u) s := by
  induction p with
  | nil => simpa [ev, dS] using hasDerivAt_const s (0 : ℝ)
  | cons m p ih =>
    have e1 : (fun x => ev (m :: p) x t u) = fun x => evm m x t u + ev p x t u := by
      funext x; exact ev_cons m p x t u
    have e2 : ev (dS (m :: p)) s t u =
        evm (m.1 * m.2.1, m.2.1 - 1, m.2.2.1, m.2.2.2) s t u + ev (dS p) s t u := by
      simp only [dS, List.map_cons]; exact ev_cons _ _ _ _ _
    rw [e1, e2]; exact (hasDerivAt_evm_s m s t u).add ih

theorem hasDerivAt_ev_t (p : PolyL) (s t u : ℝ) :
    HasDerivAt (fun x => ev p s x u) (ev (dT p) s t u) t := by
  induction p with
  | nil => simpa [ev, dT] using hasDerivAt_const t (0 : ℝ)
  | cons m p ih =>
    have e1 : (fun x => ev (m :: p) s x u) = fun x => evm m s x u + ev p s x u := by
      funext x; exact ev_cons m p s x u
    have e2 : ev (dT (m :: p)) s t u =
        evm (m.1 * m.2.2.1, m.2.1, m.2.2.1 - 1, m.2.2.2) s t u + ev (dT p) s t u := by
      simp only [dT, List.map_cons]; exact ev_cons _ _ _ _ _
    rw [e1, e2]; exact (hasDerivAt_evm_t m s t u).add ih

theorem hasDerivAt_ev_u (p : PolyL) (s t u : ℝ) :
    HasDerivAt (fun x => ev p s t x) (ev (dU p) s t u) u := by
  induction p with
  | nil => simpa [ev, dU] using hasDerivAt_const u (0 : ℝ)
  | cons m p ih =>
    have e1 : (fun x => ev (m :: p) s t x) = fun x => evm m s t x + ev p s t x := by
      funext x; exact ev_cons m p s t x
    have e2 : ev (dU (m :: p)) s t u =
        evm (m.1 * m.2.2.2, m.2.1, m.2.2.1, m.2.2.2 - 1) s t u + ev (dU p) s t u := by
      simp only [dU, List.map_cons]; exact ev_cons _ _ _ _ _
    rw [e1, e2]; exact (hasDerivAt_evm_u m s t u).add ih

theorem continuous_ev (p : PolyL) : Continuous fun q : ℝ × ℝ × ℝ => ev p q.1 q.2.1 q.2.2 := by
  induction p with
  | nil => simpa [ev] using continuous_const
  | cons m p ih =>
    simp only [ev_cons]
    exact (by unfold evm; fun_prop : Continuous fun q : ℝ × ℝ × ℝ => evm m q.1 q.2.1 q.2.2).add ih

def tauQ (B : ℕ) : ℚ := (1 - (-1) ^ (B + 1)) / (B + 1)

def momQ (A B C : ℕ) (κ : ℚ) : ℚ :=
  tauQ B / (B + C + 2) * ((A + B + C + 2).factorial / κ ^ (A + B + C + 3))

theorem momQ_cast (A B C : ℕ) (κ : ℚ) : (momQ A B C κ : ℝ) = mom A B C κ := by
  simp only [momQ, mom, tauQ, tau]; push_cast; ring

def integQ (p : PolyL) (κ : ℚ) : ℚ := (p.map fun m => m.1 * momQ m.2.1 m.2.2.1 m.2.2.2 κ).sum

theorem list_sum_fin {α : Type*} (p : List α) (f : α → ℝ) :
    (p.map f).sum = ∑ i : Fin p.length, f (p.get i) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    show f a + (p.map f).sum = ∑ i : Fin (p.length + 1), f ((a :: p).get i)
    rw [Fin.sum_univ_succ, ih]
    rfl

theorem lintegral_list (p : PolyL) {κ : ℚ} (hκ : (0 : ℝ) < κ)
    (hnn : ∀ s u t, 0 < u → u < s → -u < t → t < u → 0 ≤ ev p s t u * exp (-((κ : ℝ) * s))) :
    ∫⁻ s in Ioi (0 : ℝ), ∫⁻ u in Ioo 0 s, ∫⁻ t in Ioo (-u) u,
        ENNReal.ofReal (ev p s t u * exp (-((κ : ℝ) * s))) =
      ENNReal.ofReal (integQ p κ) := by
  have hpoly : ∀ s t u, ev p s t u * exp (-((κ : ℝ) * s)) =
      poly (Finset.univ : Finset (Fin p.length)) (fun i => ((p.get i).1 : ℝ)) (fun i => (p.get i).2.1)
        (fun i => (p.get i).2.2.1) (fun i => (p.get i).2.2.2) κ s t u := by
    intro s t u
    unfold poly ev
    rw [list_sum_fin, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [evm]; ring
  simp_rw [hpoly]
  rw [lintegral_poly _ _ _ _ _ _ hκ (fun s u t h1 h2 h3 h4 => by rw [← hpoly]; exact hnn s u t h1 h2 h3 h4)]
  congr 1
  unfold integQ
  rw [Rat.cast_list_sum, List.map_map, list_sum_fin]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp, Rat.cast_mul, momQ_cast]

end

end RecognitionPhysics.Derivation.Foundation.HylleraasPolyAlg

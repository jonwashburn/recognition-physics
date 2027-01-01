import RecognitionPhysics.Derivation.Foundation.HylleraasPolyIntegral

namespace RecognitionPhysics.Derivation.Foundation.HylleraasPolyList

open MeasureTheory Set Real HylleraasMoments HylleraasPolyIntegral

structure Mono where
  q : ℚ
  A : ℕ
  B : ℕ
  C : ℕ

abbrev HPoly := List Mono

namespace HPoly

def smul (r : ℚ) (p : HPoly) : HPoly := p.map fun m => ⟨r * m.q, m.A, m.B, m.C⟩

def mulM (m : Mono) (p : HPoly) : HPoly :=
  p.map fun n => ⟨m.q * n.q, m.A + n.A, m.B + n.B, m.C + n.C⟩

def mul : HPoly → HPoly → HPoly
  | [], _ => []
  | m :: p, q => mulM m q ++ mul p q

def ds (p : HPoly) : HPoly := p.map fun m => ⟨m.q * m.A, m.A - 1, m.B, m.C⟩

def dt (p : HPoly) : HPoly := p.map fun m => ⟨m.q * m.B, m.A, m.B - 1, m.C⟩

def du (p : HPoly) : HPoly := p.map fun m => ⟨m.q * m.C, m.A, m.B, m.C - 1⟩

def constQ (p : HPoly) : ℚ :=
  (p.map fun m => if m.A = 0 ∧ m.B = 0 ∧ m.C = 0 then m.q else 0).sum

noncomputable def evalM (m : Mono) (s t u : ℝ) : ℝ := (m.q : ℝ) * (s ^ m.A * t ^ m.B * u ^ m.C)

noncomputable def eval (p : HPoly) (s t u : ℝ) : ℝ := (p.map fun m => evalM m s t u).sum

variable {s t u : ℝ}

@[simp] theorem eval_nil : eval [] s t u = 0 := by simp [eval]

@[simp] theorem eval_cons (m : Mono) (p : HPoly) :
    eval (m :: p) s t u = evalM m s t u + eval p s t u := by simp [eval]

@[simp] theorem eval_append (p q : HPoly) :
    eval (p ++ q) s t u = eval p s t u + eval q s t u := by simp [eval]

theorem eval_smul (r : ℚ) (p : HPoly) : eval (smul r p) s t u = r * eval p s t u := by
  induction p with
  | nil => simp [smul]
  | cons m p ih =>
    simp only [smul, List.map_cons, eval_cons] at ih ⊢
    rw [ih]; simp only [evalM]; push_cast; ring

theorem eval_mulM (m : Mono) (p : HPoly) :
    eval (mulM m p) s t u = evalM m s t u * eval p s t u := by
  induction p with
  | nil => simp [mulM]
  | cons n p ih =>
    simp only [mulM, List.map_cons, eval_cons] at ih ⊢
    rw [ih]; simp only [evalM]; push_cast; ring

theorem eval_mul (p q : HPoly) : eval (mul p q) s t u = eval p s t u * eval q s t u := by
  induction p with
  | nil => simp [mul]
  | cons m p ih => rw [mul, eval_append, eval_mulM, ih, eval_cons]; ring

theorem eval_zero (p : HPoly) : eval p 0 0 0 = (constQ p : ℝ) := by
  induction p with
  | nil => simp [constQ]
  | cons m p ih =>
    rw [eval_cons, ih]
    simp only [constQ, List.map_cons, List.sum_cons, Rat.cast_add]
    congr 1
    simp only [evalM]
    by_cases h : m.A = 0 ∧ m.B = 0 ∧ m.C = 0
    · rw [if_pos h, h.1, h.2.1, h.2.2]; simp
    · rw [if_neg h]
      have : (0 : ℝ) ^ m.A * 0 ^ m.B * 0 ^ m.C = 0 := by
        rcases not_and_or.mp h with h1 | h1
        · rw [zero_pow h1]; ring
        · rcases not_and_or.mp h1 with h2 | h2
          · rw [zero_pow h2]; ring
          · rw [zero_pow h2]; ring
      rw [this]; simp

theorem continuous_eval {X : Type*} [TopologicalSpace X] (p : HPoly) {f g h : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun y => eval p (f y) (g y) (h y) := by
  induction p with
  | nil => simp only [eval_nil]; exact continuous_const
  | cons m p ih =>
    simp only [eval_cons]
    refine Continuous.add ?_ ih
    unfold evalM
    fun_prop

theorem contDiff_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    (p : HPoly) {f g h : E → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (hh : ContDiff ℝ n h) : ContDiff ℝ n fun y => eval p (f y) (g y) (h y) := by
  induction p with
  | nil => simp only [eval_nil]; exact contDiff_const
  | cons m p ih =>
    simp only [eval_cons]
    refine ContDiff.add ?_ ih
    unfold evalM
    fun_prop

theorem hasFDerivAt_evalM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : Mono)
    {f g h : E → ℝ} {f' g' h' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hh : HasFDerivAt h h' x) :
    HasFDerivAt (fun y => evalM m (f y) (g y) (h y))
      ((((m.q * m.A : ℚ) : ℝ) * (f x ^ (m.A - 1) * g x ^ m.B * h x ^ m.C)) • f' +
        (((m.q * m.B : ℚ) : ℝ) * (f x ^ m.A * g x ^ (m.B - 1) * h x ^ m.C)) • g' +
        (((m.q * m.C : ℚ) : ℝ) * (f x ^ m.A * g x ^ m.B * h x ^ (m.C - 1))) • h') x := by
  have hA := hf.pow m.A
  have hB := hg.pow m.B
  have hC := hh.pow m.C
  have hAB := hA.mul hB
  have hABC := hAB.mul hC
  have hq := hABC.const_mul (m.q : ℝ)
  refine hq.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul,
    nsmul_eq_mul, Pi.mul_apply]
  push_cast
  ring

theorem hasFDerivAt_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : HPoly)
    {f g h : E → ℝ} {f' g' h' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hh : HasFDerivAt h h' x) :
    HasFDerivAt (fun y => eval p (f y) (g y) (h y))
      (eval (ds p) (f x) (g x) (h x) • f' + eval (dt p) (f x) (g x) (h x) • g' +
        eval (du p) (f x) (g x) (h x) • h') x := by
  induction p with
  | nil =>
    simp only [eval_nil, ds, dt, du, List.map_nil, zero_smul, add_zero]
    exact hasFDerivAt_const 0 x
  | cons m p ih =>
    have hm := hasFDerivAt_evalM m hf hg hh
    simp only [eval_cons]
    refine (hm.add ih).congr_fderiv ?_
    simp only [ds, dt, du, List.map_cons, eval_cons, evalM, add_smul]
    abel

def tauQ (B : ℕ) : ℚ := (1 - (-1) ^ (B + 1)) / (B + 1)

def momQ1 (A B C : ℕ) (κ : ℚ) : ℚ :=
  tauQ B / (B + C + 2) * ((A + B + C + 2).factorial / κ ^ (A + B + C + 3))

def momQ (κ : ℚ) (p : HPoly) : ℚ := (p.map fun m => m.q * momQ1 m.A m.B m.C κ).sum

def tri (κ : ℚ) (X Y W : HPoly) : ℚ :=
  (X.map fun x => (Y.map fun y => (W.map fun w =>
    x.q * y.q * w.q * momQ1 (x.A + y.A + w.A) (x.B + y.B + w.B) (x.C + y.C + w.C) κ).sum).sum).sum

theorem momQ1_cast (A B C : ℕ) (κ : ℚ) : ((momQ1 A B C κ : ℚ) : ℝ) = mom A B C (κ : ℝ) := by
  simp only [momQ1, tauQ, mom, tau]
  push_cast
  ring

theorem momQ_cast (κ : ℚ) (p : HPoly) :
    ((momQ κ p : ℚ) : ℝ) = (p.map fun m => (m.q : ℝ) * mom m.A m.B m.C (κ : ℝ)).sum := by
  induction p with
  | nil => simp [momQ]
  | cons m p ih =>
    simp only [momQ, List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_mul] at ih ⊢
    rw [ih, momQ1_cast]

@[simp] theorem momQ_append (κ : ℚ) (p q : HPoly) : momQ κ (p ++ q) = momQ κ p + momQ κ q := by
  simp [momQ]

theorem mul_append (p q w : HPoly) : mul (p ++ q) w = mul p w ++ mul q w := by
  induction p with
  | nil => rfl
  | cons m p ih => simp only [List.cons_append, mul, ih, List.append_assoc]

theorem momQ_mulM (κ : ℚ) (n : Mono) (w : HPoly) :
    momQ κ (mulM n w) =
      (w.map fun v => n.q * v.q * momQ1 (n.A + v.A) (n.B + v.B) (n.C + v.C) κ).sum := by
  simp only [momQ, mulM, List.map_map]
  rfl

theorem momQ_mul_mulM (κ : ℚ) (x : Mono) (Y W : HPoly) :
    momQ κ (mul (mulM x Y) W) =
      (Y.map fun y => (W.map fun w => x.q * y.q * w.q *
        momQ1 (x.A + y.A + w.A) (x.B + y.B + w.B) (x.C + y.C + w.C) κ).sum).sum := by
  induction Y with
  | nil => simp [mulM, mul, momQ]
  | cons y Y ih =>
    have e : mulM x (y :: Y) = ⟨x.q * y.q, x.A + y.A, x.B + y.B, x.C + y.C⟩ :: mulM x Y := rfl
    rw [e, show mul (⟨x.q * y.q, x.A + y.A, x.B + y.B, x.C + y.C⟩ :: mulM x Y) W =
        mulM ⟨x.q * y.q, x.A + y.A, x.B + y.B, x.C + y.C⟩ W ++ mul (mulM x Y) W from rfl,
      momQ_append, ih, momQ_mulM, List.map_cons, List.sum_cons]

theorem momQ_mul3 (κ : ℚ) (X Y W : HPoly) : momQ κ (mul (mul X Y) W) = tri κ X Y W := by
  induction X with
  | nil => simp [mul, momQ, tri]
  | cons x X ih =>
    rw [show mul (x :: X) Y = mulM x Y ++ mul X Y from rfl, mul_append, momQ_append, ih,
      momQ_mul_mulM]
    simp only [tri, List.map_cons, List.sum_cons]

theorem sum_get {β : Type*} [AddCommMonoid β] (p : HPoly) (g : Mono → β) :
    ∑ i : Fin p.length, g (p.get i) = (p.map g).sum := by
  calc ∑ i : Fin p.length, g (p.get i) = (List.ofFn (g ∘ p.get)).sum := List.sum_ofFn.symm
    _ = ((List.ofFn p.get).map g).sum := by rw [List.map_ofFn]
    _ = (p.map g).sum := by rw [List.ofFn_get]

theorem poly_get (p : HPoly) (κ s t u : ℝ) :
    poly (Finset.univ : Finset (Fin p.length)) (fun i => ((p.get i).q : ℝ)) (fun i => (p.get i).A)
      (fun i => (p.get i).B) (fun i => (p.get i).C) κ s t u = eval p s t u * exp (-(κ * s)) := by
  unfold poly
  rw [sum_get p (fun m => (m.q : ℝ) * (s ^ m.A * t ^ m.B * u ^ m.C * exp (-(κ * s)))), eval,
    ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
  simp only [evalM]
  ring

theorem lintegral_list (p : HPoly) {κ : ℚ} (hκ : 0 < κ)
    (hnn : ∀ s u t, 0 < u → u < s → -u < t → t < u → 0 ≤ eval p s t u * exp (-((κ : ℝ) * s))) :
    ∫⁻ s in Ioi (0 : ℝ), ∫⁻ u in Ioo 0 s, ∫⁻ t in Ioo (-u) u,
        ENNReal.ofReal (eval p s t u * exp (-((κ : ℝ) * s))) =
      ENNReal.ofReal (momQ κ p : ℝ) := by
  have hκ' : (0 : ℝ) < κ := by exact_mod_cast hκ
  have h := lintegral_poly (Finset.univ : Finset (Fin p.length)) (fun i => ((p.get i).q : ℝ))
    (fun i => (p.get i).A) (fun i => (p.get i).B) (fun i => (p.get i).C) (κ : ℝ) hκ'
    (fun s u t h1 h2 h3 h4 => by rw [poly_get]; exact hnn s u t h1 h2 h3 h4)
  simp only [poly_get] at h
  rw [h, momQ_cast, ← sum_get p (fun m => (m.q : ℝ) * mom m.A m.B m.C (κ : ℝ))]

theorem momQ_nonneg (p : HPoly) {κ : ℚ} (hκ : 0 < κ)
    (hnn : ∀ s u t, 0 < u → u < s → -u < t → t < u → 0 ≤ eval p s t u * exp (-((κ : ℝ) * s))) :
    0 ≤ (momQ κ p : ℝ) := by
  have hκ' : (0 : ℝ) < κ := by exact_mod_cast hκ
  have h := s_level (Finset.univ : Finset (Fin p.length)) (fun i => ((p.get i).q : ℝ))
    (fun i => (p.get i).A) (fun i => (p.get i).B) (fun i => (p.get i).C) (κ : ℝ) hκ'
  rw [momQ_cast, ← sum_get p (fun m => (m.q : ℝ) * mom m.A m.B m.C (κ : ℝ)), ← h]
  refine setIntegral_nonneg measurableSet_Ioi fun s _ => ?_
  refine setIntegral_nonneg measurableSet_Ioo fun u hu => ?_
  refine setIntegral_nonneg measurableSet_Ioo fun t ht => ?_
  rw [poly_get]
  exact hnn s u t hu.1 hu.2 ht.1 ht.2

end HPoly

end RecognitionPhysics.Derivation.Foundation.HylleraasPolyList

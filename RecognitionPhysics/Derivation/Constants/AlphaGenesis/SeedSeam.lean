import Mathlib
import RecognitionPhysics.Derivation.Constants
import RecognitionPhysics.Derivation.Constants.AlphaDerivation
import RecognitionPhysics.Derivation.Constants.GapWeight
import RecognitionPhysics.Derivation.Constants.AlphaGenesis.LoopCertificate
import RecognitionPhysics.Derivation.Constants.AlphaGenesis.SeamGrammar

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace RecognitionPhysics.Derivation
namespace Constants
namespace AlphaGenesis
noncomputable section

namespace ResponseWeights

structure DiscreteWeightRule where
  w : ℕ → ℝ
  w_pos : ∀ n, 0 < w n
  factorizes : ∀ m n, w (m+n) = w m * w n
  step_self_similar : w 1 = 1 / (1 + w 1)

theorem latticeWeight_pos (n : ℕ) : 0 < latticeWeight n :=
  pow_pos (div_pos one_pos phi_pos) _

theorem DiscreteWeightRule.weight_forced (R : DiscreteWeightRule) (n : ℕ) :
    R.w n = latticeWeight n := by
  have h1 : R.w 1 = rho := by
    have hp := R.w_pos 1
    have hsum : 1 + R.w 1 ≠ 0 := by linarith
    have hEq := (eq_div_iff hsum).mp R.step_self_similar
    have hR : rho * (1 + rho) = 1 := by
      unfold rho
      field_simp [phi_ne_zero]
      nlinarith [phi_sq_eq]
    have hP : 0 < rho := div_pos one_pos phi_pos
    have hd : (R.w 1 - rho) * (R.w 1 + rho + 1) = 0 := by
      linear_combination hEq - hR
    exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right (by linarith))
  unfold latticeWeight
  induction n with
  | zero =>
    rw [pow_zero]
    have h := R.factorizes 0 0
    rw [Nat.zero_add] at h
    exact mul_left_cancel₀ (R.w_pos 0).ne' (h.symm.trans (mul_one _).symm)
  | succ n ih => rw [R.factorizes n 1, ih, h1, pow_succ]

end ResponseWeights

end

namespace SeedSeam

abbrev Vertex : Type := Bool × Bool × Bool

def vertexList : List Vertex :=
  [ (false, false, false), (false, false, true),
    (false, true, false),  (false, true, true),
    (true, false, false),  (true, false, true),
    (true, true, false),   (true, true, true) ]

def vcode (v : Vertex) : ℕ :=
  (if v.1 then 4 else 0) + (if v.2.1 then 2 else 0) + (if v.2.2 then 1 else 0)

def hamming (u v : Vertex) : ℕ :=
  (if u.1 = v.1 then 0 else 1) + (if u.2.1 = v.2.1 then 0 else 1) +
    (if u.2.2 = v.2.2 then 0 else 1)

abbrev vertexAdj (u v : Vertex) : Prop := hamming u v = 1

abbrev Edge : Type := Vertex × Vertex

abbrev isEdge (e : Edge) : Prop := vertexAdj e.1 e.2 ∧ vcode e.1 < vcode e.2

def edgeList : List Edge :=
  [ ((false, false, false), (false, false, true)),
    ((false, false, false), (false, true, false)),
    ((false, false, false), (true, false, false)),
    ((false, false, true),  (false, true, true)),
    ((false, false, true),  (true, false, true)),
    ((false, true, false),  (false, true, true)),
    ((false, true, false),  (true, true, false)),
    ((false, true, true),   (true, true, true)),
    ((true, false, false),  (true, false, true)),
    ((true, false, false),  (true, true, false)),
    ((true, false, true),   (true, true, true)),
    ((true, true, false),   (true, true, true)) ]

def seedEdge : Edge := ((false, false, false), (true, false, false))

def oppositeEdge : Edge := ((false, true, true), (true, true, true))

theorem vertexList_complete : ∀ v : Vertex, v ∈ vertexList := by decide

theorem edgeList_sound : ∀ e ∈ edgeList, isEdge e := by decide

theorem edgeList_complete' : ∀ e : Edge, ¬ isEdge e ∨ e ∈ edgeList := by
  decide

theorem edgeList_complete : ∀ e : Edge, isEdge e → e ∈ edgeList := fun e he =>
  (edgeList_complete' e).resolve_left (not_not_intro he)

theorem edgeList_length : edgeList.length = 12 := by decide

theorem edgeList_nodup : edgeList.Nodup := by decide

theorem seedEdge_mem : seedEdge ∈ edgeList := by decide

theorem oppositeEdge_mem : oppositeEdge ∈ edgeList := by decide

inductive AxisPerm where
  | idp | swapXY | swapYZ | swapXZ | cyc | cyc2
  deriving DecidableEq

def AxisPerm.apply : AxisPerm → Vertex → Vertex
  | .idp,    (a, b, c) => (a, b, c)
  | .swapXY, (a, b, c) => (b, a, c)
  | .swapYZ, (a, b, c) => (a, c, b)
  | .swapXZ, (a, b, c) => (c, b, a)
  | .cyc,    (a, b, c) => (b, c, a)
  | .cyc2,   (a, b, c) => (c, a, b)

abbrev Flip : Type := Bool × Bool × Bool

abbrev VoxelSym : Type := AxisPerm × Flip

def permList : List AxisPerm :=
  [.idp, .swapXY, .swapYZ, .swapXZ, .cyc, .cyc2]

def flipList : List Flip := vertexList

def symList : List VoxelSym :=
  permList.flatMap (fun p => flipList.map (fun f => (p, f)))

def vertexAct (g : VoxelSym) (v : Vertex) : Vertex :=
  let w := g.1.apply v
  (xor g.2.1 w.1, xor g.2.2.1 w.2.1, xor g.2.2.2 w.2.2)

def orient (e : Edge) : Edge :=
  if vcode e.1 ≤ vcode e.2 then e else (e.2, e.1)

def edgeAct (g : VoxelSym) (e : Edge) : Edge :=
  orient (vertexAct g e.1, vertexAct g e.2)

theorem symList_length : symList.length = 48 := by decide

theorem symList_nodup : symList.Nodup := by decide

theorem vertexAct_preserves_hamming :
    ∀ g ∈ symList, ∀ u ∈ vertexList, ∀ v ∈ vertexList,
      hamming (vertexAct g u) (vertexAct g v) = hamming u v := by decide

theorem edgeAct_mem :
    ∀ g ∈ symList, ∀ e ∈ edgeList, edgeAct g e ∈ edgeList := by decide

theorem edge_transitive :
    ∀ e ∈ edgeList, ∃ g ∈ symList, edgeAct g seedEdge = e := by decide

def stabList : List VoxelSym :=
  symList.filter (fun g => decide (edgeAct g seedEdge = seedEdge))

theorem stabList_length : stabList.length = 4 := by decide

theorem stabList_id_mem :
    ((AxisPerm.idp, ((false, false, false) : Flip)) : VoxelSym) ∈ stabList := by
  decide

theorem stabList_closed :
    ∀ g ∈ stabList, ∀ h ∈ stabList, ∃ k ∈ stabList,
      ∀ e ∈ edgeList, edgeAct k e = edgeAct g (edgeAct h e) := by decide

theorem stabList_inv :
    ∀ g ∈ stabList, ∃ h ∈ stabList,
      ∀ e ∈ edgeList, edgeAct h (edgeAct g e) = e := by decide

abbrev sameOrbit (e f : Edge) : Prop := ∃ g ∈ stabList, edgeAct g e = f

def orbitSize (e : Edge) : ℕ :=
  (edgeList.filter (fun f => decide (sameOrbit e f))).length

theorem sameOrbit_refl : ∀ e ∈ edgeList, sameOrbit e e := by decide

theorem sameOrbit_symm :
    ∀ e ∈ edgeList, ∀ f ∈ edgeList, sameOrbit e f → sameOrbit f e := by decide

theorem orbit_sizes :
    edgeList.map orbitSize = [4, 4, 1, 4, 2, 4, 2, 1, 4, 4, 4, 4] := by decide

theorem seed_orbit_singleton : orbitSize seedEdge = 1 := by decide

abbrev isOrbitRep (e : Edge) : Prop :=
  edgeList.find? (fun f => decide (sameOrbit e f)) = some e

def orbitReps : List Edge :=
  edgeList.filter (fun e => decide (isOrbitRep e))

theorem orbitReps_sizes : orbitReps.map orbitSize = [4, 1, 4, 2, 1] := by
  decide

theorem orbit_sizes_sum : (orbitReps.map orbitSize).sum = 12 := by decide

theorem stab_not_transitive :
    ¬ sameOrbit seedEdge ((false, false, false), (false, false, true)) := by
  decide

abbrev walkStep (e f : Edge) : Prop :=
  e ≠ f ∧ (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2)

abbrev coplanar (e f : Edge) : Prop :=
  (e.1.1 = e.2.1 ∧ f.1.1 = f.2.1 ∧ e.1.1 = f.1.1) ∨
  (e.1.2.1 = e.2.2.1 ∧ f.1.2.1 = f.2.2.1 ∧ e.1.2.1 = f.1.2.1) ∨
  (e.1.2.2 = e.2.2.2 ∧ f.1.2.2 = f.2.2.2 ∧ e.1.2.2 = f.1.2.2)

abbrev faceStep (e f : Edge) : Prop := e ≠ f ∧ coplanar e f

theorem walkStep_symm :
    ∀ e ∈ edgeList, ∀ f ∈ edgeList, walkStep e f → walkStep f e := by decide

theorem faceStep_symm :
    ∀ e ∈ edgeList, ∀ f ∈ edgeList, faceStep e f → faceStep f e := by decide

structure IsSeedDepth (step : Edge → Edge → Prop) (d : Edge → ℕ) : Prop where
  seed_zero : d seedEdge = 0
  lipschitz : ∀ e ∈ edgeList, ∀ f ∈ edgeList, step e f → d f ≤ d e + 1
  descent : ∀ e ∈ edgeList, e ≠ seedEdge →
    ∃ f ∈ edgeList, step e f ∧ d f + 1 = d e

def walkDepthList : List ℕ := [1, 1, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2]

def faceDepthList : List ℕ := [1, 1, 0, 2, 1, 2, 1, 2, 1, 1, 2, 2]

def depthTable (ds : List ℕ) (e : Edge) : ℕ :=
  (((edgeList.zip ds).find? (fun p => decide (p.1 = e))).map Prod.snd).getD 12

def walkDepth : Edge → ℕ := depthTable walkDepthList

def faceDepth : Edge → ℕ := depthTable faceDepthList

theorem walkDepth_values : edgeList.map walkDepth = walkDepthList := by decide

theorem faceDepth_values : edgeList.map faceDepth = faceDepthList := by decide

theorem walkDepth_zero_iff :
    ∀ e ∈ edgeList, (walkDepth e = 0 ↔ e = seedEdge) := by decide

theorem walkDepth_spec : IsSeedDepth walkStep walkDepth :=
  ⟨by decide, by decide, by decide⟩

theorem faceDepth_spec : IsSeedDepth faceStep faceDepth :=
  ⟨by decide, by decide, by decide⟩

theorem depth_le_of_specs {step : Edge → Edge → Prop}
    (hsymm : ∀ e ∈ edgeList, ∀ f ∈ edgeList, step e f → step f e)
    {d₁ d₂ : Edge → ℕ}
    (h₁ : IsSeedDepth step d₁) (h₂ : IsSeedDepth step d₂) :
    ∀ n : ℕ, ∀ e ∈ edgeList, d₂ e ≤ n → d₁ e ≤ d₂ e := by
  intro n
  induction n with
  | zero =>
    intro e he h0
    by_cases hs : e = seedEdge
    · subst hs
      rw [h₁.seed_zero]
      exact Nat.zero_le _
    · obtain ⟨f, hf, hstep, hdf⟩ := h₂.descent e he hs
      omega
  | succ n ih =>
    intro e he hle
    by_cases hs : e = seedEdge
    · subst hs
      rw [h₁.seed_zero]
      exact Nat.zero_le _
    · obtain ⟨f, hf, hstep, hdf⟩ := h₂.descent e he hs
      have h1f : d₁ f ≤ d₂ f := ih f hf (by omega)
      have hlip : d₁ e ≤ d₁ f + 1 :=
        h₁.lipschitz f hf e he (hsymm e he f hf hstep)
      omega

theorem seedDepth_unique {step : Edge → Edge → Prop}
    (hsymm : ∀ e ∈ edgeList, ∀ f ∈ edgeList, step e f → step f e)
    {d₁ d₂ : Edge → ℕ}
    (h₁ : IsSeedDepth step d₁) (h₂ : IsSeedDepth step d₂) :
    ∀ e ∈ edgeList, d₁ e = d₂ e := fun e he =>
  Nat.le_antisymm
    (depth_le_of_specs hsymm h₁ h₂ (d₂ e) e he le_rfl)
    (depth_le_of_specs hsymm h₂ h₁ (d₁ e) e he le_rfl)

theorem walkDepth_unique {d : Edge → ℕ} (hd : IsSeedDepth walkStep d) :
    ∀ e ∈ edgeList, d e = walkDepth e :=
  seedDepth_unique walkStep_symm hd walkDepth_spec

theorem faceDepth_unique {d : Edge → ℕ} (hd : IsSeedDepth faceStep d) :
    ∀ e ∈ edgeList, d e = faceDepth e :=
  seedDepth_unique faceStep_symm hd faceDepth_spec

theorem walk_face_depths_disagree :
    walkDepth oppositeEdge = 3 ∧ faceDepth oppositeEdge = 2 := by decide

def vertexSetDepth (e : Edge) : ℕ :=
  min (min (hamming e.1 seedEdge.1) (hamming e.1 seedEdge.2))
      (min (hamming e.2 seedEdge.1) (hamming e.2 seedEdge.2))

theorem vertexSetDepth_zero_nonseed :
    ∃ e ∈ edgeList, e ≠ seedEdge ∧ vertexSetDepth e = 0 := by decide

theorem vertexSetDepth_not_walk_depth :
    ¬ (∀ e ∈ edgeList, e ≠ seedEdge →
        ∃ f ∈ edgeList, walkStep e f ∧
          vertexSetDepth f + 1 = vertexSetDepth e) := by decide

theorem walkDepth_stab_invariant :
    ∀ g ∈ stabList, ∀ e ∈ edgeList,
      walkDepth (edgeAct g e) = walkDepth e := by decide

theorem faceDepth_stab_invariant :
    ∀ g ∈ stabList, ∀ e ∈ edgeList,
      faceDepth (edgeAct g e) = faceDepth e := by decide

theorem walkDepth_orbit_const :
    ∀ e ∈ edgeList, ∀ f ∈ edgeList, sameOrbit e f →
      walkDepth e = walkDepth f := by decide

theorem faceDepth_orbit_const :
    ∀ e ∈ edgeList, ∀ f ∈ edgeList, sameOrbit e f →
      faceDepth e = faceDepth f := by decide

noncomputable section

theorem inv_phi_eq : (1 : ℝ) / Constants.phi = Constants.phi - 1 := by
  have hne := Constants.phi_ne_zero
  rw [div_eq_iff hne]
  linear_combination (-1 : ℝ) * Constants.phi_sq_eq

theorem latticeWeight_zero : ResponseWeights.latticeWeight 0 = 1 := by
  show (1 / Constants.phi) ^ 0 = 1
  exact pow_zero _

theorem latticeWeight_one :
    ResponseWeights.latticeWeight 1 = Constants.phi - 1 := by
  show (1 / Constants.phi) ^ 1 = Constants.phi - 1
  rw [pow_one]
  exact inv_phi_eq

theorem latticeWeight_two :
    ResponseWeights.latticeWeight 2 = 2 - Constants.phi := by
  have hne := Constants.phi_ne_zero
  show (1 / Constants.phi) ^ 2 = 2 - Constants.phi
  rw [div_pow, one_pow, div_eq_iff (pow_ne_zero 2 hne)]
  linear_combination (Constants.phi - 1) * Constants.phi_sq_eq

theorem latticeWeight_three :
    ResponseWeights.latticeWeight 3 = 2 * Constants.phi - 3 := by
  have hne := Constants.phi_ne_zero
  show (1 / Constants.phi) ^ 3 = 2 * Constants.phi - 3
  rw [div_pow, one_pow, div_eq_iff (pow_ne_zero 3 hne), Constants.phi_cubed_eq]
  linear_combination (-4 : ℝ) * Constants.phi_sq_eq

def seedMeasure (d : Edge → ℕ) (e : Edge) : ℝ :=
  ResponseWeights.latticeWeight (d e)

def canonicalWeightRule : ResponseWeights.DiscreteWeightRule where
  w := ResponseWeights.latticeWeight
  w_pos := ResponseWeights.latticeWeight_pos
  factorizes := fun m n => pow_add (1 / Constants.phi) m n
  step_self_similar := by
    show ResponseWeights.latticeWeight 1 =
      1 / (1 + ResponseWeights.latticeWeight 1)
    rw [latticeWeight_one]
    have h1 : (1 : ℝ) + (Constants.phi - 1) = Constants.phi := by ring
    rw [h1, inv_phi_eq]

def SeedMeasureSpec (d : Edge → ℕ) (μ : Edge → ℝ) : Prop :=
  ∃ R : ResponseWeights.DiscreteWeightRule, ∀ e : Edge, μ e = R.w (d e)

theorem seedMeasureSpec_forced {d : Edge → ℕ} {μ : Edge → ℝ}
    (h : SeedMeasureSpec d μ) : ∀ e : Edge, μ e = seedMeasure d e := by
  obtain ⟨R, hR⟩ := h
  intro e
  rw [hR e]
  exact R.weight_forced (d e)

theorem seedMeasure_exists_unique (d : Edge → ℕ) :
    ∃! μ : Edge → ℝ, SeedMeasureSpec d μ := by
  refine ⟨seedMeasure d, ⟨canonicalWeightRule, fun _ => rfl⟩, ?_⟩
  intro μ hμ
  funext e
  exact seedMeasureSpec_forced hμ e

theorem seedMeasure_walk_stab_invariant :
    ∀ g ∈ stabList, ∀ e ∈ edgeList,
      seedMeasure walkDepth (edgeAct g e) = seedMeasure walkDepth e := by
  intro g hg e he
  unfold seedMeasure
  rw [walkDepth_stab_invariant g hg e he]

theorem seedMeasure_face_stab_invariant :
    ∀ g ∈ stabList, ∀ e ∈ edgeList,
      seedMeasure faceDepth (edgeAct g e) = seedMeasure faceDepth e := by
  intro g hg e he
  unfold seedMeasure
  rw [faceDepth_stab_invariant g hg e he]

theorem seedMeasure_walk_nonuniform :
    seedMeasure walkDepth ((false, false, false), (false, false, true)) ≠
      seedMeasure walkDepth seedEdge := by
  have h1 : walkDepth ((false, false, false), (false, false, true)) = 1 := by
    decide
  have h0 : walkDepth seedEdge = 0 := by decide
  unfold seedMeasure
  rw [h1, h0, latticeWeight_one, latticeWeight_zero]
  intro h
  have := Constants.phi_lt_two
  linarith

def emittedWeight (d : Edge → ℕ) : ℝ :=
  (edgeList.map (fun e => seedMeasure d e)).sum

def emittedWeightOf (ds : List ℕ) : ℝ :=
  (ds.map ResponseWeights.latticeWeight).sum

theorem emittedWeight_eq_of (d : Edge → ℕ) (ds : List ℕ)
    (h : edgeList.map d = ds) : emittedWeight d = emittedWeightOf ds := by
  unfold emittedWeight emittedWeightOf
  rw [← h, List.map_map]
  rfl

theorem emittedWeightOf_walk : emittedWeightOf walkDepthList = 6 := by
  unfold emittedWeightOf walkDepthList
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [latticeWeight_zero, latticeWeight_one, latticeWeight_two,
    latticeWeight_three]
  ring

theorem emittedWeightOf_face :
    emittedWeightOf faceDepthList = 5 + Constants.phi := by
  unfold emittedWeightOf faceDepthList
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [latticeWeight_zero, latticeWeight_one, latticeWeight_two]
  ring

theorem emittedWeight_walk : emittedWeight walkDepth = 6 :=
  (emittedWeight_eq_of walkDepth walkDepthList walkDepth_values).trans
    emittedWeightOf_walk

theorem emittedWeight_face : emittedWeight faceDepth = 5 + Constants.phi :=
  (emittedWeight_eq_of faceDepth faceDepthList faceDepth_values).trans
    emittedWeightOf_face

theorem emittedWeight_walk_eq_faceCount :
    emittedWeight walkDepth =
      (AlphaDerivation.cube_faces AlphaDerivation.D : ℝ) := by
  rw [emittedWeight_walk]
  have h : AlphaDerivation.cube_faces AlphaDerivation.D = 6 := rfl
  rw [h]
  norm_num

theorem emittedWeight_walk_ne_uniform : emittedWeight walkDepth ≠ 12 := by
  rw [emittedWeight_walk]
  norm_num

theorem emittedWeight_face_ne_uniform : emittedWeight faceDepth ≠ 12 := by
  rw [emittedWeight_face]
  intro h
  have := Constants.phi_lt_two
  linarith

def seedSeamFunctional (d : Edge → ℕ) (t : ℝ) : ℝ :=
  (edgeList.map (fun e => seedMeasure d e * (Real.sinh t - t))).sum

theorem seedSeamFunctional_eq (d : Edge → ℕ) (t : ℝ) :
    seedSeamFunctional d t = emittedWeight d * (Real.sinh t - t) := by
  unfold seedSeamFunctional emittedWeight
  have h : ∀ l : List Edge,
      (l.map (fun e => seedMeasure d e * (Real.sinh t - t))).sum =
        (l.map (fun e => seedMeasure d e)).sum * (Real.sinh t - t) := by
    intro l
    induction l with
    | nil => simp only [List.map_nil, List.sum_nil, zero_mul]
    | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        ring
  exact h edgeList

theorem unconditioned_limit (d : Edge → ℕ) (t : ℝ)
    (h : emittedWeight d ≠ 0) :
    (12 / emittedWeight d) * seedSeamFunctional d t =
      SeamGrammar.seamFunctional t := by
  rw [seedSeamFunctional_eq]
  have hcancel : (12 / emittedWeight d) *
      (emittedWeight d * (Real.sinh t - t)) = 12 * (Real.sinh t - t) := by
    calc (12 / emittedWeight d) * (emittedWeight d * (Real.sinh t - t))
        = (12 / emittedWeight d * emittedWeight d) * (Real.sinh t - t) := by
          ring
      _ = 12 * (Real.sinh t - t) := by
          rw [div_mul_eq_mul_div, mul_div_assoc, div_self h, mul_one]
  rw [hcancel]
  unfold SeamGrammar.seamFunctional
  rw [SeamGrammar.seamCount_eq]
  norm_num

theorem spectralLoad_band :
    (0.0180175638 : ℝ) < spectralLoad ∧ spectralLoad < 0.0180175646 :=
  ⟨SeamGrammar.spectralLoad_gt, SeamGrammar.spectralLoad_lt⟩

def deltaWalk : ℝ := seedSeamFunctional walkDepth spectralLoad

def deltaFace : ℝ := seedSeamFunctional faceDepth spectralLoad

theorem deltaWalk_eq : deltaWalk = 6 * SeamGrammar.seamExcess := by
  unfold deltaWalk
  rw [seedSeamFunctional_eq, emittedWeight_walk]
  rfl

theorem deltaFace_eq :
    deltaFace = (5 + Constants.phi) * SeamGrammar.seamExcess := by
  unfold deltaFace
  rw [seedSeamFunctional_eq, emittedWeight_face]
  rfl

theorem seedSeamFunctional_walk_taylor {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    6 * (t ^ 3 / 6 + t ^ 5 / 120) ≤ seedSeamFunctional walkDepth t ∧
      seedSeamFunctional walkDepth t ≤
        6 * (t ^ 3 / 6 + t ^ 5 / 120 + t ^ 7 / 2520) := by
  have h := SeamGrammar.sinh_sub_self_bounds ht0 ht1
  rw [seedSeamFunctional_eq, emittedWeight_walk]
  constructor
  · linarith [h.1]
  · linarith [h.2]

theorem seedSeamFunctional_face_taylor {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (5 + Constants.phi) * (t ^ 3 / 6 + t ^ 5 / 120) ≤
        seedSeamFunctional faceDepth t ∧
      seedSeamFunctional faceDepth t ≤
        (5 + Constants.phi) * (t ^ 3 / 6 + t ^ 5 / 120 + t ^ 7 / 2520) := by
  have h := SeamGrammar.sinh_sub_self_bounds ht0 ht1
  have hW : (0 : ℝ) ≤ 5 + Constants.phi := by
    linarith [Constants.phi_pos]
  rw [seedSeamFunctional_eq, emittedWeight_face]
  exact ⟨mul_le_mul_of_nonneg_left h.1 hW, mul_le_mul_of_nonneg_left h.2 hW⟩

theorem deltaWalk_gt : (0.0000058490 : ℝ) < deltaWalk := by
  rw [deltaWalk_eq]
  linarith [SeamGrammar.seamExcess_gt]

theorem deltaWalk_lt : deltaWalk < (0.0000058493 : ℝ) := by
  rw [deltaWalk_eq]
  linarith [SeamGrammar.seamExcess_lt]

theorem deltaFace_gt : (0.0000064515 : ℝ) < deltaFace := by
  rw [deltaFace_eq]
  have hW : (6.6180339885 : ℝ) < 5 + Constants.phi := by
    linarith [SeamGrammar.phi_gt]
  have h := mul_lt_mul'' hW SeamGrammar.seamExcess_gt
    (by norm_num) (by norm_num)
  nlinarith [h]

theorem deltaFace_lt : deltaFace < (0.0000064518 : ℝ) := by
  rw [deltaFace_eq]
  have hW : 5 + Constants.phi < (6.618033989 : ℝ) := by
    linarith [SeamGrammar.phi_lt]
  have hWpos : (0 : ℝ) ≤ 5 + Constants.phi := by
    linarith [Constants.phi_pos]
  have h := mul_lt_mul'' hW SeamGrammar.seamExcess_lt hWpos
    SeamGrammar.seamExcess_pos.le
  nlinarith [h]

def tailWalk : ℝ := deltaWalk - spectralLoad ^ 3

def tailFace : ℝ := deltaFace - (5 + Constants.phi) * spectralLoad ^ 3 / 6

theorem tailFace_eq :
    tailFace = (5 + Constants.phi) *
      (SeamGrammar.seamExcess - spectralLoad ^ 3 / 6) := by
  unfold tailFace
  rw [deltaFace_eq]
  ring

theorem tailWalk_scale :
    spectralLoad ^ 5 / 20 ≤ tailWalk ∧
      tailWalk ≤ spectralLoad ^ 5 / 20 + spectralLoad ^ 7 / 420 := by
  have h := SeamGrammar.seamExcess_bounds
  unfold tailWalk
  rw [deltaWalk_eq]
  constructor
  · linarith [h.1]
  · linarith [h.2]

theorem tailWalk_pos : 0 < tailWalk := by
  have h := tailWalk_scale.1
  have h5 : 0 < spectralLoad ^ 5 := pow_pos spectralLoad_pos 5
  linarith

theorem tailWalk_gt : (0.000000000094939 : ℝ) < tailWalk := by
  have h := tailWalk_scale.1
  have h5 : (0.0180175638 : ℝ) ^ 5 < spectralLoad ^ 5 :=
    pow_lt_pow_left₀ SeamGrammar.spectralLoad_gt (by norm_num) (by norm_num)
  nlinarith [h, h5]

theorem tailWalk_lt : tailWalk < (0.000000000094943 : ℝ) := by
  have h := tailWalk_scale.2
  have h5 : spectralLoad ^ 5 < (0.0180175646 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ SeamGrammar.spectralLoad_lt
      spectralLoad_pos.le (by norm_num)
  have h7 : spectralLoad ^ 7 < (0.0180175646 : ℝ) ^ 7 :=
    pow_lt_pow_left₀ SeamGrammar.spectralLoad_lt
      spectralLoad_pos.le (by norm_num)
  nlinarith [h, h5, h7]

theorem tailFace_scale :
    (5 + Constants.phi) * (spectralLoad ^ 5 / 120) ≤ tailFace ∧
      tailFace ≤ (5 + Constants.phi) *
        (spectralLoad ^ 5 / 120 + spectralLoad ^ 7 / 2520) := by
  have h := SeamGrammar.seamExcess_bounds
  have hW : (0 : ℝ) ≤ 5 + Constants.phi := by
    linarith [Constants.phi_pos]
  rw [tailFace_eq]
  constructor
  · exact mul_le_mul_of_nonneg_left (by linarith [h.1]) hW
  · exact mul_le_mul_of_nonneg_left (by linarith [h.2]) hW

theorem tailFace_pos : 0 < tailFace := by
  have h := tailFace_scale.1
  have h5 : 0 < spectralLoad ^ 5 := pow_pos spectralLoad_pos 5
  have hW : (0 : ℝ) < 5 + Constants.phi := by
    linarith [Constants.phi_pos]
  nlinarith [h, h5, hW]

theorem tailFace_gt : (0.00000000010471 : ℝ) < tailFace := by
  rw [tailFace_eq]
  have hW : (6.6180339885 : ℝ) < 5 + Constants.phi := by
    linarith [SeamGrammar.phi_gt]
  have h5 : (0.0180175638 : ℝ) ^ 5 < spectralLoad ^ 5 :=
    pow_lt_pow_left₀ SeamGrammar.spectralLoad_gt (by norm_num) (by norm_num)
  have hex := SeamGrammar.seamExcess_bounds.1
  have ht : (0.0000000000158233 : ℝ) <
      SeamGrammar.seamExcess - spectralLoad ^ 3 / 6 := by
    nlinarith [hex, h5]
  have h := mul_lt_mul'' hW ht (by norm_num) (by norm_num)
  nlinarith [h]

theorem tailFace_lt : tailFace < (0.00000000010473 : ℝ) := by
  rw [tailFace_eq]
  have hW : 5 + Constants.phi < (6.618033989 : ℝ) := by
    linarith [SeamGrammar.phi_lt]
  have hWpos : (0 : ℝ) ≤ 5 + Constants.phi := by
    linarith [Constants.phi_pos]
  have h5 : spectralLoad ^ 5 < (0.0180175646 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ SeamGrammar.spectralLoad_lt
      spectralLoad_pos.le (by norm_num)
  have h7 : spectralLoad ^ 7 < (0.0180175646 : ℝ) ^ 7 :=
    pow_lt_pow_left₀ SeamGrammar.spectralLoad_lt
      spectralLoad_pos.le (by norm_num)
  have hex := SeamGrammar.seamExcess_bounds.2
  have ht : SeamGrammar.seamExcess - spectralLoad ^ 3 / 6 <
      (0.0000000000158237 : ℝ) := by
    nlinarith [hex, h5, h7]
  have h5pos : 0 < spectralLoad ^ 5 := pow_pos spectralLoad_pos 5
  have htpos : (0 : ℝ) ≤ SeamGrammar.seamExcess - spectralLoad ^ 3 / 6 := by
    have hlow := SeamGrammar.seamExcess_bounds.1
    nlinarith [hlow, h5pos]
  have h := mul_lt_mul'' hW ht hWpos htpos
  nlinarith [h]

structure SeedSeamBounds where
  stab_order : stabList.length = 4
  orbit_partition :
    edgeList.map orbitSize = [4, 4, 1, 4, 2, 4, 2, 1, 4, 4, 4, 4]
  orbit_rep_sizes : orbitReps.map orbitSize = [4, 1, 4, 2, 1]
  different_orbits :
    ¬ sameOrbit seedEdge ((false, false, false), (false, false, true))
  walk_not_uniform : emittedWeight walkDepth ≠ 12
  face_not_uniform : emittedWeight faceDepth ≠ 12
  opposite_depths :
    walkDepth oppositeEdge = 3 ∧ faceDepth oppositeEdge = 2
  degenerate_excluded :
    ¬ (∀ e ∈ edgeList, e ≠ seedEdge →
        ∃ f ∈ edgeList, walkStep e f ∧
          vertexSetDepth f + 1 = vertexSetDepth e)
  measure_unique_walk : ∃! μ : Edge → ℝ, SeedMeasureSpec walkDepth μ
  measure_unique_face : ∃! μ : Edge → ℝ, SeedMeasureSpec faceDepth μ
  emitted_walk : emittedWeight walkDepth = 6
  emitted_face : emittedWeight faceDepth = 5 + Constants.phi
  bound_load_band :
    (0.0180175638 : ℝ) < spectralLoad ∧ spectralLoad < 0.0180175646
  bound_walk : (0.0000058490 : ℝ) < deltaWalk ∧ deltaWalk < 0.0000058493
  bound_face : (0.0000064515 : ℝ) < deltaFace ∧ deltaFace < 0.0000064518
  bound_walk_tail :
    (0.000000000094939 : ℝ) < tailWalk ∧ tailWalk < 0.000000000094943
  bound_face_tail :
    (0.00000000010471 : ℝ) < tailFace ∧ tailFace < 0.00000000010473

def seedSeamBounds : SeedSeamBounds where
  stab_order := stabList_length
  orbit_partition := orbit_sizes
  orbit_rep_sizes := orbitReps_sizes
  different_orbits := stab_not_transitive
  walk_not_uniform := emittedWeight_walk_ne_uniform
  face_not_uniform := emittedWeight_face_ne_uniform
  opposite_depths := walk_face_depths_disagree
  degenerate_excluded := vertexSetDepth_not_walk_depth
  measure_unique_walk := seedMeasure_exists_unique walkDepth
  measure_unique_face := seedMeasure_exists_unique faceDepth
  emitted_walk := emittedWeight_walk
  emitted_face := emittedWeight_face
  bound_load_band := spectralLoad_band
  bound_walk := ⟨deltaWalk_gt, deltaWalk_lt⟩
  bound_face := ⟨deltaFace_gt, deltaFace_lt⟩
  bound_walk_tail := ⟨tailWalk_gt, tailWalk_lt⟩
  bound_face_tail := ⟨tailFace_gt, tailFace_lt⟩

end

end SeedSeam
end AlphaGenesis
end Constants
end RecognitionPhysics.Derivation

import Mathlib

namespace RecognitionPhysics
namespace Holography
namespace InfiniteChainSeamLocation

open Finset
open Set

abbrev VInf := Fin 2 × Fin 2 × ℤ

abbrev FaceIdxInf := (Fin 2 × ℤ) ⊕ (Fin 2 × ℤ)

def chainFace : FaceIdxInf → Set VInf
  | Sum.inl (x, p) =>
      {v | v.1 = x ∧ (v.2.2 = p ∨ v.2.2 = p + 1)}
  | Sum.inr (y, p) =>
      {v | v.2.1 = y ∧ (v.2.2 = p ∨ v.2.2 = p + 1)}

def incidentFaces (v : VInf) : Finset FaceIdxInf :=
  {Sum.inl (v.1, v.2.2), Sum.inl (v.1, v.2.2 - 1),
   Sum.inr (v.2.1, v.2.2), Sum.inr (v.2.1, v.2.2 - 1)}

private def xFaceEmbedding (x : Fin 2) : ℤ ↪ FaceIdxInf where
  toFun := fun p => Sum.inl (x, p)
  inj' := by
    intro p q h
    have hpq : (x, p) = (x, q) := Sum.inl.inj h
    exact congrArg Prod.snd hpq

private def yFaceEmbedding (y : Fin 2) : ℤ ↪ FaceIdxInf where
  toFun := fun p => Sum.inr (y, p)
  inj' := by
    intro p q h
    have hpq : (y, p) = (y, q) := Sum.inr.inj h
    exact congrArg Prod.snd hpq

private def xInc (v : VInf) : Finset FaceIdxInf :=
  ({v.2.2, v.2.2 - 1} : Finset ℤ).map (xFaceEmbedding v.1)

private def yInc (v : VInf) : Finset FaceIdxInf :=
  ({v.2.2, v.2.2 - 1} : Finset ℤ).map (yFaceEmbedding v.2.1)

def commonFaces (u v : VInf) : ℕ :=
  (incidentFaces u ∩ incidentFaces v).card

def recordAdj (u v : VInf) : Prop := commonFaces u v = 2

instance : DecidableRel recordAdj := fun u v => by
  unfold recordAdj commonFaces
  infer_instance

theorem incidentFaces_mem_iff (v : VInf) (f : FaceIdxInf) :
    f ∈ incidentFaces v ↔ v ∈ chainFace f := by
  rcases v with ⟨x, y, z⟩
  rcases f with (⟨x', p⟩ | ⟨y', p⟩)
  · simp [incidentFaces, chainFace]
    omega
  · simp [incidentFaces, chainFace]
    omega

private lemma incidentFaces_eq (v : VInf) :
    incidentFaces v = xInc v ∪ yInc v := by
  rcases v with ⟨x, y, z⟩
  ext f
  rw [incidentFaces_mem_iff]
  rcases f with (⟨x', p⟩ | ⟨y', p⟩)
  · simp [chainFace, xInc, yInc, xFaceEmbedding, yFaceEmbedding,
      or_comm, or_left_comm, or_assoc]
    omega
  · simp [chainFace, xInc, yInc, xFaceEmbedding, yFaceEmbedding,
      or_comm, or_left_comm, or_assoc]
    omega

theorem incidentFaces_card (v : VInf) :
    (incidentFaces v).card = 4 := by
  rcases v with ⟨x, y, z⟩
  have hz : z ≠ z - 1 := by omega
  simp [incidentFaces, hz]

private lemma zPair_same (a : ℤ) :
    ({a, a - 1} : Finset ℤ).card = 2 := by
  apply Finset.card_pair
  intro h
  omega

private lemma zPair_up {a b : ℤ} (h : a + 1 = b) :
    ({a, a - 1} ∩ ({b, b - 1} : Finset ℤ)).card = 1 := by
  subst b
  have hset :
      ({a, a - 1} ∩ ({a + 1, a} : Finset ℤ)) = {a} := by
    ext t
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨(ht | ht), (ht' | ht')⟩
      · exfalso
        omega
      · exact ht'
      · exfalso
        omega
      · exact ht'
    · intro ht
      subst t
      exact ⟨Or.inl rfl, Or.inr rfl⟩
  have hstep : ({a + 1, a + 1 - 1} : Finset ℤ) = {a + 1, a} := by
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (ht | ht)
      · exact Or.inl ht
      · right
        omega
    · rintro (ht | ht)
      · exact Or.inl ht
      · right
        omega
  rw [hstep, hset]
  simp

private lemma zPair_down {a b : ℤ} (h : b + 1 = a) :
    ({a, a - 1} ∩ ({b, b - 1} : Finset ℤ)).card = 1 := by
  rw [Finset.inter_comm]
  exact zPair_up h

private lemma zPair_far_up {a b : ℤ} (h : a + 1 < b) :
    ({a, a - 1} ∩ ({b, b - 1} : Finset ℤ)).card = 0 := by
  have hset :
      ({a, a - 1} ∩ ({b, b - 1} : Finset ℤ)) = ∅ := by
    ext t
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
      Finset.not_mem_empty]
    constructor
    · rintro ⟨(ht | ht), (ht' | ht')⟩ <;> omega
    · intro h
      exact h.elim
  rw [hset]
  simp

private lemma zPair_far_down {a b : ℤ} (h : b + 1 < a) :
    ({a, a - 1} ∩ ({b, b - 1} : Finset ℤ)).card = 0 := by
  rw [Finset.inter_comm]
  exact zPair_far_up h

private def zPairCount (a b : ℤ) : ℕ :=
  if a = b then 2 else if a + 1 = b ∨ b + 1 = a then 1 else 0

private lemma zPairCount_eq_card (a b : ℤ) :
    ({a, a - 1} ∩ ({b, b - 1} : Finset ℤ)).card =
      zPairCount a b := by
  by_cases hab : a = b
  · rw [zPairCount, if_pos hab]
    subst b
    simpa using zPair_same a
  · by_cases hup : a + 1 = b
    · rw [zPairCount, if_neg hab, if_pos (Or.inl hup)]
      exact zPair_up hup
    · by_cases hdown : b + 1 = a
      · rw [zPairCount, if_neg hab, if_pos (Or.inr hdown)]
        exact zPair_down hdown
      · have hfar : a + 1 < b ∨ b + 1 < a := by omega
        rw [zPairCount, if_neg hab, if_neg (show ¬ (a + 1 = b ∨ b + 1 = a) by
          intro h
          rcases h with h | h
          · exact hup h
          · exact hdown h)]
        rcases hfar with hfar | hfar
        · exact zPair_far_up hfar
        · exact zPair_far_down hfar

private lemma xInc_disjoint_yInc (u v : VInf) :
    Disjoint (xInc u) (yInc v) := by
  refine Finset.disjoint_left.2 ?_
  intro f hf hg
  rcases Finset.mem_map.mp hf with ⟨p, hp, hpf⟩
  rcases Finset.mem_map.mp hg with ⟨q, hq, hqf⟩
  have hsum :
      Sum.inl (u.1, p) = Sum.inr (v.2.1, q) := by
    have hpf' : Sum.inl (u.1, p) = f := by
      simpa [xFaceEmbedding] using hpf
    have hqf' : Sum.inr (v.2.1, q) = f := by
      simpa [yFaceEmbedding] using hqf
    exact hpf'.trans hqf'.symm
  simpa using hsum

private lemma xInter_card (u v : VInf) :
    (xInc u ∩ xInc v).card =
      if u.1 = v.1 then zPairCount u.2.2 v.2.2 else 0 := by
  rcases u with ⟨ux, uy, uz⟩
  rcases v with ⟨vx, vy, vz⟩
  by_cases hxy : ux = vx
  · subst vx
    simp only [xInc]
    rw [← Finset.map_inter, Finset.card_map]
    exact zPairCount_eq_card uz vz
  · rw [if_neg hxy, Finset.card_eq_zero]
    ext f
    simp only [Finset.mem_inter, Finset.not_mem_empty]
    constructor
    · rintro ⟨hf, hg⟩
      rcases Finset.mem_map.mp hf with ⟨p, hp, hpf⟩
      rcases Finset.mem_map.mp hg with ⟨q, hq, hqf⟩
      have hpq : (ux, p) = (vx, q) := by
        have hpf' : Sum.inl (ux, p) = f := by
          simpa [xFaceEmbedding] using hpf
        have hqf' : Sum.inl (vx, q) = f := by
          simpa [xFaceEmbedding] using hqf
        exact Sum.inl.inj (hpf'.trans hqf'.symm)
      exact (hxy (congrArg Prod.fst hpq)).elim
    · intro hf
      exact hf.elim

private lemma yInter_card (u v : VInf) :
    (yInc u ∩ yInc v).card =
      if u.2.1 = v.2.1 then zPairCount u.2.2 v.2.2 else 0 := by
  rcases u with ⟨ux, uy, uz⟩
  rcases v with ⟨vx, vy, vz⟩
  by_cases hyy : uy = vy
  · subst vy
    simp only [yInc]
    rw [← Finset.map_inter, Finset.card_map]
    exact zPairCount_eq_card uz vz
  · rw [if_neg hyy, Finset.card_eq_zero]
    ext f
    simp only [Finset.mem_inter, Finset.not_mem_empty]
    constructor
    · rintro ⟨hf, hg⟩
      rcases Finset.mem_map.mp hf with ⟨p, hp, hpf⟩
      rcases Finset.mem_map.mp hg with ⟨q, hq, hqf⟩
      have hpq : (uy, p) = (vy, q) := by
        have hpf' : Sum.inr (uy, p) = f := by
          simpa [yFaceEmbedding] using hpf
        have hqf' : Sum.inr (vy, q) = f := by
          simpa [yFaceEmbedding] using hqf
        exact Sum.inr.inj (hpf'.trans hqf'.symm)
      exact (hyy (congrArg Prod.fst hpq)).elim
    · intro hf
      exact hf.elim

private lemma incident_inter_eq (u v : VInf) :
    (incidentFaces u ∩ incidentFaces v) =
      (xInc u ∩ xInc v) ∪ (yInc u ∩ yInc v) := by
  rw [incidentFaces_eq, incidentFaces_eq]
  ext f
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨(hxu | hyu), (hxv | hyv)⟩
    · exact Or.inl ⟨hxu, hxv⟩
    · exact ((Finset.disjoint_left.mp (xInc_disjoint_yInc u v)) hxu hyv).elim
    · exact ((Finset.disjoint_left.mp (xInc_disjoint_yInc v u)) hxv hyu).elim
    · exact Or.inr ⟨hyu, hyv⟩
  · rintro (⟨hxu, hxv⟩ | ⟨hyu, hyv⟩)
    · exact ⟨Or.inl hxu, Or.inl hxv⟩
    · exact ⟨Or.inr hyu, Or.inr hyv⟩

private lemma commonFaces_formula (u v : VInf) :
    commonFaces u v =
      (if u.1 = v.1 then zPairCount u.2.2 v.2.2 else 0) +
      (if u.2.1 = v.2.1 then zPairCount u.2.2 v.2.2 else 0) := by
  unfold commonFaces
  rw [incident_inter_eq, Finset.card_union_of_disjoint]
  · rw [xInter_card, yInter_card]
  · refine Finset.disjoint_left.2 ?_
    intro f hf hg
    exact (Finset.disjoint_left.mp (xInc_disjoint_yInc u v))
      (Finset.mem_inter.mp hf).1 (Finset.mem_inter.mp hg).2

theorem recordAdj_grid (u v : VInf) :
    recordAdj u v ↔
      ((u.1 = v.1 ∧ u.2.1 = v.2.1 ∧
          (u.2.2 + 1 = v.2.2 ∨ v.2.2 + 1 = u.2.2)) ∨
       (u.2.2 = v.2.2 ∧ u.1 ≠ v.1 ∧ u.2.1 = v.2.1) ∨
       (u.2.2 = v.2.2 ∧ u.2.1 ≠ v.2.1 ∧ u.1 = v.1)) := by
  rw [recordAdj, commonFaces_formula]
  by_cases hxy : u.1 = v.1
  · by_cases hyy : u.2.1 = v.2.1
    · by_cases hz : u.2.2 = v.2.2
      · simp [hxy, hyy, hz, zPairCount]
      · by_cases hup : u.2.2 + 1 = v.2.2
        · simp [hxy, hyy, hz, hup, zPairCount]
        · by_cases hdown : v.2.2 + 1 = u.2.2
          · simp [hxy, hyy, hz, hup, hdown, zPairCount]
          · simp [hxy, hyy, hz, hup, hdown, zPairCount]
    · by_cases hz : u.2.2 = v.2.2
      · simp [hxy, hyy, hz, zPairCount]
      · by_cases hup : u.2.2 + 1 = v.2.2
        · simp [hxy, hyy, hz, hup, zPairCount]
        · by_cases hdown : v.2.2 + 1 = u.2.2
          · simp [hxy, hyy, hz, hup, hdown, zPairCount]
          · simp [hxy, hyy, hz, hup, hdown, zPairCount]
  · by_cases hyy : u.2.1 = v.2.1
    · by_cases hz : u.2.2 = v.2.2
      · simp [hxy, hyy, hz, zPairCount]
      · by_cases hup : u.2.2 + 1 = v.2.2
        · simp [hxy, hyy, hz, hup, zPairCount]
        · by_cases hdown : v.2.2 + 1 = u.2.2
          · simp [hxy, hyy, hz, hup, hdown, zPairCount]
          · simp [hxy, hyy, hz, hup, hdown, zPairCount]
    · simp [hxy, hyy]

def translate (n : ℤ) : Equiv.Perm VInf where
  toFun := fun (x, y, z) => (x, y, z + n)
  invFun := fun (x, y, z) => (x, y, z - n)
  left_inv := by
    intro ⟨x, y, z⟩
    simp
  right_inv := by
    intro ⟨x, y, z⟩
    simp

def xFlip : Equiv.Perm VInf where
  toFun := fun (x, y, z) => (⟨1 - x.val, by omega⟩, y, z)
  invFun := fun (x, y, z) => (⟨1 - x.val, by omega⟩, y, z)
  left_inv := by
    intro ⟨x, y, z⟩
    fin_cases x <;> rfl
  right_inv := by
    intro ⟨x, y, z⟩
    fin_cases x <;> rfl

def yFlip : Equiv.Perm VInf where
  toFun := fun (x, y, z) => (x, ⟨1 - y.val, by omega⟩, z)
  invFun := fun (x, y, z) => (x, ⟨1 - y.val, by omega⟩, z)
  left_inv := by
    intro ⟨x, y, z⟩
    fin_cases y <;> rfl
  right_inv := by
    intro ⟨x, y, z⟩
    fin_cases y <;> rfl

def zReflect : Equiv.Perm VInf where
  toFun := fun (x, y, z) => (x, y, -z)
  invFun := fun (x, y, z) => (x, y, -z)
  left_inv := by
    intro ⟨x, y, z⟩
    simp
  right_inv := by
    intro ⟨x, y, z⟩
    simp

def ChainAut (σ : Equiv.Perm VInf) : Prop :=
  ∀ u v, recordAdj (σ u) (σ v) ↔ recordAdj u v

theorem translate_apply (n : ℤ) (v : VInf) :
    translate n v = (v.1, v.2.1, v.2.2 + n) := by
  rfl

theorem xFlip_apply (v : VInf) :
    xFlip v = (⟨1 - v.1.val, by omega⟩, v.2.1, v.2.2) := by
  rfl

theorem yFlip_apply (v : VInf) :
    yFlip v = (v.1, ⟨1 - v.2.1.val, by omega⟩, v.2.2) := by
  rfl

theorem zReflect_apply (v : VInf) :
    zReflect v = (v.1, v.2.1, -v.2.2) := by
  rfl

theorem translate_aut (n : ℤ) : ChainAut (translate n) := by
  intro u v
  rw [recordAdj_grid, recordAdj_grid]
  simp [translate_apply]
  omega

theorem translate_one_aut : ChainAut (translate 1) :=
  translate_aut 1

theorem xFlip_aut : ChainAut xFlip := by
  intro u v
  rw [recordAdj_grid, recordAdj_grid]
  obtain ⟨x, y, z⟩ := u
  obtain ⟨x', y', z'⟩ := v
  fin_cases x <;> fin_cases x' <;> simp [xFlip, xFlip_apply]

theorem yFlip_aut : ChainAut yFlip := by
  intro u v
  rw [recordAdj_grid, recordAdj_grid]
  obtain ⟨x, y, z⟩ := u
  obtain ⟨x', y', z'⟩ := v
  fin_cases y <;> fin_cases y' <;> simp [yFlip, yFlip_apply]

theorem zReflect_aut : ChainAut zReflect := by
  intro u v
  rw [recordAdj_grid, recordAdj_grid]
  simp [zReflect_apply]
  omega

def slice (z : ℤ) : Set VInf := {v | v.2.2 = z}

def fullInvariant (T : Set VInf) : Prop :=
  ∀ σ, ChainAut σ → σ ⁻¹' T = T

theorem translate_preimage_slice (n z : ℤ) :
    (translate n) ⁻¹' slice z = slice (z - n) := by
  ext v
  simp [translate_apply, slice]
  omega

theorem no_slice_fullInvariant (z : ℤ) :
    ¬ fullInvariant (slice z) := by
  intro h
  have heq := h (translate 1) translate_one_aut
  have hv := Set.ext_iff.mp heq (0, 0, z)
  simp [slice, translate_apply] at hv

theorem no_singleton_fullInvariant (v : VInf) :
    ¬ fullInvariant ({v} : Set VInf) := by
  intro h
  have heq := h (translate 1) translate_one_aut
  have hv := Set.ext_iff.mp heq v
  simp [translate_apply] at hv
  have hz : v.2.2 + 1 = v.2.2 := by
    simpa using congrArg (fun w : VInf => w.2.2) hv
  omega

private theorem map_to_any_vertex (u v : VInf) :
    ∃ σ : Equiv.Perm VInf, ChainAut σ ∧ σ u = v := by
  obtain ⟨xu, yu, zu⟩ := u
  obtain ⟨xv, yv, zv⟩ := v
  have hzσ :
      ∃ σ : Equiv.Perm VInf, ChainAut σ ∧
        σ (xu, yu, zu) = (xu, yu, zv) := by
    refine ⟨translate (zv - zu), translate_aut (zv - zu), ?_⟩
    show ((xu, yu, zu + (zv - zu)) : VInf) = (xu, yu, zv)
    exact Prod.ext rfl (Prod.ext rfl (by ring))
  obtain ⟨σz, hσz, hσzapp⟩ := hzσ
  have hxσ :
      ∃ σ : Equiv.Perm VInf, ChainAut σ ∧
        σ (xu, yu, zv) = (xv, yu, zv) := by
    by_cases hxx : xu = xv
    · subst hxx
      exact ⟨1, (fun i j => by simp), rfl⟩
    · refine ⟨xFlip, xFlip_aut, ?_⟩
      have hval : 1 - xu.val = xv.val := by
        have hu2 := xu.isLt
        have hv2 := xv.isLt
        have hne : xu.val ≠ xv.val := fun h => hxx (Fin.ext h)
        omega
      show (((⟨1 - xu.val, by omega⟩ : Fin 2), yu, zv) : VInf) =
        (xv, yu, zv)
      exact Prod.ext (Fin.ext hval) rfl
  obtain ⟨σx, hσx, hσxapp⟩ := hxσ
  have hyσ :
      ∃ σ : Equiv.Perm VInf, ChainAut σ ∧
        σ (xv, yu, zv) = (xv, yv, zv) := by
    by_cases hyy : yu = yv
    · subst hyy
      exact ⟨1, (fun i j => by simp), rfl⟩
    · refine ⟨yFlip, yFlip_aut, ?_⟩
      have hval : 1 - yu.val = yv.val := by
        have hu2 := yu.isLt
        have hv2 := yv.isLt
        have hne : yu.val ≠ yv.val := fun h => hyy (Fin.ext h)
        omega
      show ((xv, (⟨1 - yu.val, by omega⟩ : Fin 2), zv) : VInf) =
        (xv, yv, zv)
      exact Prod.ext rfl (Prod.ext (Fin.ext hval) rfl)
  obtain ⟨σy, hσy, hσyapp⟩ := hyσ
  refine ⟨σz.trans (σx.trans σy), ?_, ?_⟩
  · intro i j
    simp only [Equiv.trans_apply]
    exact (hσy _ _).trans ((hσx _ _).trans (hσz _ _))
  · rw [Equiv.trans_apply, Equiv.trans_apply, hσzapp, hσxapp, hσyapp]

theorem chain_aut_transitive (u v : VInf) :
    ∃ σ : Equiv.Perm VInf, ChainAut σ ∧ σ u = v :=
  map_to_any_vertex u v

theorem fullInvariant_classification (T : Set VInf) :
    fullInvariant T ↔ T = ∅ ∨ T = Set.univ := by
  constructor
  · intro hT
    by_cases hne : T.Nonempty
    · right
      apply Set.eq_univ_of_forall
      intro w
      obtain ⟨u, hu⟩ := hne
      obtain ⟨σ, hσ, hσuw⟩ := chain_aut_transitive u w
      have heq := hT σ hσ
      have hm : σ u ∈ T ↔ u ∈ T := by
        simpa using Set.ext_iff.mp heq u
      have hsw : σ u ∈ T := hm.mpr hu
      simpa [hσuw] using hsw
    · left
      apply Set.eq_empty_iff_forall_not_mem.2
      intro w hw
      exact hne ⟨w, hw⟩
  · rintro (rfl | rfl)
    · intro σ hσ
      simp
    · intro σ hσ
      simp

theorem no_absolute_slice : ¬ ∃ z : ℤ, fullInvariant (slice z) := by
  intro h
  exact no_slice_fullInvariant h.choose h.choose_spec

theorem no_vertex_location : ∀ v : VInf, ¬ fullInvariant ({v} : Set VInf) :=
  no_singleton_fullInvariant

end InfiniteChainSeamLocation
end Holography
end RecognitionPhysics

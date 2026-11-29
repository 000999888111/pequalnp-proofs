import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2902_aux

noncomputable section

open Classical

def adjA {n : Nat} (A : Finset (Fin n)) (G : SimpleGraph (Fin n)) (x y : Fin n) : Prop :=
  (x ∈ A ∨ y ∈ A) ∧ G.Adj x y

lemma adjA_symm {n : Nat} (A : Finset (Fin n)) (G : SimpleGraph (Fin n))
    {x y : Fin n} (h : adjA A G x y) : adjA A G y x :=
  ⟨h.1.symm, (G.adj_comm x y).mp h.2⟩

lemma adjA_irrefl {n : Nat} (A : Finset (Fin n)) (G : SimpleGraph (Fin n))
    (x : Fin n) : ¬ adjA A G x x :=
  fun h => G.loopless.irrefl x h.2

def edgeSet {n : Nat} (R : Fin n → Fin n → Prop) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 < p.2 ∧ R p.1 p.2)

def incident {n : Nat} (p : Fin n × Fin n) (v : Fin n) : Prop :=
  v = p.1 ∨ v = p.2

def endpts {n : Nat} (R : Fin n → Fin n → Prop) : Finset (Fin n) :=
  Finset.univ.filter (fun v => ∃ p ∈ edgeSet R, incident p v)

lemma mem_endpts_iff {n : Nat} {R : Fin n → Fin n → Prop}
    (hsym : ∀ {x y}, R x y → R y x) (hirr : ∀ x, ¬ R x x) (v : Fin n) :
    v ∈ endpts R ↔ ∃ w, R v w := by
  simp only [endpts, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, hinc⟩
    simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hinc with rfl | rfl
    · exact ⟨p.2, hp.2⟩
    · exact ⟨p.1, hsym hp.2⟩
  · rintro ⟨w, hw⟩
    have hne : v ≠ w := fun h => hirr v (h ▸ hw)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine ⟨(v, w), ?_, Or.inl rfl⟩
      simp [edgeSet, hlt, hw]
    · refine ⟨(w, v), ?_, Or.inr rfl⟩
      simp [edgeSet, hlt, hsym hw]

def Covers {n : Nat} (F : Finset (Fin n × Fin n)) (T : Finset (Fin n)) : Prop :=
  ∀ v ∈ T, ∃ p ∈ F, incident p v

def coverCandidates {n : Nat} (R : Fin n → Fin n → Prop) : Finset (Finset (Fin n × Fin n)) :=
  (edgeSet R).powerset.filter (fun F => Covers F (endpts R))

lemma edgeSet_mem_candidates {n : Nat} (R : Fin n → Fin n → Prop) :
    edgeSet R ∈ coverCandidates R := by
  simp only [coverCandidates, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨Finset.Subset.rfl, fun v hv => ?_⟩
  simp only [endpts, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  exact hv

def minCover {n : Nat} (R : Fin n → Fin n → Prop) : Finset (Fin n × Fin n) :=
  (Finset.exists_min_image (coverCandidates R) Finset.card ⟨edgeSet R, edgeSet_mem_candidates R⟩).choose

lemma minCover_mem {n : Nat} (R : Fin n → Fin n → Prop) : minCover R ∈ coverCandidates R :=
  (Finset.exists_min_image (coverCandidates R) Finset.card
    ⟨edgeSet R, edgeSet_mem_candidates R⟩).choose_spec.1

lemma minCover_sub {n : Nat} (R : Fin n → Fin n → Prop) : minCover R ⊆ edgeSet R := by
  have h := minCover_mem R
  simp only [coverCandidates, Finset.mem_filter, Finset.mem_powerset] at h
  exact h.1

lemma minCover_covers {n : Nat} (R : Fin n → Fin n → Prop) : Covers (minCover R) (endpts R) := by
  have h := minCover_mem R
  simp only [coverCandidates, Finset.mem_filter] at h
  exact h.2

lemma minCover_min {n : Nat} (R : Fin n → Fin n → Prop) {F' : Finset (Fin n × Fin n)}
    (hsub : F' ⊆ edgeSet R) (hcov : Covers F' (endpts R)) :
    (minCover R).card ≤ F'.card := by
  have h := (Finset.exists_min_image (coverCandidates R) Finset.card
    ⟨edgeSet R, edgeSet_mem_candidates R⟩).choose_spec.2
  apply h
  simp only [coverCandidates, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hsub, hcov⟩

def deg {n : Nat} (R : Fin n → Fin n → Prop) (v : Fin n) : Nat :=
  ((minCover R).filter (fun p => incident p v)).card

lemma deg_pos_of_mem {n : Nat} {R : Fin n → Fin n → Prop} {v : Fin n} (hv : v ∈ endpts R) :
    1 ≤ deg R v := by
  obtain ⟨p, hp, hinc⟩ := minCover_covers R v hv
  exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hinc⟩⟩

lemma minCover_edge_deg_one {n : Nat} (R : Fin n → Fin n → Prop)
    {p : Fin n × Fin n} (hp : p ∈ minCover R) :
    deg R p.1 = 1 ∨ deg R p.2 = 1 := by
  have h1 : 1 ≤ deg R p.1 := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, Or.inl rfl⟩⟩
  have h2 : 1 ≤ deg R p.2 := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, Or.inr rfl⟩⟩
  by_contra h
  push Not at h
  have hd1 : 2 ≤ deg R p.1 := by omega
  have hd2 : 2 ≤ deg R p.2 := by omega
  let F' := (minCover R).erase p
  have hsub : F' ⊆ edgeSet R := (Finset.erase_subset p (minCover R)).trans (minCover_sub R)
  have hcov : Covers F' (endpts R) := by
    intro w hw
    by_cases hw1 : w = p.1
    · subst hw1
      have hne : (((minCover R).filter (fun q => incident q p.1)).erase p).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, Or.inl rfl⟩)]
        change 0 < deg R p.1 - 1
        omega
      obtain ⟨q, hq⟩ := hne
      simp only [Finset.mem_erase, Finset.mem_filter] at hq
      exact ⟨q, Finset.mem_erase.mpr ⟨hq.1, hq.2.1⟩, hq.2.2⟩
    · by_cases hw2 : w = p.2
      · subst hw2
        have hne : (((minCover R).filter (fun q => incident q p.2)).erase p).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, Or.inr rfl⟩)]
          change 0 < deg R p.2 - 1
          omega
        obtain ⟨q, hq⟩ := hne
        simp only [Finset.mem_erase, Finset.mem_filter] at hq
        exact ⟨q, Finset.mem_erase.mpr ⟨hq.1, hq.2.1⟩, hq.2.2⟩
      · obtain ⟨q, hqF, hqinc⟩ := minCover_covers R w hw
        have hqp : q ≠ p := by
          rintro rfl
          rcases hqinc with rfl | rfl <;> contradiction
        exact ⟨q, Finset.mem_erase.mpr ⟨hqp, hqF⟩, hqinc⟩
  have hcard : (minCover R).card ≤ F'.card := minCover_min R hsub hcov
  have hlt : F'.card < (minCover R).card := Finset.card_erase_lt_of_mem hp
  omega

def other {n : Nat} (p : Fin n × Fin n) (v : Fin n) : Fin n :=
  if v = p.1 then p.2 else p.1

lemma other_spec {n : Nat} {R : Fin n → Fin n → Prop} {p : Fin n × Fin n} {v : Fin n}
    (hp : p ∈ minCover R) (hinc : incident p v) :
    other p v ≠ v ∧ incident p (other p v) := by
  have hpE := minCover_sub R hp
  simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hpE
  rcases hinc with rfl | rfl
  · refine ⟨?_, ?_⟩
    · simp [other, ne_of_gt hpE.1]
    · simp [other, incident]
  · refine ⟨?_, ?_⟩
    · simp [other, ne_of_lt hpE.1, ne_of_gt hpE.1]
    · simp [other, incident, ne_of_gt hpE.1]

lemma other_other_eq {n : Nat} {R : Fin n → Fin n → Prop} {p : Fin n × Fin n} {v : Fin n}
    (hp : p ∈ minCover R) (hinc : incident p v) :
    other p (other p v) = v := by
  have hpE := minCover_sub R hp
  simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hpE
  rcases hinc with rfl | rfl <;> simp [other, ne_of_gt hpE.1]

def starInfo {n : Nat} (R : Fin n → Fin n → Prop) (v : Fin n) : Fin n × Bool :=
  if h : deg R v = 1 then
    let p := (Finset.card_eq_one.mp h).choose
    let w := other p v
    if 2 ≤ deg R w then (w, true)
    else if w < v then (w, true)
    else (v, false)
  else (v, false)

def center {n : Nat} (R : Fin n → Fin n → Prop) (v : Fin n) : Fin n :=
  (starInfo R v).1

def isLeaf {n : Nat} (R : Fin n → Fin n → Prop) (v : Fin n) : Bool :=
  (starInfo R v).2

lemma uniq_edge_spec {n : Nat} {R : Fin n → Fin n → Prop} {v : Fin n} (h : deg R v = 1) :
    let p := (Finset.card_eq_one.mp h).choose
    p ∈ minCover R ∧ incident p v ∧
      ∀ q ∈ minCover R, incident q v → q = p := by
  have hs := (Finset.card_eq_one.mp h).choose_spec
  set p := (Finset.card_eq_one.mp h).choose
  have hp_mem : p ∈ (minCover R).filter (fun q => incident q v) := by
    rw [hs]; exact Finset.mem_singleton_self p
  have hpF := Finset.mem_filter.mp hp_mem
  refine ⟨hpF.1, hpF.2, fun q hqF hqinc => ?_⟩
  have hq_mem : q ∈ (minCover R).filter (fun q => incident q v) :=
    Finset.mem_filter.mpr ⟨hqF, hqinc⟩
  rw [hs, Finset.mem_singleton] at hq_mem
  exact hq_mem

lemma starInfo_ne {n : Nat} {R : Fin n → Fin n → Prop} {v : Fin n} (h : deg R v ≠ 1) :
    starInfo R v = (v, false) := by
  simp [starInfo, h]

lemma starInfo_eq_ge {n : Nat} {R : Fin n → Fin n → Prop} {v : Fin n} (h : deg R v = 1)
    (hge : 2 ≤ deg R (other (Finset.card_eq_one.mp h).choose v)) :
    starInfo R v = (other (Finset.card_eq_one.mp h).choose v, true) := by
  simp [starInfo, h, hge]

lemma starInfo_eq_lt {n : Nat} {R : Fin n → Fin n → Prop} {v : Fin n} (h : deg R v = 1)
    (hnge : ¬ 2 ≤ deg R (other (Finset.card_eq_one.mp h).choose v))
    (hlt : other (Finset.card_eq_one.mp h).choose v < v) :
    starInfo R v = (other (Finset.card_eq_one.mp h).choose v, true) := by
  simp [starInfo, h, hnge, hlt]

lemma starInfo_eq_false {n : Nat} {R : Fin n → Fin n → Prop} {v : Fin n} (h : deg R v = 1)
    (hnge : ¬ 2 ≤ deg R (other (Finset.card_eq_one.mp h).choose v))
    (hnlt : ¬ other (Finset.card_eq_one.mp h).choose v < v) :
    starInfo R v = (v, false) := by
  simp [starInfo, h, hnge, hnlt]

lemma mem_endpts_of_edge {n : Nat} {R : Fin n → Fin n → Prop} {p : Fin n × Fin n} {v : Fin n}
    (hp : p ∈ minCover R) (hinc : incident p v) : v ∈ endpts R := by
  simp only [endpts, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨p, minCover_sub R hp, hinc⟩

lemma center_mem_endpts {n : Nat} {R : Fin n → Fin n → Prop} {v : Fin n}
    (hv : v ∈ endpts R) : center R v ∈ endpts R := by
  by_cases h : deg R v = 1
  · obtain ⟨hpF, hinc, _⟩ := uniq_edge_spec h
    have hos := other_spec hpF hinc
    have hw := mem_endpts_of_edge hpF hos.2
    by_cases hge : 2 ≤ deg R (other (Finset.card_eq_one.mp h).choose v)
    · rw [center, starInfo_eq_ge h hge]; exact hw
    · by_cases hlt : other (Finset.card_eq_one.mp h).choose v < v
      · rw [center, starInfo_eq_lt h hge hlt]; exact hw
      · rw [center, starInfo_eq_false h hge hlt]; exact hv
  · rw [center, starInfo_ne h]; exact hv

lemma center_eq_self_of_not_leaf {n : Nat} {R : Fin n → Fin n → Prop} {v : Fin n}
    (hl : isLeaf R v = false) : center R v = v := by
  by_cases h : deg R v = 1
  · by_cases hge : 2 ≤ deg R (other (Finset.card_eq_one.mp h).choose v)
    · simp [isLeaf, starInfo_eq_ge h hge] at hl
    · by_cases hlt : other (Finset.card_eq_one.mp h).choose v < v
      · simp [isLeaf, starInfo_eq_lt h hge hlt] at hl
      · rw [center, starInfo_eq_false h hge hlt]
  · rw [center, starInfo_ne h]

lemma leaf_spec {n : Nat} (R : Fin n → Fin n → Prop) {v : Fin n}
    (hl : isLeaf R v = true) :
    center R v ∈ endpts R ∧ center R v ≠ v ∧
      (∃ p ∈ minCover R, incident p v ∧ incident p (center R v)) ∧
      isLeaf R (center R v) = false := by
  by_cases h : deg R v = 1
  · obtain ⟨hpF, hinc, _⟩ := uniq_edge_spec h
    let p := (Finset.card_eq_one.mp h).choose
    let w := other p v
    have hos := other_spec hpF hinc
    by_cases hdeg : 2 ≤ deg R w
    · have hc : center R v = w := by rw [center, starInfo_eq_ge h hdeg]
      rw [hc]
      refine ⟨mem_endpts_of_edge hpF hos.2, hos.1, ⟨p, hpF, hinc, hos.2⟩, ?_⟩
      rw [isLeaf, starInfo_ne (by omega)]
    · by_cases hlt : w < v
      · have hc : center R v = w := by rw [center, starInfo_eq_lt h hdeg hlt]
        rw [hc]
        refine ⟨mem_endpts_of_edge hpF hos.2, hos.1, ⟨p, hpF, hinc, hos.2⟩, ?_⟩
        have hdw1 : deg R w = 1 := by
          have hpos : 1 ≤ deg R w := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpF, hos.2⟩⟩
          omega
        have hq_eq : (Finset.card_eq_one.mp hdw1).choose = p :=
          ((uniq_edge_spec hdw1).2.2 p hpF hos.2).symm
        have hother : other (Finset.card_eq_one.mp hdw1).choose w = v := by
          rw [hq_eq, other_other_eq hpF hinc]
        have hndeg : ¬ 2 ≤ deg R (other (Finset.card_eq_one.mp hdw1).choose w) := by
          rw [hother]; omega
        have hnlt : ¬ other (Finset.card_eq_one.mp hdw1).choose w < w := by
          rw [hother]; exact lt_asymm hlt
        rw [isLeaf, starInfo_eq_false hdw1 hndeg hnlt]
      · simp [isLeaf, starInfo_eq_false h hdeg hlt] at hl
  · simp [isLeaf, starInfo_ne h] at hl

lemma center_has_leaf {n : Nat} (R : Fin n → Fin n → Prop) {c : Fin n}
    (hc : c ∈ endpts R) (hl : isLeaf R c = false) :
    ∃ v ∈ endpts R, center R v = c ∧ isLeaf R v = true := by
  have hcdeg : 1 ≤ deg R c := deg_pos_of_mem hc
  by_cases h1 : deg R c = 1
  · obtain ⟨hpF, hinc, _⟩ := uniq_edge_spec h1
    let p := (Finset.card_eq_one.mp h1).choose
    let v := other p c
    have hos := other_spec hpF hinc
    have hv_end : v ∈ endpts R := mem_endpts_of_edge hpF hos.2
    have hv_pos : 1 ≤ deg R v := deg_pos_of_mem hv_end
    by_cases h2v : 2 ≤ deg R v
    · simp [isLeaf, starInfo_eq_ge h1 h2v] at hl
    · by_cases hvc : v < c
      · simp [isLeaf, starInfo_eq_lt h1 h2v hvc] at hl
      · have hv1 : deg R v = 1 := by omega
        have hcv : c < v := lt_of_le_of_ne (not_lt.mp hvc) hos.1.symm
        have hq_eq : (Finset.card_eq_one.mp hv1).choose = p :=
          ((uniq_edge_spec hv1).2.2 p hpF hos.2).symm
        have hother : other (Finset.card_eq_one.mp hv1).choose v = c := by
          rw [hq_eq, other_other_eq hpF hinc]
        have hnc : ¬ 2 ≤ deg R (other (Finset.card_eq_one.mp hv1).choose v) := by
          rw [hother]; omega
        have hlt' : other (Finset.card_eq_one.mp hv1).choose v < v := by
          rw [hother]; exact hcv
        refine ⟨v, hv_end, ?_, ?_⟩
        · rw [center, starInfo_eq_lt hv1 hnc hlt', hother]
        · rw [isLeaf, starInfo_eq_lt hv1 hnc hlt']
  · have hc2 : 2 ≤ deg R c := by omega
    obtain ⟨p, hpF, hinc⟩ := minCover_covers R c hc
    let v := other p c
    have hos := other_spec hpF hinc
    have hv_end : v ∈ endpts R := mem_endpts_of_edge hpF hos.2
    have hpE := minCover_sub R hpF
    simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hpE
    have hv1 : deg R v = 1 := by
      rcases minCover_edge_deg_one R hpF with h | h
      · rcases hinc with hc1 | hc2'
        · exfalso; rw [hc1] at hc2; omega
        · have hve : v = p.1 := by simp [v, other, hc2', ne_of_gt hpE.1]
          rw [hve]; exact h
      · rcases hinc with hc1 | hc2'
        · have hve : v = p.2 := by simp [v, other, hc1]
          rw [hve]; exact h
        · exfalso; rw [hc2'] at hc2; omega
    have hq_eq : (Finset.card_eq_one.mp hv1).choose = p :=
      ((uniq_edge_spec hv1).2.2 p hpF hos.2).symm
    have hother : other (Finset.card_eq_one.mp hv1).choose v = c := by
      rw [hq_eq, other_other_eq hpF hinc]
    have hc2' : 2 ≤ deg R (other (Finset.card_eq_one.mp hv1).choose v) := by
      rw [hother]; exact hc2
    refine ⟨v, hv_end, ?_, ?_⟩
    · rw [center, starInfo_eq_ge hv1 hc2', hother]
    · rw [isLeaf, starInfo_eq_ge hv1 hc2']

def centers {n : Nat} (R : Fin n → Fin n → Prop) : Finset (Fin n) :=
  (endpts R).filter (fun c => isLeaf R c = false)

def block {n : Nat} (R : Fin n → Fin n → Prop) (c : Fin n) : Finset (Fin n) :=
  (endpts R).filter (fun v => center R v = c)

lemma center_mem_centers {n : Nat} (R : Fin n → Fin n → Prop) {v : Fin n} (hv : v ∈ endpts R) :
    center R v ∈ centers R := by
  rw [centers, Finset.mem_filter]
  refine ⟨center_mem_endpts hv, ?_⟩
  by_cases hl : isLeaf R v = false
  · rw [center_eq_self_of_not_leaf hl]; exact hl
  · have hlt : isLeaf R v = true := by cases b : isLeaf R v <;> simp_all
    exact (leaf_spec R hlt).2.2.2

lemma block_card_ge_two {n : Nat} (R : Fin n → Fin n → Prop) {c : Fin n} (hc : c ∈ centers R) :
    2 ≤ (block R c).card := by
  rw [centers, Finset.mem_filter] at hc
  obtain ⟨v, hv, hcv, hlv⟩ := center_has_leaf R hc.1 hc.2
  have hvc : v ≠ c := by
    intro h
    rw [h, hc.2] at hlv
    simp at hlv
  have hsub : ({c, v} : Finset (Fin n)) ⊆ block R c := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [block, Finset.mem_filter]
    rcases hx with rfl | rfl
    · exact ⟨hc.1, center_eq_self_of_not_leaf hc.2⟩
    · exact ⟨hv, hcv⟩
  have hcard : ({c, v} : Finset (Fin n)).card = 2 := Finset.card_pair hvc.symm
  rw [← hcard]
  exact Finset.card_le_card hsub

def starWidth {n : Nat} (R : Fin n → Fin n → Prop) (c : Fin n) : Nat :=
  if (block R c).card = 2 then 2 else 3

def starPat {n : Nat} (R : Fin n → Fin n → Prop) (c : Fin n)
    (j : Fin (starWidth R c)) (v : Fin n) : Fin 3 :=
  if h : (block R c).card = 2 then
    if v = c then ⟨j.val, by have hj := j.isLt; simp [starWidth, h] at hj; omega⟩
    else ⟨1 - j.val, by have hj := j.isLt; simp [starWidth, h] at hj; omega⟩
  else
    let q : Fin 3 := ⟨j.val, by have hj := j.isLt; simp [starWidth, h] at hj; omega⟩
    if v = c then q else q + 1

lemma starPat_covers {n : Nat} (R : Fin n → Fin n → Prop) {c : Fin n} (hc : c ∈ centers R)
    (d : Fin n → Fin 3) (hd : ∀ v ∈ block R c, v ≠ c → d v ≠ d c) :
    ∃ j : Fin (starWidth R c), ∀ v ∈ block R c, d v ≠ starPat R c j v := by
  have hc' := hc
  rw [centers, Finset.mem_filter] at hc'
  obtain ⟨u, hu, hcu, hlu⟩ := center_has_leaf R hc'.1 hc'.2
  have huc : u ≠ c := fun h => by rw [h, hc'.2] at hlu; simp at hlu
  have hub : u ∈ block R c := Finset.mem_filter.mpr ⟨hu, hcu⟩
  have hcb : c ∈ block R c := Finset.mem_filter.mpr ⟨hc'.1, center_eq_self_of_not_leaf hc'.2⟩
  by_cases h2 : (block R c).card = 2
  · have heq : ({c, u} : Finset (Fin n)) = block R c := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair huc.symm, h2]
    have hdu := hd u hub huc
    have htwo : (d c ≠ 0 ∧ d u ≠ 1) ∨ (d c ≠ 1 ∧ d u ≠ 0) := by
      have : ∀ a b : Fin 3, a ≠ b → (a ≠ 0 ∧ b ≠ 1) ∨ (a ≠ 1 ∧ b ≠ 0) := by decide
      exact this (d c) (d u) hdu.symm
    rcases htwo with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · refine ⟨⟨0, by simp [starWidth, h2]⟩, fun v hv => ?_⟩
      rw [← heq] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · simpa [starPat, h2] using h0
      · simpa [starPat, h2, huc] using h1
    · refine ⟨⟨1, by simp [starWidth, h2]⟩, fun v hv => ?_⟩
      rw [← heq] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · simpa [starPat, h2] using h0
      · simpa [starPat, h2, huc] using h1
  · let q : Fin 3 := d c + 2
    refine ⟨⟨q.val, by simp [starWidth, h2]⟩, fun v hv => ?_⟩
    by_cases hvc : v = c
    · subst hvc
      simp only [starPat, dite_eq_right h2, ↓reduceIte, Fin.eta]
      have : ∀ a : Fin 3, a ≠ a + 2 := by decide
      exact this (d v)
    · simp only [starPat, dite_eq_right h2, ite_eq_right hvc, Fin.eta]
      have hstep : ∀ a : Fin 3, a + 2 + 1 = a := by decide
      dsimp only [q]
      rw [hstep (d c)]
      exact hd v hv hvc

lemma starWidth_cube_le {n : Nat} (R : Fin n → Fin n → Prop) {c : Fin n} (hc : c ∈ centers R) :
    (starWidth R c) ^ 3 ≤ 3 ^ (block R c).card := by
  have hge := block_card_ge_two R hc
  by_cases h2 : (block R c).card = 2
  · simp [starWidth, h2]
  · have h3 : 3 ≤ (block R c).card := by omega
    simp only [starWidth, ite_eq_right h2]
    exact Nat.pow_le_pow_right (by omega) h3

lemma endpts_card_eq_sum {n : Nat} (R : Fin n → Fin n → Prop) :
    (endpts R).card = ∑ c ∈ centers R, (block R c).card := by
  have hu : endpts R = (centers R).biUnion (block R) := by
    ext v
    simp only [Finset.mem_biUnion, block, Finset.mem_filter]
    constructor
    · intro hv
      exact ⟨center R v, center_mem_centers R hv, hv, rfl⟩
    · rintro ⟨c, _, hv, _⟩
      exact hv
  rw [hu, Finset.card_biUnion]
  intro c1 _ c2 _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [block, Finset.mem_filter] at hv1 hv2
  exact hne (hv1.2.symm.trans hv2.2)

lemma prod_pow_three_eq {ι : Type*} (s : Finset ι) (f : ι → Nat) :
    (∏ i ∈ s, 3 ^ f i) = 3 ^ (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add]

def starMask {n : Nat} (R : Fin n → Fin n → Prop)
    (f : ∀ c : centers R, Fin (starWidth R c.1)) (v : Fin n) : Fin 3 :=
  if hv : v ∈ endpts R then
    starPat R (center R v) (f ⟨center R v, center_mem_centers R hv⟩) v
  else 0

lemma star_choice_card_cube {n : Nat} (R : Fin n → Fin n → Prop) :
    (Fintype.card (∀ c : centers R, Fin (starWidth R c.1))) ^ 3 ≤ 3 ^ (endpts R).card := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_coe_sort (centers R) (fun c => starWidth R c)]
  rw [← Finset.prod_pow]
  calc
    (∏ c ∈ centers R, (starWidth R c) ^ 3)
        ≤ ∏ c ∈ centers R, 3 ^ (block R c).card :=
      Finset.prod_le_prod (fun c hc => starWidth_cube_le R hc)
    _ = 3 ^ (∑ c ∈ centers R, (block R c).card) := prod_pow_three_eq (centers R) _
    _ = 3 ^ (endpts R).card := by rw [← endpts_card_eq_sum R]

def CoversOn {n : Nat} (F : Finset (Fin n → Fin 3)) (U : Finset (Fin n)) : Prop :=
  ∀ w : Fin n → Fin 3, ∃ m ∈ F, ∀ v ∈ U, w v ≠ m v

def colCount {n : Nat} (F : Finset (Fin n → Fin 3)) (u : Fin n) (q : Fin 3) : Nat :=
  (F.filter (fun m => m u ≠ q)).card

def bestColor {n : Nat} (F : Finset (Fin n → Fin 3)) (u : Fin n) : Fin 3 :=
  let c0 := colCount F u 0
  let c1 := colCount F u 1
  let c2 := colCount F u 2
  if c0 ≤ c1 ∧ c0 ≤ c2 then 0 else if c1 ≤ c2 then 1 else 2

def sliceStep {n : Nat} (u : Fin n) (F : Finset (Fin n → Fin 3)) : Finset (Fin n → Fin 3) :=
  F.filter (fun m => m u ≠ bestColor F u)

lemma sliceStep_card {n : Nat} (u : Fin n) (F : Finset (Fin n → Fin 3)) :
    3 * (sliceStep u F).card ≤ 2 * F.card := by
  have hsum : colCount F u 0 + colCount F u 1 + colCount F u 2 = 2 * F.card := by
    have hs : (∑ q : Fin 3, colCount F u q) = 2 * F.card := by
      calc
        ∑ q : Fin 3, colCount F u q
            = ∑ q : Fin 3, ∑ m ∈ F, (if m u ≠ q then 1 else 0) := by
          congr 1; ext q; simp [colCount, Finset.card_filter]
        _ = ∑ m ∈ F, ∑ q : Fin 3, (if m u ≠ q then 1 else 0) := Finset.sum_comm
        _ = ∑ _m ∈ F, 2 := by
          refine Finset.sum_congr rfl fun m _ => ?_
          have ha : ∀ a : Fin 3, (∑ q : Fin 3, if a ≠ q then 1 else 0) = 2 := by decide
          exact ha (m u)
        _ = 2 * F.card := by simp [Finset.sum_const, mul_comm]
    rw [Fin.sum_univ_three] at hs
    exact hs
  change 3 * colCount F u (bestColor F u) ≤ 2 * F.card
  dsimp only [bestColor]
  split_ifs <;> omega

lemma sliceStep_covers {n : Nat} {F : Finset (Fin n → Fin 3)} {U : Finset (Fin n)} {u : Fin n}
    (hcov : CoversOn F U) (hu : u ∈ U) :
    CoversOn (sliceStep u F) (U.erase u) := by
  intro w
  let q := bestColor F u
  let w' : Fin n → Fin 3 := fun v => if v = u then q else w v
  obtain ⟨m, hmF, hm⟩ := hcov w'
  refine ⟨m, Finset.mem_filter.mpr ⟨hmF, ?_⟩, fun v hv => ?_⟩
  · have hmu := hm u hu
    simpa [w'] using hmu.symm
  · rw [Finset.mem_erase] at hv
    have hmv := hm v hv.2
    simpa [w', hv.1] using hmv

def sliceList {n : Nat} : List (Fin n) → Finset (Fin n → Fin 3) → Finset (Fin n → Fin 3)
  | [], F => F
  | u :: us, F => sliceList us (sliceStep u F)

lemma sliceList_card {n : Nat} (L : List (Fin n)) (F : Finset (Fin n → Fin 3)) :
    3 ^ L.length * (sliceList L F).card ≤ 2 ^ L.length * F.card := by
  induction L generalizing F with
  | nil => simp [sliceList]
  | cons u us ih =>
    simp only [List.length_cons, sliceList]
    have h1 := ih (sliceStep u F)
    have h2 := sliceStep_card u F
    calc
      3 ^ (us.length + 1) * (sliceList us (sliceStep u F)).card
          = 3 * (3 ^ us.length * (sliceList us (sliceStep u F)).card) := by
        rw [pow_succ']; ring
      _ ≤ 3 * (2 ^ us.length * (sliceStep u F).card) := Nat.mul_le_mul_left 3 h1
      _ = 2 ^ us.length * (3 * (sliceStep u F).card) := by ring
      _ ≤ 2 ^ us.length * (2 * F.card) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ (us.length + 1) * F.card := by rw [pow_succ']; ring

lemma sliceList_covers {n : Nat} (L : List (Fin n)) (F : Finset (Fin n → Fin 3))
    (U : Finset (Fin n)) (hnodup : L.Nodup) (hsub : L.toFinset ⊆ U) (hcov : CoversOn F U) :
    CoversOn (sliceList L F) (U \ L.toFinset) := by
  induction L generalizing F U with
  | nil => simpa [sliceList] using hcov
  | cons u us ih =>
    rw [List.nodup_cons] at hnodup
    have huU : u ∈ U := hsub (by simp)
    have husSub : us.toFinset ⊆ U.erase u := by
      intro x hx
      rw [Finset.mem_erase]
      refine ⟨?_, hsub (by simp [List.mem_toFinset.mp hx])⟩
      intro hxu
      subst hxu
      exact hnodup.1 (List.mem_toFinset.mp hx)
    have hcov' := sliceStep_covers hcov huU
    have ih' := ih (sliceStep u F) (U.erase u) hnodup.2 husSub hcov'
    have hset : (U.erase u) \ us.toFinset = U \ (u :: us).toFinset := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert,
        not_or]
      tauto
    rwa [← hset]

def chooseFromRel {n : Nat} (A : Finset (Fin n))
    (B : Finset (Fin (n - A.card) → Fin 3))
    (R : Fin n → Fin n → Prop) : Finset (Fin n → Fin 3) :=
  let VA : Finset (Fin n) := Finset.univ \ A
  let hcard : Fintype.card VA = n - A.card := by
    rw [Fintype.card_coe]
    have hc : VA = Aᶜ := by ext v; simp [VA]
    rw [hc, Finset.card_compl, Fintype.card_fin]
  let e : VA ≃ Fin (n - A.card) := Fintype.equivFinOfCardEq hcard
  let B0 : Finset (Fin n → Fin 3) :=
    B.image (fun m v => if hv : v ∈ VA then m (e ⟨v, hv⟩) else 0)
  let L : List (Fin n) := (endpts R \ A).sort (· ≤ ·)
  let MR := sliceList L B0
  let S := endpts R
  let I := A \ S
  (Finset.univ ×ˢ MR).image (fun p v =>
    if v ∈ S then starMask R p.1 v else if v ∈ I then 1 else p.2 v)

lemma chooseFromRel_spec {n : Nat} (A : Finset (Fin n))
    (B : Finset (Fin (n - A.card) → Fin 3))
    (hB : ∀ w : Fin (n - A.card) → Fin 3, ∃ m ∈ B, ∀ v, w v ≠ m v)
    (G : SimpleGraph (Fin n)) :
    (chooseFromRel A B (adjA A G)).card ^ 3 ≤ B.card ^ 3 * 3 ^ A.card ∧
      ∀ c : Fin n → Fin 3, (∀ x y, G.Adj x y → c x ≠ c y) →
        ∃ d : Fin n → Fin 3, (∀ x y, G.Adj x y → d x ≠ d y) ∧
          (∀ v, (v ∉ A ∨ ∃ w, G.Adj v w) → d v = c v) ∧
          ∃ m ∈ chooseFromRel A B (adjA A G), ∀ v, d v ≠ m v := by
  let R := adjA A G
  have hsym : ∀ {x y}, R x y → R y x := fun h => adjA_symm A G h
  have hirr : ∀ x, ¬ R x x := fun x => adjA_irrefl A G x
  let VA : Finset (Fin n) := Finset.univ \ A
  have hcard : Fintype.card VA = n - A.card := by
    rw [Fintype.card_coe]
    have hc : VA = Aᶜ := by ext v; simp [VA]
    rw [hc, Finset.card_compl, Fintype.card_fin]
  let e : VA ≃ Fin (n - A.card) := Fintype.equivFinOfCardEq hcard
  let lift : (Fin (n - A.card) → Fin 3) → (Fin n → Fin 3) :=
    fun m v => if hv : v ∈ VA then m (e ⟨v, hv⟩) else 0
  let B0 : Finset (Fin n → Fin 3) := B.image lift
  let L : List (Fin n) := (endpts R \ A).sort (· ≤ ·)
  let MR := sliceList L B0
  let S := endpts R
  let I := A \ S
  have hchoose : chooseFromRel A B R = (Finset.univ ×ˢ MR).image (fun p v =>
      if v ∈ S then starMask R p.1 v else if v ∈ I then 1 else p.2 v) := rfl
  have hB0_cov : CoversOn B0 VA := by
    intro w
    obtain ⟨m, hmB, hm⟩ := hB (fun j => w (e.symm j).1)
    refine ⟨lift m, Finset.mem_image_of_mem lift hmB, fun v hv => ?_⟩
    simp only [lift, dite_eq_left hv]
    have hve := hm (e ⟨v, hv⟩)
    simpa only [Equiv.symm_apply_apply] using hve
  have hL_nodup : L.Nodup := Finset.sort_nodup (endpts R \ A) (· ≤ ·)
  have hL_fin : L.toFinset = endpts R \ A := by
    ext x
    simp [L]
  have hL_sub : L.toFinset ⊆ VA := by
    rw [hL_fin]
    intro v hv
    rw [Finset.mem_sdiff] at hv
    simp [VA, hv.2]
  have hMR_cov : CoversOn MR (VA \ L.toFinset) :=
    sliceList_covers L B0 VA hL_nodup hL_sub hB0_cov
  have hMR_card : 3 ^ L.length * MR.card ≤ 2 ^ L.length * B.card := by
    have h1 := sliceList_card L B0
    have h2 : B0.card ≤ B.card := Finset.card_image_le
    exact h1.trans (Nat.mul_le_mul_left _ h2)
  set k := L.length
  have hk : k = (S \ A).card := Finset.length_sort (· ≤ ·)
  have hs_le : S.card ≤ A.card + k := by
    rw [hk]
    have hsub : S ⊆ A ∪ (S \ A) := fun v hv => by
      by_cases hvA : v ∈ A
      · exact Finset.mem_union_left _ hvA
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, hvA⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hstar : (Fintype.card (∀ c : centers R, Fin (starWidth R c.1))) ^ 3 ≤ 3 ^ S.card :=
    star_choice_card_cube R
  have hch_card : (chooseFromRel A B R).card ≤
      Fintype.card (∀ c : centers R, Fin (starWidth R c.1)) * MR.card := by
    rw [hchoose]
    refine Finset.card_image_le.trans (le_of_eq ?_)
    rw [Finset.card_product, Finset.card_univ]
  have hbound : (chooseFromRel A B R).card ^ 3 ≤ B.card ^ 3 * 3 ^ A.card := by
    have hch3 : (chooseFromRel A B R).card ^ 3 ≤
        (Fintype.card (∀ c : centers R, Fin (starWidth R c.1))) ^ 3 * MR.card ^ 3 := by
      calc
        (chooseFromRel A B R).card ^ 3
            ≤ (Fintype.card (∀ c : centers R, Fin (starWidth R c.1)) * MR.card) ^ 3 :=
          Nat.pow_le_pow_left hch_card 3
        _ = (Fintype.card (∀ c : centers R, Fin (starWidth R c.1))) ^ 3 * MR.card ^ 3 := by ring
    have hMR3 : 3 ^ (3 * k) * MR.card ^ 3 ≤ 8 ^ k * B.card ^ 3 := by
      calc
        3 ^ (3 * k) * MR.card ^ 3
            = (3 ^ k) ^ 3 * MR.card ^ 3 := by rw [← pow_mul, mul_comm k 3]
        _ = (3 ^ k * MR.card) ^ 3 := by ring
        _ ≤ (2 ^ k * B.card) ^ 3 := Nat.pow_le_pow_left hMR_card 3
        _ = (2 ^ 3) ^ k * B.card ^ 3 := by
          rw [mul_pow, ← pow_mul, mul_comm k 3, pow_mul]
        _ = 8 ^ k * B.card ^ 3 := by norm_num
    have h3S : 3 ^ S.card ≤ 3 ^ A.card * 3 ^ k := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) hs_le
    have hmain : 3 ^ (3 * k) * (chooseFromRel A B R).card ^ 3 ≤
        3 ^ (3 * k) * (B.card ^ 3 * 3 ^ A.card) := by
      calc
        3 ^ (3 * k) * (chooseFromRel A B R).card ^ 3
            ≤ 3 ^ (3 * k) * ((Fintype.card (∀ c : centers R, Fin (starWidth R c.1))) ^ 3 * MR.card ^ 3) :=
          Nat.mul_le_mul_left _ hch3
        _ = (Fintype.card (∀ c : centers R, Fin (starWidth R c.1))) ^ 3 * (3 ^ (3 * k) * MR.card ^ 3) := by ring
        _ ≤ (3 ^ A.card * 3 ^ k) * (8 ^ k * B.card ^ 3) :=
          Nat.mul_le_mul (hstar.trans h3S) hMR3
        _ = B.card ^ 3 * 3 ^ A.card * (3 * 8) ^ k := by
          rw [mul_pow]; ring
        _ ≤ B.card ^ 3 * 3 ^ A.card * (3 ^ 3) ^ k := by
          apply Nat.mul_le_mul_left
          exact Nat.pow_le_pow_left (by decide) k
        _ = 3 ^ (3 * k) * (B.card ^ 3 * 3 ^ A.card) := by
          rw [← pow_mul]; ring
    exact Nat.le_of_mul_le_mul_left hmain (pow_pos (by decide) _)
  refine ⟨hbound, fun c hc => ?_⟩
  let d : Fin n → Fin 3 := fun v => if v ∈ I then 0 else c v
  have hI_no_adj : ∀ v ∈ I, ∀ w, ¬ G.Adj v w := by
    intro v hv w hadj
    rw [Finset.mem_sdiff] at hv
    apply hv.2
    exact (mem_endpts_iff (R := R) hsym hirr v).mpr ⟨w, Or.inl hv.1, hadj⟩
  have hd_prop : ∀ x y, G.Adj x y → d x ≠ d y := by
    intro x y hadj
    have hx : x ∉ I := fun h => hI_no_adj x h y hadj
    have hy : y ∉ I := fun h => hI_no_adj y h x ((G.adj_comm x y).mp hadj)
    simp only [d, ite_eq_right hx, ite_eq_right hy]
    exact hc x y hadj
  have hd_eq : ∀ v, (v ∉ A ∨ ∃ w, G.Adj v w) → d v = c v := by
    intro v hv
    have hvI : v ∉ I := by
      intro hmem
      rcases hv with hnA | ⟨w, hadj⟩
      · exact hnA (Finset.mem_sdiff.mp hmem).1
      · exact hI_no_adj v hmem w hadj
    simp [d, hvI]
  have hblock_prop : ∀ c0 ∈ centers R, ∀ v ∈ block R c0, v ≠ c0 → d v ≠ d c0 := by
    intro c0 hc0 v hv hvc
    have hc_eq : center R v = c0 := (Finset.mem_filter.mp hv).2
    have hleaf : isLeaf R v = true := by
      by_contra hnl
      have hnl' : isLeaf R v = false := by cases b : isLeaf R v <;> simp_all
      exact hvc (hc_eq.symm.trans (center_eq_self_of_not_leaf hnl')).symm
    obtain ⟨_, _, ⟨p, hpF, hincv, hincc⟩, _⟩ := leaf_spec R hleaf
    rw [hc_eq] at hincc
    have hpE := minCover_sub R hpF
    simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hpE
    have hadj : G.Adj v c0 := by
      rcases hincv with hvp | hvp <;> rcases hincc with hcp | hcp
      · exact absurd (hvp.trans hcp.symm) hvc
      · rw [hvp, hcp]; exact hpE.2.2
      · rw [hvp, hcp]; exact (G.adj_comm p.1 p.2).mp hpE.2.2
      · exact absurd (hvp.trans hcp.symm) hvc
    exact hd_prop v c0 hadj
  have hpat : ∀ c0 : centers R, ∃ j : Fin (starWidth R c0.1),
      ∀ v ∈ block R c0.1, d v ≠ starPat R c0.1 j v :=
    fun c0 => starPat_covers R c0.2 d (hblock_prop c0.1 c0.2)
  let p_star : ∀ c0 : centers R, Fin (starWidth R c0.1) := fun c0 => (hpat c0).choose
  obtain ⟨mR, hmR_mem, hmR⟩ := hMR_cov d
  let m : Fin n → Fin 3 := fun v =>
    if v ∈ S then starMask R p_star v else if v ∈ I then 1 else mR v
  refine ⟨d, hd_prop, hd_eq, m, ?_, fun v => ?_⟩
  · rw [hchoose]
    exact Finset.mem_image.mpr ⟨(p_star, mR), Finset.mem_product.mpr ⟨Finset.mem_univ _, hmR_mem⟩, rfl⟩
  · by_cases hvS : v ∈ S
    · have hspec := (hpat ⟨center R v, center_mem_centers R hvS⟩).choose_spec v
        (Finset.mem_filter.mpr ⟨hvS, rfl⟩)
      simp only [m, ite_eq_left hvS, starMask]
      rw [dite_eq_left (hvS : v ∈ endpts R)]
      exact hspec
    · by_cases hvA : v ∈ A
      · have hvI : v ∈ I := Finset.mem_sdiff.mpr ⟨hvA, hvS⟩
        simp only [d, m, ite_eq_left hvI, ite_eq_right hvS]
        decide
      · have hvI : v ∉ I := fun h => hvA (Finset.mem_sdiff.mp h).1
        have hv_rem : v ∈ VA \ L.toFinset := by
          rw [hL_fin, Finset.mem_sdiff]
          refine ⟨by simp [VA, hvA], ?_⟩
          intro hmem
          exact hvS (Finset.mem_sdiff.mp hmem).1
        simp only [m, ite_eq_right hvS, ite_eq_right hvI]
        exact hmR v hv_rem

end

end PEqualNP.Outside.L_lib_2902_aux

open PEqualNP.Outside.L_lib_2902_aux in
theorem PEqualNP.Outside.L_lib_2902 : (∀ n : Nat,
  let V := Fin n
  let Word := V → Fin 3
  let proper := fun (G : SimpleGraph V) (c : Word) =>
    ∀ x y, G.Adj x y → c x ≠ c y
  ∀ (A : Finset V) (B : Finset (Fin (n-A.card) → Fin 3)),
    (∀ w : Fin (n-A.card) → Fin 3, ∃ m ∈ B, ∀ v, w v ≠ m v) →
    ∃ choose : SimpleGraph V → Finset Word,
      (∀ G H, (∀ x ∈ A, ∀ y, G.Adj x y ↔ H.Adj x y) → choose G = choose H) ∧
      ∀ G : SimpleGraph V,
        (choose G).card^3 ≤ B.card^3 * 3^A.card ∧
        ∀ c, proper G c → ∃ d, proper G d ∧
          (∀ v, (v ∉ A ∨ ∃ w, G.Adj v w) → d v = c v) ∧
          ∃ m ∈ choose G, ∀ v, d v ≠ m v) := by
  intro n V Word proper A B hB
  refine ⟨fun G => chooseFromRel A B (adjA A G), ?_, ?_⟩
  · intro G H hGH
    have hR : adjA A G = adjA A H := by
      funext x y
      apply propext
      constructor <;> rintro ⟨hx | hy, hadj⟩
      · exact ⟨Or.inl hx, (hGH x hx y).mp hadj⟩
      · exact ⟨Or.inr hy, (H.adj_comm y x).mp ((hGH y hy x).mp ((G.adj_comm x y).mp hadj))⟩
      · exact ⟨Or.inl hx, (hGH x hx y).mpr hadj⟩
      · exact ⟨Or.inr hy, (G.adj_comm y x).mp ((hGH y hy x).mpr ((H.adj_comm x y).mp hadj))⟩
    exact congrArg (chooseFromRel A B) hR
  · intro G
    exact chooseFromRel_spec A B hB G

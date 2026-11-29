import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3305_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

private lemma fin3_four_not_distinct (a b c d : Fin 3) :
    ¬ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := by
  revert a b c d
  decide

private lemma fin3_eq_of_ne_pair {x y a b : Fin 3}
    (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) : x = y := by
  revert x y a b
  decide

private lemma fin3_distinct_or_avoid (a b c : Fin 3) :
    (a ≠ b ∧ a ≠ c ∧ b ≠ c) ∨ ∃ d : Fin 3, a ≠ d ∧ b ≠ d ∧ c ≠ d := by
  revert a b c
  decide

private lemma fin3_base_add_distinct (b : Fin 3) :
    b ≠ b + 1 ∧ b ≠ b + 2 ∧ b + 1 ≠ b + 2 := by
  revert b
  decide

private lemma fin3_zero_ne_two : (0 : Fin 3) ≠ 2 := by decide
private lemma fin3_one_ne_two : (1 : Fin 3) ≠ 2 := by decide
private lemma fin3_one_ne_zero : (1 : Fin 3) ≠ 0 := by decide
private lemma fin3_two_ne_zero : (2 : Fin 3) ≠ 0 := by decide

private lemma bool_eq_false_of_true_ne {b : Bool} (h : true ≠ b) : b = false := by
  cases b
  · rfl
  · exact False.elim (h rfl)

private lemma bool_eq_true_of_false_ne {b : Bool} (h : false ≠ b) : b = true := by
  cases b
  · exact False.elim (h rfl)
  · rfl

private lemma bool_eq_false_of_true_eq_not {b : Bool} (h : true = !b) : b = false := by
  cases b
  · rfl
  · cases h

private lemma bool_eq_true_of_false_eq_not {b : Bool} (h : false = !b) : b = true := by
  cases b
  · cases h
  · rfl

private lemma nat_sub_one_add_two_le {a k : Nat} (hpos : 1 ≤ a) (hle : a + 1 ≤ k) :
    a - 1 + 2 ≤ k := by
  omega

private lemma odd_not_zero (h : Odd 0) : False := by
  rcases h with ⟨m, hm⟩
  omega

private lemma odd_succ_iff_even (m : Nat) : Odd (m + 1) ↔ Even m := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by omega⟩

private lemma even_succ_iff_odd (m : Nat) : Even (m + 1) ↔ Odd m := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by omega⟩

private def OddWalk {n : Nat} (H : SimpleGraph (Fin n)) (i j : Fin n) : Prop :=
  ∃ w : H.Walk i j, Odd w.length

private lemma walk_cast_left {n : Nat} {H : SimpleGraph (Fin n)} {u1 u2 v : Fin n}
    (h : u1 = u2) (w : H.Walk u2 v) : ∃ w' : H.Walk u1 v, w'.length = w.length := by
  subst h
  exact ⟨w, rfl⟩

private lemma walk_colors {n : Nat} (H : SimpleGraph (Fin n))
    (c0 : Fin 3) (cf : Fin n → Fin 3)
    (hedg : ∀ i j : Fin n, H.Adj i j → c0 ≠ cf i ∧ c0 ≠ cf j ∧ cf i ≠ cf j) :
    ∀ {i j : Fin n} (w : H.Walk i j),
      (Odd w.length → c0 ≠ cf i ∧ c0 ≠ cf j ∧ cf i ≠ cf j) ∧
      (Even w.length → cf i = cf j) := by
  intro i j w
  induction w with
  | nil =>
    constructor
    · intro ho
      exact False.elim (odd_not_zero ho)
    · intro _
      rfl
  | @cons u v z hadj w' ih =>
    have h1 := hedg u v hadj
    rw [SimpleGraph.Walk.length_cons]
    constructor
    · intro hodd
      have hev : Even w'.length := (odd_succ_iff_even w'.length).mp hodd
      have heq : cf v = cf z := ih.2 hev
      rw [← heq]
      exact h1
    · intro hev
      have hodd : Odd w'.length := (even_succ_iff_odd w'.length).mp hev
      have h2 := ih.1 hodd
      exact fin3_eq_of_ne_pair h1.2.1 h1.1.symm h1.2.2 h2.2.1.symm h2.2.2.symm

private noncomputable def compSet {n : Nat} (H : SimpleGraph (Fin n)) (i : Fin n) : Finset (Fin n) :=
  letI : DecidablePred (fun j : Fin n => H.Reachable i j) := Classical.decPred _
  Finset.univ.filter (fun j => H.Reachable i j)

private lemma mem_compSet {n : Nat} (H : SimpleGraph (Fin n)) (i j : Fin n) :
    j ∈ compSet H i ↔ H.Reachable i j := by
  unfold compSet
  simp

private lemma compSet_nonempty {n : Nat} (H : SimpleGraph (Fin n)) (i : Fin n) :
    (compSet H i).Nonempty :=
  ⟨i, (mem_compSet H i i).mpr ⟨SimpleGraph.Walk.nil⟩⟩

private noncomputable def rep {n : Nat} (H : SimpleGraph (Fin n)) (i : Fin n) : Fin n :=
  (compSet H i).min' (compSet_nonempty H i)

private lemma rep_reachable {n : Nat} (H : SimpleGraph (Fin n)) (i : Fin n) :
    H.Reachable (rep H i) i := by
  have hm : rep H i ∈ compSet H i := Finset.min'_mem _ _
  exact ((mem_compSet H i (rep H i)).mp hm).symm

private lemma rep_eq_of_reachable {n : Nat} (H : SimpleGraph (Fin n)) {i j : Fin n}
    (h : H.Reachable i j) : rep H i = rep H j := by
  have hc : compSet H i = compSet H j := by
    ext x
    rw [mem_compSet, mem_compSet]
    exact ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩
  unfold rep
  simp [hc]

private noncomputable def par {n : Nat} (H : SimpleGraph (Fin n)) (i : Fin n) : Bool :=
  letI : Decidable (OddWalk H (rep H i) i) := Classical.propDecidable _
  decide (OddWalk H (rep H i) i)

private lemma par_eq_true_iff {n : Nat} (H : SimpleGraph (Fin n)) (i : Fin n) :
    par H i = true ↔ OddWalk H (rep H i) i := by
  unfold par
  simp

private lemma not_odd_and_even_walk {n : Nat} (H : SimpleGraph (Fin n))
    (hno : ∀ u : Fin n, ¬ OddWalk H u u) {u v : Fin n}
    (w1 : H.Walk u v) (w2 : H.Walk u v) (ho : Odd w1.length) (he : Even w2.length) : False := by
  rcases ho with ⟨k1, hk1⟩
  rcases he with ⟨k2, hk2⟩
  apply hno v
  refine ⟨w1.reverse.append w2, k1 + k2, ?_⟩
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
  omega

private lemma adj_rep_par {n : Nat} (H : SimpleGraph (Fin n))
    (hno : ∀ u : Fin n, ¬ OddWalk H u u) {i j : Fin n} (hadj : H.Adj i j) :
    rep H i = rep H j ∧ par H i = !(par H j) := by
  have hrep : rep H i = rep H j := rep_eq_of_reachable H hadj.reachable
  refine ⟨hrep, ?_⟩
  rcases rep_reachable H i with ⟨wi⟩
  rcases Nat.even_or_odd wi.length with hev | hodd
  · have hpi : par H i = false := by
      by_cases hp : par H i = true
      · rcases (par_eq_true_iff H i).mp hp with ⟨wo, hwo⟩
        exact False.elim (not_odd_and_even_walk H hno wo wi hwo hev)
      · exact Bool.eq_false_iff.mpr hp
    have hpj : par H j = true := by
      rw [par_eq_true_iff, ← hrep]
      refine ⟨wi.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), ?_⟩
      rcases hev with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
      omega
    rw [hpi, hpj]
    rfl
  · have hpi : par H i = true := (par_eq_true_iff H i).mpr ⟨wi, hodd⟩
    have hpj : par H j = false := by
      by_cases hp : par H j = true
      · rcases (par_eq_true_iff H j).mp hp with ⟨wj, hwj⟩
        rcases walk_cast_left hrep wj with ⟨wj', hwj_len⟩
        let wev : H.Walk (rep H i) i :=
          wj'.append (SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil)
        have hwev : Even wev.length := by
          rcases hwj with ⟨k, hk⟩
          refine ⟨k + 1, ?_⟩
          dsimp [wev]
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
            SimpleGraph.Walk.length_nil, hwj_len]
          omega
        exact False.elim (not_odd_and_even_walk H hno wi wev hodd hwev)
      · exact Bool.eq_false_iff.mpr hp
    rw [hpi, hpj]
    rfl

private lemma walk_rep_par {n : Nat} (H : SimpleGraph (Fin n))
    (hno : ∀ u : Fin n, ¬ OddWalk H u u) {i j : Fin n} (w : H.Walk i j) :
    rep H i = rep H j ∧ (Odd w.length ↔ par H i ≠ par H j) := by
  induction w with
  | nil =>
    refine ⟨rfl, ?_⟩
    constructor
    · intro ho
      exact False.elim (odd_not_zero ho)
    · intro hne
      exact False.elim (hne rfl)
  | @cons u v z hadj w' ih =>
    have hadj_rp := adj_rep_par H hno hadj
    refine ⟨hadj_rp.1.trans ih.1, ?_⟩
    rw [SimpleGraph.Walk.length_cons]
    have hbp : ∀ a b : Bool, a = !b → (a ≠ b) ∧ (∀ c : Bool, (b = c ↔ a ≠ c) ∧ (b ≠ c ↔ a = c)) := by
      decide
    have hrel := (hbp (par H u) (par H v) hadj_rp.2).2 (par H z)
    constructor
    · intro hodd
      have hev : Even w'.length := (odd_succ_iff_even w'.length).mp hodd
      have hnodd : ¬ Odd w'.length := fun ho => not_odd_and_even_walk H hno w' w' ho hev
      have heq : par H v = par H z := by
        by_contra hne
        exact hnodd (ih.2.mpr hne)
      exact hrel.1.mp heq
    · intro hne
      have heq : par H v = par H z := hrel.1.mpr hne
      rcases Nat.even_or_odd w'.length with hev | ho
      · exact (odd_succ_iff_even w'.length).mpr hev
      · exact False.elim ((ih.2.mp ho) heq)

private lemma oddWalk_iff_rep_par {n : Nat} (H : SimpleGraph (Fin n))
    (hno : ∀ u : Fin n, ¬ OddWalk H u u) (i j : Fin n) :
    OddWalk H i j ↔ (rep H i = rep H j ∧ par H i ≠ par H j) := by
  constructor
  · rintro ⟨w, hw⟩
    have h := walk_rep_par H hno w
    exact ⟨h.1, h.2.mp hw⟩
  · rintro ⟨hrep, hne⟩
    rcases rep_reachable H i with ⟨wi⟩
    rcases rep_reachable H j with ⟨wj0⟩
    rcases walk_cast_left hrep wj0 with ⟨wj, _⟩
    have hw : Odd (wi.reverse.append wj).length := by
      have hi := (walk_rep_par H hno wi).2
      have hj := (walk_rep_par H hno wj).2
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
      rcases Nat.even_or_odd wi.length with hevi | hoddi
      · have hn_i : ¬ Odd wi.length := fun ho => not_odd_and_even_walk H hno wi wi ho hevi
        have h_eq_i : par H (rep H i) = par H i := by
          by_contra h1
          exact hn_i (hi.mpr h1)
        have h_ne_j : par H (rep H i) ≠ par H j := by
          rw [h_eq_i]
          exact hne
        have hoddj : Odd wj.length := hj.mpr h_ne_j
        rcases hevi with ⟨k1, hk1⟩
        rcases hoddj with ⟨k2, hk2⟩
        exact ⟨k1 + k2, by omega⟩
      · have h_ne_i : par H (rep H i) ≠ par H i := hi.mp hoddi
        have h_eq_j : par H (rep H i) = par H j := by
          revert h_ne_i hne
          cases par H (rep H i) <;> cases par H i <;> cases par H j <;> decide
        have hn_j : ¬ Odd wj.length := fun ho => (hj.mp ho) h_eq_j
        rcases Nat.even_or_odd wj.length with hevj | hoddj
        · rcases hoddi with ⟨k1, hk1⟩
          rcases hevj with ⟨k2, hk2⟩
          exact ⟨k1 + k2, by omega⟩
        · exact False.elim (hn_j hoddj)
    exact ⟨wi.reverse.append wj, hw⟩

private abbrev VType (n : Nat) := Unit ⊕ (Fin n × Fin 10)

private lemma card_VType_le (n : Nat) : Fintype.card (VType n) ≤ 10 * (n + 1) := by
  change Fintype.card (Unit ⊕ (Fin n × Fin 10)) ≤ 10 * (n + 1)
  simp
  omega

private def vPortLast (n : Nat) : VType n := Sum.inl ()
private def vCSpine {n : Nat} (r : Fin n) : VType n := Sum.inr (r, 0)
private def vCPair0 {n : Nat} (r : Fin n) : VType n := Sum.inr (r, 1)
private def vCPair1 {n : Nat} (r : Fin n) : VType n := Sum.inr (r, 2)
private def vCtrl {n : Nat} (r : Fin n) : VType n := Sum.inr (r, 3)
private def vShoreF {n : Nat} (r : Fin n) : VType n := Sum.inr (r, 4)
private def vShoreT {n : Nat} (r : Fin n) : VType n := Sum.inr (r, 5)
private def vPort {n : Nat} (i : Fin n) : VType n := Sum.inr (i, 6)
private def vSSpine {n : Nat} (i : Fin n) : VType n := Sum.inr (i, 7)
private def vSPair0 {n : Nat} (i : Fin n) : VType n := Sum.inr (i, 8)
private def vSPair1 {n : Nat} (i : Fin n) : VType n := Sum.inr (i, 9)

private def pV (n : Nat) : Fin (n + 1) → VType n :=
  Fin.lastCases (vPortLast n) (fun i => vPort i)

private lemma fin_last_or_castSucc {n : Nat} (x : Fin (n + 1)) :
    x = Fin.last n ∨ ∃ i : Fin n, x = i.castSucc := by
  by_cases h : x.val = n
  · exact Or.inl (Fin.ext h)
  · exact Or.inr ⟨⟨x.val, by omega⟩, Fin.ext rfl⟩

private lemma list_nodup_sum_map {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup)
    (f : α → Nat) : (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a tail ih =>
    rw [List.nodup_cons] at hl
    have hanm : a ∉ tail.toFinset := by simpa using hl.1
    rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hanm, ih hl.2]

private lemma finset_toList_sum_map {α : Type*} [DecidableEq α] (s : Finset α) (f : α → Nat) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  have htf : s.toList.toFinset = s := by ext x; simp
  rw [list_nodup_sum_map s.toList (Finset.nodup_toList s), htf]

private lemma pV_injective (n : Nat) : Function.Injective (pV n) := by
  intro a b hab
  rcases fin_last_or_castSucc a with rfl | ⟨i, rfl⟩ <;>
    rcases fin_last_or_castSucc b with rfl | ⟨j, rfl⟩
  · rfl
  · simp [pV, vPortLast, vPort] at hab
  · simp [pV, vPortLast, vPort] at hab
  · simp [pV, vPort] at hab
    exact congrArg Fin.castSucc hab

private lemma not_port_of_ne6 {n : Nat} (k : Fin n) (t : Fin 10) (ht : t ≠ 6) :
    ¬ ∃ x : Fin (n + 1), pV n x = Sum.inr (k, t) := by
  rintro ⟨x, hx⟩
  rcases fin_last_or_castSucc x with rfl | ⟨i, rfl⟩
  · simp [pV, vPortLast] at hx
  · simp [pV, vPort] at hx
    exact ht hx.2.symm

private def cSrc {n : Nat} (r : Fin n) : VType n :=
  if h : r.val = 0 then vPortLast n else vCSpine ⟨r.val - 1, by omega⟩

private noncomputable def prevSet {n : Nat} (H : SimpleGraph (Fin n)) (i : Fin n) : Finset (Fin n) :=
  letI : DecidablePred (fun j : Fin n => j < i ∧ rep H j = rep H i ∧ par H j = par H i) :=
    Classical.decPred _
  Finset.univ.filter (fun j => j < i ∧ rep H j = rep H i ∧ par H j = par H i)

private lemma mem_prevSet {n : Nat} (H : SimpleGraph (Fin n)) (i j : Fin n) :
    j ∈ prevSet H i ↔ (j < i ∧ rep H j = rep H i ∧ par H j = par H i) := by
  unfold prevSet
  simp

private noncomputable def sSrc {n : Nat} (H : SimpleGraph (Fin n)) (i : Fin n) : VType n :=
  if h : (prevSet H i).Nonempty then
    vSSpine ((prevSet H i).max' h)
  else if par H i then
    vShoreT (rep H i)
  else
    vShoreF (rep H i)

private lemma sSrc_unique {n : Nat} (H : SimpleGraph (Fin n)) {i1 i2 : Fin n}
    (heq : sSrc H i1 = sSrc H i2) : i1 = i2 := by
  unfold sSrc at heq
  by_cases h1 : (prevSet H i1).Nonempty
  · rw [dif_pos h1] at heq
    by_cases h2 : (prevSet H i2).Nonempty
    · rw [dif_pos h2] at heq
      have hjm : (prevSet H i1).max' h1 = (prevSet H i2).max' h2 := by
        simp [vSSpine] at heq
        exact heq
      set j := (prevSet H i1).max' h1
      have hj1 : j ∈ prevSet H i1 := Finset.max'_mem _ h1
      have hj2 : j ∈ prevSet H i2 := hjm ▸ Finset.max'_mem _ h2
      rw [mem_prevSet] at hj1 hj2
      rcases lt_trichotomy i1 i2 with hlt | rfl | hgt
      · have hi1_mem : i1 ∈ prevSet H i2 := by
          rw [mem_prevSet]
          exact ⟨hlt, hj1.2.1.symm.trans hj2.2.1, hj1.2.2.symm.trans hj2.2.2⟩
        have hle : i1 ≤ (prevSet H i2).max' h2 := Finset.le_max' _ _ hi1_mem
        rw [← hjm] at hle
        exact False.elim (not_lt_of_ge hle hj1.1)
      · rfl
      · have hi2_mem : i2 ∈ prevSet H i1 := by
          rw [mem_prevSet]
          exact ⟨hgt, hj2.2.1.symm.trans hj1.2.1, hj2.2.2.symm.trans hj1.2.2⟩
        have hle : i2 ≤ j := Finset.le_max' _ _ hi2_mem
        exact False.elim (not_lt_of_ge hle hj2.1)
    · rw [dif_neg h2] at heq
      by_cases hp2 : par H i2 <;> simp [hp2, vSSpine, vShoreT, vShoreF] at heq
  · rw [dif_neg h1] at heq
    by_cases h2 : (prevSet H i2).Nonempty
    · rw [dif_pos h2] at heq
      by_cases hp1 : par H i1 <;> simp [hp1, vSSpine, vShoreT, vShoreF] at heq
    · rw [dif_neg h2] at heq
      have hrp : rep H i1 = rep H i2 ∧ par H i1 = par H i2 := by
        cases hp1 : par H i1 <;> cases hp2 : par H i2 <;>
          simp [hp1, hp2, vShoreT, vShoreF] at heq
        · exact ⟨heq, rfl⟩
        · exact ⟨heq, rfl⟩
      rcases lt_trichotomy i1 i2 with hlt | rfl | hgt
      · exfalso
        apply h2
        exact ⟨i1, (mem_prevSet H i2 i1).mpr ⟨hlt, hrp.1, hrp.2⟩⟩
      · rfl
      · exfalso
        apply h1
        exact ⟨i2, (mem_prevSet H i1 i2).mpr ⟨hgt, hrp.1.symm, hrp.2.symm⟩⟩

private def dirEdge {n : Nat} (H : SimpleGraph (Fin n)) (u w : VType n) : Prop :=
  (∃ r : Fin n,
    (u = vCPair0 r ∧ w = vCPair1 r) ∨
    (u = cSrc r ∧ (w = vCPair0 r ∨ w = vCPair1 r)) ∨
    (u = vCSpine r ∧ (w = vCPair0 r ∨ w = vCPair1 r)) ∨
    (u = vCtrl r ∧ (w = vCPair0 r ∨ w = vCPair1 r)) ∨
    (u = vCtrl r ∧ (w = vShoreF r ∨ w = vShoreT r)) ∨
    (u = vShoreF r ∧ w = vShoreT r)) ∨
  (∃ i : Fin n,
    (u = vSPair0 i ∧ w = vSPair1 i) ∨
    (u = sSrc H i ∧ (w = vSPair0 i ∨ w = vSPair1 i)) ∨
    (u = vSSpine i ∧ (w = vSPair0 i ∨ w = vSPair1 i)) ∨
    (u = vPort i ∧ (w = vSPair0 i ∨ w = vSPair1 i)))

private lemma dirEdge_irrefl {n : Nat} (H : SimpleGraph (Fin n)) (u : VType n) :
    ¬ dirEdge H u u := by
  unfold dirEdge
  rintro (⟨r, h⟩ | ⟨i, h⟩)
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩
    · rw [h1] at h2; simp [vCPair0, vCPair1] at h2
    · rw [h1] at h2; unfold cSrc at h2; split_ifs at h2 <;> simp [vPortLast, vCSpine, vCPair0] at h2
    · rw [h1] at h2; unfold cSrc at h2; split_ifs at h2 <;> simp [vPortLast, vCSpine, vCPair1] at h2
    · rw [h1] at h2; simp [vCSpine, vCPair0] at h2
    · rw [h1] at h2; simp [vCSpine, vCPair1] at h2
    · rw [h1] at h2; simp [vCtrl, vCPair0] at h2
    · rw [h1] at h2; simp [vCtrl, vCPair1] at h2
    · rw [h1] at h2; simp [vCtrl, vShoreF] at h2
    · rw [h1] at h2; simp [vCtrl, vShoreT] at h2
    · rw [h1] at h2; simp [vShoreF, vShoreT] at h2
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · rw [h1] at h2; simp [vSPair0, vSPair1] at h2
    · rw [h1] at h2; unfold sSrc at h2
      by_cases hp : (prevSet H i).Nonempty
      · rw [dif_pos hp] at h2; simp [vSSpine, vSPair0] at h2
      · rw [dif_neg hp] at h2; split_ifs at h2 <;> simp [vShoreT, vShoreF, vSPair0] at h2
    · rw [h1] at h2; unfold sSrc at h2
      by_cases hp : (prevSet H i).Nonempty
      · rw [dif_pos hp] at h2; simp [vSSpine, vSPair1] at h2
      · rw [dif_neg hp] at h2; split_ifs at h2 <;> simp [vShoreT, vShoreF, vSPair1] at h2
    · rw [h1] at h2; simp [vSSpine, vSPair0] at h2
    · rw [h1] at h2; simp [vSSpine, vSPair1] at h2
    · rw [h1] at h2; simp [vPort, vSPair0] at h2
    · rw [h1] at h2; simp [vPort, vSPair1] at h2

private def buildGV {n : Nat} (H : SimpleGraph (Fin n)) : SimpleGraph (VType n) where
  Adj u w := dirEdge H u w ∨ dirEdge H w u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with h1 | h1 <;> exact dirEdge_irrefl H u h1⟩

private lemma card_pair_le {α : Type*} [DecidableEq α] (a b : α) :
    ({a, b} : Finset α).card ≤ 2 := by
  calc ({a, b} : Finset α).card ≤ ({b} : Finset α).card + 1 := Finset.card_insert_le a {b}
    _ = 2 := by simp

private lemma card_quad_le {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α).card ≤ 4 := by
  calc ({a, b, c, d} : Finset α).card
      ≤ ({b, c, d} : Finset α).card + 1 := Finset.card_insert_le a {b, c, d}
    _ ≤ ({c, d} : Finset α).card + 1 + 1 := by
        have := Finset.card_insert_le b {c, d}; omega
    _ ≤ ({d} : Finset α).card + 1 + 1 + 1 := by
        have := Finset.card_insert_le c {d}; omega
    _ = 4 := by simp

private lemma sSrc_not_grpA {n : Nat} (H : SimpleGraph (Fin n)) (i r : Fin n) :
    sSrc H i ≠ vPortLast n ∧ sSrc H i ≠ vCSpine r ∧ sSrc H i ≠ vCPair0 r ∧
    sSrc H i ≠ vCPair1 r ∧ sSrc H i ≠ vCtrl r ∧ sSrc H i ≠ vPort r ∧
    sSrc H i ≠ vSPair0 r ∧ sSrc H i ≠ vSPair1 r := by
  unfold sSrc
  by_cases hp : (prevSet H i).Nonempty
  · rw [dif_pos hp]
    simp [vSSpine, vPortLast, vCSpine, vCPair0, vCPair1, vCtrl, vPort, vSPair0, vSPair1]
  · rw [dif_neg hp]
    by_cases hb : par H i <;>
      simp [hb, vShoreT, vShoreF, vPortLast, vCSpine, vCPair0, vCPair1, vCtrl, vPort, vSPair0, vSPair1]

private lemma cSrc_not_other {n : Nat} (r k : Fin n) :
    cSrc r ≠ vCPair0 k ∧ cSrc r ≠ vCPair1 k ∧ cSrc r ≠ vCtrl k ∧
    cSrc r ≠ vShoreF k ∧ cSrc r ≠ vShoreT k ∧ cSrc r ≠ vPort k ∧
    cSrc r ≠ vSSpine k ∧ cSrc r ≠ vSPair0 k ∧ cSrc r ≠ vSPair1 k := by
  unfold cSrc
  by_cases hr : r.val = 0
  · rw [dif_pos hr]
    simp [vPortLast, vCPair0, vCPair1, vCtrl, vShoreF, vShoreT, vPort, vSSpine, vSPair0, vSPair1]
  · rw [dif_neg hr]
    simp [vCSpine, vCPair0, vCPair1, vCtrl, vShoreF, vShoreT, vPort, vSSpine, vSPair0, vSPair1]

private lemma deg_bound_GV {n : Nat} (H : SimpleGraph (Fin n)) (u : VType n) :
    letI : DecidablePred (fun w : VType n => (buildGV H).Adj u w) := Classical.decPred _
    letI : Decidable (∃ x : Fin (n + 1), pV n x = u) := Classical.propDecidable _
    (Finset.univ.filter (fun w => (buildGV H).Adj u w)).card +
      (if ∃ x, pV n x = u then 1 else 0) ≤ 4 := by
  letI : DecidablePred (fun w : VType n => (buildGV H).Adj u w) := Classical.decPred _
  letI : Decidable (∃ x : Fin (n + 1), pV n x = u) := Classical.propDecidable _
  rcases u with ⟨⟩ | ⟨k, t⟩
  · set N := Finset.univ.filter (fun w => (buildGV H).Adj (Sum.inl ()) w)
    by_cases hn : 0 < n
    · let z0 : Fin n := ⟨0, hn⟩
      have hsub : N ⊆ {vCPair0 z0, vCPair1 z0} := by
        intro w hw
        rw [Finset.mem_filter] at hw
        rcases hw.2 with (⟨r, h⟩ | ⟨i, h⟩) | (⟨r, h⟩ | ⟨i, h⟩)
        · rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · simp [vCPair0] at h1
          · unfold cSrc at h1
            by_cases hr0 : r.val = 0
            · have hrz : r = z0 := Fin.ext hr0
              rw [hrz] at h2
              rcases h2 with rfl | rfl <;> simp
            · rw [dif_neg hr0] at h1; simp [vCSpine] at h1
          · simp [vCSpine] at h1
          · simp [vCtrl] at h1
          · simp [vCtrl] at h1
          · simp [vShoreF] at h1
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · simp [vSPair0] at h1
          · exact False.elim ((sSrc_not_grpA H i i).1 h1.symm)
          · simp [vSSpine] at h1
          · simp [vPort] at h1
        · rcases h with ⟨_, h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2⟩ <;>
            simp [vCPair1, vCPair0, vShoreF, vShoreT] at h2
        · rcases h with ⟨_, h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ <;>
            simp [vSPair1, vSPair0] at h2
      have hc : N.card ≤ 2 := (Finset.card_le_card hsub).trans (card_pair_le _ _)
      by_cases hp : ∃ x, pV n x = Sum.inl ()
      · rw [if_pos hp]; omega
      · rw [if_neg hp]; omega
    · have hsub : N ⊆ ∅ := by
        intro w hw
        rw [Finset.mem_filter] at hw
        rcases hw.2 with (⟨r, _⟩ | ⟨i, _⟩) | (⟨r, _⟩ | ⟨i, _⟩)
        · exact False.elim (hn r.pos)
        · exact False.elim (hn i.pos)
        · exact False.elim (hn r.pos)
        · exact False.elim (hn i.pos)
      have hc : N.card ≤ 0 := Finset.card_le_card hsub
      by_cases hp : ∃ x, pV n x = Sum.inl ()
      · rw [if_pos hp]; omega
      · rw [if_neg hp]; omega
  · have ht10 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 := by
      revert t; decide
    rcases ht10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [if_neg (not_port_of_ne6 k 0 (by decide))]
      set N := Finset.univ.filter (fun w => (buildGV H).Adj (Sum.inr (k, 0)) w)
      by_cases hkn : k.val + 1 < n
      · let k1 : Fin n := ⟨k.val + 1, hkn⟩
        have hsub : N ⊆ {vCPair0 k, vCPair1 k, vCPair0 k1, vCPair1 k1} := by
          intro w hw
          rw [Finset.mem_filter] at hw
          rcases hw.2 with (⟨r, h⟩ | ⟨i, h⟩) | (⟨r, h⟩ | ⟨i, h⟩)
          · rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · simp [vCPair0] at h1
            · unfold cSrc at h1
              by_cases hr0 : r.val = 0
              · rw [dif_pos hr0] at h1; simp [vPortLast] at h1
              · rw [dif_neg hr0] at h1
                simp [vCSpine] at h1
                have hrk : r = k1 := Fin.ext (by have := congrArg Fin.val h1; dsimp [k1] at this ⊢; omega)
                rw [hrk] at h2
                rcases h2 with rfl | rfl <;> simp
            · simp [vCSpine] at h1; subst h1
              rcases h2 with rfl | rfl <;> simp
            · simp [vCtrl] at h1
            · simp [vCtrl] at h1
            · simp [vShoreF] at h1
          · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · simp [vSPair0] at h1
            · exact False.elim ((sSrc_not_grpA H i k).2.1 h1.symm)
            · simp [vSSpine] at h1
            · simp [vPort] at h1
          · rcases h with ⟨_, h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2⟩ <;>
              simp [vCPair1, vCPair0, vShoreF, vShoreT] at h2
          · rcases h with ⟨_, h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ <;>
              simp [vSPair1, vSPair0] at h2
        have hc := (Finset.card_le_card hsub).trans (card_quad_le _ _ _ _)
        omega
      · have hsub : N ⊆ {vCPair0 k, vCPair1 k} := by
          intro w hw
          rw [Finset.mem_filter] at hw
          rcases hw.2 with (⟨r, h⟩ | ⟨i, h⟩) | (⟨r, h⟩ | ⟨i, h⟩)
          · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · simp [vCPair0] at h1
            · unfold cSrc at h1
              by_cases hr0 : r.val = 0
              · rw [dif_pos hr0] at h1; simp [vPortLast] at h1
              · rw [dif_neg hr0] at h1
                simp [vCSpine] at h1
                have := congrArg Fin.val h1; dsimp at this
                exact False.elim (hkn (by omega))
            · simp [vCSpine] at h1; subst h1
              rcases h2 with rfl | rfl <;> simp
            · simp [vCtrl] at h1
            · simp [vCtrl] at h1
            · simp [vShoreF] at h1
          · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · simp [vSPair0] at h1
            · exact False.elim ((sSrc_not_grpA H i k).2.1 h1.symm)
            · simp [vSSpine] at h1
            · simp [vPort] at h1
          · rcases h with ⟨_, h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2⟩ <;>
              simp [vCPair1, vCPair0, vShoreF, vShoreT] at h2
          · rcases h with ⟨_, h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ <;>
              simp [vSPair1, vSPair0] at h2
        have hc := (Finset.card_le_card hsub).trans (card_pair_le _ _)
        omega
    · rw [if_neg (not_port_of_ne6 k 1 (by decide))]
      set N := Finset.univ.filter (fun w => (buildGV H).Adj (Sum.inr (k, 1)) w)
      have hsub : N ⊆ {vCPair1 k, cSrc k, vCSpine k, vCtrl k} := by
        intro w hw
        rw [Finset.mem_filter] at hw
        rcases hw.2 with (⟨r, h⟩ | ⟨i, h⟩) | (⟨r, h⟩ | ⟨i, h⟩)
        · rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · simp [vCPair0] at h1; subst h1; subst h2; simp
          · exact False.elim ((cSrc_not_other r k).1 h1.symm)
          · simp [vCSpine] at h1
          · simp [vCtrl] at h1
          · simp [vCtrl] at h1
          · simp [vShoreF] at h1
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · simp [vSPair0] at h1
          · exact False.elim ((sSrc_not_grpA H i k).2.2.1 h1.symm)
          · simp [vSSpine] at h1
          · simp [vPort] at h1
        · rcases h with ⟨_, h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2⟩
          · simp [vCPair1] at h2
          · simp [vCPair0] at h2; subst h2; subst h1; simp
          · simp [vCPair1] at h2
          · simp [vCPair0] at h2; subst h2; subst h1; simp
          · simp [vCPair1] at h2
          · simp [vCPair0] at h2; subst h2; subst h1; simp
          · simp [vCPair1] at h2
          · simp [vShoreF] at h2
          · simp [vShoreT] at h2
          · simp [vShoreT] at h2
        · rcases h with ⟨_, h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ <;>
            simp [vSPair1, vSPair0] at h2
      have hc := (Finset.card_le_card hsub).trans (card_quad_le _ _ _ _)
      omega
    · rw [if_neg (not_port_of_ne6 k 2 (by decide))]
      set N := Finset.univ.filter (fun w => (buildGV H).Adj (Sum.inr (k, 2)) w)
      have hsub : N ⊆ {vCPair0 k, cSrc k, vCSpine k, vCtrl k} := by
        intro w hw
        rw [Finset.mem_filter] at hw
        rcases hw.2 with (⟨r, h⟩ | ⟨i, h⟩) | (⟨r, h⟩ | ⟨i, h⟩)
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · simp [vCPair0] at h1
          · exact False.elim ((cSrc_not_other r k).2.1 h1.symm)
          · simp [vCSpine] at h1
          · simp [vCtrl] at h1
          · simp [vCtrl] at h1
          · simp [vShoreF] at h1
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · simp [vSPair0] at h1
          · exact False.elim ((sSrc_not_grpA H i k).2.2.2.1 h1.symm)
          · simp [vSSpine] at h1
          · simp [vPort] at h1
        · rcases h with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2⟩
          · simp [vCPair1] at h2; subst h2; subst h1; simp
          · simp [vCPair0] at h2
          · simp [vCPair1] at h2; subst h2; subst h1; simp
          · simp [vCPair0] at h2
          · simp [vCPair1] at h2; subst h2; subst h1; simp
          · simp [vCPair0] at h2
          · simp [vCPair1] at h2; subst h2; subst h1; simp
          · simp [vShoreF] at h2
          · simp [vShoreT] at h2
          · simp [vShoreT] at h2
        · rcases h with ⟨_, h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ <;>
            simp [vSPair1, vSPair0] at h2
      have hc := (Finset.card_le_card hsub).trans (card_quad_le _ _ _ _)
      omega
    · rw [if_neg (not_port_of_ne6 k 3 (by decide))]
      set N := Finset.univ.filter (fun w => (buildGV H).Adj (Sum.inr (k, 3)) w)
      have hsub : N ⊆ {vCPair0 k, vCPair1 k, vShoreF k, vShoreT k} := by
        intro w hw
        rw [Finset.mem_filter] at hw
        rcases hw.2 with (⟨r, h⟩ | ⟨i, h⟩) | (⟨r, h⟩ | ⟨i, h⟩)
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
          · simp [vCPair0] at h1
          · exact False.elim ((cSrc_not_other r k).2.2.1 h1.symm)
          · simp [vCSpine] at h1
          · simp [vCtrl] at h1; subst h1; rcases h2 with rfl | rfl <;> simp
          · simp [vCtrl] at h1; subst h1; rcases h2 with rfl | rfl <;> simp
          · simp [vShoreF] at h1
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · simp [vSPair0] at h1
          · exact False.elim ((sSrc_not_grpA H i k).2.2.2.2.1 h1.symm)
          · simp [vSSpine] at h1
          · simp [vPort] at h1
        · rcases h with ⟨_, h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2⟩ <;>
            simp [vCPair1, vCPair0, vShoreF, vShoreT] at h2
        · rcases h with ⟨_, h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ <;>
            simp [vSPair1, vSPair0] at h2
      have hc := (Finset.card_le_card hsub).trans (card_quad_le _ _ _ _)
      omega
    · rw [if_neg (not_port_of_ne6 k 4 (by decide))]
      set N := Finset.univ.filter (fun w => (buildGV H).Adj (Sum.inr (k, 4)) w)
      by_cases hex : ∃ i : Fin n, sSrc H i = vShoreF k
      · rcases hex with ⟨i0, hi0⟩
        have hsub : N ⊆ {vCtrl k, vShoreT k, vSPair0 i0, vSPair1 i0} := by
          intro w hw
          rw [Finset.mem_filter] at hw
          rcases hw.2 with (⟨r, h⟩ | ⟨i, h⟩) | (⟨r, h⟩ | ⟨i, h⟩)
          · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
            · simp [vCPair0] at h1
            · exact False.elim ((cSrc_not_other r k).2.2.2.1 h1.symm)
            · simp [vCSpine] at h1
            · simp [vCtrl] at h1
            · simp [vCtrl] at h1
            · simp [vShoreF] at h1; subst h1; subst h2; simp
          · rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · simp [vSPair0] at h1
            · have hi_eq : i = i0 := sSrc_unique H (h1.symm.trans hi0.symm)
              rw [hi_eq] at h2
              rcases h2 with rfl | rfl <;> simp
            · simp [vSSpine] at h1
            · simp [vPort] at h1
          · rcases h with ⟨_, h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨_, h2⟩
            · simp [vCPair1] at h2
            · simp [vCPair0] at h2
            · simp [vCPair1] at h2
            · simp [vCPair0] at h2
            · simp [vCPair1] at h2
            · simp [vCPair0] at h2
            · simp [vCPair1] at h2
            · simp [vShoreF] at h2; subst h2; subst h1; simp
            · simp [vShoreT] at h2
            · simp [vShoreT] at h2
          · rcases h with ⟨_, h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ <;>
              simp [vSPair1, vSPair0] at h2
        have hc := (Finset.card_le_card hsub).trans (card_quad_le _ _ _ _)
        omega
      · have hsub : N ⊆ {vCtrl k, vShoreT k} := by
          intro w hw
          rw [Finset.mem_filter] at hw
          rcases hw.2 with (⟨r, h⟩ | ⟨i, h⟩) | (⟨r, h⟩ | ⟨i, h⟩)
          · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
            · simp [vCPair0] at h1
            · exact False.elim ((cSrc_not_other r k).2.2.2.1 h1.symm)
            · simp [vCSpine] at h1
            · simp [vCtrl] at h1
            · simp [vCtrl] at h1
            · simp [vShoreF] at h1; subst h1; subst h2; simp
          · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · simp [vSPair0] at h1
            · exact False.elim (hex ⟨i, h1.symm⟩)
            · simp [vSSpine] at h1
            · simp [vPort] at h1
          · rcases h with ⟨_, h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨_, h2⟩
            · simp [vCPair1] at h2
            · simp [vCPair0] at h2
            · simp [vCPair1] at h2
            · simp [vCPair0] at h2
            · simp [vCPair1] at h2
            · simp [vCPair0] at h2
            · simp [vCPair1] at h2
            · simp [vShoreF] at h2; subst h2; subst h1; simp
            · simp [vShoreT] at h2
            · simp [vShoreT] at h2
          · rcases h with ⟨_, h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ <;>
              simp [vSPair1, vSPair0] at h2
        have hc := (Finset.card_le_card hsub).trans (card_pair_le _ _)
        omega
    · rw [if_neg (not_port_of_ne6 k 5 (by decide))]
      set N := Finset.univ.filter (fun w => (buildGV H).Adj (Sum.inr (k, 5)) w)
      by_cases hex : ∃ i : Fin n, sSrc H i = vShoreT k
      · rcases hex with ⟨i0, hi0⟩
        have hsub : N ⊆ {vCtrl k, vShoreF k, vSPair0 i0, vSPair1 i0} := by
          intro w hw
          rw [Finset.mem_filter] at hw
          rcases hw.2 with (⟨r, h⟩ | ⟨i, h⟩) | (⟨r, h⟩ | ⟨i, h⟩)
          · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · simp [vCPair0] at h1
            · exact False.elim ((cSrc_not_other r k).2.2.2.2.1 h1.symm)
            · simp [vCSpine] at h1
            · simp [vCtrl] at h1
            · simp [vCtrl] at h1
            · simp [vShoreF] at h1
          · rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · simp [vSPair0] at h1
            · have hi_eq : i = i0 := sSrc_unique H (h1.symm.trans hi0.symm)
              rw [hi_eq] at h2
              rcases h2 with rfl | rfl <;> simp
            · simp [vSSpine] at h1
            · simp [vPort] at h1
          · rcases h with ⟨_, h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩
            · simp [vCPair1] at h2
            · simp [vCPair0] at h2
            · simp [vCPair1] at h2
            · simp [vCPair0] at h2
            · simp [vCPair1] at h2
            · simp [vCPair0] at h2
            · simp [vCPair1] at h2
            · simp [vShoreF] at h2
            · simp [vShoreT] at h2; subst h2; subst h1; simp
            · simp [vShoreT] at h2; subst h2; subst h1; simp
          · rcases h with ⟨_, h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ <;>
              simp [vSPair1, vSPair0] at h2
        have hc := (Finset.card_le_card hsub).trans (card_quad_le _ _ _ _)
        omega
      · have hsub : N ⊆ {vCtrl k, vShoreF k} := by
          intro w hw
          rw [Finset.mem_filter] at hw
          rcases hw.2 with (⟨r, h⟩ | ⟨i, h⟩) | (⟨r, h⟩ | ⟨i, h⟩)
          · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · simp [vCPair0] at h1
            · exact False.elim ((cSrc_not_other r k).2.2.2.2.1 h1.symm)
            · simp [vCSpine] at h1
            · simp [vCtrl] at h1
            · simp [vCtrl] at h1
            · simp [vShoreF] at h1
          · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · simp [vSPair0] at h1
            · exact False.elim (hex ⟨i, h1.symm⟩)
            · simp [vSSpine] at h1
            · simp [vPort] at h1
          · rcases h with ⟨_, h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩
            · simp [vCPair1] at h2
            · simp [vCPair0] at h2
            · simp [vCPair1] at h2
            · simp [vCPair0] at h2
            · simp [vCPair1] at h2
            · simp [vCPair0] at h2
            · simp [vCPair1] at h2
            · simp [vShoreF] at h2
            · simp [vShoreT] at h2; subst h2; subst h1; simp
            · simp [vShoreT] at h2; subst h2; subst h1; simp
          · rcases h with ⟨_, h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ <;>
              simp [vSPair1, vSPair0] at h2
        have hc := (Finset.card_le_card hsub).trans (card_pair_le _ _)
        omega
    · set N := Finset.univ.filter (fun w => (buildGV H).Adj (Sum.inr (k, 6)) w)
      have hsub : N ⊆ {vSPair0 k, vSPair1 k} := by
        intro w hw
        rw [Finset.mem_filter] at hw
        rcases hw.2 with (⟨r, h⟩ | ⟨i, h⟩) | (⟨r, h⟩ | ⟨i, h⟩)
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · simp [vCPair0] at h1
          · exact False.elim ((cSrc_not_other r k).2.2.2.2.2.1 h1.symm)
          · simp [vCSpine] at h1
          · simp [vCtrl] at h1
          · simp [vCtrl] at h1
          · simp [vShoreF] at h1
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
          · simp [vSPair0] at h1
          · exact False.elim ((sSrc_not_grpA H i k).2.2.2.2.2.1 h1.symm)
          · simp [vSSpine] at h1
          · simp [vPort] at h1; subst h1; rcases h2 with rfl | rfl <;> simp
        · rcases h with ⟨_, h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2⟩ <;>
            simp [vCPair1, vCPair0, vShoreF, vShoreT] at h2
        · rcases h with ⟨_, h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ <;>
            simp [vSPair1, vSPair0] at h2
      have hc := (Finset.card_le_card hsub).trans (card_pair_le _ _)
      by_cases hp : ∃ x, pV n x = Sum.inr (k, 6)
      · rw [if_pos hp]; omega
      · rw [if_neg hp]; omega
    · rw [if_neg (not_port_of_ne6 k 7 (by decide))]
      set N := Finset.univ.filter (fun w => (buildGV H).Adj (Sum.inr (k, 7)) w)
      by_cases hex : ∃ i : Fin n, sSrc H i = vSSpine k
      · rcases hex with ⟨i0, hi0⟩
        have hsub : N ⊆ {vSPair0 k, vSPair1 k, vSPair0 i0, vSPair1 i0} := by
          intro w hw
          rw [Finset.mem_filter] at hw
          rcases hw.2 with (⟨r, h⟩ | ⟨i, h⟩) | (⟨r, h⟩ | ⟨i, h⟩)
          · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · simp [vCPair0] at h1
            · exact False.elim ((cSrc_not_other r k).2.2.2.2.2.2.1 h1.symm)
            · simp [vCSpine] at h1
            · simp [vCtrl] at h1
            · simp [vCtrl] at h1
            · simp [vShoreF] at h1
          · rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
            · simp [vSPair0] at h1
            · have hi_eq : i = i0 := sSrc_unique H (h1.symm.trans hi0.symm)
              rw [hi_eq] at h2
              rcases h2 with rfl | rfl <;> simp
            · simp [vSSpine] at h1; subst h1; rcases h2 with rfl | rfl <;> simp
            · simp [vPort] at h1
          · rcases h with ⟨_, h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2⟩ <;>
              simp [vCPair1, vCPair0, vShoreF, vShoreT] at h2
          · rcases h with ⟨_, h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ <;>
              simp [vSPair1, vSPair0] at h2
        have hc := (Finset.card_le_card hsub).trans (card_quad_le _ _ _ _)
        omega
      · have hsub : N ⊆ {vSPair0 k, vSPair1 k} := by
          intro w hw
          rw [Finset.mem_filter] at hw
          rcases hw.2 with (⟨r, h⟩ | ⟨i, h⟩) | (⟨r, h⟩ | ⟨i, h⟩)
          · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · simp [vCPair0] at h1
            · exact False.elim ((cSrc_not_other r k).2.2.2.2.2.2.1 h1.symm)
            · simp [vCSpine] at h1
            · simp [vCtrl] at h1
            · simp [vCtrl] at h1
            · simp [vShoreF] at h1
          · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
            · simp [vSPair0] at h1
            · exact False.elim (hex ⟨i, h1.symm⟩)
            · simp [vSSpine] at h1; subst h1; rcases h2 with rfl | rfl <;> simp
            · simp [vPort] at h1
          · rcases h with ⟨_, h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2⟩ <;>
              simp [vCPair1, vCPair0, vShoreF, vShoreT] at h2
          · rcases h with ⟨_, h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ <;>
              simp [vSPair1, vSPair0] at h2
        have hc := (Finset.card_le_card hsub).trans (card_pair_le _ _)
        omega
    · rw [if_neg (not_port_of_ne6 k 8 (by decide))]
      set N := Finset.univ.filter (fun w => (buildGV H).Adj (Sum.inr (k, 8)) w)
      have hsub : N ⊆ {vSPair1 k, sSrc H k, vSSpine k, vPort k} := by
        intro w hw
        rw [Finset.mem_filter] at hw
        rcases hw.2 with (⟨r, h⟩ | ⟨i, h⟩) | (⟨r, h⟩ | ⟨i, h⟩)
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · simp [vCPair0] at h1
          · exact False.elim ((cSrc_not_other r k).2.2.2.2.2.2.2.1 h1.symm)
          · simp [vCSpine] at h1
          · simp [vCtrl] at h1
          · simp [vCtrl] at h1
          · simp [vShoreF] at h1
        · rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · simp [vSPair0] at h1; subst h1; subst h2; simp
          · exact False.elim ((sSrc_not_grpA H i k).2.2.2.2.2.2.1 h1.symm)
          · simp [vSSpine] at h1
          · simp [vPort] at h1
        · rcases h with ⟨_, h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2⟩ <;>
            simp [vCPair1, vCPair0, vShoreF, vShoreT] at h2
        · rcases h with ⟨_, h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
          · simp [vSPair1] at h2
          · simp [vSPair0] at h2; subst h2; subst h1; simp
          · simp [vSPair1] at h2
          · simp [vSPair0] at h2; subst h2; subst h1; simp
          · simp [vSPair1] at h2
          · simp [vSPair0] at h2; subst h2; subst h1; simp
          · simp [vSPair1] at h2
      have hc := (Finset.card_le_card hsub).trans (card_quad_le _ _ _ _)
      omega
    · rw [if_neg (not_port_of_ne6 k 9 (by decide))]
      set N := Finset.univ.filter (fun w => (buildGV H).Adj (Sum.inr (k, 9)) w)
      have hsub : N ⊆ {vSPair0 k, sSrc H k, vSSpine k, vPort k} := by
        intro w hw
        rw [Finset.mem_filter] at hw
        rcases hw.2 with (⟨r, h⟩ | ⟨i, h⟩) | (⟨r, h⟩ | ⟨i, h⟩)
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · simp [vCPair0] at h1
          · exact False.elim ((cSrc_not_other r k).2.2.2.2.2.2.2.2 h1.symm)
          · simp [vCSpine] at h1
          · simp [vCtrl] at h1
          · simp [vCtrl] at h1
          · simp [vShoreF] at h1
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · simp [vSPair0] at h1
          · exact False.elim ((sSrc_not_grpA H i k).2.2.2.2.2.2.2 h1.symm)
          · simp [vSSpine] at h1
          · simp [vPort] at h1
        · rcases h with ⟨_, h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2⟩ <;>
            simp [vCPair1, vCPair0, vShoreF, vShoreT] at h2
        · rcases h with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
          · simp [vSPair1] at h2; subst h2; subst h1; simp
          · simp [vSPair0] at h2
          · simp [vSPair1] at h2; subst h2; subst h1; simp
          · simp [vSPair0] at h2
          · simp [vSPair1] at h2; subst h2; subst h1; simp
          · simp [vSPair0] at h2
          · simp [vSPair1] at h2; subst h2; subst h1; simp
      have hc := (Finset.card_le_card hsub).trans (card_quad_le _ _ _ _)
      omega

private noncomputable def shoreColor {n : Nat} (H : SimpleGraph (Fin n))
    (flip : Fin n → Bool) (i : Fin n) : Fin 3 :=
  if par H i then (if flip (rep H i) then 1 else 2) else (if flip (rep H i) then 2 else 1)

private noncomputable def colV {n : Nat} (H : SimpleGraph (Fin n))
    (flip : Fin n → Bool) (u : VType n) : Fin 3 :=
  Sum.casesOn u (fun _ => 0) (fun p =>
    let k := p.1
    let t := p.2
    if t = 0 then 0
    else if t = 1 then 1
    else if t = 2 then 2
    else if t = 3 then 0
    else if t = 4 then (if flip k then 2 else 1)
    else if t = 5 then (if flip k then 1 else 2)
    else if t = 6 then shoreColor H flip k
    else if t = 7 then shoreColor H flip k
    else if t = 8 then shoreColor H flip k + 1
    else shoreColor H flip k + 2)

private lemma colV_portLast {n : Nat} (H : SimpleGraph (Fin n)) (flip : Fin n → Bool) :
    colV H flip (vPortLast n) = 0 := rfl

private lemma colV_port {n : Nat} (H : SimpleGraph (Fin n)) (flip : Fin n → Bool) (i : Fin n) :
    colV H flip (vPort i) = shoreColor H flip i := by
  simp [colV, vPort]

private lemma colV_port_false_ne_zero {n : Nat} (H : SimpleGraph (Fin n)) (i : Fin n) :
    colV H (fun _ => false) (vPort i) ≠ 0 := by
  rw [colV_port]
  unfold shoreColor
  cases par H i
  · exact fin3_one_ne_zero
  · exact fin3_two_ne_zero

private lemma colV_dirEdge {n : Nat} (H : SimpleGraph (Fin n))
    (flip : Fin n → Bool) {u w : VType n} (hd : dirEdge H u w) :
    colV H flip u ≠ colV H flip w := by
  rcases hd with ⟨r, h⟩ | ⟨i, h⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
        ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · simp [colV, vCPair0, vCPair1]
    · unfold cSrc; split_ifs <;> simp [colV, vPortLast, vCSpine, vCPair0]
    · unfold cSrc; split_ifs <;> simp [colV, vPortLast, vCSpine, vCPair1]
    · simp [colV, vCSpine, vCPair0]
    · simp [colV, vCSpine, vCPair1]
    · simp [colV, vCtrl, vCPair0]
    · simp [colV, vCtrl, vCPair1]
    · simp [colV, vCtrl, vShoreF]; cases flip r <;> decide
    · simp [colV, vCtrl, vShoreT]; cases flip r <;> decide
    · simp [colV, vShoreF, vShoreT]; cases flip r <;> decide
  · have hbd := fin3_base_add_distinct (shoreColor H flip i)
    have hsSrc_col : colV H flip (sSrc H i) = shoreColor H flip i := by
      unfold sSrc
      by_cases hp : (prevSet H i).Nonempty
      · rw [dif_pos hp]
        set j := (prevSet H i).max' hp
        have hj : j ∈ prevSet H i := Finset.max'_mem _ hp
        rw [mem_prevSet] at hj
        simp [colV, vSSpine, shoreColor, hj.2.1, hj.2.2]
      · rw [dif_neg hp]
        by_cases hb : par H i
        · rw [if_pos hb]
          simp [colV, vShoreT, shoreColor, hb]
        · rw [if_neg hb]
          have hbf : par H i = false := Bool.eq_false_iff.mpr hb
          simp [colV, vShoreF, shoreColor, hbf]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · change shoreColor H flip i + 1 ≠ shoreColor H flip i + 2; exact hbd.2.2
    · rw [hsSrc_col]; change shoreColor H flip i ≠ shoreColor H flip i + 1; exact hbd.1
    · rw [hsSrc_col]; change shoreColor H flip i ≠ shoreColor H flip i + 2; exact hbd.2.1
    · change shoreColor H flip i ≠ shoreColor H flip i + 1; exact hbd.1
    · change shoreColor H flip i ≠ shoreColor H flip i + 2; exact hbd.2.1
    · change shoreColor H flip i ≠ shoreColor H flip i + 1; exact hbd.1
    · change shoreColor H flip i ≠ shoreColor H flip i + 2; exact hbd.2.1

private lemma colV_proper {n : Nat} (H : SimpleGraph (Fin n))
    (flip : Fin n → Bool) {u w : VType n} (hadj : (buildGV H).Adj u w) :
    colV H flip u ≠ colV H flip w := by
  rcases hadj with hd | hd
  · exact colV_dirEdge H flip hd
  · exact (colV_dirEdge H flip hd).symm

private lemma proper_GV_forces {n : Nat} (H : SimpleGraph (Fin n))
    (col : VType n → Fin 3)
    (hprop : ∀ u w, (buildGV H).Adj u w → col u ≠ col w) :
    (∀ r : Fin n, col (vCtrl r) = col (vPortLast n)) ∧
    (∀ i : Fin n, col (vPort i) = col (if par H i then vShoreT (rep H i) else vShoreF (rep H i))) := by
  have hc_step : ∀ m : Nat, ∀ r : Fin n, r.val = m →
      col (vCSpine r) = col (vPortLast n) ∧ col (vCtrl r) = col (vPortLast n) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro r hrm
      have hp01 : col (vCPair0 r) ≠ col (vCPair1 r) :=
        hprop _ _ (Or.inl (Or.inl ⟨r, Or.inl ⟨rfl, rfl⟩⟩))
      have hsrc0 : col (cSrc r) ≠ col (vCPair0 r) :=
        hprop _ _ (Or.inl (Or.inl ⟨r, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩))
      have hsrc1 : col (cSrc r) ≠ col (vCPair1 r) :=
        hprop _ _ (Or.inl (Or.inl ⟨r, Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩))
      have hsp0 : col (vCSpine r) ≠ col (vCPair0 r) :=
        hprop _ _ (Or.inl (Or.inl ⟨r, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩))
      have hsp1 : col (vCSpine r) ≠ col (vCPair1 r) :=
        hprop _ _ (Or.inl (Or.inl ⟨r, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))⟩))
      have hct0 : col (vCtrl r) ≠ col (vCPair0 r) :=
        hprop _ _ (Or.inl (Or.inl ⟨r, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))⟩))
      have hct1 : col (vCtrl r) ≠ col (vCPair1 r) :=
        hprop _ _ (Or.inl (Or.inl ⟨r, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))⟩))
      have hsrc_eq : col (cSrc r) = col (vPortLast n) := by
        unfold cSrc
        by_cases hr0 : r.val = 0
        · rw [dif_pos hr0]
        · rw [dif_neg hr0]
          exact (ih (r.val - 1) (by omega) ⟨r.val - 1, by omega⟩ rfl).1
      rw [← hsrc_eq]
      exact ⟨fin3_eq_of_ne_pair hp01 hsp0 hsp1 hsrc0 hsrc1,
        fin3_eq_of_ne_pair hp01 hct0 hct1 hsrc0 hsrc1⟩
  have hs_step : ∀ m : Nat, ∀ i : Fin n, i.val = m →
      col (vSSpine i) = col (if par H i then vShoreT (rep H i) else vShoreF (rep H i)) ∧
      col (vPort i) = col (if par H i then vShoreT (rep H i) else vShoreF (rep H i)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i him
      have hp01 : col (vSPair0 i) ≠ col (vSPair1 i) :=
        hprop _ _ (Or.inl (Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩))
      have hsrc0 : col (sSrc H i) ≠ col (vSPair0 i) :=
        hprop _ _ (Or.inl (Or.inr ⟨i, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩))
      have hsrc1 : col (sSrc H i) ≠ col (vSPair1 i) :=
        hprop _ _ (Or.inl (Or.inr ⟨i, Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩))
      have hsp0 : col (vSSpine i) ≠ col (vSPair0 i) :=
        hprop _ _ (Or.inl (Or.inr ⟨i, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩))
      have hsp1 : col (vSSpine i) ≠ col (vSPair1 i) :=
        hprop _ _ (Or.inl (Or.inr ⟨i, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))⟩))
      have hpt0 : col (vPort i) ≠ col (vSPair0 i) :=
        hprop _ _ (Or.inl (Or.inr ⟨i, Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))⟩))
      have hpt1 : col (vPort i) ≠ col (vSPair1 i) :=
        hprop _ _ (Or.inl (Or.inr ⟨i, Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))⟩))
      have hsrc_eq : col (sSrc H i) =
          col (if par H i then vShoreT (rep H i) else vShoreF (rep H i)) := by
        unfold sSrc
        by_cases hp : (prevSet H i).Nonempty
        · rw [dif_pos hp]
          set j := (prevSet H i).max' hp
          have hj : j ∈ prevSet H i := Finset.max'_mem _ hp
          rw [mem_prevSet] at hj
          have hj_lt : j.val < m := by have := hj.1; omega
          have ihj := (ih j.val hj_lt j rfl).1
          rw [ihj, hj.2.1, hj.2.2]
        · rw [dif_neg hp]
      rw [← hsrc_eq]
      exact ⟨fin3_eq_of_ne_pair hp01 hsp0 hsp1 hsrc0 hsrc1,
        fin3_eq_of_ne_pair hp01 hpt0 hpt1 hsrc0 hsrc1⟩
  exact ⟨fun r => (hc_step r.val r rfl).2, fun i => (hs_step i.val i rfl).2⟩

private def wireStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl wireStep x := rfl

private lemma foldl_wireStep_len (gs : List Gate) (acc : List Bool) :
    (gs.foldl wireStep acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, wireStep, List.length_append, List.length_cons, List.length_nil]
    omega

private lemma foldl_wireStep_prefix (gs : List Gate) (acc : List Bool) (w : Nat) (hw : w < acc.length) :
    (gs.foldl wireStep acc).getD w false = acc.getD w false := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    have hw' : w < (wireStep acc g).length := by
      simp only [wireStep, List.length_append, List.length_singleton]; omega
    rw [List.foldl_cons, ih (wireStep acc g) hw', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    simp only [wireStep, List.getElem?_append_left hw]

private lemma wires_append_lt (N : Nat) (gs1 gs2 : List Gate) (x : Fin N → Bool)
    (w : Nat) (hw : w < N + gs1.length) :
    ((gs1 ++ gs2).foldl wireStep (List.ofFn x)).getD w false =
      (gs1.foldl wireStep (List.ofFn x)).getD w false := by
  rw [List.foldl_append]
  apply foldl_wireStep_prefix
  rw [foldl_wireStep_len, List.length_ofFn]
  exact hw

private lemma wires_append_single (N : Nat) (gs : List Gate) (g : Gate) (x : Fin N → Bool) :
    ((gs ++ [g]).foldl wireStep (List.ofFn x)).getD (N + gs.length) false =
      g.op.eval (g.inputs.map fun i => (gs.foldl wireStep (List.ofFn x)).getD i false) := by
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  set acc := gs.foldl wireStep (List.ofFn x)
  have hlen : acc.length = N + gs.length := by
    rw [foldl_wireStep_len, List.length_ofFn]
  rw [List.getD_eq_getElem?_getD]
  simp only [wireStep, List.getElem?_append_right (by omega : acc.length ≤ N + gs.length),
    hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private lemma wires_input_val (N : Nat) (gs : List Gate) (x : Fin N → Bool) (i : Fin N) :
    (gs.foldl wireStep (List.ofFn x)).getD i.val false = x i := by
  have hi : i.val < (List.ofFn x).length := by simp
  rw [foldl_wireStep_prefix gs (List.ofFn x) i.val hi]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  simp

private def fitGates (gs : List Gate) : Prop :=
  ∀ g ∈ gs,
    g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

private def buildOrChain (N : Nat) : List (Fin N) → List Gate → List Gate × Nat
  | [], gs => (gs, 0)
  | [a], gs => (gs, a.val)
  | a :: b :: rest, gs =>
    let res := buildOrChain N (b :: rest) gs
    let gs1 := res.1
    let w1 := res.2
    (gs1 ++ [⟨GateOp.or, [a.val, w1]⟩], N + gs1.length)

private lemma buildOrChain_spec (N : Nat) (xs : List (Fin N)) (hne : xs ≠ []) :
    ∀ (gs : List Gate), fitGates gs →
      fitGates (buildOrChain N xs gs).1 ∧
      (buildOrChain N xs gs).1.length = gs.length + (xs.length - 1) ∧
      (buildOrChain N xs gs).2 < N + (buildOrChain N xs gs).1.length ∧
      (∀ (x : Fin N → Bool) (w : Nat), w < N + gs.length →
        ((buildOrChain N xs gs).1.foldl wireStep (List.ofFn x)).getD w false =
          (gs.foldl wireStep (List.ofFn x)).getD w false) ∧
      (∀ x : Fin N → Bool,
        ((buildOrChain N xs gs).1.foldl wireStep (List.ofFn x)).getD (buildOrChain N xs gs).2 false =
          xs.any (fun a => x a)) := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons a tail ih =>
    cases tail with
    | nil =>
      intro gs hfit
      dsimp only [buildOrChain]
      refine ⟨hfit, by simp, by have := a.isLt; omega, fun _ _ _ => rfl, ?_⟩
      intro x
      rw [wires_input_val]
      simp
    | cons b rest =>
      intro gs hfit
      have hih := ih (by simp) gs hfit
      set res1 := buildOrChain N (b :: rest) gs
      rcases hih with ⟨hfit1, hlen1, hw1, hpres1, heval1⟩
      dsimp only [buildOrChain]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro g hg
        rw [List.mem_append] at hg
        rcases hg with hg | hg
        · exact hfit1 g hg
        · simp at hg; subst hg; simp
      · rw [List.length_append, List.length_singleton, hlen1]
        simp
        omega
      · rw [List.length_append, List.length_singleton]
        omega
      · intro x w hw
        have hw' : w < N + res1.1.length := by omega
        rw [wires_append_lt N res1.1 _ x w hw', hpres1 x w hw]
      · intro x
        rw [wires_append_single]
        dsimp only [List.map, GateOp.eval]
        rw [wires_input_val, heval1 x]
        simp [List.any_cons]

private def buildBlock (N : Nat) (A B : List (Fin N)) (gs : List Gate) : List Gate × Nat :=
  let rA := buildOrChain N A gs
  let rB := buildOrChain N B rA.1
  (rB.1 ++ [⟨GateOp.and, [rA.2, rB.2]⟩], N + rB.1.length)

private lemma buildBlock_spec (N : Nat) (A B : List (Fin N)) (hA : A ≠ []) (hB : B ≠ [])
    (gs : List Gate) (hfit : fitGates gs) :
    fitGates (buildBlock N A B gs).1 ∧
    (buildBlock N A B gs).1.length = gs.length + (A.length + B.length - 1) ∧
    (buildBlock N A B gs).2 < N + (buildBlock N A B gs).1.length ∧
    (∀ (x : Fin N → Bool) (w : Nat), w < N + gs.length →
      ((buildBlock N A B gs).1.foldl wireStep (List.ofFn x)).getD w false =
        (gs.foldl wireStep (List.ofFn x)).getD w false) ∧
    (∀ x : Fin N → Bool,
      ((buildBlock N A B gs).1.foldl wireStep (List.ofFn x)).getD (buildBlock N A B gs).2 false =
        (A.any (fun a => x a) && B.any (fun b => x b))) := by
  have h1 := buildOrChain_spec N A hA gs hfit
  set rA := buildOrChain N A gs
  rcases h1 with ⟨hfitA, hlenA, hwA, hpresA, hevalA⟩
  have h2 := buildOrChain_spec N B hB rA.1 hfitA
  set rB := buildOrChain N B rA.1
  rcases h2 with ⟨hfitB, hlenB, hwB, hpresB, hevalB⟩
  have hAlen : 1 ≤ A.length := List.length_pos_iff.mpr hA
  have hBlen : 1 ≤ B.length := List.length_pos_iff.mpr hB
  dsimp only [buildBlock]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    rw [List.mem_append] at hg
    rcases hg with hg | hg
    · exact hfitB g hg
    · simp at hg; subst hg; simp
  · rw [List.length_append, List.length_singleton, hlenB, hlenA]
    omega
  · rw [List.length_append, List.length_singleton]
    omega
  · intro x w hw
    rw [wires_append_lt N rB.1 _ x w (by omega), hpresB x w (by omega), hpresA x w hw]
  · intro x
    rw [wires_append_single]
    simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil,
      Bool.and_true, id_eq]
    rw [hpresB x rA.2 hwA, hevalA x, hevalB x]

private def blocksWeight {N : Nat} : List (List (Fin N) × List (Fin N)) → Nat
  | [] => 0
  | (A, B) :: rest => A.length + B.length + blocksWeight rest

private lemma blocksWeight_pos {N : Nat} (bs : List (List (Fin N) × List (Fin N)))
    (hne : bs ≠ []) (hnon : ∀ p ∈ bs, p.1 ≠ [] ∧ p.2 ≠ []) :
    2 ≤ blocksWeight bs := by
  cases bs with
  | nil => exact False.elim (hne rfl)
  | cons p rest =>
    rcases p with ⟨A, B⟩
    have hp := hnon (A, B) List.mem_cons_self
    have h1 : 1 ≤ A.length := List.length_pos_iff.mpr hp.1
    have h2 : 1 ≤ B.length := List.length_pos_iff.mpr hp.2
    dsimp only [blocksWeight]
    omega

private def buildBlocks (N : Nat) :
    List (List (Fin N) × List (Fin N)) → List Gate → List Gate × Nat
  | [], gs => (gs, 0)
  | [(A, B)], gs => buildBlock N A B gs
  | (A, B) :: p2 :: rest, gs =>
    let r1 := buildBlock N A B gs
    let r2 := buildBlocks N (p2 :: rest) r1.1
    (r2.1 ++ [⟨GateOp.or, [r1.2, r2.2]⟩], N + r2.1.length)

private lemma buildOrChain_append_ext (N : Nat) (xs : List (Fin N)) :
    ∀ g0 : List Gate, ∃ e, (buildOrChain N xs g0).1 = g0 ++ e := by
  induction xs with
  | nil => intro g0; exact ⟨[], by simp [buildOrChain]⟩
  | cons x1 xs1 ih =>
    cases xs1 with
    | nil => intro g0; exact ⟨[], by simp [buildOrChain]⟩
    | cons x2 xs2 =>
      intro g0
      rcases ih g0 with ⟨e1, he1⟩
      refine ⟨e1 ++ [⟨GateOp.or, [x1.val, (buildOrChain N (x2 :: xs2) g0).2]⟩], ?_⟩
      dsimp only [buildOrChain]
      rw [he1, List.append_assoc]

private lemma buildBlock_append_ext (N : Nat) (A B : List (Fin N)) (g0 : List Gate) :
    ∃ e, (buildBlock N A B g0).1 = g0 ++ e := by
  rcases buildOrChain_append_ext N A g0 with ⟨e1, he1⟩
  rcases buildOrChain_append_ext N B (buildOrChain N A g0).1 with ⟨e2, he2⟩
  refine ⟨e1 ++ e2 ++ [⟨GateOp.and, [(buildOrChain N A g0).2,
    (buildOrChain N B (buildOrChain N A g0).1).2]⟩], ?_⟩
  dsimp only [buildBlock]
  rw [he2, he1]
  simp [List.append_assoc]

private lemma buildBlocks_append_ext (N : Nat) (ts : List (List (Fin N) × List (Fin N))) :
    ∀ g0 : List Gate, ∃ e, (buildBlocks N ts g0).1 = g0 ++ e := by
  induction ts with
  | nil => intro g0; exact ⟨[], by simp [buildBlocks]⟩
  | cons q qs ih =>
    rcases q with ⟨Aq, Bq⟩
    cases qs with
    | nil =>
      intro g0
      exact buildBlock_append_ext N Aq Bq g0
    | cons q2 qs2 =>
      intro g0
      rcases buildBlock_append_ext N Aq Bq g0 with ⟨eb, heb⟩
      rcases ih (buildBlock N Aq Bq g0).1 with ⟨er, her⟩
      refine ⟨eb ++ er ++ [⟨GateOp.or, [(buildBlock N Aq Bq g0).2,
        (buildBlocks N (q2 :: qs2) (buildBlock N Aq Bq g0).1).2]⟩], ?_⟩
      dsimp only [buildBlocks]
      rw [her, heb]
      simp [List.append_assoc]

private lemma buildBlocks_spec (N : Nat) (bs : List (List (Fin N) × List (Fin N)))
    (hne : bs ≠ []) (hnon : ∀ p ∈ bs, p.1 ≠ [] ∧ p.2 ≠ []) :
    ∀ (gs : List Gate), fitGates gs →
      fitGates (buildBlocks N bs gs).1 ∧
      (buildBlocks N bs gs).1.length = gs.length + (blocksWeight bs - 1) ∧
      (buildBlocks N bs gs).2 < N + (buildBlocks N bs gs).1.length ∧
      (∀ x : Fin N → Bool,
        ((buildBlocks N bs gs).1.foldl wireStep (List.ofFn x)).getD (buildBlocks N bs gs).2 false =
          bs.any (fun p => p.1.any (fun a => x a) && p.2.any (fun b => x b))) := by
  induction bs with
  | nil => exact False.elim (hne rfl)
  | cons p1 tail ih =>
    rcases p1 with ⟨A, B⟩
    have hp1 := hnon (A, B) List.mem_cons_self
    cases tail with
    | nil =>
      intro gs hfit
      rcases buildBlock_spec N A B hp1.1 hp1.2 gs hfit with ⟨hb1, hb2, hb3, _, hb5⟩
      dsimp only [buildBlocks, blocksWeight]
      refine ⟨hb1, ?_, hb3, ?_⟩
      · rw [hb2]; omega
      · intro x
        rw [hb5 x]
        simp
    | cons p2 rest =>
      intro gs hfit
      have hnon_t : ∀ p ∈ p2 :: rest, p.1 ≠ [] ∧ p.2 ≠ [] :=
        fun p hp => hnon p (List.mem_cons_of_mem _ hp)
      have hb1 := buildBlock_spec N A B hp1.1 hp1.2 gs hfit
      set r1 := buildBlock N A B gs
      rcases hb1 with ⟨hfit1, hlen1, hw1, _, heval1⟩
      have hb2 := ih (by simp) hnon_t r1.1 hfit1
      set r2 := buildBlocks N (p2 :: rest) r1.1
      rcases hb2 with ⟨hfit2, hlen2, hw2, heval2⟩
      have hwt : 2 ≤ blocksWeight (p2 :: rest) := blocksWeight_pos (p2 :: rest) (by simp) hnon_t
      have hAlen : 1 ≤ A.length := List.length_pos_iff.mpr hp1.1
      have hBlen : 1 ≤ B.length := List.length_pos_iff.mpr hp1.2
      have hpres2 : ∀ x : Fin N → Bool,
          (r2.1.foldl wireStep (List.ofFn x)).getD r1.2 false =
            (r1.1.foldl wireStep (List.ofFn x)).getD r1.2 false := by
        rcases buildBlocks_append_ext N (p2 :: rest) r1.1 with ⟨ext, hext⟩
        intro x
        change ((buildBlocks N (p2 :: rest) r1.1).1.foldl wireStep (List.ofFn x)).getD r1.2 false = _
        rw [hext]
        exact wires_append_lt N r1.1 ext x r1.2 hw1
      have hbw_eq : blocksWeight ((A, B) :: p2 :: rest) =
          A.length + B.length + blocksWeight (p2 :: rest) := rfl
      dsimp only [buildBlocks]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro g hg
        rw [List.mem_append] at hg
        rcases hg with hg | hg
        · exact hfit2 g hg
        · simp at hg; subst hg; simp
      · rw [List.length_append, List.length_singleton, hlen2, hlen1, hbw_eq]
        omega
      · rw [List.length_append, List.length_singleton]
        omega
      · intro x
        rw [wires_append_single]
        dsimp only [List.map, GateOp.eval]
        rw [hpres2 x, heval1 x, heval2 x]
        simp [List.any_cons]

private def gateAtD (C : Circuit) (j : Nat) : Gate :=
  C.gates.getD j ⟨GateOp.or, []⟩

private lemma wires_gate_eval (N : Nat) (C : Circuit) (x : Fin N → Bool)
    (j : Nat) (hj : j < C.gates.length) :
    (C.wires (List.ofFn x)).getD (N + j) false =
      (gateAtD C j).op.eval ((gateAtD C j).inputs.map fun u =>
        if u < N + j then (C.wires (List.ofFn x)).getD u false else false) := by
  have hsplit : C.gates = C.gates.take j ++ [C.gates[j]] ++ C.gates.drop (j + 1) := by
    calc C.gates = C.gates.take j ++ C.gates.drop j := (List.take_append_drop j C.gates).symm
      _ = C.gates.take j ++ (C.gates[j] :: C.gates.drop (j + 1)) := by rw [List.drop_eq_getElem_cons hj]
      _ = C.gates.take j ++ [C.gates[j]] ++ C.gates.drop (j + 1) := by simp [List.append_assoc]
  rw [wires_eq_foldl]
  set acc := (C.gates.take j).foldl wireStep (List.ofFn x) with hacc
  have hacc_len : acc.length = N + j := by
    rw [hacc, foldl_wireStep_len, List.length_ofFn, List.length_take]
    omega
  have hpref : ∀ u < N + j, (C.gates.foldl wireStep (List.ofFn x)).getD u false = acc.getD u false := by
    intro u hu
    conv_lhs => rw [← List.take_append_drop j C.gates]
    rw [List.foldl_append, ← hacc]
    exact foldl_wireStep_prefix (C.gates.drop j) acc u (by omega)
  have hlhs : (C.gates.foldl wireStep (List.ofFn x)).getD (N + j) false =
      C.gates[j].op.eval (C.gates[j].inputs.map fun u => acc.getD u false) := by
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_append, ← hacc, List.foldl_cons, List.foldl_nil]
    have hlen : N + j < (wireStep acc C.gates[j]).length := by
      simp only [wireStep, List.length_append, List.length_singleton]; omega
    rw [foldl_wireStep_prefix (C.gates.drop (j + 1)) (wireStep acc C.gates[j]) (N + j) hlen]
    rw [List.getD_eq_getElem?_getD]
    simp only [wireStep, List.getElem?_append_right (by omega : acc.length ≤ N + j),
      hacc_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have hgat : gateAtD C j = C.gates[j] := by
    unfold gateAtD
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rfl
  rw [hlhs, hgat]
  congr 1
  apply List.map_congr_left
  intro u _
  by_cases hu : u < N + j
  · rw [if_pos hu, ← wires_eq_foldl, wires_eq_foldl, hpref u hu]
  · rw [if_neg hu, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

private def effInputs (g : Gate) : Finset Nat :=
  GateOp.casesOn g.op g.inputs.toFinset g.inputs.toFinset (g.inputs.take 1).toFinset
    (fun _ => ∅) ∅

private def realInputs (N : Nat) (C : Circuit) (j : Nat) : Finset Nat :=
  (effInputs (gateAtD C j)).filter (fun u => u < N + j)

private lemma mem_realInputs_of_and {N : Nat} {C : Circuit} {j u : Nat}
    (hop : (gateAtD C j).op = GateOp.and) (hu : u ∈ (gateAtD C j).inputs) (hlt : u < N + j) :
    u ∈ realInputs N C j := by
  unfold realInputs effInputs
  rw [hop]
  dsimp only
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu, hlt⟩

private lemma mem_realInputs_of_or {N : Nat} {C : Circuit} {j u : Nat}
    (hop : (gateAtD C j).op = GateOp.or) (hu : u ∈ (gateAtD C j).inputs) (hlt : u < N + j) :
    u ∈ realInputs N C j := by
  unfold realInputs effInputs
  rw [hop]
  dsimp only
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu, hlt⟩

private lemma mem_realInputs_of_not {N : Nat} {C : Circuit} {j u : Nat} {rest : List Nat}
    (hop : (gateAtD C j).op = GateOp.not) (hins : (gateAtD C j).inputs = u :: rest)
    (hlt : u < N + j) :
    u ∈ realInputs N C j := by
  unfold realInputs effInputs
  rw [hop, hins]
  dsimp only
  exact Finset.mem_filter.mpr ⟨by simp, hlt⟩

private lemma realInputs_card_not (N : Nat) (C : Circuit) (j : Nat)
    (hop : (gateAtD C j).op = GateOp.not) :
    (realInputs N C j).card ≤ 1 := by
  unfold realInputs effInputs
  rw [hop]
  dsimp only
  calc (((gateAtD C j).inputs.take 1).toFinset.filter (fun u => u < N + j)).card
      ≤ ((gateAtD C j).inputs.take 1).toFinset.card := Finset.card_filter_le _ _
    _ ≤ ((gateAtD C j).inputs.take 1).length := List.toFinset_card_le _
    _ ≤ 1 := List.length_take_le 1 _

private lemma realInputs_card_fit (N : Nat) (C : Circuit) (hfit : FanInTwo C)
    (j : Nat) (hj : j < C.gates.length) :
    (realInputs N C j).card ≤ 2 := by
  have hgat : gateAtD C j = C.gates[j] := by
    unfold gateAtD; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  have hg := hfit C.gates[j] (List.getElem_mem hj)
  unfold realInputs effInputs
  rw [hgat]
  rcases hg.1 with h | h | h
  · rw [h]; dsimp only
    exact (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans hg.2)
  · rw [h]; dsimp only
    exact (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans hg.2)
  · rw [h]; dsimp only
    calc ((C.gates[j].inputs.take 1).toFinset.filter _).card
        ≤ (C.gates[j].inputs.take 1).toFinset.card := Finset.card_filter_le _ _
      _ ≤ (C.gates[j].inputs.take 1).length := List.toFinset_card_le _
      _ ≤ 2 := (List.length_take_le 1 _).trans (by omega)

private def wireEdge (N : Nat) (C : Circuit) (u v : Nat) : Prop :=
  ∃ j < C.gates.length, v = N + j ∧ u ∈ realInputs N C j

private lemma wireEdge_lt {N : Nat} {C : Circuit} {u v : Nat} (h : wireEdge N C u v) : u < v := by
  rcases h with ⟨j, _, rfl, hu⟩
  unfold realInputs at hu
  rw [Finset.mem_filter] at hu
  exact hu.2

private lemma reaches_le {N : Nat} {C : Circuit} {u v : Nat}
    (h : Relation.ReflTransGen (wireEdge N C) u v) : u ≤ v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans (le_of_lt (wireEdge_lt hstep))

private def isNotOp : GateOp → Bool :=
  fun op => GateOp.casesOn op false false true (fun _ => false) false

private lemma isNotOp_eq_true_iff (op : GateOp) : isNotOp op = true ↔ op = GateOp.not := by
  cases op <;> simp [isNotOp]

private lemma circuit_lower_bound (N : Nat) (f : (Fin N → Bool) → Bool)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = false)
    (ess : Finset (Fin N))
    (hess : ∀ i ∈ ess, ∃ x y : Fin N → Bool, (∀ u : Fin N, u ≠ i → x u = y u) ∧ f x ≠ f y)
    (C : Circuit) (hfit : FanInTwo C)
    (heval : ∀ x : Fin N → Bool, C.eval (List.ofFn x) = f x) :
    ess.card ≤ C.size := by
  have hout_lt : C.output < N + C.gates.length := by
    by_contra hge
    have hlen : (C.wires (List.ofFn (fun _ : Fin N => false))).length = N + C.gates.length := by
      rw [wires_eq_foldl, foldl_wireStep_len, List.length_ofFn]
    have hfalse : C.eval (List.ofFn (fun _ : Fin N => false)) = false := by
      unfold Circuit.eval
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
    rw [heval, hf0] at hfalse
    cases hfalse
  have hout_ge : N ≤ C.output := by
    by_contra hlt
    push Not at hlt
    have hval : C.eval (List.ofFn (fun _ : Fin N => false)) = false := by
      unfold Circuit.eval
      rw [wires_eq_foldl]
      exact wires_input_val N C.gates (fun _ => false) ⟨C.output, hlt⟩
    rw [heval, hf0] at hval
    cases hval
  set jOut := C.output - N
  have hjOut_lt : jOut < C.gates.length := by omega
  have hout_eq : C.output = N + jOut := by omega
  let R : Nat → Prop := fun w => Relation.ReflTransGen (wireEdge N C) w C.output
  let dR : DecidablePred R := Classical.decPred R
  let dRN : DecidablePred (fun j : Nat => R (N + j)) := Classical.decPred _
  let I_reach : Finset Nat := @Finset.filter Nat R dR (Finset.range N)
  let G_reach : Finset Nat := @Finset.filter Nat (fun j => R (N + j)) dRN (Finset.range C.gates.length)
  have hess_sub : ess.image Fin.val ⊆ I_reach := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨i, hi_ess, rfl⟩
    dsimp only [I_reach]
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨i.isLt, ?_⟩
    by_contra hnr
    rcases hess i hi_ess with ⟨x, y, hxy, hne⟩
    have hsame : ∀ m : Nat, R m →
        (C.wires (List.ofFn x)).getD m false = (C.wires (List.ofFn y)).getD m false := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hrm
        by_cases hmN : m < N
        · have hmi : (⟨m, hmN⟩ : Fin N) ≠ i := by
            intro heq
            apply hnr
            have : m = i.val := congrArg Fin.val heq
            rw [← this]
            exact hrm
          rw [wires_eq_foldl, wires_eq_foldl]
          change (C.gates.foldl wireStep (List.ofFn x)).getD (⟨m, hmN⟩ : Fin N).val false =
            (C.gates.foldl wireStep (List.ofFn y)).getD (⟨m, hmN⟩ : Fin N).val false
          rw [wires_input_val, wires_input_val]
          exact hxy ⟨m, hmN⟩ hmi
        · have hm_lt : m < N + C.gates.length :=
            lt_of_le_of_lt (reaches_le hrm) hout_lt
          set j := m - N
          have hj : j < C.gates.length := by omega
          have hmj : m = N + j := by omega
          rw [hmj, wires_gate_eval N C x j hj, wires_gate_eval N C y j hj]
          have hgat : gateAtD C j = C.gates[j] := by
            unfold gateAtD; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
          have hgop := (hfit C.gates[j] (List.getElem_mem hj)).1
          rw [← hgat] at hgop
          rcases hgop with hand | hor | hnot
          · rw [hand]
            congr 1
            apply List.map_congr_left
            intro u hu
            by_cases hu_lt : u < N + j
            · rw [if_pos hu_lt, if_pos hu_lt]
              have hur : R u := Relation.ReflTransGen.head
                ⟨j, hj, rfl, mem_realInputs_of_and hand hu hu_lt⟩ (hmj ▸ hrm)
              exact ih u (by omega) hur
            · rw [if_neg hu_lt, if_neg hu_lt]
          · rw [hor]
            congr 1
            apply List.map_congr_left
            intro u hu
            by_cases hu_lt : u < N + j
            · rw [if_pos hu_lt, if_pos hu_lt]
              have hur : R u := Relation.ReflTransGen.head
                ⟨j, hj, rfl, mem_realInputs_of_or hor hu hu_lt⟩ (hmj ▸ hrm)
              exact ih u (by omega) hur
            · rw [if_neg hu_lt, if_neg hu_lt]
          · rw [hnot]
            cases hins : (gateAtD C j).inputs with
            | nil => simp [GateOp.eval]
            | cons u rest =>
              simp only [List.map_cons, GateOp.eval, List.headD_cons]
              by_cases hu_lt : u < N + j
              · rw [if_pos hu_lt, if_pos hu_lt]
                have hur : R u := Relation.ReflTransGen.head
                  ⟨j, hj, rfl, mem_realInputs_of_not hnot hins hu_lt⟩ (hmj ▸ hrm)
                rw [ih u (by omega) hur]
              · rw [if_neg hu_lt, if_neg hu_lt]
    have heq_out := hsame C.output Relation.ReflTransGen.refl
    change C.eval (List.ofFn x) = C.eval (List.ofFn y) at heq_out
    rw [heval x, heval y] at heq_out
    exact hne heq_out
  have hI_card : ess.card ≤ I_reach.card := by
    rw [← Finset.card_image_of_injective ess Fin.val_injective]
    exact Finset.card_le_card hess_sub
  let G_not := G_reach.filter (fun j => isNotOp (gateAtD C j).op = true)
  have hnot_pos : 1 ≤ G_not.card := by
    apply Finset.card_pos.mpr
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hmono : ∀ m : Nat, R m →
        (C.wires (List.ofFn (fun _ : Fin N => false))).getD m false = true →
        (C.wires (List.ofFn (fun _ : Fin N => true))).getD m false = true := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hrm hmf
        by_cases hmN : m < N
        · rw [wires_eq_foldl] at hmf
          change (C.gates.foldl wireStep (List.ofFn (fun _ : Fin N => false))).getD
            (⟨m, hmN⟩ : Fin N).val false = true at hmf
          rw [wires_input_val] at hmf
          cases hmf
        · have hm_lt : m < N + C.gates.length :=
            lt_of_le_of_lt (reaches_le hrm) hout_lt
          set j := m - N
          have hj : j < C.gates.length := by omega
          have hmj : m = N + j := by omega
          have hj_gr : j ∈ G_reach :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hmj ▸ hrm⟩
          have hj_nnot : (gateAtD C j).op ≠ GateOp.not := by
            intro hnot
            have : j ∈ G_not :=
              Finset.mem_filter.mpr ⟨hj_gr, (isNotOp_eq_true_iff _).mpr hnot⟩
            rw [hemp] at this
            exact Finset.notMem_empty j this
          have hgat : gateAtD C j = C.gates[j] := by
            unfold gateAtD; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
          have hgop := (hfit C.gates[j] (List.getElem_mem hj)).1
          rw [← hgat] at hgop
          rw [hmj, wires_gate_eval N C _ j hj] at hmf ⊢
          rcases hgop with hand | hor | hnot
          · rw [hand] at hmf ⊢
            simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq] at hmf ⊢
            intro u hu
            have hu1 := hmf u hu
            by_cases hu_lt : u < N + j
            · rw [if_pos hu_lt] at hu1 ⊢
              have hur : R u := Relation.ReflTransGen.head
                ⟨j, hj, rfl, mem_realInputs_of_and hand hu hu_lt⟩ (hmj ▸ hrm)
              exact ih u (by omega) hur hu1
            · rw [if_neg hu_lt] at hu1
              cases hu1
          · rw [hor] at hmf ⊢
            simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq] at hmf ⊢
            rcases hmf with ⟨u, hu, hu1⟩
            refine ⟨u, hu, ?_⟩
            by_cases hu_lt : u < N + j
            · rw [if_pos hu_lt] at hu1 ⊢
              have hur : R u := Relation.ReflTransGen.head
                ⟨j, hj, rfl, mem_realInputs_of_or hor hu hu_lt⟩ (hmj ▸ hrm)
              exact ih u (by omega) hur hu1
            · rw [if_neg hu_lt] at hu1
              cases hu1
          · exact False.elim (hj_nnot hnot)
    have hf_eval : C.eval (List.ofFn (fun _ : Fin N => false)) = true := by
      rw [heval, hf0]
    have ht_eval := hmono C.output Relation.ReflTransGen.refl hf_eval
    change C.eval (List.ofFn (fun _ : Fin N => true)) = true at ht_eval
    rw [heval, hf1] at ht_eval
    cases ht_eval
  let AllW := I_reach ∪ G_reach.image (fun j => N + j)
  have hdisj_IG : Disjoint I_reach (G_reach.image (fun j => N + j)) := by
    rw [Finset.disjoint_left]
    intro w hwI hwG
    dsimp only [I_reach] at hwI
    rw [Finset.mem_filter, Finset.mem_range] at hwI
    rcases Finset.mem_image.mp hwG with ⟨j, _, rfl⟩
    omega
  have hAll_card : AllW.card = I_reach.card + G_reach.card := by
    rw [Finset.card_union_of_disjoint hdisj_IG,
      Finset.card_image_of_injective G_reach (fun a b h => by omega)]
  have hout_mem : C.output ∈ AllW := by
    apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨jOut, ?_, hout_eq.symm⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjOut_lt, hout_eq ▸ Relation.ReflTransGen.refl⟩
  have herase_sub : AllW.erase C.output ⊆ G_reach.biUnion (realInputs N C) := by
    intro w hw
    rw [Finset.mem_erase] at hw
    have hwR : R w := by
      rcases Finset.mem_union.mp hw.2 with hwI | hwG
      · exact (Finset.mem_filter.mp hwI).2
      · rcases Finset.mem_image.mp hwG with ⟨j, hjG, rfl⟩
        exact (Finset.mem_filter.mp hjG).2
    rcases Relation.ReflTransGen.cases_head hwR with rfl | ⟨v, hstep, hvR⟩
    · exact False.elim (hw.1 rfl)
    · rcases hstep with ⟨j, hj, rfl, hw_in⟩
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hvR⟩, hw_in⟩
  have hcard_er : I_reach.card + G_reach.card - 1 ≤ ∑ j ∈ G_reach, (realInputs N C j).card := by
    have h1 : (AllW.erase C.output).card = AllW.card - 1 := Finset.card_erase_of_mem hout_mem
    rw [hAll_card] at h1
    rw [← h1]
    exact (Finset.card_le_card herase_sub).trans Finset.card_biUnion_le
  let G_bin := G_reach.filter (fun j => isNotOp (gateAtD C j).op = false)
  have hpart : G_reach = G_not ∪ G_bin := by
    ext j
    simp only [G_not, G_bin, Finset.mem_union, Finset.mem_filter]
    cases isNotOp (gateAtD C j).op <;> simp
  have hdisj_nb : Disjoint G_not G_bin := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 := (Finset.mem_filter.mp hj1).2
    have h2 := (Finset.mem_filter.mp hj2).2
    rw [h1] at h2
    cases h2
  have hG_split : G_reach.card = G_not.card + G_bin.card := by
    conv_lhs => rw [hpart]
    exact Finset.card_union_of_disjoint hdisj_nb
  have hsum_ub : ∑ j ∈ G_reach, (realInputs N C j).card ≤ G_not.card + 2 * G_bin.card := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj_nb]
    have hs1 : ∑ j ∈ G_not, (realInputs N C j).card ≤ ∑ _j ∈ G_not, 1 := by
      apply Finset.sum_le_sum
      intro j hj
      exact realInputs_card_not N C j ((isNotOp_eq_true_iff _).mp (Finset.mem_filter.mp hj).2)
    have hs2 : ∑ j ∈ G_bin, (realInputs N C j).card ≤ ∑ _j ∈ G_bin, 2 := by
      apply Finset.sum_le_sum
      intro j hj
      have hjG := (Finset.mem_filter.mp hj).1
      exact realInputs_card_fit N C hfit j (Finset.mem_range.mp (Finset.mem_filter.mp hjG).1)
    simp at hs1 hs2
    omega
  have hcomb : I_reach.card + G_reach.card - 1 ≤ G_not.card + 2 * G_bin.card :=
    hcard_er.trans hsum_ub
  have hG_le_size : G_reach.card ≤ C.size := by
    unfold Circuit.size
    calc G_reach.card ≤ (Finset.range C.gates.length).card := Finset.card_filter_le _ _
      _ = C.gates.length := Finset.card_range _
  omega

end PEqualNP.Outside.L_lib_3305_aux

theorem PEqualNP.Outside.L_lib_3305 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ c : Nat, 0 < c ∧ ∀ (n : Nat) (H : SimpleGraph (Fin n)),
  let oddWalk := fun i j => ∃ w : H.Walk i j, Odd w.length
  let closed := fun (S : Finset (Fin (n+1))) =>
    Fin.last n ∉ S ∨ ∀ i j : Fin n, oddWalk i j → ¬(i.castSucc ∈ S ∧ j.castSucc ∈ S)
  let fits := fun (f : Finset (Fin (n+1)) → Prop) (v d : Nat) =>
    ∃ (G : SimpleGraph (Fin v)) (p : Fin (n+1) → Fin v),
      Function.Injective p ∧ (∀ u, (Finset.univ.filter (fun j => G.Adj u j)).card +
        (if ∃ i, p i = u then 1 else 0) ≤ d) ∧
      ∀ S, f S ↔ ∃ (col : Fin v → Fin 3) (a : Fin 3),
        (∀ i j, G.Adj i j → col i ≠ col j) ∧ ∀ i ∈ S, col (p i) ≠ a
  let safe := fun (f : Finset (Fin (n+1)) → Prop) =>
    f ∅ ∧ ∀ i j : Fin n, H.Adj i j → ¬ f {Fin.last n, i.castSucc, j.castSucc}
  let live := Finset.univ.filter (fun i : Fin n => ∃ j, H.Adj i j)
  ((∃ f v d, fits f v d ∧ safe f) ↔ ∀ i, ¬oddWalk i i) ∧
  (∀ f v d, fits f v d → safe f → ∀ S, f S → closed S) ∧
  ((∀ i, ¬oddWalk i i) →
    (∃ v ≤ c*(n+1), fits closed v 4 ∧ safe closed) ∧
    ((∃ i j, H.Adj i j) → ∀ k : Nat, PEqualNP.MetaComplexity.HasCircuitSize (n+1)
      (fun x => decide (closed (Finset.univ.filter (fun i => x i = true)))) k ↔
      live.card+1 ≤ k)) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  refine ⟨10, Nat.zero_lt_succ 9, ?_⟩
  intro n H oddWalk closed fits safe live
  have hsound_no_odd : ∀ f v d, fits f v d → safe f → ∀ i, ¬ oddWalk i i := by
    rintro f v d ⟨G, p, _, _, hiff⟩ ⟨hf0, hforb⟩ i ⟨w, hw⟩
    rcases (hiff ∅).mp hf0 with ⟨col, _, hprop, _⟩
    have hedg : ∀ a b : Fin n, H.Adj a b →
        col (p (Fin.last n)) ≠ col (p a.castSucc) ∧
        col (p (Fin.last n)) ≠ col (p b.castSucc) ∧
        col (p a.castSucc) ≠ col (p b.castSucc) := by
      intro a b hab
      rcases PEqualNP.Outside.L_lib_3305_aux.fin3_distinct_or_avoid
          (col (p (Fin.last n))) (col (p a.castSucc)) (col (p b.castSucc)) with hdist | ⟨d0, hd0⟩
      · exact hdist
      · exfalso
        apply hforb a b hab
        rw [hiff]
        refine ⟨col, d0, hprop, ?_⟩
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hd0.1
        · exact hd0.2.1
        · exact hd0.2.2
    have hc := (PEqualNP.Outside.L_lib_3305_aux.walk_colors H
      (col (p (Fin.last n))) (fun u => col (p u.castSucc)) hedg w).1 hw
    exact hc.2.2 rfl
  have hsound_closed : ∀ f v d, fits f v d → safe f → ∀ S, f S → closed S := by
    rintro f v d ⟨G, p, _, _, hiff⟩ ⟨_, hforb⟩ S hfS
    rcases (hiff S).mp hfS with ⟨col, a0, hprop, hScol⟩
    by_cases hlast : Fin.last n ∈ S
    · right
      intro i j ⟨w, hw⟩ ⟨hiS, hjS⟩
      have hedg : ∀ a b : Fin n, H.Adj a b →
          col (p (Fin.last n)) ≠ col (p a.castSucc) ∧
          col (p (Fin.last n)) ≠ col (p b.castSucc) ∧
          col (p a.castSucc) ≠ col (p b.castSucc) := by
        intro a b hab
        rcases PEqualNP.Outside.L_lib_3305_aux.fin3_distinct_or_avoid
            (col (p (Fin.last n))) (col (p a.castSucc)) (col (p b.castSucc)) with hdist | ⟨d0, hd0⟩
        · exact hdist
        · exfalso
          apply hforb a b hab
          rw [hiff]
          refine ⟨col, d0, hprop, ?_⟩
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hd0.1
          · exact hd0.2.1
          · exact hd0.2.2
      have hc := (PEqualNP.Outside.L_lib_3305_aux.walk_colors H
        (col (p (Fin.last n))) (fun u => col (p u.castSucc)) hedg w).1 hw
      exact PEqualNP.Outside.L_lib_3305_aux.fin3_four_not_distinct
        (col (p (Fin.last n))) (col (p i.castSucc)) (col (p j.castSucc)) a0
        ⟨hc.1, hc.2.1, hScol _ hlast, hc.2.2, hScol _ hiS, hScol _ hjS⟩
    · exact Or.inl hlast
  have hbuild : (∀ i, ¬ oddWalk i i) → ∃ v ≤ 10 * (n + 1), fits closed v 4 ∧ safe closed := by
    intro hno
    have hno' : ∀ i : Fin n, ¬ PEqualNP.Outside.L_lib_3305_aux.OddWalk H i i := hno
    let e := Fintype.equivFin (PEqualNP.Outside.L_lib_3305_aux.VType n)
    let v := Fintype.card (PEqualNP.Outside.L_lib_3305_aux.VType n)
    have hv_le : v ≤ 10 * (n + 1) := PEqualNP.Outside.L_lib_3305_aux.card_VType_le n
    let GV := PEqualNP.Outside.L_lib_3305_aux.buildGV H
    let G : SimpleGraph (Fin v) := SimpleGraph.comap e.symm GV
    let p : Fin (n + 1) → Fin v := fun x => e (PEqualNP.Outside.L_lib_3305_aux.pV n x)
    have hsafe : safe closed := by
      refine ⟨Or.inl (Finset.notMem_empty _), ?_⟩
      intro i j hadj hcl
      rcases hcl with hnl | hall
      · simp at hnl
      · apply hall i j ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, ⟨0, by simp⟩⟩
        simp
    refine ⟨v, hv_le, ⟨G, p, ?_, ?_, ?_⟩, hsafe⟩
    · exact e.injective.comp (PEqualNP.Outside.L_lib_3305_aux.pV_injective n)
    · intro u
      have hcard_eq : (Finset.univ.filter (fun j => G.Adj u j)).card =
          (@Finset.filter (PEqualNP.Outside.L_lib_3305_aux.VType n)
            (fun w => GV.Adj (e.symm u) w) (Classical.decPred _) Finset.univ).card := by
        apply Finset.card_bij (fun j _ => e.symm j)
        · intro j hj
          rw [Finset.mem_filter] at hj ⊢
          exact ⟨Finset.mem_univ _, hj.2⟩
        · intro j1 _ j2 _ heq
          exact e.symm.injective heq
        · intro w hw
          rw [Finset.mem_filter] at hw
          refine ⟨e w, ?_, by simp⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          change GV.Adj (e.symm u) (e.symm (e w))
          simpa using hw.2
      have hport_iff : (∃ i, p i = u) ↔
          (∃ i, PEqualNP.Outside.L_lib_3305_aux.pV n i = e.symm u) := by
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨i, by dsimp only [p]; rw [Equiv.symm_apply_apply]⟩
        · rintro ⟨i, hi⟩
          refine ⟨i, ?_⟩
          dsimp only [p]
          rw [hi, Equiv.apply_symm_apply]
      have hif_eq : (if ∃ i, p i = u then 1 else 0) =
          (@ite Nat (∃ i, PEqualNP.Outside.L_lib_3305_aux.pV n i = e.symm u)
            (Classical.propDecidable _) 1 0) := by
        by_cases hp : ∃ i, p i = u
        · rw [if_pos hp, @if_pos _ (Classical.propDecidable _) (hport_iff.mp hp)]
        · rw [if_neg hp, @if_neg _ (Classical.propDecidable _) (fun h => hp (hport_iff.mpr h))]
      rw [hcard_eq, hif_eq]
      exact PEqualNP.Outside.L_lib_3305_aux.deg_bound_GV H (e.symm u)
    · intro S
      constructor
      · intro hcl
        rcases hcl with hnl | hall
        · let col0 := PEqualNP.Outside.L_lib_3305_aux.colV H (fun _ => false)
          refine ⟨fun u => col0 (e.symm u), 0, ?_, ?_⟩
          · intro x y hxy
            exact PEqualNP.Outside.L_lib_3305_aux.colV_proper H (fun _ => false) hxy
          · intro x hx
            rcases PEqualNP.Outside.L_lib_3305_aux.fin_last_or_castSucc x with rfl | ⟨i, rfl⟩
            · exact False.elim (hnl hx)
            · dsimp only [p, col0]
              rw [Equiv.symm_apply_apply]
              simp only [PEqualNP.Outside.L_lib_3305_aux.pV, Fin.lastCases_castSucc]
              exact PEqualNP.Outside.L_lib_3305_aux.colV_port_false_ne_zero H i
        · let flip : Fin n → Bool := fun r =>
            decide (∃ j : Fin n,
              PEqualNP.Outside.L_lib_3305_aux.rep H j = r ∧
              PEqualNP.Outside.L_lib_3305_aux.par H j = true ∧ j.castSucc ∈ S)
          let col1 := PEqualNP.Outside.L_lib_3305_aux.colV H flip
          refine ⟨fun u => col1 (e.symm u), 2, ?_, ?_⟩
          · intro x y hxy
            exact PEqualNP.Outside.L_lib_3305_aux.colV_proper H flip hxy
          · intro x hx
            rcases PEqualNP.Outside.L_lib_3305_aux.fin_last_or_castSucc x with rfl | ⟨i, rfl⟩
            · dsimp only [p, col1]
              rw [Equiv.symm_apply_apply]
              simp only [PEqualNP.Outside.L_lib_3305_aux.pV, Fin.lastCases_last,
                PEqualNP.Outside.L_lib_3305_aux.colV_portLast]
              exact PEqualNP.Outside.L_lib_3305_aux.fin3_zero_ne_two
            · dsimp only [p, col1]
              rw [Equiv.symm_apply_apply]
              simp only [PEqualNP.Outside.L_lib_3305_aux.pV, Fin.lastCases_castSucc,
                PEqualNP.Outside.L_lib_3305_aux.colV_port]
              unfold PEqualNP.Outside.L_lib_3305_aux.shoreColor
              by_cases hpi : PEqualNP.Outside.L_lib_3305_aux.par H i = true
              · rw [if_pos hpi]
                have hfl : flip (PEqualNP.Outside.L_lib_3305_aux.rep H i) = true := by
                  simp only [flip, decide_eq_true_eq]
                  exact ⟨i, rfl, hpi, hx⟩
                rw [hfl]
                exact PEqualNP.Outside.L_lib_3305_aux.fin3_one_ne_two
              · rw [if_neg hpi]
                have hpif : PEqualNP.Outside.L_lib_3305_aux.par H i = false :=
                  Bool.eq_false_iff.mpr hpi
                have hfl : flip (PEqualNP.Outside.L_lib_3305_aux.rep H i) = false := by
                  by_cases hf : flip (PEqualNP.Outside.L_lib_3305_aux.rep H i) = true
                  · simp only [flip, decide_eq_true_eq] at hf
                    rcases hf with ⟨j, hjr, hjp, hjS⟩
                    have how : oddWalk i j :=
                      (PEqualNP.Outside.L_lib_3305_aux.oddWalk_iff_rep_par H hno' i j).mpr
                        ⟨hjr.symm, by rw [hpif, hjp]; exact Bool.noConfusion⟩
                    exact False.elim (hall i j how ⟨hx, hjS⟩)
                  · exact Bool.eq_false_iff.mpr hf
                rw [hfl]
                exact PEqualNP.Outside.L_lib_3305_aux.fin3_one_ne_two
      · rintro ⟨col, a0, hprop, hScol⟩
        by_cases hlast : Fin.last n ∈ S
        · right
          intro i j how ⟨hiS, hjS⟩
          have how_rp := (PEqualNP.Outside.L_lib_3305_aux.oddWalk_iff_rep_par H hno' i j).mp how
          let colV' : PEqualNP.Outside.L_lib_3305_aux.VType n → Fin 3 := fun u => col (e u)
          have hpropV : ∀ u w, GV.Adj u w → colV' u ≠ colV' w := by
            intro u w huw
            apply hprop (e u) (e w)
            change GV.Adj (e.symm (e u)) (e.symm (e w))
            simpa using huw
          have hforces := PEqualNP.Outside.L_lib_3305_aux.proper_GV_forces H colV' hpropV
          set r := PEqualNP.Outside.L_lib_3305_aux.rep H i
          have htr1 : colV' (PEqualNP.Outside.L_lib_3305_aux.vCtrl r) ≠
              colV' (PEqualNP.Outside.L_lib_3305_aux.vShoreF r) :=
            hpropV _ _ (Or.inl (Or.inl ⟨r, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))))⟩))
          have htr2 : colV' (PEqualNP.Outside.L_lib_3305_aux.vCtrl r) ≠
              colV' (PEqualNP.Outside.L_lib_3305_aux.vShoreT r) :=
            hpropV _ _ (Or.inl (Or.inl ⟨r, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))))⟩))
          have htr3 : colV' (PEqualNP.Outside.L_lib_3305_aux.vShoreF r) ≠
              colV' (PEqualNP.Outside.L_lib_3305_aux.vShoreT r) :=
            hpropV _ _ (Or.inl (Or.inl ⟨r, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩))
          have hcl_last : colV' (PEqualNP.Outside.L_lib_3305_aux.vCtrl r) ≠ a0 := by
            rw [hforces.1 r]
            have := hScol (Fin.last n) hlast
            simpa [colV', p, PEqualNP.Outside.L_lib_3305_aux.pV] using this
          have hci : colV' (PEqualNP.Outside.L_lib_3305_aux.vPort i) ≠ a0 := by
            have := hScol i.castSucc hiS
            simpa [colV', p, PEqualNP.Outside.L_lib_3305_aux.pV] using this
          have hcj : colV' (PEqualNP.Outside.L_lib_3305_aux.vPort j) ≠ a0 := by
            have := hScol j.castSucc hjS
            simpa [colV', p, PEqualNP.Outside.L_lib_3305_aux.pV] using this
          rw [hforces.2 i] at hci
          rw [hforces.2 j, ← how_rp.1] at hcj
          by_cases hpi : PEqualNP.Outside.L_lib_3305_aux.par H i = true
          · have hpj : PEqualNP.Outside.L_lib_3305_aux.par H j = false :=
              PEqualNP.Outside.L_lib_3305_aux.bool_eq_false_of_true_ne (hpi ▸ how_rp.2)
            rw [hpi] at hci; dsimp at hci
            rw [hpj] at hcj; dsimp at hcj
            exact PEqualNP.Outside.L_lib_3305_aux.fin3_four_not_distinct
              (colV' (PEqualNP.Outside.L_lib_3305_aux.vCtrl r))
              (colV' (PEqualNP.Outside.L_lib_3305_aux.vShoreF r))
              (colV' (PEqualNP.Outside.L_lib_3305_aux.vShoreT r)) a0
              ⟨htr1, htr2, hcl_last, htr3, hcj, hci⟩
          · have hpif : PEqualNP.Outside.L_lib_3305_aux.par H i = false := Bool.eq_false_iff.mpr hpi
            have hpj : PEqualNP.Outside.L_lib_3305_aux.par H j = true :=
              PEqualNP.Outside.L_lib_3305_aux.bool_eq_true_of_false_ne (hpif ▸ how_rp.2)
            rw [hpif] at hci; dsimp at hci
            rw [hpj] at hcj; dsimp at hcj
            exact PEqualNP.Outside.L_lib_3305_aux.fin3_four_not_distinct
              (colV' (PEqualNP.Outside.L_lib_3305_aux.vCtrl r))
              (colV' (PEqualNP.Outside.L_lib_3305_aux.vShoreF r))
              (colV' (PEqualNP.Outside.L_lib_3305_aux.vShoreT r)) a0
              ⟨htr1, htr2, hcl_last, htr3, hci, hcj⟩
        · exact Or.inl hlast
  refine ⟨⟨?_, ?_⟩, hsound_closed, ?_⟩
  · rintro ⟨f, v, d, hfit, hsf⟩
    exact hsound_no_odd f v d hfit hsf
  · intro hno
    rcases hbuild hno with ⟨v, _, hfit, hsf⟩
    exact ⟨closed, v, 4, hfit, hsf⟩
  · intro hno
    refine ⟨hbuild hno, ?_⟩
    rintro ⟨i0, j0, hadj0⟩ k
    have hno' : ∀ i : Fin n, ¬ PEqualNP.Outside.L_lib_3305_aux.OddWalk H i i := hno
    let target : (Fin (n + 1) → Bool) → Bool :=
      fun x => decide (closed (Finset.univ.filter (fun i => x i = true)))
    constructor
    · rintro ⟨C, hfit, hsize, heval⟩
      have hf0 : target (fun _ => false) = true := by
        simp only [target, decide_eq_true_eq]
        left
        simp
      have hf1 : target (fun _ => true) = false := by
        simp only [target, decide_eq_false_iff_not]
        rintro (hnl | hall)
        · simp at hnl
        · apply hall i0 j0 ⟨SimpleGraph.Walk.cons hadj0 SimpleGraph.Walk.nil, ⟨0, by simp⟩⟩
          simp
      let ess : Finset (Fin (n + 1)) := insert (Fin.last n) (live.image Fin.castSucc)
      have hess_card : ess.card = live.card + 1 := by
        have hnotmem : Fin.last n ∉ live.image Fin.castSucc := by
          intro hm
          rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
          exact Fin.castSucc_ne_last i hi
        rw [Finset.card_insert_of_notMem hnotmem,
          Finset.card_image_of_injective live (Fin.castSucc_injective n)]
      have hess_dep : ∀ u ∈ ess, ∃ x y : Fin (n + 1) → Bool,
          (∀ z : Fin (n + 1), z ≠ u → x z = y z) ∧ target x ≠ target y := by
        intro u hu
        rw [Finset.mem_insert] at hu
        rcases hu with rfl | hu_im
        · let x : Fin (n + 1) → Bool := fun z => decide (z = i0.castSucc ∨ z = j0.castSucc)
          let y : Fin (n + 1) → Bool := fun z =>
            decide (z = Fin.last n ∨ z = i0.castSucc ∨ z = j0.castSucc)
          refine ⟨x, y, ?_, ?_⟩
          · intro z hzne
            simp [x, y, hzne]
          · have hx : target x = true := by
              simp only [target, decide_eq_true_eq]
              left
              intro hm
              rw [Finset.mem_filter] at hm
              have hd : decide (Fin.last n = i0.castSucc ∨ Fin.last n = j0.castSucc) = true := hm.2
              rw [decide_eq_true_eq] at hd
              rcases hd with h1 | h1
              · exact Fin.castSucc_ne_last i0 h1.symm
              · exact Fin.castSucc_ne_last j0 h1.symm
            have hy : target y = false := by
              simp only [target, decide_eq_false_iff_not]
              rintro (hnl | hall)
              · simp [y] at hnl
              · apply hall i0 j0 ⟨SimpleGraph.Walk.cons hadj0 SimpleGraph.Walk.nil, ⟨0, by simp⟩⟩
                simp [y]
            rw [hx, hy]
            exact Bool.noConfusion
        · rcases Finset.mem_image.mp hu_im with ⟨i, hi_live, rfl⟩
          rw [Finset.mem_filter] at hi_live
          rcases hi_live.2 with ⟨j, hadj_ij⟩
          let x : Fin (n + 1) → Bool := fun z => decide (z = Fin.last n ∨ z = j.castSucc)
          let y : Fin (n + 1) → Bool := fun z =>
            decide (z = Fin.last n ∨ z = i.castSucc ∨ z = j.castSucc)
          refine ⟨x, y, ?_, ?_⟩
          · intro z hzne
            simp [x, y, hzne]
          · have hx : target x = true := by
              simp only [target, decide_eq_true_eq]
              right
              intro a b how ⟨ha, hb⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, x, decide_eq_true_eq] at ha hb
              have ha_eq : a = j := by
                rcases ha with h1 | h1
                · exact False.elim (Fin.castSucc_ne_last a h1)
                · exact Fin.castSucc_injective n h1
              have hb_eq : b = j := by
                rcases hb with h1 | h1
                · exact False.elim (Fin.castSucc_ne_last b h1)
                · exact Fin.castSucc_injective n h1
              rw [ha_eq, hb_eq] at how
              exact hno j how
            have hy : target y = false := by
              simp only [target, decide_eq_false_iff_not]
              rintro (hnl | hall)
              · simp [y] at hnl
              · apply hall i j ⟨SimpleGraph.Walk.cons hadj_ij SimpleGraph.Walk.nil, ⟨0, by simp⟩⟩
                simp [y]
            rw [hx, hy]
            exact Bool.noConfusion
      have hlb := PEqualNP.Outside.L_lib_3305_aux.circuit_lower_bound
        (n + 1) target hf0 hf1 ess hess_dep C hfit heval
      rw [hess_card] at hlb
      exact hlb.trans hsize
    · intro hk
      let Rset : Finset (Fin n) := live.image (PEqualNP.Outside.L_lib_3305_aux.rep H)
      have hi0_live : i0 ∈ live := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j0, hadj0⟩⟩
      have hR_ne : Rset.Nonempty := ⟨PEqualNP.Outside.L_lib_3305_aux.rep H i0,
        Finset.mem_image_of_mem _ hi0_live⟩
      let Aset : Fin n → Finset (Fin (n + 1)) := fun r =>
        (live.filter (fun i => PEqualNP.Outside.L_lib_3305_aux.rep H i = r ∧
          PEqualNP.Outside.L_lib_3305_aux.par H i = false)).image Fin.castSucc
      let Bset : Fin n → Finset (Fin (n + 1)) := fun r =>
        (live.filter (fun i => PEqualNP.Outside.L_lib_3305_aux.rep H i = r ∧
          PEqualNP.Outside.L_lib_3305_aux.par H i = true)).image Fin.castSucc
      have hAB_ne : ∀ r ∈ Rset, (Aset r).Nonempty ∧ (Bset r).Nonempty := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨u, hu_live, rfl⟩
        rcases (Finset.mem_filter.mp hu_live).2 with ⟨w, hadj_uw⟩
        have hw_live : w ∈ live := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, hadj_uw.symm⟩⟩
        have hrp := PEqualNP.Outside.L_lib_3305_aux.adj_rep_par H hno' hadj_uw
        by_cases hpu : PEqualNP.Outside.L_lib_3305_aux.par H u = true
        · have hpw : PEqualNP.Outside.L_lib_3305_aux.par H w = false :=
            PEqualNP.Outside.L_lib_3305_aux.bool_eq_false_of_true_eq_not (hpu ▸ hrp.2)
          refine ⟨⟨w.castSucc, Finset.mem_image_of_mem _
              (Finset.mem_filter.mpr ⟨hw_live, hrp.1.symm, hpw⟩)⟩,
            ⟨u.castSucc, Finset.mem_image_of_mem _
              (Finset.mem_filter.mpr ⟨hu_live, rfl, hpu⟩)⟩⟩
        · have hpuf : PEqualNP.Outside.L_lib_3305_aux.par H u = false := Bool.eq_false_iff.mpr hpu
          have hpw : PEqualNP.Outside.L_lib_3305_aux.par H w = true :=
            PEqualNP.Outside.L_lib_3305_aux.bool_eq_true_of_false_eq_not (hpuf ▸ hrp.2)
          refine ⟨⟨u.castSucc, Finset.mem_image_of_mem _
              (Finset.mem_filter.mpr ⟨hu_live, rfl, hpuf⟩)⟩,
            ⟨w.castSucc, Finset.mem_image_of_mem _
              (Finset.mem_filter.mpr ⟨hw_live, hrp.1.symm, hpw⟩)⟩⟩
      let rList : List (Fin n) := Rset.toList
      have hrList_ne : rList ≠ [] := by
        intro hnil
        rcases hR_ne with ⟨r, hr⟩
        have : r ∈ rList := Finset.mem_toList.mpr hr
        rw [hnil] at this
        cases this
      let bs : List (List (Fin (n + 1)) × List (Fin (n + 1))) :=
        rList.map (fun r => ((Aset r).toList, (Bset r).toList))
      have hbs_ne : bs ≠ [] := by
        intro hnil
        apply hrList_ne
        exact List.map_eq_nil_iff.mp hnil
      have hbs_non : ∀ p ∈ bs, p.1 ≠ [] ∧ p.2 ≠ [] := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨r, hr_mem, rfl⟩
        have hrR : r ∈ Rset := Finset.mem_toList.mp hr_mem
        rcases hAB_ne r hrR with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        refine ⟨?_, ?_⟩
        · intro hn
          dsimp only at hn
          have : a ∈ (Aset r).toList := Finset.mem_toList.mpr ha
          rw [hn] at this
          cases this
        · intro hn
          dsimp only at hn
          have : b ∈ (Bset r).toList := Finset.mem_toList.mpr hb
          rw [hn] at this
          cases this
      have hwt_eq : PEqualNP.Outside.L_lib_3305_aux.blocksWeight bs = live.card := by
        have hsum_list : ∀ rs : List (Fin n),
            PEqualNP.Outside.L_lib_3305_aux.blocksWeight
              (rs.map (fun r => ((Aset r).toList, (Bset r).toList))) =
            (rs.map (fun r => (Aset r).card + (Bset r).card)).sum := by
          intro rs
          induction rs with
          | nil => rfl
          | cons r tail ih =>
            simp [PEqualNP.Outside.L_lib_3305_aux.blocksWeight, ih, Finset.length_toList, Nat.add_assoc]
        rw [hsum_list rList]
        have hsum_fin : (rList.map (fun r => (Aset r).card + (Bset r).card)).sum =
            ∑ r ∈ Rset, ((Aset r).card + (Bset r).card) :=
          PEqualNP.Outside.L_lib_3305_aux.finset_toList_sum_map Rset
            (fun r => (Aset r).card + (Bset r).card)
        rw [hsum_fin]
        have hfiber : ∀ r ∈ Rset, (Aset r).card + (Bset r).card =
            (live.filter (fun i => PEqualNP.Outside.L_lib_3305_aux.rep H i = r)).card := by
          intro r _
          have hcA : (Aset r).card =
              (live.filter (fun i => PEqualNP.Outside.L_lib_3305_aux.rep H i = r ∧
                PEqualNP.Outside.L_lib_3305_aux.par H i = false)).card :=
            Finset.card_image_of_injective _ (Fin.castSucc_injective n)
          have hcB : (Bset r).card =
              (live.filter (fun i => PEqualNP.Outside.L_lib_3305_aux.rep H i = r ∧
                PEqualNP.Outside.L_lib_3305_aux.par H i = true)).card :=
            Finset.card_image_of_injective _ (Fin.castSucc_injective n)
          rw [hcA, hcB, ← Finset.card_union_of_disjoint]
          · congr 1
            ext i
            simp only [Finset.mem_union, Finset.mem_filter]
            cases PEqualNP.Outside.L_lib_3305_aux.par H i <;> simp
          · rw [Finset.disjoint_left]
            intro i hi1 hi2
            have h1 := (Finset.mem_filter.mp hi1).2.2
            have h2 := (Finset.mem_filter.mp hi2).2.2
            rw [h1] at h2; cases h2
        rw [Finset.sum_congr rfl hfiber]
        exact (Finset.card_eq_sum_card_image (PEqualNP.Outside.L_lib_3305_aux.rep H) live).symm
      have hb_spec := PEqualNP.Outside.L_lib_3305_aux.buildBlocks_spec
        (n + 1) bs hbs_ne hbs_non [] (fun _ h => False.elim (List.not_mem_nil h))
      set rb := PEqualNP.Outside.L_lib_3305_aux.buildBlocks (n + 1) bs []
      rcases hb_spec with ⟨hfit_b, hlen_b, _, heval_b⟩
      let gAnd : PEqualNP.CircuitLowerBounds.Gate :=
        ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [(Fin.last n).val, rb.2]⟩
      let gs1 := rb.1 ++ [gAnd]
      let wAnd := (n + 1) + rb.1.length
      let gNot : PEqualNP.CircuitLowerBounds.Gate :=
        ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [wAnd]⟩
      let gs2 := gs1 ++ [gNot]
      let wNot := (n + 1) + gs1.length
      let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨gs2, wNot⟩
      have hlive_pos : 1 ≤ live.card := Finset.card_pos.mpr ⟨i0, hi0_live⟩
      refine ⟨C, ?_, ?_, ?_⟩
      · intro g hg
        change g ∈ rb.1 ++ [gAnd] ++ [gNot] at hg
        rw [List.mem_append, List.mem_append] at hg
        rcases hg with (hg | hg) | hg
        · exact hfit_b g hg
        · simp [gAnd] at hg; subst hg; simp
        · simp [gNot] at hg; subst hg; simp
      · change gs2.length ≤ k
        have h1 : gs2.length = rb.1.length + 2 := by simp [gs2, gs1]
        rw [h1, hlen_b, List.length_nil, Nat.zero_add, hwt_eq]
        exact PEqualNP.Outside.L_lib_3305_aux.nat_sub_one_add_two_le hlive_pos hk
      · intro x
        have hw1 : (gs1.foldl PEqualNP.Outside.L_lib_3305_aux.wireStep (List.ofFn x)).getD wAnd false =
            (x (Fin.last n) &&
              bs.any (fun p => p.1.any (fun a => x a) && p.2.any (fun b => x b))) := by
          dsimp only [gs1, wAnd]
          rw [PEqualNP.Outside.L_lib_3305_aux.wires_append_single]
          simp only [gAnd, List.map_cons, List.map_nil, PEqualNP.CircuitLowerBounds.GateOp.eval,
            List.all_cons, List.all_nil, Bool.and_true, id_eq]
          rw [PEqualNP.Outside.L_lib_3305_aux.wires_input_val, heval_b x]
        have hw2 : C.eval (List.ofFn x) =
            !(x (Fin.last n) &&
              bs.any (fun p => p.1.any (fun a => x a) && p.2.any (fun b => x b))) := by
          unfold PEqualNP.CircuitLowerBounds.Circuit.eval
          rw [PEqualNP.Outside.L_lib_3305_aux.wires_eq_foldl]
          dsimp only [C, gs2, wNot]
          rw [PEqualNP.Outside.L_lib_3305_aux.wires_append_single]
          simp only [gNot, List.map_cons, List.map_nil, PEqualNP.CircuitLowerBounds.GateOp.eval,
            List.headD_cons]
          rw [hw1]
        rw [hw2]
        have hany_iff : bs.any (fun p => p.1.any (fun a => x a) && p.2.any (fun b => x b)) = true ↔
            ∃ i j : Fin n, oddWalk i j ∧ x i.castSucc = true ∧ x j.castSucc = true := by
          dsimp only [bs, rList]
          simp only [List.any_map, Function.comp_apply, List.any_eq_true, Bool.and_eq_true,
            Finset.mem_toList]
          constructor
          · rintro ⟨r, _, ⟨a, haA, hxa⟩, ⟨b, hbB, hxb⟩⟩
            rcases Finset.mem_image.mp haA with ⟨i, hi_f, rfl⟩
            rcases Finset.mem_image.mp hbB with ⟨j, hj_f, rfl⟩
            rw [Finset.mem_filter] at hi_f hj_f
            refine ⟨i, j, ?_, hxa, hxb⟩
            exact (PEqualNP.Outside.L_lib_3305_aux.oddWalk_iff_rep_par H hno' i j).mpr
              ⟨hi_f.2.1.trans hj_f.2.1.symm, by rw [hi_f.2.2, hj_f.2.2]; exact Bool.noConfusion⟩
          · rintro ⟨i, j, how, hxi, hxj⟩
            rcases how with ⟨w, hw⟩
            have hilive : i ∈ live := by
              cases w with
              | nil => exact False.elim (PEqualNP.Outside.L_lib_3305_aux.odd_not_zero hw)
              | @cons _ mid _ hadj _ =>
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨mid, hadj⟩⟩
            have hjlive : j ∈ live := by
              cases hrev : w.reverse with
              | nil =>
                have hlen0 : w.reverse.length = 0 := by rw [hrev]; rfl
                rw [SimpleGraph.Walk.length_reverse] at hlen0
                rw [hlen0] at hw
                exact False.elim (PEqualNP.Outside.L_lib_3305_aux.odd_not_zero hw)
              | @cons _ mid _ hadj _ =>
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨mid, hadj⟩⟩
            have hrp := PEqualNP.Outside.L_lib_3305_aux.walk_rep_par H hno' w
            have hne_par : PEqualNP.Outside.L_lib_3305_aux.par H i ≠
                PEqualNP.Outside.L_lib_3305_aux.par H j := hrp.2.mp hw
            refine ⟨PEqualNP.Outside.L_lib_3305_aux.rep H i,
              Finset.mem_image_of_mem _ hilive, ?_⟩
            by_cases hpi : PEqualNP.Outside.L_lib_3305_aux.par H i = false
            · have hpj : PEqualNP.Outside.L_lib_3305_aux.par H j = true :=
                PEqualNP.Outside.L_lib_3305_aux.bool_eq_true_of_false_ne (hpi ▸ hne_par)
              exact ⟨⟨i.castSucc, Finset.mem_image_of_mem _
                  (Finset.mem_filter.mpr ⟨hilive, rfl, hpi⟩), hxi⟩,
                ⟨j.castSucc, Finset.mem_image_of_mem _
                  (Finset.mem_filter.mpr ⟨hjlive, hrp.1.symm, hpj⟩), hxj⟩⟩
            · have hpit : PEqualNP.Outside.L_lib_3305_aux.par H i = true := by
                cases hb : PEqualNP.Outside.L_lib_3305_aux.par H i
                · exact False.elim (hpi hb)
                · rfl
              have hpj : PEqualNP.Outside.L_lib_3305_aux.par H j = false :=
                PEqualNP.Outside.L_lib_3305_aux.bool_eq_false_of_true_ne (hpit ▸ hne_par)
              exact ⟨⟨j.castSucc, Finset.mem_image_of_mem _
                  (Finset.mem_filter.mpr ⟨hjlive, hrp.1.symm, hpj⟩), hxj⟩,
                ⟨i.castSucc, Finset.mem_image_of_mem _
                  (Finset.mem_filter.mpr ⟨hilive, rfl, hpit⟩), hxi⟩⟩
        have hcl_iff : target x = true ↔
            (x (Fin.last n) = false ∨
              ¬ ∃ i j : Fin n, oddWalk i j ∧ x i.castSucc = true ∧ x j.castSucc = true) := by
          simp only [target, decide_eq_true_eq, closed, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (hnl | hall)
            · exact Or.inl (Bool.eq_false_iff.mpr hnl)
            · right
              rintro ⟨i, j, how, hxi, hxj⟩
              exact hall i j how ⟨hxi, hxj⟩
          · rintro (hxf | hn)
            · left; rw [hxf]; exact Bool.noConfusion
            · right; intro i j how ⟨hxi, hxj⟩; exact hn ⟨i, j, how, hxi, hxj⟩
        by_cases hbval :
            (x (Fin.last n) &&
              bs.any (fun p => p.1.any (fun a => x a) && p.2.any (fun b => x b))) = true
        · rw [hbval]
          simp only [Bool.not_true]
          symm
          rw [Bool.eq_false_iff]
          intro ht
          rw [Bool.and_eq_true] at hbval
          have hex := hany_iff.mp hbval.2
          rcases hcl_iff.mp ht with hxf | hn
          · rw [hbval.1] at hxf; cases hxf
          · exact hn hex
        · have hbf : (x (Fin.last n) &&
              bs.any (fun p => p.1.any (fun a => x a) && p.2.any (fun b => x b))) = false :=
            Bool.eq_false_iff.mpr hbval
          rw [hbf]
          simp only [Bool.not_false]
          symm
          apply hcl_iff.mpr
          by_cases hxlast : x (Fin.last n) = true
          · right
            intro hex
            apply hbval
            rw [Bool.and_eq_true]
            exact ⟨hxlast, hany_iff.mpr hex⟩
          · exact Or.inl (Bool.eq_false_iff.mpr hxlast)

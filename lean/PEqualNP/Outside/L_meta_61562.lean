import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61562_aux

open Classical

abbrev Pair (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

def ok {q n : ℕ} (A : Finset (Pair n)) (w : Fin n → Fin q) : Prop :=
  ∀ e ∈ A, w e.val.1 ≠ w e.val.2

def vital {q n : ℕ} (A : Finset (Pair n)) : Prop :=
  ∀ e ∈ A, ∃ w : Fin n → Fin q, ok (A.erase e) w ∧ w e.val.1 = w e.val.2

def extremal {q n : ℕ} (A : Finset (Pair n)) : Prop :=
  vital (q := q) A ∧ ∀ B : Finset (Pair n), vital (q := q) B → B.card ≤ A.card

def mkPair {n : ℕ} {u v : Fin n} (h : u ≠ v) : Pair n :=
  if hlt : u < v then ⟨(u, v), hlt⟩
  else ⟨(v, u), lt_of_le_of_ne (le_of_not_gt hlt) h.symm⟩

lemma mkPair_symm {n : ℕ} {u v : Fin n} (h : u ≠ v) : mkPair h = mkPair h.symm := by
  unfold mkPair
  by_cases hlt : u < v
  · have hnot : ¬ v < u := not_lt.mpr (le_of_lt hlt)
    simp [hlt, hnot]
  · have hlt' : v < u := lt_of_le_of_ne (le_of_not_gt hlt) h.symm
    simp [hlt, hlt']

lemma mkPair_of_lt {n : ℕ} {u v : Fin n} (hlt : u < v) :
    mkPair (ne_of_lt hlt) = ⟨(u, v), hlt⟩ := by
  unfold mkPair
  simp [hlt]

def adj {n : ℕ} (A : Finset (Pair n)) (u v : Fin n) : Prop :=
  ∃ h : u ≠ v, mkPair h ∈ A

lemma adj_symm {n : ℕ} (A : Finset (Pair n)) {u v : Fin n} (h : adj A u v) : adj A v u := by
  rcases h with ⟨hne, hmem⟩
  refine ⟨hne.symm, ?_⟩
  rwa [← mkPair_symm hne]

lemma adj_irrefl {n : ℕ} (A : Finset (Pair n)) (u : Fin n) : ¬ adj A u u := by
  rintro ⟨hne, _⟩
  exact hne rfl

lemma adj_pair_iff {n : ℕ} (A : Finset (Pair n)) (e : Pair n) :
    adj A e.val.1 e.val.2 ↔ e ∈ A := by
  constructor
  · rintro ⟨hne, hmem⟩
    have hmk : mkPair hne = e := by
      rcases e with ⟨⟨u, v⟩, hlt⟩
      exact mkPair_of_lt hlt
    rwa [hmk] at hmem
  · intro hmem
    refine ⟨ne_of_lt e.property, ?_⟩
    rcases e with ⟨⟨u, v⟩, hlt⟩
    simpa [mkPair_of_lt hlt] using hmem

def turan : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, r => turan m r + (m - m / r)

def balSumSq (m r : ℕ) : ℕ :=
  (m % r) * (m / r + 1) ^ 2 + (r - m % r) * (m / r) ^ 2

lemma two_turan_add_balSumSq (m r : ℕ) (hr : 0 < r) :
    2 * turan m r + balSumSq m r = m ^ 2 := by
  induction m with
  | zero =>
    simp [turan, balSumSq]
  | succ m ih =>
    have hrem_lt : m % r < r := Nat.mod_lt m hr
    have hdiv_le : m / r ≤ m := Nat.div_le_self m r
    have hstep : balSumSq (m + 1) r = balSumSq m r + (2 * (m / r) + 1) := by
      unfold balSumSq
      by_cases hlast : m % r + 1 = r
      · have hdiv1 : (m + 1) / r = m / r + 1 := by
          have h1 : m + 1 = (m / r + 1) * r := by
            have hd := Nat.div_add_mod m r
            nlinarith
          rw [h1, Nat.mul_div_cancel _ hr]
        have hmod1 : (m + 1) % r = 0 := by
          have h1 : m + 1 = (m / r + 1) * r := by
            have hd := Nat.div_add_mod m r
            nlinarith
          rw [h1, Nat.mul_mod_left]
        rw [hdiv1, hmod1]
        have hrsub : r - m % r = 1 := by omega
        rw [hrsub]
        simp only [Nat.sub_zero, zero_mul, zero_add, one_mul]
        zify [le_of_lt hrem_lt] at hlast ⊢
        nlinarith
      · have hlt1 : m % r + 1 < r := by omega
        have hdiv1 : (m + 1) / r = m / r := by
          have h1 : m + 1 = r * (m / r) + (m % r + 1) := by
            have hd := Nat.div_add_mod m r
            omega
          rw [h1, Nat.mul_add_div hr, Nat.div_eq_of_lt hlt1, add_zero]
        have hmod1 : (m + 1) % r = m % r + 1 := by
          have h1 : m + 1 = r * (m / r) + (m % r + 1) := by
            have hd := Nat.div_add_mod m r
            omega
          rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1]
        rw [hdiv1, hmod1]
        have hle1 : m % r + 1 ≤ r := le_of_lt hlt1
        have hle2 : m % r ≤ r := le_of_lt hrem_lt
        zify [hle1, hle2]
        ring
    simp only [turan]
    rw [hstep]
    zify [hdiv_le] at ih ⊢
    linarith

lemma sum_sq_ge_balSumSq {r : ℕ} (hr : 0 < r) (c : Fin r → ℕ) :
    let m := Finset.univ.sum c
    balSumSq m r ≤ Finset.univ.sum (fun i : Fin r => (c i) ^ 2) ∧
    (Finset.univ.sum (fun i : Fin r => (c i) ^ 2) = balSumSq m r ↔
      ∀ i j : Fin r, c i ≤ c j + 1) := by
  intro m
  set s := m / r with hs_def
  set rem := m % r with hrem_def
  have hrem_le : rem ≤ r := le_of_lt (Nat.mod_lt m hr)
  have hm_eq : r * s + rem = m := Nat.div_add_mod m r
  have hterm_nn : ∀ i : Fin r,
      (0 : ℤ) ≤ ((c i : ℤ) - (s : ℤ)) * ((c i : ℤ) - (s : ℤ) - 1) := by
    intro i
    by_cases h : c i ≤ s
    · have h1 : (c i : ℤ) - (s : ℤ) ≤ 0 := by omega
      have h2 : (c i : ℤ) - (s : ℤ) - 1 ≤ 0 := by omega
      exact mul_nonneg_of_nonpos_of_nonpos h1 h2
    · have h1 : 0 ≤ (c i : ℤ) - (s : ℤ) := by omega
      have h2 : 0 ≤ (c i : ℤ) - (s : ℤ) - 1 := by omega
      exact mul_nonneg h1 h2
  have hsum_ident :
      Finset.univ.sum (fun i : Fin r => ((c i : ℤ) - (s : ℤ)) * ((c i : ℤ) - (s : ℤ) - 1)) =
      (Finset.univ.sum (fun i : Fin r => (c i) ^ 2) : ℤ) - (balSumSq m r : ℤ) := by
    have hexp : Finset.univ.sum (fun i : Fin r =>
        ((c i : ℤ) - (s : ℤ)) * ((c i : ℤ) - (s : ℤ) - 1)) =
        Finset.univ.sum (fun i : Fin r => (c i : ℤ) ^ 2) -
        (2 * (s : ℤ) + 1) * Finset.univ.sum (fun i : Fin r => (c i : ℤ)) +
        (r : ℤ) * ((s : ℤ) * ((s : ℤ) + 1)) := by
      calc
        Finset.univ.sum (fun i : Fin r => ((c i : ℤ) - (s : ℤ)) * ((c i : ℤ) - (s : ℤ) - 1))
          = Finset.univ.sum (fun i : Fin r =>
              ((c i : ℤ) ^ 2 - (2 * (s : ℤ) + 1) * (c i : ℤ)) + (s : ℤ) * ((s : ℤ) + 1)) :=
            Finset.sum_congr rfl fun i _ => by ring
        _ = Finset.univ.sum (fun i : Fin r => (c i : ℤ) ^ 2) -
            Finset.univ.sum (fun i : Fin r => (2 * (s : ℤ) + 1) * (c i : ℤ)) +
            Finset.univ.sum (fun _ : Fin r => (s : ℤ) * ((s : ℤ) + 1)) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = Finset.univ.sum (fun i : Fin r => (c i : ℤ) ^ 2) -
            (2 * (s : ℤ) + 1) * Finset.univ.sum (fun i : Fin r => (c i : ℤ)) +
            (r : ℤ) * ((s : ℤ) * ((s : ℤ) + 1)) := by
            rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hexp]
    have hcsum : Finset.univ.sum (fun i : Fin r => (c i : ℤ)) = (m : ℤ) := by
      exact_mod_cast rfl
    have hcsq : Finset.univ.sum (fun i : Fin r => (c i : ℤ) ^ 2) =
        ((Finset.univ.sum (fun i : Fin r => (c i) ^ 2) : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => by push_cast; rfl
    rw [hcsum, hcsq]
    unfold balSumSq
    rw [← hs_def, ← hrem_def]
    zify [hrem_le] at hm_eq ⊢
    nlinarith
  have hsum_nn : (0 : ℤ) ≤
      Finset.univ.sum (fun i : Fin r => ((c i : ℤ) - (s : ℤ)) * ((c i : ℤ) - (s : ℤ) - 1)) :=
    Finset.sum_nonneg fun i _ => hterm_nn i
  have hsum_ident' : Finset.univ.sum (fun i : Fin r => ((c i : ℤ) - (s : ℤ)) * ((c i : ℤ) - (s : ℤ) - 1)) =
      ((Finset.univ.sum (fun i : Fin r => (c i) ^ 2) : ℕ) : ℤ) - (balSumSq m r : ℤ) := by
    rw [hsum_ident, Nat.cast_sum]
    simp only [Nat.cast_pow]
  constructor
  · omega
  · constructor
    · intro heq i j
      have hzero : Finset.univ.sum (fun k : Fin r =>
          ((c k : ℤ) - (s : ℤ)) * ((c k : ℤ) - (s : ℤ) - 1)) = 0 := by
        rw [hsum_ident', heq, sub_self]
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hterm_nn k)).mp hzero
      have hi := mul_eq_zero.mp (hall i (Finset.mem_univ i))
      have hj := mul_eq_zero.mp (hall j (Finset.mem_univ j))
      omega
    · intro hbal
      have hall0 : ∀ i : Fin r, c i = s ∨ c i = s + 1 := by
        intro i
        by_contra hnot
        push Not at hnot
        by_cases hlt : c i < s
        · have hle : ∀ j : Fin r, c j ≤ s := fun j => by
            have := hbal j i; omega
          have hsum_lt : Finset.univ.sum c < r * s := by
            have h1 : Finset.univ.sum c < Finset.univ.sum (fun _ : Fin r => s) :=
              Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
            simpa using h1
          omega
        · have hgt : s + 1 < c i := by omega
          have hge : ∀ j : Fin r, s + 1 ≤ c j := fun j => by
            have := hbal i j; omega
          have hsum_gt : r * (s + 1) < Finset.univ.sum c := by
            have h1 : Finset.univ.sum (fun _ : Fin r => s + 1) < Finset.univ.sum c :=
              Finset.sum_lt_sum (fun j _ => hge j) ⟨i, Finset.mem_univ i, hgt⟩
            simpa using h1
          have hrem_lt : rem < r := Nat.mod_lt m hr
          have hcm : Finset.univ.sum c = m := rfl
          nlinarith
      have hzero : Finset.univ.sum (fun i : Fin r =>
          ((c i : ℤ) - (s : ℤ)) * ((c i : ℤ) - (s : ℤ) - 1)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rcases hall0 i with hi | hi <;> rw [hi] <;> push_cast <;> ring
      rw [hsum_ident'] at hzero
      omega

lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] [DecidablePred (fun x => ¬ p x)] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  · rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

lemma turan_split_le (a b r : ℕ) (hr : 0 < r) :
    turan a r + a * b ≤ turan (a + b) (r + 1) ∧
    (turan a r + a * b = turan (a + b) (r + 1) ↔
      (∀ i j : Fin (r + 1),
        (if i.val = 0 then b else a / r + if i.val - 1 < a % r then 1 else 0) ≤
        (if j.val = 0 then b else a / r + if j.val - 1 < a % r then 1 else 0) + 1)) := by
  let c : Fin (r + 1) → ℕ := fun i =>
    if i.val = 0 then b else a / r + if i.val - 1 < a % r then 1 else 0
  have hsum_c : Finset.univ.sum c = a + b := by
    rw [Fin.sum_univ_succ]
    change c 0 + Finset.univ.sum (fun i : Fin r => c i.succ) = a + b
    have hc0 : c 0 = b := by simp [c]
    rw [hc0]
    have htail : Finset.univ.sum (fun i : Fin r => c i.succ) = a := by
      have h1 : Finset.univ.sum (fun i : Fin r => c i.succ) =
          Finset.univ.sum (fun i : Fin r => a / r + if i.val < a % r then 1 else 0) :=
        Finset.sum_congr rfl fun i _ => by simp [c]
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      have hrem : Finset.univ.sum (fun i : Fin r => if i.val < a % r then 1 else 0) = a % r := by
        rw [Finset.sum_boole, Nat.cast_id]
        have hlt : a % r ≤ r := le_of_lt (Nat.mod_lt a hr)
        have hbi : (Finset.univ.filter (fun i : Fin r => i.val < a % r)).card =
            (Finset.range (a % r)).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_range.mpr hi
          · intro i₁ _ i₂ _ heq; exact Fin.ext heq
          · intro k hk
            have hk' : k < a % r := Finset.mem_range.mp hk
            exact ⟨⟨k, by omega⟩, by simp [hk'], rfl⟩
        rw [hbi, Finset.card_range]
      rw [hrem, Nat.div_add_mod]
    rw [htail]
    omega
  have hsq_c : Finset.univ.sum (fun i : Fin (r + 1) => (c i) ^ 2) = b ^ 2 + balSumSq a r := by
    rw [Fin.sum_univ_succ]
    have hc0 : c 0 = b := by simp [c]
    rw [hc0]
    congr 1
    have h1 : Finset.univ.sum (fun i : Fin r => (c i.succ) ^ 2) =
        (Finset.univ.filter (fun i : Fin r => i.val < a % r)).sum (fun _ => (a / r + 1) ^ 2) +
        (Finset.univ.filter (fun i : Fin r => ¬ i.val < a % r)).sum (fun _ => (a / r) ^ 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin r)))
        (p := fun i => i.val < a % r) (f := fun i => (c i.succ) ^ 2)]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hlt : i.val < a % r := (Finset.mem_filter.mp hi).2
        simp [c, hlt]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hlt : ¬ i.val < a % r := (Finset.mem_filter.mp hi).2
        simp [c, hlt]
    rw [h1, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have hrem : (Finset.univ.filter (fun i : Fin r => i.val < a % r)).card = a % r := by
      have hlt : a % r ≤ r := le_of_lt (Nat.mod_lt a hr)
      have hbi : (Finset.univ.filter (fun i : Fin r => i.val < a % r)).card =
          (Finset.range (a % r)).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr hi
        · intro i₁ _ i₂ _ heq; exact Fin.ext heq
        · intro k hk
          have hk' : k < a % r := Finset.mem_range.mp hk
          exact ⟨⟨k, by omega⟩, by simp [hk'], rfl⟩
      rw [hbi, Finset.card_range]
    have hcompl : (Finset.univ.filter (fun i : Fin r => ¬ i.val < a % r)).card = r - a % r := by
      have htot := card_filter_add_not (Finset.univ : Finset (Fin r)) (fun i : Fin r => i.val < a % r)
      rw [Finset.card_univ, Fintype.card_fin, hrem] at htot
      omega
    rw [hrem, hcompl]
    rfl
  have hbal := sum_sq_ge_balSumSq (show 0 < r + 1 by omega) c
  dsimp only at hbal
  rw [hsum_c, hsq_c] at hbal
  have ht1 := two_turan_add_balSumSq a r hr
  have ht2 := two_turan_add_balSumSq (a + b) (r + 1) (by omega)
  have hid : 2 * (turan a r + a * b) + (b ^ 2 + balSumSq a r) = (a + b) ^ 2 := by
    nlinarith
  have hle_bal := hbal.1
  constructor
  · omega
  · rw [← hbal.2]
    omega

noncomputable def edgesIn {n : ℕ} (A : Finset (Pair n)) (S : Finset (Fin n)) : Finset (Pair n) :=
  A.filter (fun e => e.val.1 ∈ S ∧ e.val.2 ∈ S)

noncomputable def degIn {n : ℕ} (A : Finset (Pair n)) (S : Finset (Fin n)) (v : Fin n) : ℕ :=
  (S.filter (fun u => adj A v u)).card

def hasClique {n : ℕ} (A : Finset (Pair n)) (S : Finset (Fin n)) (k : ℕ) : Prop :=
  ∃ K : Finset (Fin n), K ⊆ S ∧ K.card = k ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → adj A u v

lemma edgesIn_univ {n : ℕ} (A : Finset (Pair n)) : edgesIn A Finset.univ = A := by
  ext e
  simp [edgesIn]

lemma edgesIn_le_choose {n : ℕ} (A : Finset (Pair n)) (S : Finset (Fin n)) :
    2 * (edgesIn A S).card ≤ S.card * (S.card - 1) := by
  have h1 : 2 * (edgesIn A S).card = S.sum (fun v => degIn A S v) := by
    have hpair : S.sum (fun v => degIn A S v) =
        ((S ×ˢ S).filter (fun p => adj A p.1 p.2)).card := by
      unfold degIn
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_filter] at hp
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩
      · intro p₁ _ p₂ _ heq
        cases p₁; cases p₂
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        rfl
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product] at hq
        exact ⟨⟨q.1, q.2⟩, by simp [hq], rfl⟩
    rw [hpair]
    have hsplit : ((S ×ˢ S).filter (fun p => adj A p.1 p.2)).card =
        ((S ×ˢ S).filter (fun p => adj A p.1 p.2 ∧ p.1 < p.2)).card +
        ((S ×ˢ S).filter (fun p => adj A p.1 p.2 ∧ p.2 < p.1)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_product]
        constructor
        · rintro ⟨huv, hadj⟩
          have hne : u ≠ v := fun h => by subst h; exact adj_irrefl A u hadj
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨huv, hadj, hlt⟩
          · exact Or.inr ⟨huv, hadj, hgt⟩
        · rintro (⟨huv, hadj, _⟩ | ⟨huv, hadj, _⟩) <;> exact ⟨huv, hadj⟩
      · rw [Finset.disjoint_left]
        intro ⟨u, v⟩ h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact lt_asymm h1.2.2 h2.2.2
    have hlt_eq : ((S ×ˢ S).filter (fun p => adj A p.1 p.2 ∧ p.1 < p.2)).card =
        (edgesIn A S).card := by
      refine Finset.card_bij (fun p hp =>
        (⟨p, (Finset.mem_filter.mp hp).2.2⟩ : Pair n)) ?_ ?_ ?_
      · intro ⟨u, v⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        simp only [edgesIn, Finset.mem_filter]
        exact ⟨(adj_pair_iff A ⟨(u, v), hp.2.2⟩).mp hp.2.1, hp.1.1, hp.1.2⟩
      · intro p₁ _ p₂ _ heq
        exact congrArg Subtype.val heq
      · intro ⟨⟨u, v⟩, hlt⟩ he
        simp only [edgesIn, Finset.mem_filter] at he
        refine ⟨(u, v), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨he.2.1, he.2.2⟩, (adj_pair_iff A ⟨(u, v), hlt⟩).mpr he.1, hlt⟩
    have hgt_eq : ((S ×ˢ S).filter (fun p => adj A p.1 p.2 ∧ p.2 < p.1)).card =
        ((S ×ˢ S).filter (fun p => adj A p.1 p.2 ∧ p.1 < p.2)).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro ⟨u, v⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, adj_symm A hp.2.1, hp.2.2⟩
      · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext heq.2 heq.1
      · intro ⟨u, v⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        refine ⟨(v, u), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hp.1.2, hp.1.1⟩, adj_symm A hp.2.1, hp.2.2⟩
    omega
  rw [h1]
  calc
    S.sum (fun v => degIn A S v)
      ≤ S.sum (fun _ => S.card - 1) := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hsub : S.filter (fun u => adj A v u) ⊆ S.erase v := by
          intro u hu
          simp only [Finset.mem_filter] at hu
          refine Finset.mem_erase.mpr ⟨?_, hu.1⟩
          intro h; subst h; exact adj_irrefl A u hu.2
        calc
          degIn A S v ≤ (S.erase v).card := Finset.card_le_card hsub
          _ = S.card - 1 := Finset.card_erase_of_mem hv
    _ = S.card * (S.card - 1) := by simp [smul_eq_mul]

lemma edgesIn_partition_sum {n : ℕ} (A : Finset (Pair n)) (S N : Finset (Fin n)) (hNS : N ⊆ S) :
    let I := S \ N
    (edgesIn A S).card + (edgesIn A I).card = (edgesIn A N).card + I.sum (fun u => degIn A S u) := by
  intro I
  have h1 : I.sum (fun u => degIn A S u) =
      I.sum (fun u => degIn A N u) + I.sum (fun u => degIn A I u) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold degIn
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_union, I, Finset.mem_sdiff]
      constructor
      · intro ⟨hvS, hadj⟩
        by_cases hvN : v ∈ N
        · exact Or.inl ⟨hvN, hadj⟩
        · exact Or.inr ⟨⟨hvS, hvN⟩, hadj⟩
      · rintro (⟨hvN, hadj⟩ | ⟨⟨hvS, _⟩, hadj⟩)
        · exact ⟨hNS hvN, hadj⟩
        · exact ⟨hvS, hadj⟩
    · rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [Finset.mem_filter, I, Finset.mem_sdiff] at h1 h2
      exact h2.1.2 h1.1
  have h2 : I.sum (fun u => degIn A I u) = 2 * (edgesIn A I).card := by
    have hpair : I.sum (fun v => degIn A I v) =
        ((I ×ˢ I).filter (fun p => adj A p.1 p.2)).card := by
      unfold degIn
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_filter] at hp
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩
      · intro p₁ _ p₂ _ heq
        cases p₁; cases p₂
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩; rfl
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product] at hq
        exact ⟨⟨q.1, q.2⟩, by simp [hq], rfl⟩
    rw [hpair]
    have hsplit : ((I ×ˢ I).filter (fun p => adj A p.1 p.2)).card =
        ((I ×ˢ I).filter (fun p => adj A p.1 p.2 ∧ p.1 < p.2)).card +
        ((I ×ˢ I).filter (fun p => adj A p.1 p.2 ∧ p.2 < p.1)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_product]
        constructor
        · rintro ⟨huv, hadj⟩
          have hne : u ≠ v := fun h => by subst h; exact adj_irrefl A u hadj
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨huv, hadj, hlt⟩
          · exact Or.inr ⟨huv, hadj, hgt⟩
        · rintro (⟨huv, hadj, _⟩ | ⟨huv, hadj, _⟩) <;> exact ⟨huv, hadj⟩
      · rw [Finset.disjoint_left]
        intro ⟨u, v⟩ ha hb
        simp only [Finset.mem_filter] at ha hb
        exact lt_asymm ha.2.2 hb.2.2
    have hlt_eq : ((I ×ˢ I).filter (fun p => adj A p.1 p.2 ∧ p.1 < p.2)).card =
        (edgesIn A I).card := by
      refine Finset.card_bij (fun p hp => (⟨p, (Finset.mem_filter.mp hp).2.2⟩ : Pair n)) ?_ ?_ ?_
      · intro ⟨u, v⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        simp only [edgesIn, Finset.mem_filter]
        exact ⟨(adj_pair_iff A ⟨(u, v), hp.2.2⟩).mp hp.2.1, hp.1.1, hp.1.2⟩
      · intro p₁ _ p₂ _ heq; exact congrArg Subtype.val heq
      · intro ⟨⟨u, v⟩, hlt⟩ he
        simp only [edgesIn, Finset.mem_filter] at he
        refine ⟨(u, v), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨he.2.1, he.2.2⟩, (adj_pair_iff A ⟨(u, v), hlt⟩).mpr he.1, hlt⟩
    have hgt_eq : ((I ×ˢ I).filter (fun p => adj A p.1 p.2 ∧ p.2 < p.1)).card =
        ((I ×ˢ I).filter (fun p => adj A p.1 p.2 ∧ p.1 < p.2)).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro ⟨u, v⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, adj_symm A hp.2.1, hp.2.2⟩
      · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1
      · intro ⟨u, v⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        refine ⟨(v, u), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hp.1.2, hp.1.1⟩, adj_symm A hp.2.1, hp.2.2⟩
    omega
  have hcross : I.sum (fun u => degIn A N u) + (edgesIn A N).card + (edgesIn A I).card =
      (edgesIn A S).card := by
    have hsplitE : (edgesIn A S).card =
        (edgesIn A N).card + (edgesIn A I).card +
        ((edgesIn A S).filter (fun e =>
          (e.val.1 ∈ I ∧ e.val.2 ∈ N) ∨ (e.val.1 ∈ N ∧ e.val.2 ∈ I))).card := by
      have hsubN : edgesIn A N ⊆ edgesIn A S := by
        intro e he; simp only [edgesIn, Finset.mem_filter] at he ⊢
        exact ⟨he.1, hNS he.2.1, hNS he.2.2⟩
      have hsubI : edgesIn A I ⊆ edgesIn A S := by
        intro e he; simp only [edgesIn, Finset.mem_filter, I, Finset.mem_sdiff] at he ⊢
        exact ⟨he.1, he.2.1.1, he.2.2.1⟩
      have hdNI : Disjoint (edgesIn A N) (edgesIn A I) := by
        rw [Finset.disjoint_left]
        intro e hN hI
        simp only [edgesIn, Finset.mem_filter, I, Finset.mem_sdiff] at hN hI
        exact hI.2.1.2 hN.2.1
      have hdC : Disjoint (edgesIn A N ∪ edgesIn A I)
          ((edgesIn A S).filter (fun e =>
            (e.val.1 ∈ I ∧ e.val.2 ∈ N) ∨ (e.val.1 ∈ N ∧ e.val.2 ∈ I))) := by
        rw [Finset.disjoint_left]
        intro e hNI hC
        simp only [Finset.mem_union, edgesIn, Finset.mem_filter, I, Finset.mem_sdiff] at hNI hC
        rcases hNI with ⟨_, h1, h2⟩ | ⟨_, ⟨_, h1⟩, ⟨_, h2⟩⟩
        · rcases hC.2 with ⟨⟨_, hn⟩, _⟩ | ⟨_, ⟨_, hn⟩⟩
          · exact hn h1
          · exact hn h2
        · rcases hC.2 with ⟨_, h2'⟩ | ⟨h1', _⟩
          · exact h2 h2'
          · exact h1 h1'
      rw [← Finset.card_union_of_disjoint hdNI, ← Finset.card_union_of_disjoint hdC]
      congr 1
      ext e
      simp only [Finset.mem_union, edgesIn, Finset.mem_filter, I, Finset.mem_sdiff]
      constructor
      · intro ⟨heA, h1S, h2S⟩
        by_cases h1N : e.val.1 ∈ N <;> by_cases h2N : e.val.2 ∈ N
        · exact Or.inl (Or.inl ⟨heA, h1N, h2N⟩)
        · exact Or.inr ⟨⟨heA, h1S, h2S⟩, Or.inr ⟨h1N, h2S, h2N⟩⟩
        · exact Or.inr ⟨⟨heA, h1S, h2S⟩, Or.inl ⟨⟨h1S, h1N⟩, h2N⟩⟩
        · exact Or.inl (Or.inr ⟨heA, ⟨h1S, h1N⟩, ⟨h2S, h2N⟩⟩)
      · rintro ((⟨heA, h1N, h2N⟩ | ⟨heA, ⟨h1S, _⟩, ⟨h2S, _⟩⟩) | ⟨⟨heA, h1S, h2S⟩, _⟩)
        · exact ⟨heA, hNS h1N, hNS h2N⟩
        · exact ⟨heA, h1S, h2S⟩
        · exact ⟨heA, h1S, h2S⟩
    have hbi : I.sum (fun u => degIn A N u) =
        ((edgesIn A S).filter (fun e =>
          (e.val.1 ∈ I ∧ e.val.2 ∈ N) ∨ (e.val.1 ∈ N ∧ e.val.2 ∈ I))).card := by
      unfold degIn
      rw [← Finset.card_sigma]
      refine Finset.card_bij
        (fun (p : (u : Fin n) × Fin n) hp =>
          mkPair (u := p.1) (v := p.2) (by
            intro h
            simp only [Finset.mem_sigma, Finset.mem_filter, I, Finset.mem_sdiff] at hp
            exact hp.1.2 (h ▸ hp.2.1))) ?_ ?_ ?_
      · intro ⟨u, v⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_filter] at hp
        have hne : u ≠ v := fun h => by
          subst h
          have hI : u ∈ S ∧ u ∉ N := Finset.mem_sdiff.mp hp.1
          exact hI.2 hp.2.1
        have hmem : mkPair hne ∈ A := by
          rcases hp.2.2 with ⟨hne', hm⟩
          simpa using hm
        have hS1 : u ∈ S := (Finset.mem_sdiff.mp hp.1).1
        have hS2 : v ∈ S := hNS hp.2.1
        simp only [Finset.mem_filter, edgesIn]
        by_cases hlt : u < v
        · simp only [mkPair, hlt, dite_true] at hmem ⊢
          exact ⟨⟨hmem, hS1, hS2⟩, Or.inl ⟨hp.1, hp.2.1⟩⟩
        · simp only [mkPair, hlt, dite_false] at hmem ⊢
          exact ⟨⟨hmem, hS2, hS1⟩, Or.inr ⟨hp.2.1, hp.1⟩⟩
      · intro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
        simp only [Finset.mem_sigma, Finset.mem_filter] at hp₁ hp₂
        have hval := congrArg Subtype.val heq
        by_cases h1 : u₁ < v₁ <;> by_cases h2 : u₂ < v₂
        · simp only [mkPair, h1, h2, dite_true, Prod.mk.injEq] at hval
          rcases hval with ⟨rfl, rfl⟩; rfl
        · simp only [mkPair, h1, h2, dite_true, dite_false, Prod.mk.injEq] at hval
          rcases hval with ⟨rfl, rfl⟩
          exact absurd hp₂.2.1 (Finset.mem_sdiff.mp hp₁.1).2
        · simp only [mkPair, h1, h2, dite_true, dite_false, Prod.mk.injEq] at hval
          rcases hval with ⟨rfl, rfl⟩
          exact absurd hp₁.2.1 (Finset.mem_sdiff.mp hp₂.1).2
        · simp only [mkPair, h1, h2, dite_false, Prod.mk.injEq] at hval
          rcases hval with ⟨rfl, rfl⟩; rfl
      · intro ⟨⟨u, v⟩, hlt⟩ he
        simp only [Finset.mem_filter, edgesIn] at he
        rcases he.2 with ⟨huI, hvN⟩ | ⟨huN, hvI⟩
        · refine ⟨⟨u, v⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_filter]
            exact ⟨huI, hvN, (adj_pair_iff A ⟨(u, v), hlt⟩).mpr he.1.1⟩
          · exact mkPair_of_lt hlt
        · refine ⟨⟨v, u⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_filter]
            exact ⟨hvI, huN, adj_symm A ((adj_pair_iff A ⟨(u, v), hlt⟩).mpr he.1.1)⟩
          · have hnot : ¬ v < u := not_lt.mpr (le_of_lt hlt)
            unfold mkPair
            simp [hnot]
    omega
  omega

lemma turan_theorem {n : ℕ} (A : Finset (Pair n)) :
    ∀ r : ℕ, 1 ≤ r → ∀ S : Finset (Fin n),
      ¬ hasClique A S (r + 1) →
      (edgesIn A S).card ≤ turan S.card r ∧
      ((edgesIn A S).card = turan S.card r →
        ∃ part : Fin n → Fin r,
          (∀ u ∈ S, ∀ v ∈ S, u ≠ v → (adj A u v ↔ part u ≠ part v)) ∧
          ∀ i j : Fin r, (S.filter (fun v => part v = i)).card ≤
            (S.filter (fun v => part v = j)).card + 1) := by
  intro r
  induction r with
  | zero => intro hr; omega
  | succ r ih =>
    intro _ S hno
    by_cases hr0 : r = 0
    · subst hr0
      have hempty : edgesIn A S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        simp only [edgesIn, Finset.mem_filter] at he
        apply hno
        refine ⟨{e.val.1, e.val.2}, ?_, Finset.card_pair (ne_of_lt e.property), ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact he.2.1
          · exact he.2.2
        · intro u hu v hv hne
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact absurd rfl hne
          · exact (adj_pair_iff A e).mpr he.1
          · exact adj_symm A ((adj_pair_iff A e).mpr he.1)
          · exact absurd rfl hne
      have ht1 : ∀ m, turan m 1 = 0 := by
        intro m; induction m with | zero => rfl | succ m ihm => simp [turan, ihm]
      rw [hempty, Finset.card_empty, ht1]
      refine ⟨le_rfl, fun _ => ⟨fun _ => 0, fun u hu v hv hne => ?_, fun i j => ?_⟩⟩
      · constructor
        · intro hadj
          exfalso
          apply hno
          refine ⟨{u, v}, ?_, Finset.card_pair hne, ?_⟩
          · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          · intro a ha b hb hab
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact absurd rfl hab
            · exact hadj
            · exact adj_symm A hadj
            · exact absurd rfl hab
        · intro h; exact absurd rfl h
      · fin_cases i; fin_cases j; omega
    · have hrpos : 1 ≤ r := by omega
      by_cases hSe : S = ∅
      · subst hSe
        simp only [edgesIn, Finset.notMem_empty, and_self, Finset.filter_false,
          Finset.card_empty, turan]
        exact ⟨le_rfl, fun _ => ⟨fun _ => 0, fun _ hu => False.elim hu,
          fun _ _ => by simp⟩⟩
      · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
        obtain ⟨v₀, hv₀S, hv₀max⟩ := Finset.exists_max_image S (degIn A S) hSne
        let N := S.filter (fun u => adj A v₀ u)
        let I := S \ N
        have hNS : N ⊆ S := Finset.filter_subset _ _
        have hΔ : N.card = degIn A S v₀ := rfl
        have hIcard : I.card = S.card - N.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNS]
        have hNleS : N.card ≤ S.card := Finset.card_le_card hNS
        have hnoN : ¬ hasClique A N (r + 1) := by
          rintro ⟨K, hKN, hKcard, hKclq⟩
          have hv₀notK : v₀ ∉ K := fun h => adj_irrefl A v₀ (Finset.mem_filter.mp (hKN h)).2
          apply hno
          refine ⟨insert v₀ K, ?_, ?_, ?_⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxK
            · exact hv₀S
            · exact hNS (hKN hxK)
          · rw [Finset.card_insert_of_notMem hv₀notK, hKcard]
          · intro u hu v hv hne
            rcases Finset.mem_insert.mp hu with rfl | huK <;>
              rcases Finset.mem_insert.mp hv with rfl | hvK
            · exact absurd rfl hne
            · exact (Finset.mem_filter.mp (hKN hvK)).2
            · exact adj_symm A (Finset.mem_filter.mp (hKN huK)).2
            · exact hKclq u huK v hvK hne
        have hIH := ih hrpos N hnoN
        have hpart := edgesIn_partition_sum A S N hNS
        dsimp only at hpart
        change (edgesIn A S).card + (edgesIn A I).card = (edgesIn A N).card + I.sum (fun u => degIn A S u) at hpart
        have hdeg_sum : I.sum (fun u => degIn A S u) ≤ I.card * N.card := by
          calc
            I.sum (fun u => degIn A S u) ≤ I.sum (fun _ => degIn A S v₀) :=
              Finset.sum_le_sum fun u hu => hv₀max u (Finset.mem_sdiff.mp hu).1
            _ = I.card * N.card := by simp [hΔ, smul_eq_mul]
        have hsplit_t := turan_split_le N.card I.card r (by omega)
        have hNI_sum : N.card + I.card = S.card := by omega
        rw [hNI_sum] at hsplit_t
        have hle_all : (edgesIn A S).card ≤ turan S.card (r + 1) := by
          have h1 : (edgesIn A S).card ≤ (edgesIn A N).card + I.sum (fun u => degIn A S u) := by
            omega
          have h2 : (edgesIn A N).card ≤ turan N.card r := hIH.1
          have h3 : turan N.card r + N.card * I.card ≤ turan S.card (r + 1) := hsplit_t.1
          have hmul : I.card * N.card = N.card * I.card := Nat.mul_comm _ _
          omega
        refine ⟨hle_all, fun heq => ?_⟩
        have hI_empty : (edgesIn A I).card = 0 := by
          have h2 := hIH.1
          have h3 := hsplit_t.1
          have hmul : I.card * N.card = N.card * I.card := Nat.mul_comm _ _
          omega
        have hN_eq : (edgesIn A N).card = turan N.card r := by
          have h2 := hIH.1
          have h3 := hsplit_t.1
          have hmul : I.card * N.card = N.card * I.card := Nat.mul_comm _ _
          omega
        have hdeg_eq : I.sum (fun u => degIn A S u) = I.card * N.card := by
          have h2 := hIH.1
          have h3 := hsplit_t.1
          have hmul : I.card * N.card = N.card * I.card := Nat.mul_comm _ _
          omega
        have ht_eq : turan N.card r + N.card * I.card = turan S.card (r + 1) := by
          have h2 := hIH.1
          have h3 := hsplit_t.1
          have hmul : I.card * N.card = N.card * I.card := Nat.mul_comm _ _
          omega
        have hI_indep : ∀ u ∈ I, ∀ v ∈ I, ¬ adj A u v := by
          intro u hu v hv hadj
          rcases hadj with ⟨hne, hmem⟩
          have hmemI : mkPair hne ∈ edgesIn A I := by
            simp only [edgesIn, Finset.mem_filter]
            refine ⟨hmem, ?_, ?_⟩
            · by_cases hlt : u < v <;> simp [mkPair, hlt, hu, hv]
            · by_cases hlt : u < v <;> simp [mkPair, hlt, hu, hv]
          have hpos : 0 < (edgesIn A I).card := Finset.card_pos.mpr ⟨_, hmemI⟩
          omega
        have hI_deg : ∀ u ∈ I, degIn A S u = N.card := by
          intro u hu
          by_contra hne
          have hle : ∀ w ∈ I, degIn A S w ≤ N.card := fun w hw =>
            hv₀max w (Finset.mem_sdiff.mp hw).1
          have hlt : degIn A S u < N.card := lt_of_le_of_ne (hle u hu) hne
          have hsum_lt : I.sum (fun w => degIn A S w) < I.sum (fun _ => N.card) :=
            Finset.sum_lt_sum hle ⟨u, hu, hlt⟩
          simp only [Finset.sum_const, smul_eq_mul] at hsum_lt
          omega
        have hIN_complete : ∀ u ∈ I, ∀ v ∈ N, adj A u v := by
          intro u hu v hv
          have hsub : S.filter (fun w => adj A u w) ⊆ N := by
            intro w hw
            simp only [Finset.mem_filter] at hw
            by_contra hwN
            exact hI_indep u hu w (Finset.mem_sdiff.mpr ⟨hw.1, hwN⟩) hw.2
          have hcard_eq : (S.filter (fun w => adj A u w)).card = N.card := hI_deg u hu
          have hfeq : S.filter (fun w => adj A u w) = N :=
            Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
          rw [← hfeq] at hv
          exact (Finset.mem_filter.mp hv).2
        obtain ⟨partN, hpartN_adj, hpartN_bal⟩ := hIH.2 hN_eq
        let part : Fin n → Fin (r + 1) := fun v =>
          if v ∈ I then 0 else (partN v).succ
        refine ⟨part, ?_, ?_⟩
        · intro u huS v hvS hne
          by_cases huI : u ∈ I <;> by_cases hvI : v ∈ I
          · simp only [part, huI, hvI, ite_true, ne_eq, not_true_eq_false, iff_false]
            exact hI_indep u huI v hvI
          · have hvN : v ∈ N := by
              by_contra h; exact hvI (Finset.mem_sdiff.mpr ⟨hvS, h⟩)
            simp only [part, huI, hvI, ite_true, ite_false]
            exact ⟨fun _ => (Fin.succ_ne_zero _).symm, fun _ => hIN_complete u huI v hvN⟩
          · have huN : u ∈ N := by
              by_contra h; exact huI (Finset.mem_sdiff.mpr ⟨huS, h⟩)
            simp only [part, huI, hvI, ite_true, ite_false]
            exact ⟨fun _ => Fin.succ_ne_zero _, fun _ => adj_symm A (hIN_complete v hvI u huN)⟩
          · have huN : u ∈ N := by
              by_contra h; exact huI (Finset.mem_sdiff.mpr ⟨huS, h⟩)
            have hvN : v ∈ N := by
              by_contra h; exact hvI (Finset.mem_sdiff.mpr ⟨hvS, h⟩)
            simp only [part, huI, hvI, ite_false, ne_eq, Fin.succ_inj]
            exact hpartN_adj u huN v hvN hne
        · have hbal_c := hsplit_t.2.mp ht_eq
          have hpart_I : S.filter (fun v => part v = 0) = I := by
            ext v
            simp only [Finset.mem_filter, part, I, Finset.mem_sdiff]
            constructor
            · rintro ⟨hvS, hp0⟩
              by_cases hvN : v ∈ N
              · simp only [hvN, not_true_eq_false, and_false, ite_false] at hp0
                exact absurd hp0 (Fin.succ_ne_zero _)
              · exact ⟨hvS, hvN⟩
            · rintro ⟨hvS, hvN⟩
              exact ⟨hvS, by simp [hvS, hvN]⟩
          have hpart_succ : ∀ j : Fin r,
              S.filter (fun v => part v = j.succ) = N.filter (fun v => partN v = j) := by
            intro j
            ext v
            simp only [Finset.mem_filter, part]
            constructor
            · rintro ⟨hvS, hpj⟩
              by_cases hvI : v ∈ I
              · simp only [hvI, ite_true] at hpj
                exact absurd hpj (Fin.succ_ne_zero _).symm
              · simp only [hvI, ite_false, Fin.succ_inj] at hpj
                have hvN : v ∈ N := by
                  by_contra h; exact hvI (Finset.mem_sdiff.mpr ⟨hvS, h⟩)
                exact ⟨hvN, hpj⟩
            · rintro ⟨hvN, hpj⟩
              have hvI : v ∉ I := fun h => (Finset.mem_sdiff.mp h).2 hvN
              simp [hNS hvN, hvI, hpj]
          have hN_sizes : ∀ j : Fin r,
              (N.filter (fun v => partN v = j)).card = N.card / r ∨
              (N.filter (fun v => partN v = j)).card = N.card / r + 1 := by
            intro j
            let cN : Fin r → ℕ := fun k => (N.filter (fun v => partN v = k)).card
            have hsum_cN : Finset.univ.sum cN = N.card := by
              rw [← Finset.card_biUnion]
              · congr 1; ext v; simp [Finset.mem_biUnion]
              · intro a _ b _ hab
                change Disjoint _ _
                rw [Finset.disjoint_left]
                intro v ha hb
                simp only [Finset.mem_filter] at ha hb
                exact hab (ha.2.symm.trans hb.2)
            have hdiv := Nat.div_add_mod N.card r
            have hrem_lt : N.card % r < r := Nat.mod_lt N.card (by omega)
            change cN j = N.card / r ∨ cN j = N.card / r + 1
            by_contra hnot
            push Not at hnot
            by_cases hlt : cN j < N.card / r
            · have hle : ∀ k : Fin r, cN k ≤ N.card / r := fun k => by
                have : cN k ≤ cN j + 1 := hpartN_bal k j; omega
              have hslt : Finset.univ.sum cN < Finset.univ.sum (fun _ : Fin r => N.card / r) :=
                Finset.sum_lt_sum (fun k _ => hle k) ⟨j, Finset.mem_univ j, hlt⟩
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hslt
              omega
            · have hgt : N.card / r + 1 < cN j := by omega
              have hge : ∀ k : Fin r, N.card / r + 1 ≤ cN k := fun k => by
                have : cN j ≤ cN k + 1 := hpartN_bal j k; omega
              have hsgt : Finset.univ.sum (fun _ : Fin r => N.card / r + 1) < Finset.univ.sum cN :=
                Finset.sum_lt_sum (fun k _ => hge k) ⟨j, Finset.mem_univ j, hgt⟩
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsgt
              nlinarith
          have hI_vs_N : ∀ j : Fin r,
              I.card ≤ (N.filter (fun v => partN v = j)).card + 1 ∧
              (N.filter (fun v => partN v = j)).card ≤ I.card + 1 := by
            intro j
            have h0_le : ∀ k : Fin r, I.card ≤ N.card / r + (if k.val < N.card % r then 1 else 0) + 1 :=
              fun k => by
                have := hbal_c 0 k.succ
                simpa using this
            have hk_le : ∀ k : Fin r, N.card / r + (if k.val < N.card % r then 1 else 0) ≤ I.card + 1 :=
              fun k => by
                have := hbal_c k.succ 0
                simpa using this
            have hrem_lt : N.card % r < r := Nat.mod_lt N.card (by omega)
            by_cases hrem0 : N.card % r = 0
            · have hNj : (N.filter (fun v => partN v = j)).card = N.card / r := by
                have hcN_sum : Finset.univ.sum (fun k : Fin r => (N.filter (fun v => partN v = k)).card) = N.card := by
                  rw [← Finset.card_biUnion]
                  · congr 1; ext v; simp [Finset.mem_biUnion]
                  · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]; intro v ha hb
                    simp only [Finset.mem_filter] at ha hb; exact hab (ha.2.symm.trans hb.2)
                rcases hN_sizes j with h | h
                · exact h
                · exfalso
                  have hge : ∀ k : Fin r, N.card / r ≤ (N.filter (fun v => partN v = k)).card := fun k => by
                    rcases hN_sizes k with hk | hk <;> omega
                  have hgt : Finset.univ.sum (fun _ : Fin r => N.card / r) <
                      Finset.univ.sum (fun k : Fin r => (N.filter (fun v => partN v = k)).card) :=
                    Finset.sum_lt_sum (fun k _ => hge k) ⟨j, Finset.mem_univ j, by omega⟩
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hgt
                  have hdiv := Nat.div_add_mod N.card r
                  omega
              have h1 := h0_le ⟨0, by omega⟩
              have h2 := hk_le ⟨0, by omega⟩
              simp [hrem0] at h1 h2
              omega
            · have h1 := h0_le ⟨N.card % r, hrem_lt⟩
              have h2 := hk_le ⟨0, by omega⟩
              have hpos_rem : 0 < N.card % r := Nat.pos_of_ne_zero hrem0
              simp only [lt_self_iff_false, ite_false, add_zero, hpos_rem, ite_true] at h1 h2
              rcases hN_sizes j with hj | hj <;> omega
          intro i j
          refine Fin.cases ?_ (fun i' => ?_) i
          · refine Fin.cases ?_ (fun j' => ?_) j
            · omega
            · rw [hpart_I, hpart_succ j']
              exact (hI_vs_N j').1
          · refine Fin.cases ?_ (fun j' => ?_) j
            · rw [hpart_I, hpart_succ i']
              exact (hI_vs_N i').2
            · rw [hpart_succ i', hpart_succ j']
              exact hpartN_bal i' j'

lemma balanced_vital {q n : ℕ} (hq : 2 ≤ q) (A : Finset (Pair n))
    (part : Fin n → Fin (q - 1))
    (hA : ∀ e : Pair n, e ∈ A ↔ part e.val.1 ≠ part e.val.2) :
    vital (q := q) A := by
  intro e he
  let spare : Fin q := ⟨q - 1, by omega⟩
  let w : Fin n → Fin q := fun v =>
    if v = e.val.1 ∨ v = e.val.2 then spare else ⟨(part v).val, by omega⟩
  refine ⟨w, ?_, ?_⟩
  · intro e' he'
    have hne : e' ≠ e := (Finset.mem_erase.mp he').1
    have he'A : e' ∈ A := (Finset.mem_erase.mp he').2
    have hpart_ne : part e'.val.1 ≠ part e'.val.2 := (hA e').mp he'A
    by_cases h1 : e'.val.1 = e.val.1 ∨ e'.val.1 = e.val.2 <;>
      by_cases h2 : e'.val.2 = e.val.1 ∨ e'.val.2 = e.val.2
    · exfalso
      apply hne
      apply Subtype.ext
      have hlt := e.property
      have hlt' := e'.property
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · rw [h1a, h2a] at hlt'; exact absurd hlt' (lt_irrefl _)
      · exact Prod.ext h1a h2b
      · rw [h1b, h2a] at hlt'; exact absurd hlt (lt_asymm hlt')
      · rw [h1b, h2b] at hlt'; exact absurd hlt' (lt_irrefl _)
    · simp only [w, h1, h2, ite_true, ite_false]
      intro heq
      have hval := congrArg Fin.val heq
      have hlt := (part e'.val.2).isLt
      simp [spare] at hval
      omega
    · simp only [w, h1, h2, ite_true, ite_false]
      intro heq
      have hval := congrArg Fin.val heq
      have hlt := (part e'.val.1).isLt
      simp [spare] at hval
      omega
    · simp only [w, h1, h2, ite_false]
      intro heq
      have hval := congrArg Fin.val heq
      exact hpart_ne (Fin.ext hval)
  · simp [w]

lemma balanced_card_eq_turan {q n : ℕ} (hq : 2 ≤ q) (A : Finset (Pair n))
    (part : Fin n → Fin (q - 1))
    (hA : ∀ e : Pair n, e ∈ A ↔ part e.val.1 ≠ part e.val.2)
    (hbal : ∀ i j : Fin (q - 1),
      ((Finset.univ : Finset (Fin n)).filter (fun v => part v = i)).card ≤
      ((Finset.univ : Finset (Fin n)).filter (fun v => part v = j)).card + 1) :
    A.card = turan n (q - 1) := by
  let c : Fin (q - 1) → ℕ := fun i =>
    ((Finset.univ : Finset (Fin n)).filter (fun v => part v = i)).card
  have hsum_c : Finset.univ.sum c = n := by
    rw [← Finset.card_biUnion]
    · have hun : Finset.univ.biUnion (fun i : Fin (q - 1) =>
          (Finset.univ : Finset (Fin n)).filter (fun v => part v = i)) = Finset.univ := by
        ext v; simp
      rw [hun, Finset.card_univ, Fintype.card_fin]
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v ha hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hab (ha.symm.trans hb)
  have h2A : 2 * A.card + Finset.univ.sum (fun i : Fin (q - 1) => (c i) ^ 2) = n ^ 2 := by
    have hsq : n ^ 2 = ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p => part p.1 ≠ part p.2)).card +
        ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p => part p.1 = part p.2)).card := by
      have htot := card_filter_add_not (Finset.univ : Finset (Fin n × Fin n)) (fun p => part p.1 ≠ part p.2)
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
      have heq_f : ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => ¬ part p.1 ≠ part p.2)).card =
          ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => part p.1 = part p.2)).card := by
        apply congrArg Finset.card; ext p; simp
      rw [sq, ← heq_f]
      exact htot.symm
    have hsame : ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p => part p.1 = part p.2)).card =
        Finset.univ.sum (fun i : Fin (q - 1) => (c i) ^ 2) := by
      have hbi : ((Finset.univ : Finset (Fin n × Fin n)).filter
          (fun p => part p.1 = part p.2)) =
          Finset.univ.biUnion (fun i : Fin (q - 1) =>
            ((Finset.univ : Finset (Fin n)).filter (fun v => part v = i)) ×ˢ
            ((Finset.univ : Finset (Fin n)).filter (fun v => part v = i))) := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_product]
        constructor
        · intro h; exact ⟨part u, rfl, h.symm⟩
        · rintro ⟨i, hi1, hi2⟩; exact hi1.trans hi2.symm
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => by rw [Finset.card_product, sq]
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ⟨u, v⟩ ha hb
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact hab (ha.1.symm.trans hb.1)
    have hdiff : ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p => part p.1 ≠ part p.2)).card = 2 * A.card := by
      have hsplit : ((Finset.univ : Finset (Fin n × Fin n)).filter
          (fun p => part p.1 ≠ part p.2)).card =
          ((Finset.univ : Finset (Fin n × Fin n)).filter
            (fun p => part p.1 ≠ part p.2 ∧ p.1 < p.2)).card +
          ((Finset.univ : Finset (Fin n × Fin n)).filter
            (fun p => part p.1 ≠ part p.2 ∧ p.2 < p.1)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext ⟨u, v⟩
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
          constructor
          · intro hne
            have huv : u ≠ v := fun h => hne (congrArg part h)
            rcases lt_or_gt_of_ne huv with hlt | hgt
            · exact Or.inl ⟨hne, hlt⟩
            · exact Or.inr ⟨hne, hgt⟩
          · rintro (⟨hne, _⟩ | ⟨hne, _⟩) <;> exact hne
        · rw [Finset.disjoint_left]
          intro ⟨u, v⟩ ha hb
          simp only [Finset.mem_filter] at ha hb
          exact lt_asymm ha.2.2 hb.2.2
      have hlt_eq : ((Finset.univ : Finset (Fin n × Fin n)).filter
          (fun p => part p.1 ≠ part p.2 ∧ p.1 < p.2)).card = A.card := by
        refine Finset.card_bij (fun p hp => (⟨p, (Finset.mem_filter.mp hp).2.2⟩ : Pair n)) ?_ ?_ ?_
        · intro ⟨u, v⟩ hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact (hA ⟨(u, v), hp.2⟩).mpr hp.1
        · intro p₁ _ p₂ _ heq; exact congrArg Subtype.val heq
        · intro ⟨⟨u, v⟩, hlt⟩ he
          refine ⟨(u, v), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(hA ⟨(u, v), hlt⟩).mp he, hlt⟩
      have hgt_eq : ((Finset.univ : Finset (Fin n × Fin n)).filter
          (fun p => part p.1 ≠ part p.2 ∧ p.2 < p.1)).card =
          ((Finset.univ : Finset (Fin n × Fin n)).filter
            (fun p => part p.1 ≠ part p.2 ∧ p.1 < p.2)).card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro ⟨u, v⟩ hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨hp.1.symm, hp.2⟩
        · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
          simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1
        · intro ⟨u, v⟩ hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ⟨(v, u), by simp [hp.1.symm, hp.2], rfl⟩
      omega
    omega
  have hsq_eq := (sum_sq_ge_balSumSq (by omega : 0 < q - 1) c).2.mpr hbal
  rw [hsum_c] at hsq_eq
  have ht := two_turan_add_balSumSq n (q - 1) (by omega)
  omega

lemma exists_balanced {q n : ℕ} (hq : 2 ≤ q) :
    ∃ A : Finset (Pair n), vital (q := q) A ∧ A.card = turan n (q - 1) := by
  let part : Fin n → Fin (q - 1) := fun v => ⟨v.val % (q - 1), Nat.mod_lt v.val (by omega)⟩
  let A : Finset (Pair n) := Finset.univ.filter (fun e => part e.val.1 ≠ part e.val.2)
  have hA : ∀ e : Pair n, e ∈ A ↔ part e.val.1 ≠ part e.val.2 := fun e => by simp [A]
  have hbal : ∀ i j : Fin (q - 1),
      ((Finset.univ : Finset (Fin n)).filter (fun v => part v = i)).card ≤
      ((Finset.univ : Finset (Fin n)).filter (fun v => part v = j)).card + 1 := by
    have hcard_i : ∀ i : Fin (q - 1),
        ((Finset.univ : Finset (Fin n)).filter (fun v => part v = i)).card =
        n / (q - 1) + if i.val < n % (q - 1) then 1 else 0 := by
      intro i
      let r := q - 1
      have hr : 0 < r := by omega
      let cnt := n / r + if i.val < n % r then 1 else 0
      have hbi : ((Finset.univ : Finset (Fin n)).filter (fun v => part v = i)).card =
          (Finset.range cnt).card := by
        symm
        refine Finset.card_bij
          (fun k hk => (⟨k * r + i.val, by
            have hk' : k < cnt := Finset.mem_range.mp hk
            have hdiv := Nat.div_add_mod n r
            have hilt := i.isLt
            by_cases hlt : i.val < n % r
            · simp only [cnt, hlt, ite_true] at hk'
              nlinarith
            · simp only [cnt, hlt, ite_false, add_zero] at hk'
              have hir : i.val < r := hilt
              have hkr : (k + 1) * r ≤ (n / r) * r := Nat.mul_le_mul_right r (by omega)
              have hlt1 : k * r + i.val < (k + 1) * r := by rw [Nat.add_mul, one_mul]; omega
              have hcomm : (n / r) * r = r * (n / r) := Nat.mul_comm _ _
              omega⟩ : Fin n)) ?_ ?_ ?_
        · intro k _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, part]
          apply Fin.ext
          change (k * r + i.val) % r = i.val
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
        · intro k₁ _ k₂ _ heq
          have hv := congrArg Fin.val heq
          dsimp only at hv
          nlinarith
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, part] at hv
          have hvmod : v.val % r = i.val := congrArg Fin.val hv
          refine ⟨v.val / r, ?_, ?_⟩
          · rw [Finset.mem_range]
            have hvlt := v.isLt
            have hdv := Nat.div_add_mod v.val r
            have hdn := Nat.div_add_mod n r
            by_cases hlt : i.val < n % r
            · simp only [cnt, hlt, ite_true]
              by_contra hge
              push Not at hge
              have : r * (n / r + 1) ≤ r * (v.val / r) := Nat.mul_le_mul_left r hge
              nlinarith [Nat.mod_lt n hr]
            · simp only [cnt, hlt, ite_false, add_zero]
              by_contra hge
              push Not at hge
              have hge' : n % r ≤ i.val := le_of_not_gt hlt
              have : r * (n / r) ≤ r * (v.val / r) := Nat.mul_le_mul_left r hge
              omega
          · apply Fin.ext
            have hdv := Nat.div_add_mod v.val r
            dsimp only
            linarith
      rw [hbi, Finset.card_range]
    intro i j
    rw [hcard_i i, hcard_i j]
    split_ifs <;> omega
  exact ⟨A, balanced_vital hq A part hA, balanced_card_eq_turan hq A part hA hbal⟩

lemma vital_clique_q1_bound {q n : ℕ} (hq : 4 ≤ q) (hn : 20 * q ^ 4 ≤ n)
    (A : Finset (Pair n)) (hvit : vital (q := q) A)
    (hQ1 : hasClique A Finset.univ (q + 1)) :
    A.card < turan n (q - 1) := by
  rcases hQ1 with ⟨K, _, hKcard, hKclq⟩
  have hsub : A ⊆ edgesIn A K := by
    intro e he
    by_contra hnotK
    obtain ⟨w, hwok, hweq⟩ := hvit e he
    have hinj : Set.InjOn w ↑K := by
      intro u hu v hv hwuv
      by_contra hne
      have hadj : adj A u v := hKclq u hu v hv hne
      have hmk : mkPair hne ∈ A := by rcases hadj with ⟨_, hm⟩; exact hm
      have hne_e : mkPair hne ≠ e := by
        intro heq
        apply hnotK
        simp only [edgesIn, Finset.mem_filter]
        rw [← heq]
        have huK : u ∈ K := Finset.mem_coe.mp hu
        have hvK : v ∈ K := Finset.mem_coe.mp hv
        refine ⟨hmk, ?_, ?_⟩
        · by_cases hlt : u < v <;> simp [mkPair, hlt, huK, hvK]
        · by_cases hlt : u < v <;> simp [mkPair, hlt, huK, hvK]
      have hmem_erase : mkPair hne ∈ A.erase e := Finset.mem_erase.mpr ⟨hne_e, hmk⟩
      have hneq := hwok (mkPair hne) hmem_erase
      by_cases hlt : u < v
      · simp only [mkPair, hlt, dite_true] at hneq
        exact hneq hwuv
      · simp only [mkPair, hlt, dite_false] at hneq
        exact hneq hwuv.symm
    have hcard_im : (K.image w).card = K.card := Finset.card_image_of_injOn hinj
    have hle_q : (K.image w).card ≤ q := by
      calc
        (K.image w).card ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = q := by simp
    omega
  have hAle : 2 * A.card ≤ (q + 1) * q := by
    have h1 := edgesIn_le_choose A K
    have h2 : A.card ≤ (edgesIn A K).card := Finset.card_le_card hsub
    rw [hKcard] at h1
    have hsub1 : q + 1 - 1 = q := by omega
    rw [hsub1] at h1
    omega
  have ht_lb : 2 * turan n (q - 1) + (q - 1) * (n / (q - 1) + 1) ^ 2 ≥ n ^ 2 := by
    have ht := two_turan_add_balSumSq n (q - 1) (by omega)
    have hbal_le : balSumSq n (q - 1) ≤ (q - 1) * (n / (q - 1) + 1) ^ 2 := by
      unfold balSumSq
      set r := q - 1
      have hrem_le : n % r ≤ r := le_of_lt (Nat.mod_lt n (by omega))
      have hsq_le : (n / r) ^ 2 ≤ (n / r + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ _) 2
      have h1 : (r - n % r) * (n / r) ^ 2 ≤ (r - n % r) * (n / r + 1) ^ 2 := Nat.mul_le_mul_left _ hsq_le
      have h2 : n % r * (n / r + 1) ^ 2 + (r - n % r) * (n / r + 1) ^ 2 = r * (n / r + 1) ^ 2 := by
        rw [← add_mul, Nat.add_sub_of_le hrem_le]
      omega
    omega
  have hdiv_le : (q - 1) * (n / (q - 1)) ≤ n := Nat.mul_div_le n (q - 1)
  have hq3 : 3 ≤ q - 1 := by omega
  have h1 : (q - 1) * (n / (q - 1) + 1) ≤ n + q := by
    have : (q - 1) * (n / (q - 1) + 1) = (q - 1) * (n / (q - 1)) + (q - 1) := by ring
    omega
  have h2 : (q - 1) * ((q - 1) * (n / (q - 1) + 1) ^ 2) ≤ (n + q) ^ 2 := by
    have hsq : ((q - 1) * (n / (q - 1) + 1)) ^ 2 ≤ (n + q) ^ 2 := Nat.pow_le_pow_left h1 2
    have hmul : (q - 1) * ((q - 1) * (n / (q - 1) + 1) ^ 2) = ((q - 1) * (n / (q - 1) + 1)) ^ 2 := by ring
    rw [hmul]; exact hsq
  have h3 : (q - 1) * (2 * turan n (q - 1)) + (n + q) ^ 2 ≥ (q - 1) * n ^ 2 := by
    have hmul := Nat.mul_le_mul_left (q - 1) ht_lb
    rw [mul_add] at hmul
    omega
  have h4 : (q - 1) * n ^ 2 ≥ 3 * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) hq3
  have hq2 : q ^ 2 ≥ 16 := by nlinarith
  have hq4 : q ^ 4 ≥ 16 * q ^ 2 := by nlinarith
  have hqn : 4 * q ≤ n := by nlinarith
  have h5 : (n + q) ^ 2 ≤ 2 * n ^ 2 := by
    have : (n + q) ^ 2 = n ^ 2 + 2 * n * q + q ^ 2 := by ring
    nlinarith
  have h6 : (q - 1) * (2 * turan n (q - 1)) ≥ n ^ 2 := by omega
  have h7 : n ^ 2 > (q - 1) * ((q + 1) * q) := by
    have hqle : q - 1 ≤ q := Nat.sub_le q 1
    have hq3le : (q - 1) * ((q + 1) * q) ≤ q * ((q + 1) * q) := Nat.mul_le_mul_right _ hqle
    have : q * ((q + 1) * q) < n ^ 2 := by nlinarith
    omega
  have h8 : (q - 1) * (2 * A.card) ≤ (q - 1) * ((q + 1) * q) := Nat.mul_le_mul_left _ hAle
  have h9 : (q - 1) * (2 * A.card) < (q - 1) * (2 * turan n (q - 1)) := by omega
  have h10 : 2 * A.card < 2 * turan n (q - 1) := Nat.lt_of_mul_lt_mul_left h9
  omega

lemma common_clique_deg_sum {q n : ℕ} (hq : 4 ≤ q)
    (A : Finset (Pair n)) (hvit : vital (q := q) A)
    (hnoQ1 : ¬ hasClique A Finset.univ (q + 1))
    (S : Finset (Fin n)) (C : Finset (Fin n)) (x y : Fin n)
    (hCcard : C.card = q - 1)
    (hCclq : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → adj A u v)
    (hxS : x ∈ S) (hyS : y ∈ S) (hxy : x ≠ y)
    (hxC : ∀ u ∈ C, adj A x u) (hyC : ∀ u ∈ C, adj A y u) :
    ¬ adj A x y ∧ degIn A S x + degIn A S y ≤ S.card + q - 3 := by
  have hxnotC : x ∉ C := fun h => adj_irrefl A x (hxC x h)
  have hynotC : y ∉ C := fun h => adj_irrefl A y (hyC y h)
  have hnoxy : ¬ adj A x y := by
    intro hadj
    apply hnoQ1
    refine ⟨insert x (insert y C), Finset.subset_univ _, ?_, ?_⟩
    · have hxnotyC : x ∉ insert y C := by
        simp [hxy, hxnotC]
      rw [Finset.card_insert_of_notMem hxnotyC, Finset.card_insert_of_notMem hynotC, hCcard]
      omega
    · intro u hu v hv hne
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact absurd rfl hne
        · rcases Finset.mem_insert.mp hv' with rfl | hvC
          · exact hadj
          · exact hxC v hvC
      · rcases Finset.mem_insert.mp hu' with rfl | huC
        · rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact adj_symm A hadj
          · rcases Finset.mem_insert.mp hv' with rfl | hvC
            · exact absurd rfl hne
            · exact hyC v hvC
        · rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact adj_symm A (hxC u huC)
          · rcases Finset.mem_insert.mp hv' with rfl | hvC
            · exact adj_symm A (hyC u huC)
            · exact hCclq u huC v hvC hne
  refine ⟨hnoxy, ?_⟩
  have hno_extra : ∀ z ∈ S, adj A x z → adj A y z → z ∈ C := by
    intro z _ hxz hyz
    by_contra hzC
    have hxz_ne : x ≠ z := fun h => by subst h; exact adj_irrefl A x hxz
    have hyz_ne : y ≠ z := fun h => by subst h; exact adj_irrefl A y hyz
    let e : Pair n := mkPair hxz_ne
    have heA : e ∈ A := by rcases hxz with ⟨_, hm⟩; exact hm
    obtain ⟨w, hwok, hweq⟩ := hvit e heA
    have hwxz : w x = w z := by
      unfold e mkPair at hweq
      by_cases hlt : x < z
      · simpa [hlt] using hweq
      · simpa [hlt] using hweq.symm
    have hC_inj : Set.InjOn w ↑C := by
      intro u hu v hv hwuv
      by_contra huv
      have hm : mkPair huv ∈ A := by rcases hCclq u hu v hv huv with ⟨_, h⟩; exact h
      have hne_e : mkPair huv ≠ e := by
        intro heq
        have hval := congrArg Subtype.val heq
        unfold e mkPair at hval
        by_cases h1 : u < v <;> by_cases h2 : x < z <;>
          simp only [h1, h2, dite_true, dite_false, Prod.mk.injEq] at hval
        · exact hzC (hval.2 ▸ hv)
        · exact hzC (hval.1 ▸ hu)
        · exact hzC (hval.2 ▸ hu)
        · exact hzC (hval.1 ▸ hv)
      have hneq := hwok (mkPair huv) (Finset.mem_erase.mpr ⟨hne_e, hm⟩)
      by_cases hlt : u < v
      · simp only [mkPair, hlt, dite_true] at hneq; exact hneq hwuv
      · simp only [mkPair, hlt, dite_false] at hneq; exact hneq hwuv.symm
    have hwx_notC : w x ∉ C.image w := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨u, huC, hwu⟩
      have hxu : x ≠ u := fun h => by subst h; exact hxnotC huC
      have hm : mkPair hxu ∈ A := by rcases hxC u huC with ⟨_, h⟩; exact h
      have hne_e : mkPair hxu ≠ e := by
        intro heq
        have hval := congrArg Subtype.val heq
        unfold e mkPair at hval
        by_cases h1 : x < u <;> by_cases h2 : x < z <;>
          simp only [h1, h2, dite_true, dite_false, Prod.mk.injEq] at hval
        · exact hzC (hval.2 ▸ huC)
        · exact hxz_ne hval.1
        · exact hxu hval.1.symm
        · exact hzC (hval.1 ▸ huC)
      have hneq := hwok (mkPair hxu) (Finset.mem_erase.mpr ⟨hne_e, hm⟩)
      by_cases hlt : x < u
      · simp only [mkPair, hlt, dite_true] at hneq; exact hneq hwu.symm
      · simp only [mkPair, hlt, dite_false] at hneq; exact hneq hwu
    have hwy_notC : w y ∉ C.image w := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨u, huC, hwu⟩
      have hyu : y ≠ u := fun h => by subst h; exact hynotC huC
      have hm : mkPair hyu ∈ A := by rcases hyC u huC with ⟨_, h⟩; exact h
      have hne_e : mkPair hyu ≠ e := by
        intro heq
        have hval := congrArg Subtype.val heq
        unfold e mkPair at hval
        by_cases h1 : y < u <;> by_cases h2 : x < z <;>
          simp only [h1, h2, dite_true, dite_false, Prod.mk.injEq] at hval
        · exact hxy hval.1.symm
        · exact hxnotC (hval.2 ▸ huC)
        · exact hxnotC (hval.1 ▸ huC)
        · exact hxy hval.2.symm
      have hneq := hwok (mkPair hyu) (Finset.mem_erase.mpr ⟨hne_e, hm⟩)
      by_cases hlt : y < u
      · simp only [mkPair, hlt, dite_true] at hneq; exact hneq hwu.symm
      · simp only [mkPair, hlt, dite_false] at hneq; exact hneq hwu
    have hwx_eq_wy : w x = w y := by
      by_contra hne_xy
      have hcard_im : (C.image w).card = q - 1 := by
        rw [Finset.card_image_of_injOn hC_inj, hCcard]
      have hcard_ins : (insert (w x) (insert (w y) (C.image w))).card = q + 1 := by
        have hx_ny : w x ∉ insert (w y) (C.image w) := by simp [hne_xy, hwx_notC]
        rw [Finset.card_insert_of_notMem hx_ny, Finset.card_insert_of_notMem hwy_notC, hcard_im]
        omega
      have hle_q : (insert (w x) (insert (w y) (C.image w))).card ≤ q := by
        calc
          (insert (w x) (insert (w y) (C.image w))).card ≤ (Finset.univ : Finset (Fin q)).card :=
            Finset.card_le_card (Finset.subset_univ _)
          _ = q := by simp
      omega
    have hyz_mem : mkPair hyz_ne ∈ A := by rcases hyz with ⟨_, h⟩; exact h
    have hyz_ne_e : mkPair hyz_ne ≠ e := by
      intro heq
      have hval := congrArg Subtype.val heq
      unfold e mkPair at hval
      by_cases h1 : y < z <;> by_cases h2 : x < z <;>
        simp only [h1, h2, dite_true, dite_false, Prod.mk.injEq] at hval
      · exact hxy hval.1.symm
      · exact hyz_ne hval.1
      · exact hxz_ne hval.1.symm
      · exact hxy hval.2.symm
    have hneq_yz := hwok (mkPair hyz_ne) (Finset.mem_erase.mpr ⟨hyz_ne_e, hyz_mem⟩)
    have hwyz : w y ≠ w z := by
      by_cases hlt : y < z
      · simpa [mkPair, hlt] using hneq_yz
      · exact Ne.symm (by simpa [mkPair, hlt] using hneq_yz)
    exact hwyz (hwx_eq_wy.symm.trans hwxz)
  let Nx := S.filter (fun z => adj A x z)
  let Ny := S.filter (fun z => adj A y z)
  have hun : Nx ∪ Ny ⊆ S \ {x, y} := by
    intro z hz
    simp only [Finset.mem_union, Nx, Ny, Finset.mem_filter] at hz
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    rcases hz with ⟨hzS, hadj⟩ | ⟨hzS, hadj⟩
    · refine ⟨hzS, ?_⟩
      rintro (rfl | rfl)
      · exact adj_irrefl A z hadj
      · exact hnoxy hadj
    · refine ⟨hzS, ?_⟩
      rintro (rfl | rfl)
      · exact hnoxy (adj_symm A hadj)
      · exact adj_irrefl A z hadj
  have hinter : Nx ∩ Ny ⊆ C := by
    intro z hz
    simp only [Finset.mem_inter, Nx, Ny, Finset.mem_filter] at hz
    exact hno_extra z hz.1.1 hz.1.2 hz.2.2
  have h1 := Finset.card_union_add_card_inter Nx Ny
  have h2 : (Nx ∪ Ny).card ≤ (S \ {x, y}).card := Finset.card_le_card hun
  have h3 : (Nx ∩ Ny).card ≤ C.card := Finset.card_le_card hinter
  have h4 : (S \ {x, y}).card = S.card - 2 := by
    rw [Finset.card_sdiff]
    have hsub : ({x, y} : Finset (Fin n)) ⊆ S := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    rw [Finset.inter_eq_left.mpr hsub, Finset.card_pair hxy]
  have hSge2 : 2 ≤ S.card := by
    have hsub : ({x, y} : Finset (Fin n)) ⊆ S := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    calc
      2 = ({x, y} : Finset (Fin n)).card := (Finset.card_pair hxy).symm
      _ ≤ S.card := Finset.card_le_card hsub
  change Nx.card + Ny.card ≤ S.card + q - 3
  omega

lemma turan_diff_ge (m d r : ℕ) (hdm : d ≤ m) (hr : 0 < r) :
    r * (turan m r - turan (m - d) r) ≥ d * (r * (m - d) - m) := by
  have hstep : ∀ k : ℕ, turan (m - d + k) r ≥ turan (m - d) r + k * ((m - d) - m / r) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : m - d + (k + 1) = (m - d + k) + 1 := by omega
      rw [h1, turan]
      have h2 : m - d + k ≤ m ∨ m < m - d + k := le_or_gt _ _
      by_cases hle : m - d + k ≤ m
      · have hdiv : (m - d + k) / r ≤ m / r := Nat.div_le_div_right hle
        have h3 : (m - d) - m / r ≤ (m - d + k) - (m - d + k) / r := by omega
        have h4 : (k + 1) * (m - d - m / r) = k * (m - d - m / r) + (m - d - m / r) := by ring
        omega
      · have h3 : (m - d) - m / r ≤ (m - d + k) - (m - d + k) / r := by
          have : m - d + k - (m - d + k) / r ≥ m - m / r := by
            have hle' : m ≤ m - d + k := le_of_lt (not_le.mp hle)
            have hd1 : (m - d + k) = m + ((m - d + k) - m) := by omega
            have hd2 : (m - d + k) / r ≤ m / r + ((m - d + k) - m) := by
              have hd_m := Nat.div_add_mod m r
              have hrem_m := Nat.mod_lt m hr
              have hrt : (m - d + k) - m ≤ r * ((m - d + k) - m) := Nat.le_mul_of_pos_left _ hr
              have hmul : (m - d + k) < r * (m / r + ((m - d + k) - m) + 1) := by nlinarith
              have hlt' := Nat.div_lt_of_lt_mul hmul
              omega
            omega
          omega
        have h4 : (k + 1) * (m - d - m / r) = k * (m - d - m / r) + (m - d - m / r) := by ring
        omega
  have hk := hstep d
  rw [Nat.sub_add_cancel hdm] at hk
  have hsub : turan m r - turan (m - d) r ≥ d * ((m - d) - m / r) := by omega
  have hdiv_le : r * (m / r) ≤ m := Nat.mul_div_le m r
  by_cases hpos : m / r ≤ m - d
  · have h1 : r * ((m - d) - m / r) = r * (m - d) - r * (m / r) := by
      have hle' : r * (m / r) ≤ r * (m - d) := Nat.mul_le_mul_left r hpos
      zify [hpos, hle']; ring
    have h2 : r * (m - d) - m ≤ r * ((m - d) - m / r) := by omega
    have h3 : d * (r * (m - d) - m) ≤ d * (r * ((m - d) - m / r)) := Nat.mul_le_mul_left d h2
    have h4 : d * (r * ((m - d) - m / r)) = r * (d * ((m - d) - m / r)) := by ring
    have h5 : r * (d * ((m - d) - m / r)) ≤ r * (turan m r - turan (m - d) r) :=
      Nat.mul_le_mul_left r hsub
    omega
  · have h0 : r * (m - d) ≤ m := by
      have : m - d + 1 ≤ m / r := by omega
      have : r * (m - d + 1) ≤ r * (m / r) := Nat.mul_le_mul_left r this
      nlinarith
    have h0' : r * (m - d) - m = 0 := by omega
    rw [h0', mul_zero]
    exact Nat.zero_le _

lemma turan_mono_m (m₁ m₂ r : ℕ) (h : m₁ ≤ m₂) : turan m₁ r ≤ turan m₂ r := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    simp only [turan]
    omega

lemma peel_K_arith (q m : ℕ) (hq : 4 ≤ q) (hSm : 4 * q ^ 2 ≤ m) :
    (q - 1) * (q * (q - 1) + 2 * ((m - q) * (q - 2)) + 2) ≤
      2 * (q * ((q - 1) * (m - q) - m)) := by
  have hmq : q ≤ m := by nlinarith
  have hqm_le : m ≤ (q - 1) * (m - q) := by
    have h1 : 3 * (m - q) ≤ (q - 1) * (m - q) := Nat.mul_le_mul_right _ (by omega)
    have h2 : 3 * q ≤ 2 * m := by nlinarith
    omega
  zify [hmq, show 1 ≤ q by omega, show 2 ≤ q by omega, hqm_le] at hSm ⊢
  have hdiff : (2 * ((q : ℤ) * (((q : ℤ) - 1) * ((m : ℤ) - (q : ℤ)) - (m : ℤ)))) -
      (((q : ℤ) - 1) * ((q : ℤ) * ((q : ℤ) - 1) + 2 * (((m : ℤ) - (q : ℤ)) * ((q : ℤ) - 2)) + 2)) =
      2 * ((q : ℤ) - 2) * ((m : ℤ) - 4 * (q : ℤ) ^ 2) +
        (7 * (q : ℤ) ^ 3 - 18 * (q : ℤ) ^ 2 + (q : ℤ) + 2) := by ring
  have hp1 : 0 ≤ 2 * ((q : ℤ) - 2) * ((m : ℤ) - 4 * (q : ℤ) ^ 2) :=
    mul_nonneg (by omega) (by linarith)
  have hqZ : (4 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  have hp2 : 0 ≤ 7 * (q : ℤ) ^ 3 - 18 * (q : ℤ) ^ 2 + (q : ℤ) + 2 := by nlinarith
  linarith

lemma peel_step_saves {q n : ℕ} (hq : 4 ≤ q)
    (A : Finset (Pair n)) (hvit : vital (q := q) A)
    (hnoQ1 : ¬ hasClique A Finset.univ (q + 1))
    (S : Finset (Fin n)) (hSm : 4 * q ^ 2 ≤ S.card)
    (hK : hasClique A S q) :
    ∃ D : Finset (Fin n), D ⊆ S ∧ 1 ≤ D.card ∧ D.card ≤ q ∧
      (edgesIn A S).card + turan (S \ D).card (q - 1) + 1 ≤
        (edgesIn A (S \ D)).card + turan S.card (q - 1) := by
  rcases hK with ⟨K, hKS, hKcard, hKclq⟩
  by_cases hex : ∃ x ∈ S \ K, q - 1 ≤ (K.filter (fun u => adj A x u)).card
  · rcases hex with ⟨x, hxSK, hxdeg⟩
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hxSK).1
    have hxnotK : x ∉ K := (Finset.mem_sdiff.mp hxSK).2
    obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq hxdeg
    have hCK : C ⊆ K := Finset.Subset.trans hCsub (Finset.filter_subset _ _)
    have hKdiff : (K \ C).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCK, hKcard, hCcard]
      omega
    obtain ⟨y, hyKC⟩ := Finset.card_eq_one.mp hKdiff
    have hyK : y ∈ K := by
      have : y ∈ K \ C := by rw [hyKC]; simp
      exact (Finset.mem_sdiff.mp this).1
    have hynotC : y ∉ C := by
      have : y ∈ K \ C := by rw [hyKC]; simp
      exact (Finset.mem_sdiff.mp this).2
    have hxy : x ≠ y := fun h => by subst h; exact hxnotK hyK
    have hxC : ∀ u ∈ C, adj A x u := fun u hu => (Finset.mem_filter.mp (hCsub hu)).2
    have hyC : ∀ u ∈ C, adj A y u := fun u hu =>
      hKclq y hyK u (hCK hu) (fun h => by subst h; exact hynotC hu)
    have hCclq : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → adj A u v :=
      fun u hu v hv hne => hKclq u (hCK hu) v (hCK hv) hne
    obtain ⟨hnoxy, hdegsum⟩ := common_clique_deg_sum hq A hvit hnoQ1 S C x y hCcard hCclq
      hxS (hKS hyK) hxy hxC hyC
    let D : Finset (Fin n) := {x, y}
    have hDS : D ⊆ S := by
      intro z hz; simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hxS
      · exact hKS hyK
    have hDcard : D.card = 2 := Finset.card_pair hxy
    have hSD_card : (S \ D).card = S.card - 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hDS, hDcard]
    have hpart := edgesIn_partition_sum A S (S \ D) Finset.sdiff_subset
    have hSS : S \ (S \ D) = D := Finset.sdiff_sdiff_eq_self hDS
    rw [hSS] at hpart
    have hED0 : (edgesIn A D).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      simp only [edgesIn, Finset.mem_filter, D, Finset.mem_insert, Finset.mem_singleton] at he
      have hadj := (adj_pair_iff A e).mpr he.1
      rcases he.2.1 with h1 | h1 <;> rcases he.2.2 with h2 | h2
      · rw [h1, h2] at hadj; exact adj_irrefl A x hadj
      · rw [h1, h2] at hadj; exact hnoxy hadj
      · rw [h1, h2] at hadj; exact hnoxy (adj_symm A hadj)
      · rw [h1, h2] at hadj; exact adj_irrefl A y hadj
    have hDsum : D.sum (fun u => degIn A S u) = degIn A S x + degIn A S y :=
      Finset.sum_pair hxy
    have hrem_edges : (edgesIn A S).card ≤ (edgesIn A (S \ D)).card + (S.card + q - 3) := by
      omega
    have htd := turan_diff_ge S.card 2 (q - 1) (by nlinarith) (by omega)
    have htmono := turan_mono_m (S.card - 2) S.card (q - 1) (by omega)
    have htd_need : (S.card + q - 3) + 1 ≤ turan S.card (q - 1) - turan (S.card - 2) (q - 1) := by
      set m := S.card
      have hm2 : 2 ≤ m := by nlinarith
      have hqm_le : m ≤ (q - 1) * (m - 2) := by
        have h1 : 3 * (m - 2) ≤ (q - 1) * (m - 2) := Nat.mul_le_mul_right _ (by omega)
        have hm6 : 6 ≤ m := by nlinarith
        omega
      have h1 : (q - 1) * (m + q - 2) ≤ 2 * ((q - 1) * (m - 2) - m) := by
        zify [hm2, show 1 ≤ q by omega, hqm_le, show 2 ≤ m + q by omega] at hSm ⊢
        nlinarith
      have h2 : (q - 1) * (m + q - 2) ≤
          (q - 1) * (turan m (q - 1) - turan (m - 2) (q - 1)) := by omega
      have h3 := Nat.le_of_mul_le_mul_left h2 (by omega)
      omega
    refine ⟨D, hDS, by omega, by omega, ?_⟩
    rw [hSD_card]
    omega
  · push Not at hex
    have hSD_card : (S \ K).card = S.card - q := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hKS, hKcard]
    have hpart := edgesIn_partition_sum A S (S \ K) Finset.sdiff_subset
    have hSS : S \ (S \ K) = K := Finset.sdiff_sdiff_eq_self hKS
    rw [hSS] at hpart
    have hEK_le : 2 * (edgesIn A K).card ≤ q * (q - 1) := by
      have h1 := edgesIn_le_choose A K
      rw [hKcard] at h1
      exact h1
    have hK_cross : K.sum (fun u => degIn A (S \ K) u) ≤ (S.card - q) * (q - 2) := by
      have hswap : K.sum (fun u => degIn A (S \ K) u) =
          (S \ K).sum (fun v => degIn A K v) := by
        unfold degIn
        rw [← Finset.card_sigma, ← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
        · intro ⟨u, v⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_filter] at hp ⊢
          exact ⟨hp.2.1, hp.1, adj_symm A hp.2.2⟩
        · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
          simp only [Sigma.mk.inj_iff] at heq
          rcases heq with ⟨rfl, h2⟩
          rw [eq_of_heq h2]
        · intro ⟨v, u⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_filter] at hp
          exact ⟨⟨u, v⟩, by simp [hp.1, hp.2.1, adj_symm A hp.2.2], rfl⟩
      rw [hswap]
      calc
        (S \ K).sum (fun v => degIn A K v) ≤ (S \ K).sum (fun _ => q - 2) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hlt := hex v hv
          unfold degIn
          omega
        _ = (S.card - q) * (q - 2) := by rw [Finset.sum_const, hSD_card, smul_eq_mul]
    have hK_deg_split : K.sum (fun u => degIn A S u) =
        K.sum (fun u => degIn A K u) + K.sum (fun u => degIn A (S \ K) u) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold degIn
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext v
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · intro ⟨hvS, hadj⟩
          by_cases hvK : v ∈ K
          · exact Or.inl ⟨hvK, hadj⟩
          · exact Or.inr ⟨⟨hvS, hvK⟩, hadj⟩
        · rintro (⟨hvK, hadj⟩ | ⟨⟨hvS, _⟩, hadj⟩)
          · exact ⟨hKS hvK, hadj⟩
          · exact ⟨hvS, hadj⟩
      · rw [Finset.disjoint_left]
        intro v h1 h2
        simp only [Finset.mem_filter, Finset.mem_sdiff] at h1 h2
        exact h2.1.2 h1.1
    have hK_in : K.sum (fun u => degIn A K u) = 2 * (edgesIn A K).card := by
      have hp0 := edgesIn_partition_sum A K ∅ (Finset.empty_subset _)
      dsimp only at hp0
      have he0 : (edgesIn A ∅).card = 0 := by
        simp [edgesIn]
      rw [Finset.sdiff_empty, he0, zero_add] at hp0
      omega
    have hrem_edges : 2 * (edgesIn A S).card ≤
        2 * (edgesIn A (S \ K)).card + q * (q - 1) + 2 * ((S.card - q) * (q - 2)) := by
      omega
    have htd := turan_diff_ge S.card q (q - 1) (by nlinarith) (by omega)
    have htmono := turan_mono_m (S.card - q) S.card (q - 1) (by omega)
    have htd_need : q * (q - 1) + 2 * ((S.card - q) * (q - 2)) + 2 ≤
        2 * (turan S.card (q - 1) - turan (S.card - q) (q - 1)) := by
      have h1 := peel_K_arith q S.card hq hSm
      have h2 : (q - 1) * (q * (q - 1) + 2 * ((S.card - q) * (q - 2)) + 2) ≤
          (q - 1) * (2 * (turan S.card (q - 1) - turan (S.card - q) (q - 1))) := by
        have h3 : 2 * (q * ((q - 1) * (S.card - q) - S.card)) ≤
            2 * ((q - 1) * (turan S.card (q - 1) - turan (S.card - q) (q - 1))) := Nat.mul_le_mul_left 2 htd
        have h4 : 2 * ((q - 1) * (turan S.card (q - 1) - turan (S.card - q) (q - 1))) =
            (q - 1) * (2 * (turan S.card (q - 1) - turan (S.card - q) (q - 1))) := by ring
        omega
      exact Nat.le_of_mul_le_mul_left h2 (by omega)
    refine ⟨K, hKS, by omega, by omega, ?_⟩
    rw [hSD_card]
    omega

lemma small_excess_bound {q n : ℕ} (hq : 4 ≤ q)
    (A : Finset (Pair n)) (S : Finset (Fin n)) (hsmall : S.card < 4 * q ^ 2) :
    ((edgesIn A S).card : ℤ) - (turan S.card (q - 1) : ℤ) ≤ 16 * (q : ℤ) ^ 3 := by
  have h1 := edgesIn_le_choose A S
  have h2 := two_turan_add_balSumSq S.card (q - 1) (by omega)
  have hbal_le : balSumSq S.card (q - 1) ≤ (q - 1) * (S.card / (q - 1) + 1) ^ 2 := by
    unfold balSumSq
    set r := q - 1
    have hrem_le : S.card % r ≤ r := le_of_lt (Nat.mod_lt S.card (by omega))
    have hsq_le : (S.card / r) ^ 2 ≤ (S.card / r + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ _) 2
    have h3 : (r - S.card % r) * (S.card / r) ^ 2 ≤
        (r - S.card % r) * (S.card / r + 1) ^ 2 := Nat.mul_le_mul_left _ hsq_le
    have h4 : S.card % r * (S.card / r + 1) ^ 2 + (r - S.card % r) * (S.card / r + 1) ^ 2 =
        r * (S.card / r + 1) ^ 2 := by rw [← add_mul, Nat.add_sub_of_le hrem_le]
    omega
  have hdiv_le : S.card / (q - 1) ≤ 4 * q + 5 := by
    have hmul : (q - 1) * (S.card / (q - 1)) ≤ S.card := Nat.mul_div_le S.card (q - 1)
    by_contra hgt
    push Not at hgt
    have hge : 4 * q + 6 ≤ S.card / (q - 1) := hgt
    have h3 : (q - 1) * (4 * q + 6) ≤ (q - 1) * (S.card / (q - 1)) := Nat.mul_le_mul_left _ hge
    have h4 : 4 * q ^ 2 ≤ (q - 1) * (4 * q + 6) := by
      zify [show 1 ≤ q by omega]
      nlinarith
    omega
  have hsq_bound : (q - 1) * (S.card / (q - 1) + 1) ^ 2 ≤ 32 * q ^ 3 := by
    have h3 : (S.card / (q - 1) + 1) ^ 2 ≤ (4 * q + 6) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h4 : (q - 1) * (S.card / (q - 1) + 1) ^ 2 ≤ (q - 1) * (4 * q + 6) ^ 2 :=
      Nat.mul_le_mul_left _ h3
    have h5 : (q - 1) * (4 * q + 6) ^ 2 ≤ 32 * q ^ 3 := by
      zify [show 1 ≤ q by omega]
      nlinarith
    omega
  have hch_le : S.card * (S.card - 1) ≤ S.card ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hfin : (edgesIn A S).card ≤ turan S.card (q - 1) + 16 * q ^ 3 := by omega
  have hfinZ : ((edgesIn A S).card : ℤ) ≤ (turan S.card (q - 1) : ℤ) + 16 * (q : ℤ) ^ 3 := by
    exact_mod_cast hfin
  linarith

lemma peel_invariant {q n : ℕ} (hq : 4 ≤ q)
    (A : Finset (Pair n)) (hvit : vital (q := q) A)
    (hnoQ1 : ¬ hasClique A Finset.univ (q + 1)) :
    ∀ m : ℕ, ∀ S : Finset (Fin n), S.card = m → hasClique A S q →
      ((edgesIn A S).card : ℤ) < (turan S.card (q - 1) : ℤ) ∨
      (q : ℤ) * (((edgesIn A S).card : ℤ) - (turan S.card (q - 1) : ℤ)) + (S.card : ℤ) ≤
        16 * (q : ℤ) ^ 4 + 4 * (q : ℤ) ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hSm hK
    by_cases hsmall : S.card < 4 * q ^ 2
    · right
      have hex := small_excess_bound hq A S hsmall
      have hmul : (q : ℤ) * (((edgesIn A S).card : ℤ) - (turan S.card (q - 1) : ℤ)) ≤
          (q : ℤ) * (16 * (q : ℤ) ^ 3) := mul_le_mul_of_nonneg_left hex (by positivity)
      have hsc : (S.card : ℤ) ≤ 4 * (q : ℤ) ^ 2 := by exact_mod_cast le_of_lt hsmall
      linarith
    · push Not at hsmall
      obtain ⟨D, hDS, hD1, hDq, hsave⟩ := peel_step_saves hq A hvit hnoQ1 S hsmall hK
      let S' := S \ D
      have hS'card : S'.card = S.card - D.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hDS]
      have hDleS : D.card ≤ S.card := Finset.card_le_card hDS
      have hS'lt : S'.card < m := by omega
      have hsaveZ : ((edgesIn A S).card : ℤ) - (turan S.card (q - 1) : ℤ) ≤
          ((edgesIn A S').card : ℤ) - (turan S'.card (q - 1) : ℤ) - 1 := by
        dsimp only [S']
        omega
      by_cases hK' : hasClique A S' q
      · rcases ih S'.card hS'lt S' rfl hK' with hlt' | hpot'
        · left; linarith
        · right
          have hqD : (D.card : ℤ) ≤ (q : ℤ) := by exact_mod_cast hDq
          have hcardZ : (S.card : ℤ) = (S'.card : ℤ) + (D.card : ℤ) := by omega
          nlinarith
      · left
        have htur' := (turan_theorem A (q - 1) (by omega) S' (by
          have hq1 : q - 1 + 1 = q := by omega
          rwa [hq1])).1
        have hle0 : ((edgesIn A S').card : ℤ) - (turan S'.card (q - 1) : ℤ) ≤ 0 := by omega
        linarith

lemma main_aux (q n : ℕ) (hq : 4 ≤ q) (hn : 20 * q ^ 4 ≤ n) (A : Finset (Pair n)) :
    extremal (q := q) A ↔ ∃ part : Fin n → Fin (q - 1),
      (∀ e : Pair n, e ∈ A ↔ part e.val.1 ≠ part e.val.2) ∧
      ∀ i j : Fin (q - 1), ((Finset.univ : Finset (Fin n)).filter (fun v => part v = i)).card ≤
        ((Finset.univ : Finset (Fin n)).filter (fun v => part v = j)).card + 1 := by
  have hvit_le_turan : ∀ B : Finset (Pair n), vital (q := q) B →
      B.card ≤ turan n (q - 1) ∧
      (hasClique B Finset.univ q → B.card < turan n (q - 1)) := by
    intro B hvitB
    by_cases hQ1 : hasClique B Finset.univ (q + 1)
    · have hlt := vital_clique_q1_bound hq hn B hvitB hQ1
      exact ⟨le_of_lt hlt, fun _ => hlt⟩
    · by_cases hQ : hasClique B Finset.univ q
      · have hinv := peel_invariant hq B hvitB hQ1 n Finset.univ (by simp) hQ
        rw [edgesIn_univ, Finset.card_univ, Fintype.card_fin] at hinv
        have hlt : B.card < turan n (q - 1) := by
          rcases hinv with hlt' | hpot'
          · omega
          · have h1 : (20 * (q : ℤ) ^ 4) ≤ (n : ℤ) := by exact_mod_cast hn
            have hqZ : (4 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
            have hq2Z : (16 : ℤ) ≤ (q : ℤ) ^ 2 := by nlinarith
            have h2 : (4 * (q : ℤ) ^ 2) < (4 * (q : ℤ) ^ 4) := by nlinarith
            have hneg : (q : ℤ) * ((B.card : ℤ) - (turan n (q - 1) : ℤ)) < 0 := by linarith
            have hltZ : (B.card : ℤ) - (turan n (q - 1) : ℤ) < 0 := by nlinarith
            omega
        exact ⟨le_of_lt hlt, fun _ => hlt⟩
      · have htur := (turan_theorem B (q - 1) (by omega) Finset.univ (by
          have hq1 : q - 1 + 1 = q := by omega
          rwa [hq1])).1
        rw [edgesIn_univ, Finset.card_univ, Fintype.card_fin] at htur
        exact ⟨htur, fun h => absurd h hQ⟩
  constructor
  · rintro ⟨hvitA, hmaxA⟩
    obtain ⟨B0, hvitB0, hcardB0⟩ := exists_balanced (q := q) (n := n) (by omega)
    have hge : turan n (q - 1) ≤ A.card := by
      rw [← hcardB0]; exact hmaxA B0 hvitB0
    have hle := (hvit_le_turan A hvitA).1
    have heq : A.card = turan n (q - 1) := le_antisymm hle hge
    have hnoQ : ¬ hasClique A Finset.univ q := by
      intro hQ
      have hlt := (hvit_le_turan A hvitA).2 hQ
      omega
    have htur := (turan_theorem A (q - 1) (by omega) Finset.univ (by
      have hq1 : q - 1 + 1 = q := by omega
      rwa [hq1])).2
    rw [edgesIn_univ, Finset.card_univ, Fintype.card_fin] at htur
    obtain ⟨part, hadj, hbal⟩ := htur heq
    refine ⟨part, fun e => ?_, hbal⟩
    rw [← adj_pair_iff A e]
    exact hadj e.val.1 (Finset.mem_univ _) e.val.2 (Finset.mem_univ _) (ne_of_lt e.property)
  · rintro ⟨part, hA, hbal⟩
    refine ⟨balanced_vital (by omega) A part hA, fun B hvitB => ?_⟩
    rw [balanced_card_eq_turan (by omega) A part hA hbal]
    exact (hvit_le_turan B hvitB).1

noncomputable def eraseAux {n : ℕ} (B : Finset (Pair n)) (e : Pair n) : Finset (Pair n) :=
  B.erase e

noncomputable def partCardAux {q n : ℕ} (part : Fin n → Fin (q - 1)) (i : Fin (q - 1)) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter (fun v => part v = i)).card

lemma main_aux_wrapped (q n : ℕ) (hq : 4 ≤ q) (hn : 20 * q ^ 4 ≤ n) (A : Finset (Pair n)) :
    extremal (q := q) A ↔ ∃ part : Fin n → Fin (q - 1),
      (∀ e : Pair n, e ∈ A ↔ part e.val.1 ≠ part e.val.2) ∧
      ∀ i j : Fin (q - 1), partCardAux part i ≤ partCardAux part j + 1 :=
  main_aux q n hq hn A

end PEqualNP.Outside.L_meta_61562_aux

theorem PEqualNP.Outside.L_meta_61562 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (q n : ℕ), 4 ≤ q → 20*q^4 ≤ n →
  let P := {p : Fin n × Fin n // p.1 < p.2}
  let ok := fun (A : Finset P) (w : Fin n → Fin q) => ∀ e ∈ A, w e.val.1 ≠ w e.val.2
  let vital := fun (A : Finset P) => ∀ e ∈ A, ∃ w : Fin n → Fin q,
    ok (A.erase e) w ∧ w e.val.1 = w e.val.2
  let extremal := fun (A : Finset P) => vital A ∧ ∀ B : Finset P, vital B → B.card ≤ A.card
  ∀ A : Finset P, extremal A ↔ ∃ part : Fin n → Fin (q-1),
    (∀ e : P, e ∈ A ↔ part e.val.1 ≠ part e.val.2) ∧
    ∀ i j : Fin (q-1), ((Finset.univ : Finset (Fin n)).filter (fun v => part v = i)).card ≤
      ((Finset.univ : Finset (Fin n)).filter (fun v => part v = j)).card+1 := by
  let _inst : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro q n hq hn P ok vital extremal A
  have hmain := PEqualNP.Outside.L_meta_61562_aux.main_aux_wrapped q n hq hn A
  have hvit_eq : ∀ B : Finset P, vital B ↔ PEqualNP.Outside.L_meta_61562_aux.vital (q := q) B := by
    intro B
    unfold PEqualNP.Outside.L_meta_61562_aux.vital PEqualNP.Outside.L_meta_61562_aux.ok
    dsimp only [vital, ok]
    refine forall_congr' fun e => imp_congr Iff.rfl <| exists_congr fun w => and_congr_left fun _ => ?_
    have her : B.erase e = PEqualNP.Outside.L_meta_61562_aux.eraseAux B e := by
      unfold PEqualNP.Outside.L_meta_61562_aux.eraseAux
      ext x
      simp only [Finset.mem_erase]
    change (∀ e' ∈ B.erase e, w e'.val.1 ≠ w e'.val.2) ↔
      (∀ e' ∈ PEqualNP.Outside.L_meta_61562_aux.eraseAux B e, w e'.val.1 ≠ w e'.val.2)
    rw [her]
  have hext_eq : extremal A ↔ PEqualNP.Outside.L_meta_61562_aux.extremal (q := q) A := by
    unfold PEqualNP.Outside.L_meta_61562_aux.extremal
    dsimp only [extremal]
    refine and_congr (hvit_eq A) (forall_congr' fun B => imp_congr (hvit_eq B) Iff.rfl)
  have hcard_eq : ∀ (part : Fin n → Fin (q - 1)) (i : Fin (q - 1)),
      ((Finset.univ : Finset (Fin n)).filter (fun v => part v = i)).card =
      PEqualNP.Outside.L_meta_61562_aux.partCardAux part i := by
    intro part i
    unfold PEqualNP.Outside.L_meta_61562_aux.partCardAux
    apply congrArg Finset.card
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hext_eq]
  refine hmain.trans ?_
  refine exists_congr fun part => and_congr_right fun _ =>
    forall_congr' fun i => forall_congr' fun j => ?_
  rw [hcard_eq part i, hcard_eq part j]

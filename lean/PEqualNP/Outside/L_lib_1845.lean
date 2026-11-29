import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1845

def ev (n : ℕ) (p : ℕ → Bool) (x : ℕ) : Bool := p x != p ((x + 1) % n)

def fireB (n : ℕ) (p u : ℕ → Bool) : Bool :=
  decide (((Finset.range n).filter (fun x => u x = true ∧ ev n p x = true)).card % 2 = 1)

def evc (n : ℕ) (p : ℕ → Bool) : ℕ :=
  ((Finset.range n).filter (fun x => ev n p x = true)).card

def cnt (n : ℕ) (p : ℕ → Bool) : ℕ := ((Finset.range n).filter (fun x => p x = true)).card

theorem fire_single (n : ℕ) (p : ℕ → Bool) (x0 : ℕ) (h : x0 < n) :
    fireB n p (fun x => decide (x = x0)) = true ↔ ev n p x0 = true := by
  unfold fireB
  rw [decide_eq_true_eq]
  by_cases hx : ev n p x0 = true
  · have : (Finset.range n).filter (fun x => decide (x = x0) = true ∧ ev n p x = true) = {x0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h1, _⟩; exact h1
      · rintro rfl; exact ⟨h, rfl, hx⟩
    rw [this]; simp [hx]
  · have : (Finset.range n).filter (fun x => decide (x = x0) = true ∧ ev n p x = true) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq, Finset.notMem_empty,
        iff_false]
      rintro ⟨_, h1, h2⟩
      rw [h1] at h2; exact hx h2
    rw [this]; simp [hx]

theorem bool3 (a b c : Bool) (x : ℕ) (hx : x % 2 = if a ≠ b then 1 else 0) :
    (if (b != c) = true then x + 1 else x) % 2 = if a ≠ c then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> simp at hx ⊢ <;> omega

theorem tele (n : ℕ) (p : ℕ → Bool) : ∀ i, i + 1 < n →
    ((Finset.range (i + 1)).filter (fun x => ev n p x = true)).card % 2
      = if p 0 ≠ p (i + 1) then 1 else 0 := by
  intro i
  induction i with
  | zero =>
    intro h
    have h1 : ev n p 0 = (p 0 != p 1) := by unfold ev; rw [Nat.mod_eq_of_lt h]
    rw [Finset.range_one, Finset.filter_singleton, h1]
    cases p 0 <;> cases p 1 <;> simp
  | succ i ih =>
    intro h
    have ih' := ih (by omega)
    have h1 : ev n p (i + 1) = (p (i + 1) != p (i + 1 + 1)) := by
      unfold ev; rw [Nat.mod_eq_of_lt h]
    rw [Finset.range_add_one, Finset.filter_insert, h1]
    have h2 := bool3 (p 0) (p (i + 1)) (p (i + 1 + 1)) _ ih'
    split_ifs at h2 ⊢ with ha hb
    · rw [Finset.card_insert_of_notMem (by simp)]; exact h2
    · rw [Finset.card_insert_of_notMem (by simp)]; exact h2
    · exact h2
    · exact h2

theorem fire_prefix (n : ℕ) (p : ℕ → Bool) (i : ℕ) (h : i + 1 < n) :
    fireB n p (fun x => decide (x ≤ i)) = true ↔ p 0 ≠ p (i + 1) := by
  unfold fireB
  rw [decide_eq_true_eq]
  have : (Finset.range n).filter (fun x => decide (x ≤ i) = true ∧ ev n p x = true)
      = (Finset.range (i + 1)).filter (fun x => ev n p x = true) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega, h2⟩
  rw [this, tele n p i h]
  split_ifs with hc
  · simp [hc]
  · simp [hc]

theorem tele2 (G : ℕ → ℕ) : ∀ M, 1 ≤ M →
    (∑ v ∈ Finset.Ico 1 M, (G (v - 1) + G v)) + G 0 + G (M - 1) = 2 * ∑ i ∈ Finset.range M, G i := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simp; ring
  | succ M hM ih =>
    rw [Finset.sum_Ico_succ_top hM, Finset.sum_range_succ]
    have : M + 1 - 1 = M := by omega
    rw [this]
    omega

theorem bool_cov (a b c : Bool) :
    (if a ≠ b then 1 else 0) + (if a ≠ c then 1 else 0) + (if (b != c) = true then 1 else 0)
      = 2 * (if (a ≠ b ∨ a ≠ c) then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> simp

theorem ident (m' k : ℕ) :
    m' * (3 * k + 2) + 2 * (2 * k + 1) + 1 = (2 * k + 1) * (m' + 1) + (k + 1) * (m' + 2) := by
  ring

theorem lb {n m k h : ℕ} (p : Fin h → ℕ → Bool) (hm : 2 ≤ m) (hmn : m ≤ n)
    (hn2 : 2 * (m - 1) ≤ n)
    (HT1' : ∀ j, evc n (p j) ≤ 2)
    (H0 : ∀ u : ℕ → Bool, (∀ x y, x < m → y < m → u x = u y) →
        ∀ j, fireB n (p j) u = false)
    (H1 : ∀ u : ℕ → Bool, ¬ (∀ x y, x < m → y < m → u x = u y) →
        2 * k + 1 ≤ (Finset.univ.filter (fun j => fireB n (p j) u = true)).card) :
    (2 * k + 1) * m ≤ 2 * h ∧
      (2 * k + 1) * (m - 1) + ((k + 1) * m - 1 - h) ≤ ∑ j, cnt n (p j) := by
  have HT1 : ∀ j, ((Finset.range n).filter (fun x => ev n (p j) x = true)).card ≤ 2 := HT1'
  have hT2 : ∀ j x, m ≤ x → x < n → ev n (p j) x = false := by
    intro j x hx hxn
    have h1 := H0 (fun y => decide (y = x)) (by
      intro a b ha hb
      have h2 : a ≠ x := by omega
      have h3 : b ≠ x := by omega
      simp [h2, h3]) j
    have h4 : ¬ ev n (p j) x = true := fun h5 => by
      rw [(fire_single n (p j) x hxn).mpr h5] at h1
      exact Bool.noConfusion h1
    simpa using h4
  have hdeg : ∀ v, v < m →
      2 * k + 1 ≤ (Finset.univ.filter (fun j => ev n (p j) v = true)).card := by
    intro v hv
    have h1 := H1 (fun y => decide (y = v)) (by
      intro hc
      by_cases hv0 : v = 0
      · have := hc 0 1 (by omega) (by omega)
        simp [hv0] at this
      · have := hc v 0 hv (by omega)
        simp at this
        omega)
    have h2 : Finset.univ.filter (fun j => fireB n (p j) (fun y => decide (y = v)) = true)
        = Finset.univ.filter (fun j => ev n (p j) v = true) :=
      Finset.filter_congr (fun j _ => fire_single n (p j) v (by omega))
    rw [h2] at h1
    exact h1
  have hpre : ∀ i, i + 1 < m →
      2 * k + 1 ≤ (Finset.univ.filter (fun j => p j 0 ≠ p j (i + 1))).card := by
    intro i hi
    have h1 := H1 (fun y => decide (y ≤ i)) (by
      intro hc
      have := hc 0 (m - 1) (by omega) (by omega)
      simp at this
      omega)
    have h2 : Finset.univ.filter (fun j => fireB n (p j) (fun y => decide (y ≤ i)) = true)
        = Finset.univ.filter (fun j => p j 0 ≠ p j (i + 1)) :=
      Finset.filter_congr (fun j _ => fire_prefix n (p j) i (by omega))
    rw [h2] at h1
    exact h1
  have hevF : ∀ j x, ev n (p j) x = false → p j x = p j ((x + 1) % n) := by
    intro j x hx
    unfold ev at hx
    simpa using hx
  have htail : ∀ j d x, x + d + 1 = n → m ≤ x → p j x = p j 0 := by
    intro j d
    induction d with
    | zero =>
      intro x hx hmx
      have h1 := hevF j x (hT2 j x hmx (by omega))
      have h2 : (x + 1) % n = 0 := by
        have : x + 1 = n := by omega
        rw [this, Nat.mod_self]
      rw [h2] at h1; exact h1
    | succ d ih =>
      intro x hx hmx
      have h1 := hevF j x (hT2 j x hmx (by omega))
      rw [Nat.mod_eq_of_lt (by omega)] at h1
      rw [h1]; exact ih (x + 1) (by omega) (by omega)
  have hcross : ∀ j, ((Finset.range (m - 1)).filter (fun i => p j 0 ≠ p j (i + 1))).card
      ≤ cnt n (p j) := by
    intro j
    unfold cnt
    cases hp0 : p j 0
    · apply Finset.card_le_card_of_injOn (fun i => i + 1)
      · intro i hi
        have hi' := Finset.mem_filter.mp hi
        have hi1 := Finset.mem_range.mp hi'.1
        have hi2 := hi'.2
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
        refine ⟨by omega, ?_⟩
        cases hq : p j (i + 1)
        · rw [hq] at hi2; exact absurd rfl hi2
        · rfl
      · intro a _ b _ hab
        simpa using hab
    · have h1 : (insert 0 (Finset.Ico m n)) ⊆ (Finset.range n).filter (fun x => p j x = true) := by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_Ico] at hx
        rw [Finset.mem_filter, Finset.mem_range]
        rcases hx with rfl | ⟨hx1, hx2⟩
        · exact ⟨by omega, hp0⟩
        · refine ⟨hx2, ?_⟩
          rw [htail j (n - x - 1) x (by omega) hx1]; exact hp0
      have h2 : (insert 0 (Finset.Ico m n)).card = n - m + 1 := by
        rw [Finset.card_insert_of_notMem (by simp; omega), Nat.card_Ico]
      have h3 := Finset.card_le_card h1
      have h4 : ((Finset.range (m - 1)).filter (fun i => true ≠ p j (i + 1))).card ≤ m - 1 :=
        (Finset.card_filter_le _ _).trans (by simp)
      omega
  have hsum1 : (2 * k + 1) * (m - 1) ≤ ∑ j, cnt n (p j) := by
    calc (2 * k + 1) * (m - 1) = ∑ _i ∈ Finset.range (m - 1), (2 * k + 1) := by
          simp [mul_comm]
      _ ≤ ∑ i ∈ Finset.range (m - 1),
            (Finset.univ.filter (fun j => p j 0 ≠ p j (i + 1))).card :=
          Finset.sum_le_sum (fun i hi => hpre i (by have := Finset.mem_range.mp hi; omega))
      _ = ∑ j, ((Finset.range (m - 1)).filter (fun i => p j 0 ≠ p j (i + 1))).card := by
          simp only [Finset.card_filter]; exact Finset.sum_comm
      _ ≤ ∑ j, cnt n (p j) := Finset.sum_le_sum (fun j _ => hcross j)
  have hE : ∀ j, ((Finset.range m).filter (fun v => ev n (p j) v = true)).card ≤ 2 := by
    intro j
    refine le_trans (Finset.card_le_card ?_) (HT1 j)
    intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨by omega, hx.2⟩
  have hdegsum : (2 * k + 1) * m ≤ 2 * h := by
    calc (2 * k + 1) * m = ∑ _v ∈ Finset.range m, (2 * k + 1) := by simp [mul_comm]
      _ ≤ ∑ v ∈ Finset.range m, (Finset.univ.filter (fun j => ev n (p j) v = true)).card :=
          Finset.sum_le_sum (fun v hv => hdeg v (Finset.mem_range.mp hv))
      _ = ∑ j, ((Finset.range m).filter (fun v => ev n (p j) v = true)).card := by
          simp only [Finset.card_filter]; exact Finset.sum_comm
      _ ≤ ∑ _j : Fin h, 2 := Finset.sum_le_sum (fun j _ => hE j)
      _ = 2 * h := by simp [mul_comm]
  refine ⟨hdegsum, ?_⟩

  have hevv : ∀ j v, v + 1 < n → ev n (p j) v = (p j v != p j (v + 1)) := by
    intro j v hv; unfold ev; rw [Nat.mod_eq_of_lt hv]
  have hcov : ∀ v, 1 ≤ v → v + 1 < m →
      3 * k + 2 ≤ (Finset.univ.filter (fun j => p j 0 ≠ p j v ∨ p j 0 ≠ p j (v + 1))).card := by
    intro v hv1 hv2
    have h1 := hpre (v - 1) (by omega)
    have h2 := hpre v hv2
    have h3 := hdeg v (by omega)
    have e : v - 1 + 1 = v := by omega
    rw [e] at h1
    have h4 : (Finset.univ.filter (fun j => p j 0 ≠ p j v)).card
        + (Finset.univ.filter (fun j => p j 0 ≠ p j (v + 1))).card
        + (Finset.univ.filter (fun j => ev n (p j) v = true)).card
        = 2 * (Finset.univ.filter (fun j => p j 0 ≠ p j v ∨ p j 0 ≠ p j (v + 1))).card := by
      simp only [Finset.card_filter]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hevv j v (by omega)]
      exact bool_cov _ _ _
    omega
  have hper : ∀ j, (∑ v ∈ Finset.Ico 1 (m - 1),
        (if (p j 0 ≠ p j v ∨ p j 0 ≠ p j (v + 1)) then 1 else 0))
      + (if ev n (p j) 0 = true then 1 else 0) + (if ev n (p j) (m - 1) = true then 1 else 0)
      ≤ cnt n (p j) + 1 := by
    intro j
    have hG := tele2 (fun i => if p j 0 ≠ p j (i + 1) then 1 else 0) (m - 1) (by omega)
    have hC : ∑ v ∈ Finset.range m, (if ev n (p j) v = true then 1 else 0) ≤ 2 := by
      rw [← Finset.card_filter]; exact hE j
    have hC2 : ∑ v ∈ Finset.range m, (if ev n (p j) v = true then 1 else 0)
        = (if ev n (p j) 0 = true then 1 else 0)
          + (∑ v ∈ Finset.Ico 1 (m - 1), (if ev n (p j) v = true then 1 else 0))
          + (if ev n (p j) (m - 1) = true then 1 else 0) := by
      obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
      rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      simp
    have hcr := hcross j
    rw [Finset.card_filter] at hcr
    have h0 : ev n (p j) 0 = (p j 0 != p j 1) := hevv j 0 (by omega)
    have hlast : (if ev n (p j) (m - 1) = true then 1 else 0)
        = (if p j 0 ≠ p j (m - 1 - 1 + 1) then 1 else 0) := by
      have e : m - 1 - 1 + 1 = m - 1 := by omega
      rw [e]
      have h5 : p j ((m - 1 + 1) % n) = p j 0 := by
        by_cases hmn' : m = n
        · have : m - 1 + 1 = n := by omega
          rw [this, Nat.mod_self]
        · have : (m - 1 + 1) % n = m := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [this]; exact htail j (n - m - 1) m (by omega) le_rfl
      unfold ev
      rw [h5]
      cases p j 0 <;> cases p j (m - 1) <;> simp
    have hpt : ∑ v ∈ Finset.Ico 1 (m - 1),
        ((if p j 0 ≠ p j (v - 1 + 1) then 1 else 0) + (if p j 0 ≠ p j (v + 1) then 1 else 0)
          + (if ev n (p j) v = true then 1 else 0))
        = 2 * ∑ v ∈ Finset.Ico 1 (m - 1),
          (if (p j 0 ≠ p j v ∨ p j 0 ≠ p j (v + 1)) then 1 else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      have hv' := Finset.mem_Ico.mp hv
      have e : v - 1 + 1 = v := by omega
      rw [e, hevv j v (by omega)]
      exact bool_cov _ _ _
    rw [Finset.sum_add_distrib] at hpt
    have h00 : (if ev n (p j) 0 = true then 1 else 0) = (if p j 0 ≠ p j (0 + 1) then 1 else 0) := by
      rw [h0]; cases p j 0 <;> cases p j (0 + 1) <;> simp
    beta_reduce at hG
    omega
  have htot : (m - 2) * (3 * k + 2) + 2 * (2 * k + 1) ≤ ∑ j, cnt n (p j) + h := by
    have h1 : ∑ j : Fin h, ((∑ v ∈ Finset.Ico 1 (m - 1),
        (if (p j 0 ≠ p j v ∨ p j 0 ≠ p j (v + 1)) then 1 else 0))
      + (if ev n (p j) 0 = true then 1 else 0) + (if ev n (p j) (m - 1) = true then 1 else 0))
        ≤ ∑ j : Fin h, (cnt n (p j) + 1) := Finset.sum_le_sum (fun j _ => hper j)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_comm] at h1
    simp only [← Finset.card_filter] at h1
    have h2 : (m - 2) * (3 * k + 2) ≤ ∑ v ∈ Finset.Ico 1 (m - 1),
        (Finset.univ.filter (fun j => p j 0 ≠ p j v ∨ p j 0 ≠ p j (v + 1))).card := by
      calc (m - 2) * (3 * k + 2) = ∑ _v ∈ Finset.Ico 1 (m - 1), (3 * k + 2) := by
            have e : m - 1 - 1 = m - 2 := by omega
            rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, e]
        _ ≤ _ := Finset.sum_le_sum (fun v hv => by
            have hv' := Finset.mem_Ico.mp hv
            exact hcov v hv'.1 (by omega))
    have h3 := hdeg 0 (by omega)
    have h4 := hdeg (m - 1) (by omega)
    have hh : ∑ _x : Fin h, 1 = h := by simp
    rw [hh] at h1
    omega
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  have hid := ident m' k
  have e1 : m' + 2 - 2 = m' := by omega
  have e2 : m' + 2 - 1 = m' + 1 := by omega
  rw [e1] at htot
  rw [e2] at hsum1 ⊢
  generalize (2 * k + 1) * (m' + 1) = X at *
  generalize (k + 1) * (m' + 2) = Y at *
  generalize m' * (3 * k + 2) = Z at *
  omega
def cyc (m i : ℕ) : ℕ × ℕ := if i < m - 1 then (i, i + 1) else (0, m - 1)

def ch (s e : ℕ) : ℕ × ℕ :=
  if e < s then (2 * e - 1, 2 * e + 2)
  else if e = s then (2 * s - 1, 2 * s + 1) else (e + s, e + s + 1)

def edge (m k s j : ℕ) : ℕ × ℕ :=
  if j < k * m then cyc m (j % m)
  else if j < k * m + (m - 1 - s) then ch s (j - k * m) else (0, 0)

theorem cyc_lt (m i : ℕ) (h : i < m - 1) : cyc m i = (i, i + 1) := by
  unfold cyc; rw [if_pos h]

theorem cyc_ge (m i : ℕ) (h : ¬ i < m - 1) : cyc m i = (0, m - 1) := by
  unfold cyc; rw [if_neg h]

theorem edge_lo (m k s j : ℕ) (h : j < k * m) : edge m k s j = cyc m (j % m) := by
  unfold edge; rw [if_pos h]

theorem edge_mid (m k s e : ℕ) (h : e < m - 1 - s) : edge m k s (k * m + e) = ch s e := by
  have h1 : ¬ (k * m + e < k * m) := by omega
  have h2 : k * m + e < k * m + (m - 1 - s) := by omega
  unfold edge; rw [if_neg h1, if_pos h2, Nat.add_sub_cancel_left]

theorem edge_hi (m k s x : ℕ) : edge m k s (k * m + (m - 1 - s) + x) = (0, 0) := by
  have h1 : ¬ (k * m + (m - 1 - s) + x < k * m) := by omega
  have h2 : ¬ (k * m + (m - 1 - s) + x < k * m + (m - 1 - s)) := by omega
  unfold edge; rw [if_neg h1, if_neg h2]

theorem const_run (u : ℕ → Bool) (a : ℕ) :
    ∀ b, a ≤ b → (∀ i, a ≤ i → i < b → u i = u (i + 1)) → u a = u b := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => intro _; rfl
  | succ b hb ih =>
    intro h
    rw [ih (fun i h1 h2 => h i h1 (by omega))]
    exact h b hb (by omega)

theorem fc (u : ℕ → Bool) (a b c : ℕ) (hac : a ≤ c) (hcb : c < b) (hc : u c ≠ u (c + 1))
    (h : ∀ i, a ≤ i → i < b → i ≠ c → u i = u (i + 1)) : u a ≠ u b := by
  have h1 := const_run u a c hac (fun i h1 h2 => h i h1 (by omega) (by omega))
  have h2 := const_run u (c + 1) b (by omega) (fun i h1 h2 => h i (by omega) h2 (by omega))
  rw [h1, ← h2]; exact hc

theorem sum_mod (f : ℕ → ℕ) (m : ℕ) (hm : 0 < m) :
    ∀ k, ∑ j ∈ Finset.range (k * m), f (j % m) = k * ∑ i ∈ Finset.range m, f i := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.succ_mul]
    congr 1
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]

theorem sep (m s c d : ℕ) (hs : 2 * s + 2 ≤ m) (hcd : c < d) (hd : d < m - 1) :
    ∃ e, e < m - 1 - s ∧ (((ch s e).1 ≤ c ∧ c < (ch s e).2 ∧ (ch s e).2 ≤ d) ∨
      (c < (ch s e).1 ∧ (ch s e).1 ≤ d ∧ d < (ch s e).2 ∧ (ch s e).2 ≤ m - 1)) := by
  by_cases h1 : 2 * s + 1 ≤ c
  · refine ⟨c - s, by omega, Or.inl ?_⟩
    have : ch s (c - s) = (c - s + s, c - s + s + 1) := by
      unfold ch; rw [if_neg (by omega), if_neg (by omega)]
    rw [this]; dsimp only; omega
  · by_cases h2 : c % 2 = 1
    · refine ⟨c / 2, by omega, Or.inl ?_⟩
      have : ch s (c / 2) = (2 * (c / 2) - 1, 2 * (c / 2) + 2) := by
        unfold ch; rw [if_pos (by omega)]
      rw [this]; dsimp only; omega
    · by_cases h3 : c + 2 ≤ d ∨ c = 2 * s
      · refine ⟨c / 2, by omega, Or.inl ?_⟩
        by_cases h4 : c / 2 < s
        · have : ch s (c / 2) = (2 * (c / 2) - 1, 2 * (c / 2) + 2) := by
            unfold ch; rw [if_pos h4]
          rw [this]; dsimp only; omega
        · have : ch s (c / 2) = (2 * s - 1, 2 * s + 1) := by
            unfold ch; rw [if_neg h4, if_pos (by omega)]
          rw [this]; dsimp only; omega
      · refine ⟨c / 2 + 1, by omega, Or.inr ?_⟩
        by_cases h4 : c / 2 + 1 < s
        · have : ch s (c / 2 + 1) = (2 * (c / 2 + 1) - 1, 2 * (c / 2 + 1) + 2) := by
            unfold ch; rw [if_pos h4]
          rw [this]; dsimp only; omega
        · have : ch s (c / 2 + 1) = (2 * s - 1, 2 * s + 1) := by
            unfold ch; rw [if_neg h4, if_pos (by omega)]
          rw [this]; dsimp only; omega

theorem cov1 (m s c : ℕ) (hs : 2 * s + 2 ≤ m) (hc : c < m - 1) :
    ∃ e, e < m - 1 - s ∧ (ch s e).1 ≤ c ∧ c < (ch s e).2 ∧ (ch s e).2 ≤ m - 1 := by
  by_cases h1 : 2 * s + 1 ≤ c
  · refine ⟨c - s, by omega, ?_⟩
    have : ch s (c - s) = (c - s + s, c - s + s + 1) := by
      unfold ch; rw [if_neg (by omega), if_neg (by omega)]
    rw [this]; dsimp only; omega
  · refine ⟨c / 2, by omega, ?_⟩
    by_cases h4 : c / 2 < s
    · have : ch s (c / 2) = (2 * (c / 2) - 1, 2 * (c / 2) + 2) := by
        unfold ch; rw [if_pos h4]
      rw [this]; dsimp only; omega
    · have : ch s (c / 2) = (2 * s - 1, 2 * s + 1) := by
        unfold ch; rw [if_neg h4, if_pos (by omega)]
      rw [this]; dsimp only; omega

theorem edge_bd (m k s j : ℕ) (hm : 2 ≤ m) (hs : 2 * s + 2 ≤ m) :
    (edge m k s j).1 ≤ (edge m k s j).2 ∧ (edge m k s j).2 ≤ m - 1 := by
  unfold edge cyc ch
  split_ifs <;> dsimp only <;> omega

theorem fire_cnt (m k s h : ℕ) (hm : 2 ≤ m) (hk : 0 < k) (hs : 2 * s + 2 ≤ m)
    (hh : k * m + (m - 1 - s) ≤ h) (u : ℕ → Bool)
    (hu : ¬ ∀ x y, x < m → y < m → u x = u y) :
    2 * k + 1 ≤ ∑ j ∈ Finset.range h,
      (if u (edge m k s j).1 ≠ u (edge m k s j).2 then 1 else 0) := by
  have hsplit : (∑ j ∈ Finset.range (k * m), (if u (cyc m (j % m)).1 ≠ u (cyc m (j % m)).2 then 1 else 0))
      + (∑ e ∈ Finset.range (m - 1 - s), (if u (ch s e).1 ≠ u (ch s e).2 then 1 else 0))
      ≤ ∑ j ∈ Finset.range h, (if u (edge m k s j).1 ≠ u (edge m k s j).2 then 1 else 0) := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset (Finset.range_mono hh))
    rw [Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [edge_lo m k s j (Finset.mem_range.mp hj)]
    · refine Finset.sum_congr rfl (fun e he => ?_)
      rw [edge_mid m k s e (Finset.mem_range.mp he)]
  rw [sum_mod (fun i => if u (cyc m i).1 ≠ u (cyc m i).2 then 1 else 0) m (by omega) k] at hsplit
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  have hM : M + 1 - 1 = M := by omega
  rw [hM] at hsplit
  have hcyc : ∑ i ∈ Finset.range (M + 1), (if u (cyc (M + 1) i).1 ≠ u (cyc (M + 1) i).2 then 1 else 0)
      = (∑ i ∈ Finset.range M, (if u i ≠ u (i + 1) then 1 else 0))
        + (if u 0 ≠ u M then 1 else 0) := by
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [cyc_lt (M + 1) i (by have := Finset.mem_range.mp hi; omega)]
    · rw [cyc_ge (M + 1) M (by omega), hM]
  rw [hcyc, ← Finset.card_filter] at hsplit
  have hnotin : ∀ i, i < M → i ∉ (Finset.range M).filter (fun i => u i ≠ u (i + 1)) →
      u i = u (i + 1) := by
    intro i hi h
    by_contra hne
    exact h (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hne⟩)
  have hpos : 1 ≤ ((Finset.range M).filter (fun i => u i ≠ u (i + 1))).card := by
    by_contra h0
    have he : (Finset.range M).filter (fun i => u i ≠ u (i + 1)) = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    apply hu
    intro x y hx hy
    have hx0 := const_run u 0 x (by omega)
      (fun i _ h2 => hnotin i (by omega) (by rw [he]; exact Finset.notMem_empty i))
    have hy0 := const_run u 0 y (by omega)
      (fun i _ h2 => hnotin i (by omega) (by rw [he]; exact Finset.notMem_empty i))
    rw [← hx0, ← hy0]
  have hone : ∀ e, e < M + 1 - 1 - s → u (ch s e).1 ≠ u (ch s e).2 →
      1 ≤ ∑ e ∈ Finset.range (M + 1 - 1 - s), (if u (ch s e).1 ≠ u (ch s e).2 then 1 else 0) := by
    intro e he hf
    have h1 := Finset.single_le_sum
      (f := fun e => if u (ch s e).1 ≠ u (ch s e).2 then 1 else 0)
      (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr he)
    rw [if_pos hf] at h1
    exact h1
  rw [hM] at hone
  have htwo : ∀ c d, c < d →
      (Finset.range M).filter (fun i => u i ≠ u (i + 1)) = {c, d} →
      1 ≤ ∑ e ∈ Finset.range (M - s), (if u (ch s e).1 ≠ u (ch s e).2 then 1 else 0) := by
    intro c d hcd hCs
    have hc := Finset.mem_filter.mp (by rw [hCs]; simp : c ∈ (Finset.range M).filter (fun i => u i ≠ u (i + 1)))
    have hd := Finset.mem_filter.mp (by rw [hCs]; simp : d ∈ (Finset.range M).filter (fun i => u i ≠ u (i + 1)))
    have hcM := Finset.mem_range.mp hc.1
    have hdM := Finset.mem_range.mp hd.1
    obtain ⟨e, he, h1 | h1⟩ := sep (M + 1) s c d hs hcd (by omega)
    · apply hone e (by omega)
      apply fc u _ _ c h1.1 h1.2.1 hc.2
      intro i hi1 hi2 hne
      apply hnotin i (by omega)
      rw [hCs, Finset.mem_insert, Finset.mem_singleton]
      omega
    · apply hone e (by omega)
      apply fc u _ _ d h1.2.1 h1.2.2.1 hd.2
      intro i hi1 hi2 hne
      apply hnotin i (by omega)
      rw [hCs, Finset.mem_insert, Finset.mem_singleton]
      omega
  generalize hN : ((Finset.range M).filter (fun i => u i ≠ u (i + 1))).card = N at hsplit hpos
  rcases (by omega : N = 1 ∨ N = 2 ∨ 3 ≤ N) with h1 | h2 | h3
  · obtain ⟨c, hCs⟩ := Finset.card_eq_one.mp (hN.trans h1)
    have hc := Finset.mem_filter.mp (by rw [hCs]; simp : c ∈ (Finset.range M).filter (fun i => u i ≠ u (i + 1)))
    have hcM := Finset.mem_range.mp hc.1
    have hoth : ∀ i, i < M → i ≠ c → u i = u (i + 1) := by
      intro i hi hne
      apply hnotin i hi
      rw [hCs, Finset.mem_singleton]; exact hne
    have hchord : u 0 ≠ u M := fc u 0 M c (Nat.zero_le _) hcM hc.2 (fun i _ hi hne => hoth i hi hne)
    obtain ⟨e, he, h4⟩ := cov1 (M + 1) s c hs (by omega)
    have h5 := hone e (by omega) (fc u _ _ c h4.1 h4.2.1 hc.2
      (fun i _ hi hne => hoth i (by omega) hne))
    rw [if_pos hchord, h1] at hsplit
    have : k * (1 + 1) = 2 * k := by ring
    omega
  · obtain ⟨x, y, hxy, hCs⟩ := Finset.card_eq_two.mp (hN.trans h2)
    have h5 : 1 ≤ ∑ e ∈ Finset.range (M - s), (if u (ch s e).1 ≠ u (ch s e).2 then 1 else 0) := by
      rcases Nat.lt_or_gt_of_ne hxy with h | h
      · exact htwo x y h hCs
      · exact htwo y x h (by rw [hCs, Finset.pair_comm])
    rw [h2] at hsplit
    have h6 : k * 2 ≤ k * (2 + if u 0 ≠ u M then 1 else 0) := Nat.mul_le_mul_left k (by omega)
    omega
  · have h6 : k * 3 ≤ k * (N + if u 0 ≠ u M then 1 else 0) := Nat.mul_le_mul_left k (by omega)
    omega

theorem chainlen : ∀ s : ℕ, (∑ e ∈ Finset.range s, (2 * e + 2 - (2 * e - 1)))
    + (2 * s + 1 - (2 * s - 1)) = 3 * s + 1 := by
  intro s
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ]; omega

theorem ch_len (s t : ℕ) :
    ∑ e ∈ Finset.range (s + 1 + t), ((ch s e).2 - (ch s e).1) = 3 * s + 1 + t := by
  rw [Finset.sum_range_add, Finset.sum_range_succ]
  have h1 : ∑ e ∈ Finset.range s, ((ch s e).2 - (ch s e).1)
      = ∑ e ∈ Finset.range s, (2 * e + 2 - (2 * e - 1)) := by
    refine Finset.sum_congr rfl (fun e he => ?_)
    unfold ch; rw [if_pos (Finset.mem_range.mp he)]
  have h2 : (ch s s).2 - (ch s s).1 = 2 * s + 1 - (2 * s - 1) := by
    unfold ch; rw [if_neg (by omega), if_pos rfl]
  have h3 : ∑ x ∈ Finset.range t, ((ch s (s + 1 + x)).2 - (ch s (s + 1 + x)).1) = t := by
    have : ∀ x ∈ Finset.range t, (ch s (s + 1 + x)).2 - (ch s (s + 1 + x)).1 = 1 := by
      intro x _
      unfold ch; rw [if_neg (by omega), if_neg (by omega)]; dsimp only; omega
    rw [Finset.sum_congr rfl this]; simp
  rw [h1, h2, h3]
  have := chainlen s
  omega

theorem cost_sum (m k s h : ℕ) (hm : 2 ≤ m) (hs : 2 * s + 2 ≤ m)
    (hh : k * m + (m - 1 - s) ≤ h) :
    ∑ j ∈ Finset.range h, ((edge m k s j).2 - (edge m k s j).1)
      = k * (2 * (m - 1)) + (m - 1 + s) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∑ j ∈ Finset.range (k * m), ((edge m k s j).2 - (edge m k s j).1)
      = k * (2 * (m - 1)) := by
    have e1 : ∑ j ∈ Finset.range (k * m), ((edge m k s j).2 - (edge m k s j).1)
        = ∑ j ∈ Finset.range (k * m), ((cyc m (j % m)).2 - (cyc m (j % m)).1) := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [edge_lo m k s j (Finset.mem_range.mp hj)]
    rw [e1, sum_mod (fun i => (cyc m i).2 - (cyc m i).1) m (by omega) k]
    congr 1
    obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
    have hM : M + 1 - 1 = M := by omega
    rw [Finset.sum_range_succ, hM]
    have : ∀ i ∈ Finset.range M, (cyc (M + 1) i).2 - (cyc (M + 1) i).1 = 1 := by
      intro i hi
      rw [cyc_lt (M + 1) i (by have := Finset.mem_range.mp hi; omega)]; dsimp only; omega
    rw [Finset.sum_congr rfl this]
    have h2 : (cyc (M + 1) M).2 - (cyc (M + 1) M).1 = M := by
      rw [cyc_ge (M + 1) M (by omega)]; dsimp only; omega
    rw [h2]; simp; omega
  have h2 : ∑ x ∈ Finset.range (m - 1 - s), ((edge m k s (k * m + x)).2 - (edge m k s (k * m + x)).1)
      = m - 1 + s := by
    have e1 : ∑ x ∈ Finset.range (m - 1 - s), ((edge m k s (k * m + x)).2 - (edge m k s (k * m + x)).1)
        = ∑ x ∈ Finset.range (m - 1 - s), ((ch s x).2 - (ch s x).1) := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [edge_mid m k s x (Finset.mem_range.mp hx)]
    have e2 : m - 1 - s = s + 1 + (m - 2 - 2 * s) := by omega
    rw [e1, e2, ch_len]; omega
  have h3 : ∑ x ∈ Finset.range r',
      ((edge m k s (k * m + (m - 1 - s) + x)).2 - (edge m k s (k * m + (m - 1 - s) + x)).1) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    simp [edge_hi]
  rw [h1, h2, h3]; omega

theorem con {m k h budget : ℕ} (hm : 2 ≤ m) (hk : 0 < k)
    (h1 : (2 * k + 1) * m ≤ 2 * h)
    (h2 : (2 * k + 1) * (m - 1) + ((k + 1) * m - 1 - h) ≤ budget) :
    ∃ a b : ℕ → ℕ, (∀ j, a j ≤ b j ∧ b j < m) ∧
      (∑ j ∈ Finset.range h, (b j - a j)) ≤ budget ∧
      ∀ u : ℕ → Bool, ¬ (∀ x y, x < m → y < m → u x = u y) →
        2 * k + 1 ≤ ∑ j ∈ Finset.range h, (if u (a j) ≠ u (b j) then 1 else 0) := by
  have e1 : (2 * k + 1) * m = 2 * (k * m) + m := by ring
  have e2 : (k + 1) * m = k * m + m := by ring
  have e3 : (2 * k + 1) * (m - 1) = k * (2 * (m - 1)) + (m - 1) := by ring
  rw [e1] at h1
  rw [e2, e3] at h2
  have hs : 2 * (k * m + m - 1 - h) + 2 ≤ m := by omega
  have hh : k * m + (m - 1 - (k * m + m - 1 - h)) ≤ h := by omega
  refine ⟨fun j => (edge m k (k * m + m - 1 - h) j).1, fun j => (edge m k (k * m + m - 1 - h) j).2,
    ?_, ?_, ?_⟩
  · intro j
    have := edge_bd m k (k * m + m - 1 - h) j hm hs
    exact ⟨this.1, lt_of_le_of_lt this.2 (by omega)⟩
  · rw [cost_sum m k _ h hm hs hh]; omega
  · intro u hu
    exact fire_cnt m k _ h hm hk hs hh u hu
def cntA (n : ℕ) (u p : ℕ → Bool) : ℕ :=
  ((Finset.range n).filter (fun x => u x = true ∧ p x = true)).card

def stc (n : ℕ) (p : ℕ → Bool) : ℕ :=
  ((Finset.range n).filter (fun x => p x = false ∧ p ((x + 1) % n) = true)).card

def fcount (h : ℕ) (a b : ℕ → ℕ) (u : ℕ → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin h)).filter (fun j : Fin h => u (a j.val) ≠ u (b j.val))).card

theorem mem_cnt (n : ℕ) (p : ℕ → Bool) (x : ℕ) :
    x ∈ (Finset.range n).filter (fun x => p x = true) ↔ x < n ∧ p x = true := by
  rw [Finset.mem_filter, Finset.mem_range]

theorem mem_cntA (n : ℕ) (u p : ℕ → Bool) (x : ℕ) :
    x ∈ (Finset.range n).filter (fun x => u x = true ∧ p x = true) ↔
      x < n ∧ u x = true ∧ p x = true := by
  rw [Finset.mem_filter, Finset.mem_range]

theorem mem_stc (n : ℕ) (p : ℕ → Bool) (x : ℕ) :
    x ∈ (Finset.range n).filter (fun x => p x = false ∧ p ((x + 1) % n) = true) ↔
      x < n ∧ p x = false ∧ p ((x + 1) % n) = true := by
  rw [Finset.mem_filter, Finset.mem_range]

theorem mem_fcount (h : ℕ) (a b : ℕ → ℕ) (u : ℕ → Bool) (j : Fin h) :
    j ∈ (Finset.univ : Finset (Fin h)).filter (fun j : Fin h => u (a j.val) ≠ u (b j.val)) ↔
      u (a j.val) ≠ u (b j.val) := by
  rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem mem_fire {h : ℕ} (n : ℕ) (p : Fin h → ℕ → Bool) (u : ℕ → Bool) (j : Fin h) :
    j ∈ Finset.univ.filter (fun j => fireB n (p j) u = true) ↔ fireB n (p j) u = true := by
  rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem nx_inj (n a b : ℕ) (ha : a < n) (hb : b < n) (h : (a + 1) % n = (b + 1) % n) : a = b := by
  rcases Nat.lt_or_ge (a + 1) n with h1 | h1 <;> rcases Nat.lt_or_ge (b + 1) n with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · have hb' : b + 1 = n := by omega
    rw [Nat.mod_eq_of_lt h1, hb', Nat.mod_self] at h; omega
  · have ha' : a + 1 = n := by omega
    rw [Nat.mod_eq_of_lt h2, ha', Nat.mod_self] at h; omega
  · omega

def nxF (n : ℕ) (hn : 0 < n) (x : Fin n) : Fin n := ⟨(x.val + 1) % n, Nat.mod_lt _ hn⟩

theorem nxF_inj (n : ℕ) (hn : 0 < n) : Function.Injective (nxF n hn) := by
  intro x y h
  have := congrArg Fin.val h
  exact Fin.ext (nx_inj n x.val y.val x.2 y.2 this)

theorem nxF_surj (n : ℕ) (hn : 0 < n) : Function.Surjective (nxF n hn) :=
  Finite.surjective_of_injective (nxF_inj n hn)

theorem par3 (n : ℕ) (u p : ℕ → Bool) :
    (cntA n u p % 2 ≠ cntA n u (fun x => p ((x + 1) % n)) % 2) ↔ fireB n p u = true := by
  unfold cntA fireB
  rw [decide_eq_true_eq]
  beta_reduce
  have h : ((Finset.range n).filter (fun x => u x = true ∧ p x = true)).card
      + ((Finset.range n).filter (fun x => u x = true ∧ p ((x + 1) % n) = true)).card
      = ((Finset.range n).filter (fun x => u x = true ∧ ev n p x = true)).card
        + 2 * ((Finset.range n).filter
          (fun x => u x = true ∧ p x = true ∧ p ((x + 1) % n) = true)).card := by
    simp only [Finset.card_filter]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    unfold ev
    cases u x <;> cases p x <;> cases p ((x + 1) % n) <;> simp
  omega

theorem rot (n : ℕ) (hn : 0 < n) (f : ℕ → ℕ) :
    ∑ x ∈ Finset.range n, f ((x + 1) % n) = ∑ x ∈ Finset.range n, f x := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ, Nat.mod_self, Finset.sum_range_succ']
  congr 1
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [Nat.mod_eq_of_lt (by have := Finset.mem_range.mp hx; omega)]

theorem evcount (n : ℕ) (hn : 0 < n) (p : ℕ → Bool) : evc n p = 2 * stc n p := by
  unfold evc stc
  have h1 := rot n hn (fun x => if p x = true then 1 else 0)
  have h2 : ∑ x ∈ Finset.range n,
      ((if ev n p x = true then 1 else 0) + (if p ((x + 1) % n) = true then 1 else 0))
      = ∑ x ∈ Finset.range n,
        (2 * (if (p x = false ∧ p ((x + 1) % n) = true) then 1 else 0)
          + (if p x = true then 1 else 0)) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    unfold ev
    cases p x <;> cases p ((x + 1) % n) <;> simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  simp only [Finset.card_filter]
  beta_reduce at h1
  omega

def iv (a b x : ℕ) : Bool := decide (a < x ∧ x ≤ b)

theorem iv_lt (n a b x : ℕ) (hb : b < n) (h : iv a b x = true) : x < n := by
  unfold iv at h
  rw [decide_eq_true_eq] at h
  omega

theorem iv_cnt (n a b : ℕ) (hb : b < n) : cnt n (iv a b) = b - a := by
  unfold cnt
  have : (Finset.range n).filter (fun x => iv a b x = true) = Finset.Ioc a b := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, iv, decide_eq_true_eq, Finset.mem_Ioc]
    omega
  rw [this, Nat.card_Ioc]

theorem iv_start (n a b : ℕ) (hb : b < n) : stc n (iv a b) ≤ 1 := by
  unfold stc
  refine le_trans (Finset.card_le_card (t := {a}) ?_) (by simp)
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_range, iv, decide_eq_true_eq,
    decide_eq_false_iff_not] at hx
  rw [Finset.mem_singleton]
  obtain ⟨hxn, h1, h2⟩ := hx
  rcases Nat.lt_or_ge (x + 1) n with h3 | h3
  · rw [Nat.mod_eq_of_lt h3] at h2; omega
  · have : x + 1 = n := by omega
    rw [this, Nat.mod_self] at h2; omega

theorem iv_ev (n a b x : ℕ) (hab : a < b) (hb : b < n) (hx : x < n) :
    ev n (iv a b) x = true ↔ (x = a ∨ x = b) := by
  unfold ev iv
  rw [bne_iff_ne, Ne, decide_eq_decide]
  rcases Nat.lt_or_ge (x + 1) n with h3 | h3
  · rw [Nat.mod_eq_of_lt h3]; omega
  · have : x + 1 = n := by omega
    rw [this, Nat.mod_self]; omega

theorem iv_fire (n a b : ℕ) (u : ℕ → Bool) (hab : a ≤ b) (hb : b < n) :
    fireB n (iv a b) u = true ↔ u a ≠ u b := by
  unfold fireB
  rw [decide_eq_true_eq]
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · have : (Finset.range n).filter (fun x => u x = true ∧ ev n (iv a a) x = true) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      rintro ⟨_, _, h⟩
      unfold ev iv at h
      rw [bne_iff_ne] at h
      apply h
      have e1 : ¬ (a < x ∧ x ≤ a) := by omega
      have e2 : ¬ (a < (x + 1) % n ∧ (x + 1) % n ≤ a) := by omega
      simp [e1, e2]
    rw [this]; simp
  · have hS : (Finset.range n).filter (fun x => u x = true ∧ ev n (iv a b) x = true)
        = ({a, b} : Finset ℕ).filter (fun x => u x = true) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hu, he⟩; exact ⟨(iv_ev n a b x hlt hb hx).mp he, hu⟩
      · rintro ⟨hx, hu⟩
        have hxn : x < n := by omega
        exact ⟨hxn, hu, (iv_ev n a b x hlt hb hxn).mpr hx⟩
    rw [hS, Finset.filter_insert, Finset.filter_singleton]
    have hne : a ≠ b := by omega
    cases hua : u a <;> cases hub : u b <;> simp [hne]

theorem fire_congr (n : ℕ) (p u u' : ℕ → Bool) (h : ∀ x, x < n → u x = u' x) :
    fireB n p u = fireB n p u' := by
  unfold fireB
  have : (Finset.range n).filter (fun x => u x = true ∧ ev n p x = true)
      = (Finset.range n).filter (fun x => u' x = true ∧ ev n p x = true) :=
    Finset.filter_congr (fun x hx => by rw [h x (Finset.mem_range.mp hx)])
  rw [this]

theorem con2 {m k h budget : ℕ} (hm : 2 ≤ m) (hk : 0 < k)
    (h1 : (2 * k + 1) * m ≤ 2 * h)
    (h2 : (2 * k + 1) * (m - 1) + ((k + 1) * m - 1 - h) ≤ budget) :
    ∃ a b : ℕ → ℕ, (∀ j, a j ≤ b j ∧ b j < m) ∧
      (∑ j : Fin h, (b j - a j)) ≤ budget ∧
      ∀ u : ℕ → Bool, ¬ (∀ x y, x < m → y < m → u x = u y) → 2 * k + 1 ≤ fcount h a b u := by
  obtain ⟨a, b, hab, hc, hf⟩ := con hm hk h1 h2
  refine ⟨a, b, hab, ?_, ?_⟩
  · rw [Fin.sum_univ_eq_sum_range (fun j => b j - a j) h]; exact hc
  · intro u hu
    have := hf u hu
    unfold fcount
    rw [Finset.card_filter,
      Fin.sum_univ_eq_sum_range (fun j => if u (a j) ≠ u (b j) then 1 else 0) h]
    exact this

def bp {n : ℕ} [dec : ∀ p : Prop, Decidable p] (P : Finset (Fin n)) (x : ℕ) : Bool :=
  decide (∃ hx : x < n, (⟨x, hx⟩ : Fin n) ∈ P)

theorem bp_iff {n : ℕ} [dec : ∀ p : Prop, Decidable p] (P : Finset (Fin n)) (x : ℕ)
    (hx : x < n) : bp P x = true ↔ (⟨x, hx⟩ : Fin n) ∈ P := by
  unfold bp
  rw [decide_eq_true_eq]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hx, h⟩⟩

theorem tr {n : ℕ} [dec : ∀ p : Prop, Decidable p] (Q : Finset (Fin n)) :
    Q.card = cnt n (bp Q) := by
  unfold cnt
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x
  rw [Finset.mem_map, mem_cnt]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a.2, (bp_iff Q a.val a.2).mpr ha⟩
  · rintro ⟨hx, h⟩; exact ⟨⟨x, hx⟩, (bp_iff Q x hx).mp h, rfl⟩

theorem trA {n : ℕ} [dec : ∀ p : Prop, Decidable p] (U P : Finset (Fin n)) :
    (U ∩ P).card = cntA n (bp U) (bp P) := by
  unfold cntA
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x
  rw [Finset.mem_map, mem_cntA]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [Finset.mem_inter] at ha
    exact ⟨a.2, (bp_iff U a.val a.2).mpr ha.1, (bp_iff P a.val a.2).mpr ha.2⟩
  · rintro ⟨hx, h1, h2⟩
    exact ⟨⟨x, hx⟩, Finset.mem_inter.mpr ⟨(bp_iff U x hx).mp h1, (bp_iff P x hx).mp h2⟩, rfl⟩

theorem trS {n : ℕ} [dec : ∀ p : Prop, Decidable p] (hn : 0 < n) (U P : Finset (Fin n)) :
    ((Finset.univ.filter (fun x : Fin n => ∃ y ∈ U, x.val = (y.val+1) % n)) ∩ P).card
      = cntA n (bp U) (fun x => bp P ((x + 1) % n)) := by
  unfold cntA
  symm
  apply Finset.card_bij
    (fun x hx => nxF n hn ⟨x, ((mem_cntA n _ _ x).mp hx).1⟩)
  · intro x hx
    have hx' := (mem_cntA n _ _ x).mp hx
    have hxn := hx'.1
    rw [Finset.mem_inter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, ⟨⟨x, hxn⟩, (bp_iff U x hxn).mp hx'.2.1, rfl⟩⟩,
      (bp_iff P ((x + 1) % n) (Nat.mod_lt _ hn)).mp hx'.2.2⟩
  · intro x hx y hy hxy
    have := nxF_inj n hn hxy
    exact congrArg Fin.val this
  · intro z hz
    rw [Finset.mem_inter, Finset.mem_filter] at hz
    obtain ⟨⟨_, y, hy, hzy⟩, hzP⟩ := hz
    have hz' : z = nxF n hn y := Fin.ext hzy
    refine ⟨y.val, (mem_cntA n _ _ _).mpr
      ⟨y.2, (bp_iff U y.val y.2).mpr hy, (bp_iff P _ (Nat.mod_lt _ hn)).mpr ?_⟩, hz'.symm⟩
    rw [hz'] at hzP
    exact hzP

theorem fire_bridge {n : ℕ} [dec : ∀ p : Prop, Decidable p] (hn : 0 < n)
    (U P : Finset (Fin n)) :
    ((U ∩ P).card % 2 ≠
      ((Finset.univ.filter (fun x : Fin n => ∃ y ∈ U, x.val = (y.val+1) % n)) ∩ P).card % 2) ↔
    fireB n (bp P) (bp U) = true := by
  rw [trA, trS hn, par3]

theorem st_bridge {n : ℕ} [dec : ∀ p : Prop, Decidable p] (hn : 0 < n) (P : Finset (Fin n)) :
    (P \ (Finset.univ.filter (fun x : Fin n => ∃ y ∈ P, x.val = (y.val+1) % n))).card
      = stc n (bp P) := by
  unfold stc
  symm
  apply Finset.card_bij
    (fun x hx => nxF n hn ⟨x, ((mem_stc n _ x).mp hx).1⟩)
  · intro x hx
    have hx' := (mem_stc n _ x).mp hx
    have hxn := hx'.1
    rw [Finset.mem_sdiff, Finset.mem_filter]
    refine ⟨(bp_iff P ((x + 1) % n) (Nat.mod_lt _ hn)).mp hx'.2.2, ?_⟩
    rintro ⟨_, y, hy, hzy⟩
    have hxy : x = y.val := nx_inj n x y.val hxn y.2 hzy
    have h1 : bp P x = true := by rw [hxy]; exact (bp_iff P y.val y.2).mpr hy
    rw [hx'.2.1] at h1
    exact Bool.false_ne_true h1
  · intro x hx y hy hxy
    have := nxF_inj n hn hxy
    exact congrArg Fin.val this
  · intro z hz
    rw [Finset.mem_sdiff, Finset.mem_filter] at hz
    obtain ⟨y, rfl⟩ := nxF_surj n hn z
    refine ⟨y.val, (mem_stc n _ _).mpr ⟨y.2, ?_, (bp_iff P _ (Nat.mod_lt _ hn)).mpr hz.1⟩, rfl⟩
    rw [Bool.eq_false_iff]
    intro hy
    exact hz.2 ⟨Finset.mem_univ _, y, (bp_iff P y.val y.2).mp hy, rfl⟩

theorem hid_bridge {n m : ℕ} [dec : ∀ p : Prop, Decidable p] (U : Finset (Fin n))
    (hmn : m ≤ n) :
    (∀ x y : Fin n, x.val < m → y.val < m → (x ∈ U ↔ y ∈ U)) ↔
      ∀ x y, x < m → y < m → bp U x = bp U y := by
  constructor
  · intro h x y hx hy
    rw [Bool.eq_iff_iff, bp_iff U x (lt_of_lt_of_le hx hmn), bp_iff U y (lt_of_lt_of_le hy hmn)]
    exact h ⟨x, _⟩ ⟨y, _⟩ hx hy
  · intro h x y hx hy
    have := h x.val y.val hx hy
    rw [Bool.eq_iff_iff, bp_iff U x.val x.2, bp_iff U y.val y.2] at this
    exact this

def ofu {n : ℕ} [dec : ∀ p : Prop, Decidable p] (u : ℕ → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n => u x.val = true)

theorem bp_ofu {n : ℕ} [dec : ∀ p : Prop, Decidable p] (u : ℕ → Bool) (x : ℕ) (hx : x < n) :
    bp (ofu (n := n) u) x = u x := by
  rw [Bool.eq_iff_iff, bp_iff _ x hx]
  unfold ofu
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem bp_ofu_eq {n : ℕ} [dec : ∀ p : Prop, Decidable p] (u : ℕ → Bool)
    (hu : ∀ x, u x = true → x < n) : bp (ofu (n := n) u) = u := by
  funext x
  by_cases hx : x < n
  · exact bp_ofu u x hx
  · rw [Bool.eq_iff_iff]
    constructor
    · intro h
      unfold bp at h
      rw [decide_eq_true_eq] at h
      exact absurd h.1 hx
    · intro h; exact absurd (hu x h) hx

theorem main' [dec : ∀ p : Prop, Decidable p] :
∀ n m k h budget : Nat, 2 ≤ m → m ≤ n → 2*(m-1) ≤ n → 0 < k →
  let Col := Finset (Fin n)
  let shift := fun U : Col => Finset.univ.filter (fun x : Fin n =>
    ∃ y ∈ U, x.val = (y.val+1) % n)
  let interval := fun p : Col => (p \ shift p).card ≤ 1
  let hidden := fun U : Col => ∀ x y : Fin n, x.val < m → y.val < m → (x ∈ U ↔ y ∈ U)
  let r := 2*k+1
  (∃ P : Fin h → Col, (∀ j, interval (P j)) ∧ (∑ j, (P j).card) ≤ budget ∧
    ∀ U : Col, let d := (Finset.univ.filter (fun j =>
      (U ∩ P j).card % 2 ≠ (shift U ∩ P j).card % 2)).card
    if hidden U then d = 0 else r ≤ d) ↔
    r*m ≤ 2*h ∧ r*(m-1) + ((k+1)*m-1-h) ≤ budget := by
  intro n m k h budget hm hmn hn2 hk
  dsimp only
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_two (le_trans hm hmn)
  constructor
  · rintro ⟨P, hint, hbud, hU⟩
    have key := lb (k := k) (fun j => bp (P j)) hm hmn hn2
      (fun j => by
        rw [evcount n hn, ← st_bridge hn (P j)]
        exact Nat.mul_le_mul_left 2 (hint j))
      (fun u hu j => by
        have hhid := (hid_bridge (ofu (n := n) u) hmn).mpr (fun x y hx hy => by
          rw [bp_ofu u x (lt_of_lt_of_le hx hmn), bp_ofu u y (lt_of_lt_of_le hy hmn)]
          exact hu x y hx hy)
        have h3 := hU (ofu u)
        rw [if_pos hhid] at h3
        have h5 := Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp h3) (Finset.mem_univ j)
        rw [Bool.eq_false_iff]
        intro hf
        apply h5
        rw [fire_bridge hn, fire_congr n _ _ u (fun x hx => bp_ofu u x hx)]
        exact hf)
      (fun u hu => by
        have hhid : ¬ (∀ x y : Fin n, x.val < m → y.val < m →
            (x ∈ ofu (n := n) u ↔ y ∈ ofu (n := n) u)) := fun hc => hu (fun x y hx hy => by
          have := (hid_bridge (ofu (n := n) u) hmn).mp hc x y hx hy
          rw [bp_ofu u x (lt_of_lt_of_le hx hmn), bp_ofu u y (lt_of_lt_of_le hy hmn)] at this
          exact this)
        have h3 := hU (ofu u)
        rw [if_neg hhid] at h3
        refine le_trans h3 (Finset.card_le_card ?_)
        intro j hj
        rw [mem_fire]
        have := (fire_bridge hn (ofu u) (P j)).mp (Finset.mem_filter.mp hj).2
        rw [fire_congr n _ _ u (fun x hx => bp_ofu u x hx)] at this
        exact this)
    refine ⟨key.1, le_trans (le_trans key.2 (le_of_eq ?_)) hbud⟩
    exact Finset.sum_congr rfl (fun j _ => (tr (P j)).symm)
  · rintro ⟨h1, h2⟩
    obtain ⟨a, b, hab, hcost, hfire⟩ := con2 (h := h) hm hk h1 h2
    have hbn : ∀ j, b j < n := fun j => lt_of_lt_of_le (hab j).2 hmn
    have hbp : ∀ j : ℕ, bp (ofu (n := n) (iv (a j) (b j))) = iv (a j) (b j) :=
      fun j => bp_ofu_eq _ (fun x hx => iv_lt n _ _ x (hbn j) hx)
    have hf : ∀ (U : Finset (Fin n)) (j : ℕ),
        ((U ∩ ofu (iv (a j) (b j))).card % 2 ≠
          ((Finset.univ.filter (fun x : Fin n => ∃ y ∈ U, x.val = (y.val+1) % n))
            ∩ ofu (iv (a j) (b j))).card % 2) ↔ bp U (a j) ≠ bp U (b j) := fun U j => by
      rw [fire_bridge hn, hbp, iv_fire n _ _ _ (hab j).1 (hbn j)]
    refine ⟨fun j => ofu (iv (a j.val) (b j.val)), ?_, ?_, ?_⟩
    · intro j
      rw [st_bridge hn, hbp]
      exact iv_start n _ _ (hbn j)
    · refine le_trans (le_of_eq ?_) hcost
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [tr, hbp, iv_cnt n _ _ (hbn j)]
    · intro U
      by_cases hh : (∀ x y : Fin n, x.val < m → y.val < m → (x ∈ U ↔ y ∈ U))
      · rw [if_pos hh, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ hj
        exact (hf U j).mp hj ((hid_bridge U hmn).mp hh _ _
          (lt_of_le_of_lt (hab j).1 (hab j).2) (hab j).2)
      · rw [if_neg hh]
        refine le_trans (hfire (bp U) (fun hc => hh ((hid_bridge U hmn).mpr hc))) ?_
        unfold fcount
        apply Finset.card_le_card
        intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hf U j.val).mpr ((mem_fcount h a b (bp U) j).mp hj)⟩

end PEqualNP.Outside.L_lib_1845

theorem PEqualNP.Outside.L_lib_1845 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n m k h budget : Nat, 2 ≤ m → m ≤ n → 2*(m-1) ≤ n → 0 < k →
  let Col := Finset (Fin n)
  let shift := fun U : Col => Finset.univ.filter (fun x : Fin n =>
    ∃ y ∈ U, x.val = (y.val+1) % n)
  let interval := fun p : Col => (p \ shift p).card ≤ 1
  let hidden := fun U : Col => ∀ x y : Fin n, x.val < m → y.val < m → (x ∈ U ↔ y ∈ U)
  let r := 2*k+1
  (∃ P : Fin h → Col, (∀ j, interval (P j)) ∧ (∑ j, (P j).card) ≤ budget ∧
    ∀ U : Col, let d := (Finset.univ.filter (fun j =>
      (U ∩ P j).card % 2 ≠ (shift U ∩ P j).card % 2)).card
    if hidden U then d = 0 else r ≤ d) ↔
    r*m ≤ 2*h ∧ r*(m-1) + ((k+1)*m-1-h) ≤ budget) :=
  @PEqualNP.Outside.L_lib_1845.main' Classical.propDecidable

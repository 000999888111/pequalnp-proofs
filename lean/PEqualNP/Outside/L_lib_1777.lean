import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas

namespace PEqualNP.Outside.L_lib_1777_aux

def cnt (i k : ℕ) : ℕ := ((Finset.range k).filter (fun r => r.testBit i = true)).card

theorem cnt_succ (i k : ℕ) : cnt i (k+1) = cnt i k + if k.testBit i = true then 1 else 0 := by
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]; simp
  · simp

theorem testBit_lt (b i : ℕ) (hb : b < 2*2^i) :
    (if b.testBit i = true then 1 else 0) = if 2^i ≤ b then 1 else 0 := by
  have hq0 : 0 < 2^i := by positivity
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h1 : b / 2^i < 2 := (Nat.div_lt_iff_lt_mul hq0).2 (by linarith)
  have h2 : 2^i ≤ b ↔ 1 ≤ b / 2^i := by rw [Nat.le_div_iff_mul_le hq0]; simp
  by_cases h : 2^i ≤ b
  · have : b / 2^i % 2 = 1 := by omega
    simp [this, h]
  · have : b / 2^i = 0 := Nat.div_eq_of_lt (by omega)
    simp [this, h]

theorem cnt_formula (i k : ℕ) : cnt i k = 2^i * (k / (2*2^i)) + (k % (2*2^i) - 2^i) := by
  have hq0 : 0 < 2^i := by positivity
  induction k with
  | zero => simp [cnt]
  | succ k ih =>
    rw [cnt_succ, ih]
    obtain ⟨a, b, hb, rfl⟩ : ∃ a b, b < 2*2^i ∧ k = 2*2^i*a + b :=
      ⟨k/(2*2^i), k %(2*2^i), Nat.mod_lt _ (by omega), (Nat.div_add_mod k (2*2^i)).symm⟩
    have tb : (2*2^i*a + b).testBit i = b.testBit i := by
      have : 2*2^i = 2^(i+1) := by ring
      rw [this, Nat.testBit_two_pow_mul_add a (by omega)]; simp
    rw [tb, testBit_lt b i hb]
    have e1 : (2*2^i*a + b) / (2*2^i) = a := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb]; simp
    have e2 : (2*2^i*a + b) % (2*2^i) = b := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    rw [e1, e2]
    clear ih
    rcases Nat.lt_or_ge (b+1) (2*2^i) with h | h
    · have f1 : (2*2^i*a + b + 1) / (2*2^i) = a := by
        rw [Nat.add_assoc, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h]; simp
      have f2 : (2*2^i*a + b + 1) % (2*2^i) = b + 1 := by
        rw [Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
      rw [f1, f2]
      split_ifs <;> omega
    · have hb' : b + 1 = 2*2^i := by omega
      have f1 : (2*2^i*a + b + 1) / (2*2^i) = a + 1 := by
        rw [Nat.add_assoc, hb', show 2*2^i*a + 2*2^i = 2*2^i*(a+1) by ring, Nat.mul_div_cancel_left _ (by omega)]
      have f2 : (2*2^i*a + b + 1) % (2*2^i) = 0 := by
        rw [Nat.add_assoc, hb', show 2*2^i*a + 2*2^i = 2*2^i*(a+1) by ring, Nat.mul_mod_right]
      rw [f1, f2, Nat.mul_add]
      split_ifs <;> omega

theorem cnt0 (k : ℕ) : cnt 0 k = k / 2 + (k % 2 - 1) := by
  rw [cnt_formula]; norm_num

theorem cnt1 (k : ℕ) : cnt 1 k = 2 * (k / 4) + (k % 4 - 2) := by
  rw [cnt_formula]; norm_num

theorem cnt2 (k : ℕ) : cnt 2 k = 4 * (k / 8) + (k % 8 - 4) := by
  rw [cnt_formula]; norm_num

theorem tie01 (k : ℕ) (h : k % 4 ≠ 2) : cnt 0 k = cnt 1 k := by
  rw [cnt0, cnt1]; omega

theorem tie12 (k : ℕ) (h : k % 4 = 2) : cnt 1 k = cnt 2 k := by
  rw [cnt1, cnt2]; omega

theorem lt_step (i k : ℕ) (h1 : 2^i < k % (4*2^i)) (h2 : k % (4*2^i) < 3*2^i) :
    cnt (i+1) k < cnt i k := by
  have hq0 : 0 < 2^i := by positivity
  rw [cnt_formula, cnt_formula, pow_succ]
  obtain ⟨a, s, hs, rfl⟩ : ∃ a s, s < 4*2^i ∧ k = 4*2^i*a + s :=
    ⟨k/(4*2^i), k %(4*2^i), Nat.mod_lt _ (by omega), (Nat.div_add_mod k (4*2^i)).symm⟩
  have m4 : (4*2^i*a + s) % (4*2^i) = s := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  rw [m4] at h1 h2
  have e1 : 2 * (2^i * 2) = 4*2^i := by ring
  have e2 : 2^i * 2 = 2*2^i := by ring
  rw [e1, e2, m4]
  have d4 : (4*2^i*a + s) / (4*2^i) = a := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs]; simp
  rw [d4]
  have r2 : 4*2^i*a + s = 2*2^i*(2*a) + s := by ring
  rw [r2, Nat.mul_add_div (by omega), Nat.mul_add_mod]
  rcases Nat.lt_or_ge s (2*2^i) with h | h
  · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    have : 2 * 2 ^ i * a = 2^i * (2*a) := by ring
    rw [this]; simp; omega
  · have hs' : s = 2*2^i*1 + (s - 2*2^i) := by omega
    have hlt : s - 2*2^i < 2*2^i := by omega
    rw [hs', Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
    have : 2^i * (2*a + (1 + 0)) = 2^i * (2*a) + 2^i := by ring
    rw [this]
    have : 2 * 2 ^ i * a = 2^i * (2*a) := by ring
    rw [this]; omega

def K (t : ℕ) : ℕ := 2*(2^t/3)+1

theorem three_K (t : ℕ) : 3 * K t = 2*2^t + 1 ∨ 3 * K t + 1 = 2*2^t := by
  have h : 2^t % 3 ≠ 0 := by
    intro h0
    have h3 : 3 ∣ 2^t := Nat.dvd_of_mod_eq_zero h0
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
    omega
  unfold K; omega

theorem K_odd (t : ℕ) : K t % 4 ≠ 2 := by unfold K; omega

theorem K_bounds (t : ℕ) (ht : 3 ≤ t) : 2^(t-1) < K t ∧ K t < 2^t := by
  have e : 2^t = 2*2^(t-1) := by
    rw [← pow_succ']; congr 1; omega
  have h8 : 4 ≤ 2^(t-1) := by
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^(t-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rcases three_K t with h | h <;> omega

theorem K_mod (t i : ℕ) (hi : 1 ≤ i) (hit : i + 2 ≤ t) :
    2^i < K t % (4*2^i) ∧ K t % (4*2^i) < 3*2^i := by
  have hq : 2 ≤ 2^i := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^i := Nat.pow_le_pow_right (by norm_num) hi
  have hM : 2*2^t = 4*2^i * 2^(t-1-i) := by
    have : t + 1 = (i + 2) + (t-1-i) := by omega
    rw [← pow_succ', this, pow_add, pow_add]; ring
  have hK := (Nat.div_add_mod (K t) (4*2^i)).symm
  have hs := Nat.mod_lt (K t) (show 0 < 4*2^i by omega)
  set s := K t % (4*2^i)
  set a := K t / (4*2^i)
  set q := 2^i
  set M := 2^(t-1-i)
  have h3 := three_K t
  rw [hM] at h3
  have key : ∃ d : ℤ, ((3:ℤ)*s = 4*q*d + 1 ∨ (3:ℤ)*s + 1 = 4*q*d) := by
    refine ⟨(M:ℤ) - 3*a, ?_⟩
    rcases h3 with h | h
    · left
      have h' : (3:ℤ) * (K t) = 4*q*M + 1 := by exact_mod_cast h
      have hK' : ((K t : ℕ) : ℤ) = 4*q*a + s := by exact_mod_cast hK
      rw [hK'] at h'; linear_combination h'
    · right
      have h' : (3:ℤ) * (K t) + 1 = 4*q*M := by exact_mod_cast h
      have hK' : ((K t : ℕ) : ℤ) = 4*q*a + s := by exact_mod_cast hK
      rw [hK'] at h'; linear_combination h'
  obtain ⟨d, hd⟩ := key
  have hq' : (2:ℤ) ≤ q := by exact_mod_cast hq
  have hs' : (s:ℤ) < 4*q := by exact_mod_cast hs
  have hs0 : (0:ℤ) ≤ s := by positivity
  have d1 : 1 ≤ d := by
    by_contra hc
    have : (q:ℤ)*d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    have e : (4:ℤ)*q*d = 4*(q*d) := by ring
    rw [e] at hd; omega
  have d2 : d ≤ 2 := by
    by_contra hc
    have : (q:ℤ)*3 ≤ q*d := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have e : (4:ℤ)*q*d = 4*(q*d) := by ring
    rw [e] at hd; omega
  have : d = 1 ∨ d = 2 := by omega
  rcases this with rfl | rfl <;> constructor <;> omega

theorem K_dec (t : ℕ) : ∀ n a, 1 ≤ a → a + n + 1 < t → cnt (a+n+1) (K t) < cnt a (K t) := by
  intro n
  induction n with
  | zero =>
    intro a ha hat
    have := K_mod t a ha (by omega)
    exact lt_step a (K t) this.1 this.2
  | succ n ih =>
    intro a ha hat
    have h1 := ih a ha (by omega)
    have := K_mod t (a+n+1) (by omega) (by omega)
    have h2 := lt_step (a+n+1) (K t) this.1 this.2
    have e : a + (n+1) + 1 = a+n+1+1 := by omega
    rw [e]; omega

theorem K_inj (t a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hat : a < t) (hbt : b < t)
    (h : cnt a (K t) = cnt b (K t)) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · have := K_dec t (b - a - 1) a ha (by omega)
    rw [show a + (b-a-1) + 1 = b by omega] at this; omega
  · exact hab
  · have := K_dec t (a - b - 1) b hb (by omega)
    rw [show b + (a-b-1) + 1 = a by omega] at this; omega

theorem K_iff (t i j : ℕ) (ht : 3 ≤ t) (hi : i < t) (hj : j < t) :
    cnt i (K t) = cnt j (K t) ↔ i = j ∨ (i < 2 ∧ j < 2) := by
  have e01 := tie01 (K t) (K_odd t)
  have c : ∀ m, cnt m (K t) = cnt (max m 1) (K t) := by
    intro m
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simpa using e01
    · rw [max_eq_left h]
  rw [c i, c j]
  constructor
  · intro h
    have := K_inj t (max i 1) (max j 1) (by omega) (by omega) (by omega) (by omega) h
    omega
  · intro h
    have : max i 1 = max j 1 := by omega
    rw [this]

theorem fin_card (k : ℕ) (p : ℕ → Prop) [DecidablePred p]
    [DecidablePred (fun r : Fin k => p r.val)] :
    ((Finset.univ : Finset (Fin k)).filter (fun r => p r.val)).card
      = ((Finset.range k).filter p).card := by
  apply Finset.card_bij (fun r _ => r.val)
  · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp [hr, r.2]
  · intro a _ b _ h; exact Fin.ext h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    exact ⟨⟨b, hb.1⟩, by simp [hb.2], rfl⟩

theorem perm_char (t : ℕ) (ht : 3 ≤ t) (W : Fin t → ℕ)
    (hW : ∀ i j : Fin t, W i = W j ↔ i = j ∨ (i.val < 2 ∧ j.val < 2))
    (σ : Equiv.Perm (Fin t)) (h : ∀ i, W i = W (σ i)) :
    σ = 1 ∨ σ = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  have hfix : ∀ i : Fin t, 2 ≤ i.val → σ i = i := by
    intro i hi
    rcases (hW i (σ i)).1 (h i) with e | e
    · exact e.symm
    · omega
  have hlow : ∀ i : Fin t, i.val < 2 → (σ i).val < 2 := by
    intro i hi
    rcases (hW i (σ i)).1 (h i) with e | e
    · rw [← e]; exact hi
    · exact e.2
  set z : Fin t := ⟨0, by omega⟩
  set o : Fin t := ⟨1, by omega⟩
  have hz := hlow z (by simp [z])
  have ho := hlow o (by simp [o])
  have hzo : σ z ≠ σ o := by
    intro e; have := σ.injective e; simp [z, o, Fin.ext_iff] at this
  have hval : ∀ i : Fin t, i.val < 2 → i = z ∨ i = o := by
    intro i hi
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with e | e
    · left; exact Fin.ext e
    · right; exact Fin.ext e
  rcases hval (σ z) hz with e1 | e1
  · left
    have e2 : σ o = o := by
      rcases hval (σ o) ho with e2 | e2
      · exact absurd (e1.trans e2.symm) hzo
      · exact e2
    ext i
    by_cases hi : i.val < 2
    · rcases hval i hi with rfl | rfl
      · rw [e1]; rfl
      · rw [e2]; rfl
    · rw [hfix i (by omega)]; rfl
  · right
    have e2 : σ o = z := by
      rcases hval (σ o) ho with e2 | e2
      · exact e2
      · exact absurd (e1.trans e2.symm) hzo
    ext i
    by_cases hi : i.val < 2
    · rcases hval i hi with rfl | rfl
      · rw [e1, Equiv.swap_apply_left]
      · rw [e2, Equiv.swap_apply_right]
    · have hz' : i ≠ z := by intro e; rw [e] at hi; simp [z] at hi
      have ho' : i ≠ o := by intro e; rw [e] at hi; simp [o] at hi
      rw [hfix i (by omega), Equiv.swap_apply_of_ne_of_ne hz' ho']

theorem swap_ok (t : ℕ) (W : Fin t → ℕ) (a b : Fin t) (hab : W a = W b) :
    ∀ i, W i = W (Equiv.swap a b i) := by
  intro i
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, hab]
  · rw [h2, hab]
  · rfl

theorem perms_ge (t : ℕ) (W : Fin t → ℕ) (a b : Fin t) (hne : a ≠ b) (hab : W a = W b)
    [DecidablePred (fun σ : Equiv.Perm (Fin t) => ∀ i, W i = W (σ i))] :
    2 ≤ ((Finset.univ : Finset (Equiv.Perm (Fin t))).filter (fun σ => ∀ i, W i = W (σ i))).card := by
  classical
  have hs : ({1, Equiv.swap a b} : Finset (Equiv.Perm (Fin t))) ⊆
      (Finset.univ.filter (fun σ => ∀ i, W i = W (σ i))) := by
    intro σ hσ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hσ with rfl | rfl
    · intro i; rfl
    · exact swap_ok t W a b hab
  have hne' : (1 : Equiv.Perm (Fin t)) ≠ Equiv.swap a b := by
    intro e
    have := congrArg (fun f : Equiv.Perm (Fin t) => f a) e
    simp at this; exact hne this
  calc 2 = ({1, Equiv.swap a b} : Finset (Equiv.Perm (Fin t))).card := (Finset.card_pair hne').symm
    _ ≤ _ := Finset.card_le_card hs

theorem perms_eq (t : ℕ) (ht : 3 ≤ t) (W : Fin t → ℕ)
    (hW : ∀ i j : Fin t, W i = W j ↔ i = j ∨ (i.val < 2 ∧ j.val < 2))
    [DecidablePred (fun σ : Equiv.Perm (Fin t) => ∀ i, W i = W (σ i))] :
    ((Finset.univ : Finset (Equiv.Perm (Fin t))).filter (fun σ => ∀ i, W i = W (σ i))).card = 2 := by
  classical
  have hne : (⟨0, by omega⟩ : Fin t) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hab : W ⟨0, by omega⟩ = W ⟨1, by omega⟩ := (hW _ _).2 (Or.inr ⟨by simp, by simp⟩)
  have hset : (Finset.univ.filter (fun σ : Equiv.Perm (Fin t) => ∀ i, W i = W (σ i))) =
      {1, Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact perm_char t ht W hW σ
    · rintro (rfl | rfl)
      · intro i; rfl
      · exact swap_ok t W _ _ hab
  rw [hset]
  apply Finset.card_pair
  intro e
  have := congrArg (fun f : Equiv.Perm (Fin t) => f ⟨0, by omega⟩) e
  simp at this


def f (r : ℕ) : ℕ := if r % 4 = 1 then r + 1 else if r % 4 = 2 then r - 1 else r

theorem f_lt (k r : ℕ) (hk : k % 4 ≠ 2) (hr : r < k) : f r < k := by
  unfold f; split_ifs <;> omega

theorem f_f (r : ℕ) : f (f r) = r := by
  unfold f; split_ifs <;> omega

def sw (j : ℕ) : ℕ := if j = 0 then 1 else if j = 1 then 0 else j

def g (c : ℕ) : ℕ := if c = 1 then 2 else if c = 2 then 1 else c

theorem f_bits (r j : ℕ) : (f r).testBit j = r.testBit (sw j) := by
  have hf : f r = 2^2 * (r/4) + g (r % 4) := by
    unfold f g; split_ifs <;> omega
  have hr : r = 2^2 * (r/4) + r % 4 := by omega
  have hg : g (r % 4) < 2^2 := by unfold g; split_ifs <;> omega
  have hm : r % 4 < 2^2 := by have := Nat.mod_lt r (show 0 < 4 by norm_num); omega
  rw [hf]
  conv_rhs => rw [hr]
  rw [Nat.testBit_two_pow_mul_add _ hg, Nat.testBit_two_pow_mul_add _ hm]
  have hc : r % 4 < 4 := Nat.mod_lt r (by norm_num)
  generalize r % 4 = c at hc ⊢
  unfold sw
  rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hj
  · interval_cases c <;> simp [g, Nat.testBit_eq_decide_div_mod_eq]
  · interval_cases c <;> simp [g, Nat.testBit_eq_decide_div_mod_eq]
  · have h1 : ¬ j = 0 := by omega
    have h2 : ¬ j = 1 := by omega
    have h3 : ¬ j < 2 := by omega
    simp [h1, h2, h3]

def tau (k : ℕ) (hk : k % 4 ≠ 2) : Equiv.Perm (Fin k) where
  toFun r := ⟨f r.val, f_lt k r.val hk r.2⟩
  invFun r := ⟨f r.val, f_lt k r.val hk r.2⟩
  left_inv r := Fin.ext (f_f r.val)
  right_inv r := Fin.ext (f_f r.val)

theorem tau_val (k : ℕ) (hk : k % 4 ≠ 2) (r : Fin k) : (tau k hk r).val = f r.val := rfl

theorem tau_tau (k : ℕ) (hk : k % 4 ≠ 2) (r : Fin k) : tau k hk (tau k hk r) = r :=
  Fin.ext (f_f r.val)

theorem high_false (t k : ℕ) (hk : k ≤ 2^t) (r : ℕ) (hr : r < k) (i : ℕ) (hi : t ≤ i) :
    r.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (le_trans hk (Nat.pow_le_pow_right (by norm_num) hi)))

theorem swap_val (t : ℕ) (ht : 3 ≤ t) (i : Fin t) :
    (Equiv.swap (⟨0, by omega⟩ : Fin t) ⟨1, by omega⟩ i).val = sw i.val := by
  rw [Equiv.swap_apply_def]
  unfold sw
  split_ifs with h1 h2 h3 h4 h5 h6 <;> simp_all [Fin.ext_iff]

theorem weight_pres (t k : ℕ) (σ : Equiv.Perm (Fin t)) (τ : Equiv.Perm (Fin k))
    (hrel : ∀ i : Fin t, ∀ r : Fin k, (τ r).val.testBit i.val = r.val.testBit (σ i).val)
    (i : Fin t) : cnt i.val k = cnt (σ i).val k := by
  have e1 := fin_card k (fun r => r.testBit i.val = true)
  have e2 := fin_card k (fun r => r.testBit (σ i).val = true)
  unfold cnt; rw [← e1, ← e2]
  apply Finset.card_bij (fun r _ => τ.symm r)
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rw [← hrel i (τ.symm r)]; simpa using hr
  · intro a _ b _ h; exact τ.symm.injective h
  · intro b hb
    refine ⟨τ b, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    rw [hrel i b]; exact hb

theorem orbit_char (t : ℕ) (ht : 3 ≤ t) (hk1 : K t ≤ 2^t) (x y : Fin (K t) → Bool) :
    (∃ (σ : Equiv.Perm (Fin t)) (τ : Equiv.Perm (Fin (K t))),
       (∀ i : Fin t, ∀ r : Fin (K t), (τ r).val.testBit i.val = r.val.testBit (σ i).val) ∧
       ∀ r, y r = x (τ r)) ↔
    (y = x ∨ y = fun r => x (tau (K t) (K_odd t) r)) := by
  have hW : ∀ i j : Fin t, cnt i.val (K t) = cnt j.val (K t) ↔ i = j ∨ (i.val < 2 ∧ j.val < 2) := by
    intro i j; rw [K_iff t i.val j.val ht i.2 j.2, Fin.ext_iff]
  constructor
  · rintro ⟨σ, τ, hrel, hy⟩
    rcases perm_char t ht (fun i => cnt i.val (K t)) hW σ (weight_pres t (K t) σ τ hrel) with hs | hs
    · left
      funext r
      rw [hy r]; congr 1
      apply Fin.ext; apply Nat.eq_of_testBit_eq; intro i
      by_cases hi : i < t
      · have := hrel ⟨i, hi⟩ r; rw [hs] at this; simpa using this
      · rw [high_false t (K t) hk1 _ (τ r).2 i (by omega), high_false t (K t) hk1 _ r.2 i (by omega)]
    · right
      funext r
      rw [hy r]; congr 1
      apply Fin.ext; apply Nat.eq_of_testBit_eq; intro i
      rw [tau_val]
      by_cases hi : i < t
      · have := hrel ⟨i, hi⟩ r
        rw [hs, swap_val t ht] at this
        rw [this, f_bits]
      · rw [high_false t (K t) hk1 _ (τ r).2 i (by omega),
          high_false t (K t) hk1 _ (f_lt (K t) r.val (K_odd t) r.2) i (by omega)]
  · rintro (rfl | rfl)
    · exact ⟨1, 1, fun i r => rfl, fun r => rfl⟩
    · refine ⟨Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, tau (K t) (K_odd t), ?_, fun r => rfl⟩
      intro i r
      rw [tau_val, swap_val t ht, f_bits]

theorem mod2_card (k : ℕ) : ((Finset.range k).filter (fun r => r % 4 = 2)).card = (k+1)/4 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), ih]; omega
    · rw [ih]; omega

theorem fixed_card (k : ℕ) (hk : k % 4 ≠ 2)
    [DecidablePred (fun x : Fin k → Bool => (fun r => x (tau k hk r)) = x)] :
    ((Finset.univ : Finset (Fin k → Bool)).filter (fun x => (fun r => x (tau k hk r)) = x)).card
      = 2^(k - (k+1)/4) := by
  classical
  have hS : Fintype.card {r : Fin k // r.val % 4 ≠ 2} = k - (k+1)/4 := by
    rw [Fintype.card_subtype]
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k))) (fun r => r.val % 4 = 2)
    rw [fin_card k (fun r => r % 4 = 2), mod2_card, Finset.card_univ, Fintype.card_fin] at h1
    have h2 : ((Finset.univ : Finset (Fin k)).filter (fun r => r.val % 4 ≠ 2)).card =
        ((Finset.univ : Finset (Fin k)).filter (fun r => ¬ (r.val % 4 = 2))).card := rfl
    rw [h2]; omega
  have h2 : ∀ r : Fin k, r.val % 4 = 2 → (tau k hk r).val % 4 ≠ 2 := by
    intro r hr; rw [tau_val]; unfold f; split_ifs <;> omega
  let e : {x : Fin k → Bool // (fun r => x (tau k hk r)) = x} ≃ ({r : Fin k // r.val % 4 ≠ 2} → Bool) :=
    { toFun := fun x s => x.1 s.1
      invFun := fun g' => ⟨fun r => if h : r.val % 4 = 2 then g' ⟨tau k hk r, h2 r h⟩ else g' ⟨r, h⟩, by
        funext r
        by_cases hr2 : r.val % 4 = 2
        · have : ¬ (tau k hk r).val % 4 = 2 := h2 r hr2
          simp only [this, hr2, dite_false, dite_true]
        · by_cases hr1 : r.val % 4 = 1
          · have h3 : (tau k hk r).val % 4 = 2 := by rw [tau_val]; unfold f; split_ifs <;> omega
            simp only [h3, hr2, dite_false, dite_true, tau_tau]
          · have h3 : tau k hk r = r := by
              apply Fin.ext; rw [tau_val]; unfold f; split_ifs <;> omega
            simp only [h3]⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext r
        by_cases hr2 : r.val % 4 = 2
        · simp only [hr2, dite_true]
          exact congrFun x.2 r
        · simp only [hr2, dite_false]
      right_inv := by
        intro g'
        funext s
        simp only [s.2, dite_false] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, hS]

theorem orbit_count (k : ℕ) (hk : k % 4 ≠ 2) (O : (Fin k → Bool) → Finset (Fin k → Bool))
    (hO : ∀ x y, y ∈ O x ↔ (y = x ∨ y = fun r => x (tau k hk r)))
    [DecidableEq (Finset (Fin k → Bool))] :
    2 * ((Finset.univ : Finset (Fin k → Bool)).image O).card = 2^k + 2^(k - (k+1)/4) := by
  classical
  set T : (Fin k → Bool) → (Fin k → Bool) := fun x r => x (tau k hk r) with hT
  have TT : ∀ x, T (T x) = x := by intro x; funext r; simp [hT, tau_tau]
  have hOe : ∀ x, O x = {x, T x} := by
    intro x; ext y; rw [hO]; simp [hT]
  have key : ∀ j c, O j = O c ↔ (j = c ∨ j = T c) := by
    intro j c
    constructor
    · intro h
      have : j ∈ O c := by rw [← h, hO]; left; rfl
      rw [hO] at this; exact this
    · rintro (rfl | rfl)
      · rfl
      · rw [hOe, hOe, TT, Finset.pair_comm]
  let w : (Fin k → Bool) → ℕ := fun x => if T x = x then 2 else 1
  have hsum : ∑ a ∈ (Finset.univ : Finset (Fin k → Bool)).image O, (fun _ => 2) a
      = ∑ x : Fin k → Bool, w x := by
    apply Finset.sum_image'
    intro c _
    have hf : (Finset.univ.filter (fun j => O j = O c)) = ({c, T c} : Finset (Fin k → Bool)) := by
      ext j; simp [key]
    rw [hf]
    by_cases hc : T c = c
    · rw [hc]; simp [w, hc]
    · rw [Finset.sum_pair (Ne.symm hc)]
      have hc' : T (T c) ≠ T c := by rw [TT]; exact Ne.symm hc
      simp [w, hc, hc']
  have hw : ∀ x, w x = 1 + if T x = x then 1 else 0 := by
    intro x; simp only [w]; split_ifs <;> rfl
  simp only [Finset.sum_const, smul_eq_mul] at hsum
  rw [mul_comm, hsum, Finset.sum_congr rfl (fun x _ => hw x), Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, smul_eq_mul, mul_one]
  rw [← Finset.card_filter]
  congr 1
  exact fixed_card k hk

end PEqualNP.Outside.L_lib_1777_aux

open PEqualNP.Outside.L_lib_1777_aux in
theorem PEqualNP.Outside.L_lib_1777 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ t : Nat, 3 ≤ t →
  let weight := fun (k : Nat) (i : Fin t) =>
    ((Finset.univ : Finset (Fin k)).filter (fun r => r.val.testBit i.val = true)).card
  let perms := fun k => (Finset.univ : Finset (Equiv.Perm (Fin t))).filter
    (fun σ => ∀ i, weight k i = weight k (σ i))
  (∀ k : Nat, 2^(t-1) < k → k ≤ 2^t → 2 ≤ (perms k).card) ∧
  (let k := 2*(2^t/3)+1
   let names : Finset (Fin k → Bool) := Finset.univ
   let orbit := fun (x : Fin k → Bool) => names.filter (fun y =>
     ∃ (σ : Equiv.Perm (Fin t)) (τ : Equiv.Perm (Fin k)),
       (∀ i : Fin t, ∀ r : Fin k, (τ r).val.testBit i.val = r.val.testBit (σ i).val) ∧
       ∀ r, y r = x (τ r))
   2^(t-1) < k ∧ k < 2^t ∧
   (∀ i j : Fin t, weight k i = weight k j ↔ i = j ∨ (i.val < 2 ∧ j.val < 2)) ∧
   (perms k).card = 2 ∧ 2*(names.image orbit).card = 2^k + 2^(k-(k+1)/4))) := by
  intro t ht weight perms
  have hw : ∀ k (i : Fin t), weight k i = cnt i.val k := by
    intro k i
    simp only [weight]
    unfold cnt
    convert fin_card k (fun r => r.testBit i.val = true)
  refine ⟨?_, ?_⟩
  · intro k _ _
    by_cases h : k % 4 = 2
    · have := perms_ge t (fun i => weight k i) ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff])
        (by rw [hw, hw]; exact tie12 k h)
      simp only [perms]
      convert this using 3 <;> first | rfl | (ext; simp)
    · have := perms_ge t (fun i => weight k i) ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
        (by rw [hw, hw]; exact tie01 k h)
      simp only [perms]
      convert this using 3 <;> first | rfl | (ext; simp)
  · intro k names orbit
    have hb := K_bounds t ht
    have hW : ∀ i j : Fin t, weight k i = weight k j ↔ i = j ∨ (i.val < 2 ∧ j.val < 2) := by
      intro i j; rw [hw, hw, Fin.ext_iff]; exact K_iff t i.val j.val ht i.2 j.2
    have hp := perms_eq t ht (fun i => weight k i) hW
    have hO : ∀ x y, y ∈ orbit x ↔ (y = x ∨ y = fun r => x (tau k (K_odd t) r)) := by
      intro x y
      simp only [orbit, names, Finset.mem_filter, Finset.mem_univ, true_and]
      exact orbit_char t ht hb.2.le x y
    have hc := orbit_count k (K_odd t) orbit hO
    refine ⟨hb.1, hb.2, hW, ?_, ?_⟩
    · simp only [perms]
      convert hp using 3 <;> first | rfl | (ext; simp)
    · simp only [names]
      convert hc using 4 <;> first | rfl | (ext; simp)

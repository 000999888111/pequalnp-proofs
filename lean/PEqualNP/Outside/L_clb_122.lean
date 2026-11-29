import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_lib_826
import PEqualNP.Outside.L_meta_25699

namespace PEqualNP.Outside.L_clb_122

def loc (n : Nat) (hn : 0 < n) (k : Nat) : Fin n := ⟨k % n, Nat.mod_lt _ hn⟩

def cnt (n w : Nat) (hn : 0 < n) (tab : Fin n × (Fin (w+1) → Bool) → Bool) : Nat :=
  ((Finset.univ : Finset (Fin n → Bool)).filter (fun x =>
    ∀ i : Fin n, tab (i, fun j => x (loc n hn (i.val+j.val))) = true)).card

def fval (n w : Nat) (hn : 0 < n) (raw : Fin (n*2^(w+1)) → Bool) : Bool :=
  (((Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ i : Fin n,
    (List.ofFn raw).getD (i.val*2^(w+1) +
      ∑ j : Fin (w+1), if x (loc n hn (i.val+j.val)) then 2^j.val else 0) false = true)).card).testBit 0

def pval (w : Nat) (p : Fin (w+1) → Bool) : Nat := ∑ j : Fin (w+1), if p j then 2^j.val else 0

lemma ha_bsum_lt (k : Nat) (p : Fin k → Bool) :
    (∑ j : Fin k, if p j then 2^j.val else 0) < 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun j => p j.castSucc)
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [pow_succ]
    split_ifs <;> omega

lemma ha_bsum_bit (k : Nat) (p : Fin k → Bool) (i : Nat) :
    (∑ j : Fin k, if p j then 2^j.val else 0).testBit i =
      if h : i < k then p ⟨i, h⟩ else false := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 := ha_bsum_lt k (fun j => p j.castSucc)
    have h2 := ih (fun j => p j.castSucc)
    simp only [Fin.val_castSucc, Fin.val_last] at h1 h2 ⊢
    have e : (∑ j : Fin k, if p j.castSucc then 2^j.val else 0) +
        (if p (Fin.last k) then 2^k else 0) =
        2^k * (if p (Fin.last k) then 1 else 0) +
          (∑ j : Fin k, if p j.castSucc then 2^j.val else 0) := by
      split_ifs <;> omega
    rw [e, Nat.testBit_two_pow_mul_add _ h1, h2 i]
    by_cases hik : i < k
    · have hik' : i < k+1 := by omega
      rw [if_pos hik, dif_pos hik, dif_pos hik']
      rfl
    · rw [if_neg hik]
      by_cases hik' : i < k+1
      · have hi : i = k := by omega
        subst hi
        rw [dif_pos hik', Nat.sub_self]
        have hl : (⟨i, hik'⟩ : Fin (i+1)) = Fin.last i := rfl
        rw [hl]
        cases p (Fin.last i) <;> simp
      · rw [dif_neg hik']
        have hz : (if p (Fin.last k) then 1 else 0 : Nat).testBit (i - k) = false := by
          apply Nat.testBit_eq_false_of_lt
          have h3 : 2 ≤ 2^(i-k) := by
            calc 2 = 2^1 := by norm_num
              _ ≤ 2^(i-k) := Nat.pow_le_pow_right (by norm_num) (by omega)
          split_ifs <;> omega
        exact hz

lemma ha_bsum_of (k m : Nat) (hm : m < 2^k) :
    (∑ j : Fin k, if m.testBit j.val then 2^j.val else 0) = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [ha_bsum_bit k (fun j => m.testBit j.val) i]
  by_cases hik : i < k
  · rw [dif_pos hik]
  · rw [dif_neg hik]
    symm
    apply Nat.testBit_eq_false_of_lt
    calc m < 2^k := hm
      _ ≤ 2^i := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma pval_lt (w : Nat) (p : Fin (w+1) → Bool) : pval w p < 2^(w+1) := by
  exact ha_bsum_lt (w+1) p

lemma enc_bound (n w : Nat) (s : Fin n × (Fin (w+1) → Bool)) :
    s.1.val*2^(w+1) + pval w s.2 < n*2^(w+1) := by
  have h1 := pval_lt w s.2
  have h2 : (s.1.val+1)*2^(w+1) ≤ n*2^(w+1) := Nat.mul_le_mul_right _ s.1.isLt
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

lemma dec_bound (n w : Nat) (idx : Fin (n*2^(w+1))) : idx.val / 2^(w+1) < n := by
  rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by norm_num))]
  exact idx.isLt

def enc (n w : Nat) (s : Fin n × (Fin (w+1) → Bool)) : Fin (n*2^(w+1)) :=
  ⟨s.1.val*2^(w+1) + pval w s.2, enc_bound n w s⟩

def dec (n w : Nat) (idx : Fin (n*2^(w+1))) : Fin n × (Fin (w+1) → Bool) :=
  (⟨idx.val / 2^(w+1), dec_bound n w idx⟩, fun j => (idx.val % 2^(w+1)).testBit j.val)

lemma dec_enc (n w : Nat) (s : Fin n × (Fin (w+1) → Bool)) : dec n w (enc n w s) = s := by
  have hp := pval_lt w s.2
  have hpos : 0 < 2^(w+1) := Nat.pow_pos (by norm_num)
  apply Prod.ext
  · apply Fin.ext
    show (s.1.val*2^(w+1) + pval w s.2) / 2^(w+1) = s.1.val
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hp, Nat.zero_add]
  · funext j
    show ((s.1.val*2^(w+1) + pval w s.2) % 2^(w+1)).testBit j.val = s.2 j
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
    have h := ha_bsum_bit (w+1) s.2 j.val
    rw [dif_pos j.isLt] at h
    exact h

lemma enc_dec (n w : Nat) (idx : Fin (n*2^(w+1))) : enc n w (dec n w idx) = idx := by
  have hpos : 0 < 2^(w+1) := Nat.pow_pos (by norm_num)
  apply Fin.ext
  show idx.val / 2^(w+1) * 2^(w+1) + pval w (fun j => (idx.val % 2^(w+1)).testBit j.val) = idx.val
  have h : pval w (fun j => (idx.val % 2^(w+1)).testBit j.val) = idx.val % 2^(w+1) :=
    ha_bsum_of (w+1) _ (Nat.mod_lt _ hpos)
  rw [h]
  exact Nat.div_add_mod' _ _

lemma ha_getD (N : Nat) (raw : Fin N → Bool) (k : Nat) (h : k < N) :
    (List.ofFn raw).getD k false = raw ⟨k, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

lemma fval_tab (n w : Nat) (hn : 0 < n) (tab : Fin n × (Fin (w+1) → Bool) → Bool) :
    fval n w hn (fun idx => tab (dec n w idx)) = (cnt n w hn tab).testBit 0 := by
  unfold fval cnt
  congr 2
  apply Finset.filter_congr
  intro x _
  apply forall_congr'
  intro i
  have hb := enc_bound n w (i, fun j => x (loc n hn (i.val+j.val)))
  have hg := ha_getD _ (fun idx => tab (dec n w idx)) _ hb
  have hd := dec_enc n w (i, fun j => x (loc n hn (i.val+j.val)))
  have he : (⟨i.val*2^(w+1) + pval w (fun j => x (loc n hn (i.val+j.val))), hb⟩ :
      Fin (n*2^(w+1))) = enc n w (i, fun j => x (loc n hn (i.val+j.val))) := rfl
  rw [he] at hg
  simp only [hd] at hg
  have hs : (∑ j : Fin (w+1), if x (loc n hn (i.val+j.val)) then 2^j.val else 0) =
      pval w (fun j => x (loc n hn (i.val+j.val))) := rfl
  rw [hs, hg]

lemma ha_upd (n w : Nat) (tab : Fin n × (Fin (w+1) → Bool) → Bool)
    (s : Fin n × (Fin (w+1) → Bool)) (b : Bool) :
    Function.update (fun idx => tab (dec n w idx)) (enc n w s) b =
      fun idx => (Function.update tab s b) (dec n w idx) := by
  funext idx
  by_cases h : idx = enc n w s
  · subst h
    rw [Function.update_self, dec_enc, Function.update_self]
  · have h2 : dec n w idx ≠ s := by
      intro e
      apply h
      rw [← e, enc_dec]
    rw [Function.update_of_ne h, Function.update_of_ne h2]

lemma dep_mem (n w : Nat) (hn : 0 < n) (tab : Fin n × (Fin (w+1) → Bool) → Bool)
    (s : Fin n × (Fin (w+1) → Bool))
    (h : (cnt n w hn (Function.update tab s false)).testBit 0 ≠
      (cnt n w hn (Function.update tab s true)).testBit 0) :
    ∃ x : Fin (n*2^(w+1)) → Bool,
      fval n w hn (Function.update x (enc n w s) false) ≠
        fval n w hn (Function.update x (enc n w s) true) := by
  refine ⟨fun idx => tab (dec n w idx), ?_⟩
  rw [ha_upd, ha_upd, fval_tab, fval_tab]
  exact h

lemma hc_loc_zero (n w : Nat) (hn : 0 < n) (i : Fin n) :
    loc n hn (i.val + (0 : Fin (w+1)).val) = i := by
  apply Fin.ext
  show (i.val + (0 : Fin (w+1)).val) % n = i.val
  rw [Fin.val_zero, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]

lemma hc_upd (n w : Nat) (hn : 0 < n) (x0 x : Fin n → Bool) (i : Fin n) (b : Bool) :
    (∀ r : Fin n, Function.update
      (fun s : Fin n × (Fin (w+1) → Bool) =>
        decide (s.1 ≠ i ∧ s.2 = fun j : Fin (w+1) => x0 (loc n hn (s.1.val + j.val))))
      (i, fun j : Fin (w+1) => x0 (loc n hn (i.val + j.val))) b
      (r, fun j : Fin (w+1) => x (loc n hn (r.val + j.val))) = true) ↔ (x = x0 ∧ b = true) := by
  constructor
  · intro h
    have hpat : ∀ r : Fin n, (fun j : Fin (w+1) => x (loc n hn (r.val + j.val))) =
        fun j : Fin (w+1) => x0 (loc n hn (r.val + j.val)) := by
      intro r
      by_contra hne
      have hr := h r
      have hs : (r, fun j : Fin (w+1) => x (loc n hn (r.val + j.val))) ≠
          (i, fun j : Fin (w+1) => x0 (loc n hn (i.val + j.val))) := by
        intro he
        have h1 : r = i := congrArg Prod.fst he
        subst h1
        exact hne (congrArg Prod.snd he)
      rw [Function.update_of_ne hs] at hr
      simp only [decide_eq_true_eq] at hr
      exact hne hr.2
    have hx : x = x0 := by
      funext p
      have h0 := congrFun (hpat p) 0
      simp only [hc_loc_zero] at h0
      exact h0
    refine ⟨hx, ?_⟩
    subst hx
    have hi := h i
    rw [Function.update_self] at hi
    exact hi
  · rintro ⟨rfl, rfl⟩ r
    by_cases hr : r = i
    · subst hr
      rw [Function.update_self]
    · have hs : (r, fun j : Fin (w+1) => x (loc n hn (r.val + j.val))) ≠
          (i, fun j : Fin (w+1) => x (loc n hn (i.val + j.val))) := by
        intro he
        exact hr (congrArg Prod.fst he)
      rw [Function.update_of_ne hs]
      simp only [decide_eq_true_eq]
      exact ⟨hr, trivial⟩

lemma hc_dep_real (n w : Nat) (hn : 0 < n) (x0 : Fin n → Bool) (i : Fin n) :
    ∃ x : Fin (n*2^(w+1)) → Bool,
      fval n w hn (Function.update x
        (enc n w (i, fun j : Fin (w+1) => x0 (loc n hn (i.val + j.val)))) false) ≠
      fval n w hn (Function.update x
        (enc n w (i, fun j : Fin (w+1) => x0 (loc n hn (i.val + j.val)))) true) := by
  apply dep_mem n w hn (fun s : Fin n × (Fin (w+1) → Bool) =>
        decide (s.1 ≠ i ∧ s.2 = fun j : Fin (w+1) => x0 (loc n hn (s.1.val + j.val))))
  have h0 : cnt n w hn (Function.update (fun s : Fin n × (Fin (w+1) → Bool) =>
        decide (s.1 ≠ i ∧ s.2 = fun j : Fin (w+1) => x0 (loc n hn (s.1.val + j.val))))
      (i, fun j : Fin (w+1) => x0 (loc n hn (i.val + j.val))) false) = 0 := by
    unfold cnt
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    have := (hc_upd n w hn x0 x i false).1 hx
    exact Bool.false_ne_true this.2
  have h1 : cnt n w hn (Function.update (fun s : Fin n × (Fin (w+1) → Bool) =>
        decide (s.1 ≠ i ∧ s.2 = fun j : Fin (w+1) => x0 (loc n hn (s.1.val + j.val))))
      (i, fun j : Fin (w+1) => x0 (loc n hn (i.val + j.val))) true) = 1 := by
    unfold cnt
    rw [Finset.card_eq_one]
    refine ⟨x0, ?_⟩
    ext x
    rw [Finset.mem_filter, Finset.mem_singleton, hc_upd n w hn x0 x i true]
    simp
  rw [h0, h1]
  decide

def hc_xz (n m : Nat) (i : Fin n) (z : Fin m → Bool) : Fin n → Bool :=
  fun p => if h : (p.val + n - i.val) % n < m then z ⟨(p.val + n - i.val) % n, h⟩ else false

lemma hc_xz_at (n w : Nat) (hn : 0 < n) (m : Nat) (hmn : m ≤ n) (i : Fin n) (z : Fin m → Bool)
    (j : Nat) (hj : j < m) : hc_xz n m i z (loc n hn (i.val + j)) = z ⟨j, hj⟩ := by
  have hi := i.isLt
  have key : ((loc n hn (i.val + j)).val + n - i.val) % n = j := by
    show ((i.val + j) % n + n - i.val) % n = j
    by_cases hlt : i.val + j < n
    · rw [Nat.mod_eq_of_lt hlt]
      have : i.val + j + n - i.val = j + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have h2 : (i.val + j) % n = i.val + j - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h2]
      have : i.val + j - n + n - i.val = j := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
  unfold hc_xz
  have hlt : ((loc n hn (i.val + j)).val + n - i.val) % n < m := by rw [key]; exact hj
  rw [dif_pos hlt]
  congr 1
  exact Fin.ext key

lemma dep_count (n w : Nat) (hn : 0 < n) :
    n * 2^(min n (w+1)) ≤ ((Finset.univ : Finset (Fin (n*2^(w+1)))).filter (fun i =>
      ∃ x : Fin (n*2^(w+1)) → Bool,
        fval n w hn (Function.update x i false) ≠ fval n w hn (Function.update x i true))).card := by
  have hmn : min n (w+1) ≤ n := Nat.min_le_left _ _
  have hmw : min n (w+1) ≤ w+1 := Nat.min_le_right _ _
  have hcard : (Finset.univ : Finset (Fin n × (Fin (min n (w+1)) → Bool))).card =
      n * 2^(min n (w+1)) := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun s : Fin n × (Fin (min n (w+1)) → Bool) =>
    enc n w (s.1, fun j : Fin (w+1) =>
      hc_xz n (min n (w+1)) s.1 s.2 (loc n hn (s.1.val + j.val))))
  · intro s _
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact hc_dep_real n w hn (hc_xz n (min n (w+1)) s.1 s.2) s.1
  · rintro ⟨i, z⟩ _ ⟨i', z'⟩ _ he
    have he2 := congrArg (dec n w) he
    simp only [dec_enc] at he2
    have h1 : i = i' := congrArg Prod.fst he2
    subst h1
    have h2 := congrArg Prod.snd he2
    simp only at h2
    have hz : z = z' := by
      funext j
      have h3 := congrFun h2 ⟨j.val, by omega⟩
      simp only at h3
      rw [hc_xz_at n w hn _ hmn i z j.val j.isLt, hc_xz_at n w hn _ hmn i z' j.val j.isLt] at h3
      exact h3
    rw [hz]

open PEqualNP.MetaComplexity

def win (n w : Nat) (hn : 0 < n) (x : Fin n → Bool) (i : Fin n) : Fin (w+1) → Bool :=
  fun j => x (loc n hn (i.val + j.val))

lemma fval_enc (n w : Nat) (hn : 0 < n) (raw : Fin (n*2^(w+1)) → Bool) :
    fval n w hn raw = ((Finset.univ.filter (fun x : Fin n → Bool =>
      ∀ i : Fin n, raw (enc n w (i, win n w hn x i)) = true)).card).testBit 0 := by
  unfold fval
  congr 2
  apply Finset.filter_congr
  intro x _
  apply forall_congr'
  intro i
  have hb := enc_bound n w (i, win n w hn x i)
  have hg := ha_getD _ raw _ hb
  have hs : (∑ j : Fin (w+1), if x (loc n hn (i.val+j.val)) then 2^j.val else 0) =
      pval w (win n w hn x i) := rfl
  rw [hs, hg]
  rfl

def lcnt {N : ℕ} (p : Fin N → Bool) : DMFormula N → ℕ
  | DMFormula.lit i _ => if p i then 1 else 0
  | DMFormula.and a b => lcnt p a + lcnt p b
  | DMFormula.or a b => lcnt p a + lcnt p b

lemma lcnt_split {N : ℕ} (p : Fin N → Bool) (φ : DMFormula N) :
    φ.leaves = lcnt p φ + lcnt (fun i => !p i) φ := by
  induction φ with
  | lit i b => cases h : p i <;> simp [lcnt, DMFormula.leaves, h]
  | and a b iha ihb => simp only [lcnt, DMFormula.leaves]; omega
  | or a b iha ihb => simp only [lcnt, DMFormula.leaves]; omega

lemma lcnt_mono {N : ℕ} (p q : Fin N → Bool) (h : ∀ i, p i = true → q i = true)
    (φ : DMFormula N) : lcnt p φ ≤ lcnt q φ := by
  induction φ with
  | lit i b =>
    simp only [lcnt]
    cases hp : p i
    · simp
    · simp [h i hp]
  | and a b iha ihb => simp only [lcnt]; omega
  | or a b iha ihb => simp only [lcnt]; omega

lemma lcnt_sum {N : ℕ} (T : Finset (Fin N)) (φ : DMFormula N) :
    lcnt (fun u => decide (u ∈ T)) φ = ∑ v ∈ T, lcnt (fun u => decide (u = v)) φ := by
  induction φ with
  | lit i b => simp [lcnt]
  | and a b iha ihb => simp only [lcnt, iha, ihb, Finset.sum_add_distrib]
  | or a b iha ihb => simp only [lcnt, iha, ihb, Finset.sum_add_distrib]

lemma lcnt_dep {N : ℕ} (v : Fin N) (φ : DMFormula N) (x : Fin N → Bool)
    (h : φ.eval (Function.update x v false) ≠ φ.eval (Function.update x v true)) :
    1 ≤ lcnt (fun u => decide (u = v)) φ := by
  induction φ with
  | lit i b =>
    simp only [lcnt]
    by_cases hi : i = v
    · simp [hi]
    · exfalso; apply h; simp [DMFormula.eval, Function.update_of_ne hi]
  | and a b iha ihb =>
    simp only [lcnt]
    by_cases ha : a.eval (Function.update x v false) = a.eval (Function.update x v true)
    · by_cases hb : b.eval (Function.update x v false) = b.eval (Function.update x v true)
      · exfalso; apply h; simp [DMFormula.eval, ha, hb]
      · have := ihb hb; omega
    · have := iha ha; omega
  | or a b iha ihb =>
    simp only [lcnt]
    by_cases ha : a.eval (Function.update x v false) = a.eval (Function.update x v true)
    · by_cases hb : b.eval (Function.update x v false) = b.eval (Function.update x v true)
      · exfalso; apply h; simp [DMFormula.eval, ha, hb]
      · have := ihb hb; omega
    · have := iha ha; omega

lemma lcnt_card {N : ℕ} (T : Finset (Fin N)) (φ : DMFormula N)
    (h : ∀ v ∈ T, ∃ x : Fin N → Bool,
      φ.eval (Function.update x v false) ≠ φ.eval (Function.update x v true)) :
    T.card ≤ lcnt (fun u => decide (u ∈ T)) φ := by
  rw [lcnt_sum, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro v hv
  obtain ⟨x, hx⟩ := h v hv
  exact lcnt_dep v φ x hx

lemma leaves_part {N n : ℕ} (g : Fin N → Fin n) (φ : DMFormula N) :
    φ.leaves = ∑ i : Fin n, lcnt (fun v => decide (g v = i)) φ := by
  induction φ with
  | lit v b => simp [lcnt, DMFormula.leaves]
  | and a b iha ihb => simp only [lcnt, DMFormula.leaves, iha, ihb, Finset.sum_add_distrib]
  | or a b iha ihb => simp only [lcnt, DMFormula.leaves, iha, ihb, Finset.sum_add_distrib]

def expand {N M : ℕ} (σ : Fin N → Bool ⊕ Fin M) (z : Fin M → Bool) : Fin N → Bool :=
  fun v => Sum.elim (fun b => b) z (σ v)

lemma restrict {N M : ℕ} (σ : Fin N → Bool ⊕ Fin M) (φ : DMFormula N) :
    (∃ b : Bool, ∀ z, φ.eval (expand σ z) = b) ∨
    (∃ G : DMFormula M, (∀ z, G.eval z = φ.eval (expand σ z)) ∧
      G.leaves ≤ lcnt (fun v => (σ v).isRight) φ) := by
  induction φ with
  | lit v b =>
    cases hσ : σ v with
    | inl c =>
      left
      exact ⟨if b then c else !c, fun z => by simp [DMFormula.eval, expand, hσ]⟩
    | inr k =>
      right
      exact ⟨DMFormula.lit k b, fun z => by simp [DMFormula.eval, expand, hσ],
        by simp [DMFormula.leaves, lcnt, hσ]⟩
  | and a b iha ihb =>
    rcases iha with ⟨ca, ha⟩ | ⟨Ga, ha, la⟩ <;> rcases ihb with ⟨cb, hb⟩ | ⟨Gb, hb, lb⟩
    · left; exact ⟨ca && cb, fun z => by simp [DMFormula.eval, ha z, hb z]⟩
    · cases ca
      · left; exact ⟨false, fun z => by simp [DMFormula.eval, ha z]⟩
      · right; exact ⟨Gb, fun z => by simp [DMFormula.eval, ha z, hb z],
          by simp only [lcnt]; omega⟩
    · cases cb
      · left; exact ⟨false, fun z => by simp [DMFormula.eval, hb z]⟩
      · right; exact ⟨Ga, fun z => by simp [DMFormula.eval, ha z, hb z],
          by simp only [lcnt]; omega⟩
    · right; exact ⟨DMFormula.and Ga Gb, fun z => by simp [DMFormula.eval, ha z, hb z],
        by simp only [lcnt, DMFormula.leaves]; omega⟩
  | or a b iha ihb =>
    rcases iha with ⟨ca, ha⟩ | ⟨Ga, ha, la⟩ <;> rcases ihb with ⟨cb, hb⟩ | ⟨Gb, hb, lb⟩
    · left; exact ⟨ca || cb, fun z => by simp [DMFormula.eval, ha z, hb z]⟩
    · cases ca
      · right; exact ⟨Gb, fun z => by simp [DMFormula.eval, ha z, hb z],
          by simp only [lcnt]; omega⟩
      · left; exact ⟨true, fun z => by simp [DMFormula.eval, ha z]⟩
    · cases cb
      · right; exact ⟨Ga, fun z => by simp [DMFormula.eval, ha z, hb z],
          by simp only [lcnt]; omega⟩
      · left; exact ⟨true, fun z => by simp [DMFormula.eval, hb z]⟩
    · right; exact ⟨DMFormula.or Ga Gb, fun z => by simp [DMFormula.eval, ha z, hb z],
        by simp only [lcnt, DMFormula.leaves]; omega⟩

def fmap {M N : ℕ} (ρ : Fin M → Fin N) : DMFormula M → DMFormula N
  | DMFormula.lit i b => DMFormula.lit (ρ i) b
  | DMFormula.and a b => DMFormula.and (fmap ρ a) (fmap ρ b)
  | DMFormula.or a b => DMFormula.or (fmap ρ a) (fmap ρ b)

lemma fmap_eval {M N : ℕ} (ρ : Fin M → Fin N) (G : DMFormula M) (x : Fin N → Bool) :
    (fmap ρ G).eval x = G.eval (fun k => x (ρ k)) := by
  induction G with
  | lit i b => simp [fmap, DMFormula.eval]
  | and a b iha ihb => simp [fmap, DMFormula.eval, iha, ihb]
  | or a b iha ihb => simp [fmap, DMFormula.eval, iha, ihb]

lemma fmap_leaves {M N : ℕ} (ρ : Fin M → Fin N) (G : DMFormula M) :
    (fmap ρ G).leaves = G.leaves := by
  induction G with
  | lit i b => simp [fmap, DMFormula.leaves]
  | and a b iha ihb => simp [fmap, DMFormula.leaves, iha, ihb]
  | or a b iha ihb => simp [fmap, DMFormula.leaves, iha, ihb]

lemma bigAnd {N : ℕ} : ∀ (m : ℕ) (g : Fin (m+1) → DMFormula N), ∃ F : DMFormula N,
    (∀ x, F.eval x = decide (∀ i, (g i).eval x = true)) ∧ F.leaves = ∑ i, (g i).leaves := by
  intro m
  induction m with
  | zero =>
    intro g
    refine ⟨g 0, fun x => ?_, by simp⟩
    cases h : (g 0).eval x <;> simp [Fin.forall_fin_one, h]
  | succ m ih =>
    intro g
    obtain ⟨F, hF, hl⟩ := ih (fun i => g i.castSucc)
    refine ⟨DMFormula.and F (g (Fin.last _)), fun x => ?_, ?_⟩
    · have e : (∀ i : Fin (m+1+1), (g i).eval x = true) ↔
          ((∀ i : Fin (m+1), (g i.castSucc).eval x = true) ∧ (g (Fin.last (m+1))).eval x = true) :=
        Fin.forall_fin_succ'
      simp only [DMFormula.eval, hF, e, Bool.decide_and, Bool.decide_eq_true]
    · simp only [DMFormula.leaves, hl, Fin.sum_univ_castSucc]

def xorF {N : ℕ} (a b : Fin N) : DMFormula N :=
  DMFormula.or (DMFormula.and (DMFormula.lit a true) (DMFormula.lit b false))
    (DMFormula.and (DMFormula.lit a false) (DMFormula.lit b true))

lemma xorF_eval {N : ℕ} (a b : Fin N) (x : Fin N → Bool) :
    (xorF a b).eval x = decide (x a ≠ x b) := by
  cases ha : x a <;> cases hb : x b <;> simp [xorF, DMFormula.eval, ha, hb]

lemma xorF_leaves {N : ℕ} (a b : Fin N) : (xorF a b).leaves = 4 := rfl

lemma prod_odd {ι : Type} (s : Finset ι) (f : ι → ℕ) :
    Odd (∏ i ∈ s, f i) ↔ ∀ i ∈ s, Odd (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Nat.odd_mul, ih]; simp

lemma prod_parity (n : ℕ) (Q : Fin n → Bool → Bool) :
    ((Finset.univ.filter (fun x : Fin n → Bool => ∀ i, Q i (x i) = true)).card).testBit 0 =
      decide (∀ i, Q i false ≠ Q i true) := by
  have h1 : (Finset.univ.filter (fun x : Fin n → Bool => ∀ i, Q i (x i) = true)) =
      Fintype.piFinset (fun i => Finset.univ.filter (fun b : Bool => Q i b = true)) := by
    ext x
    simp [Fintype.mem_piFinset]
  rw [h1, Fintype.card_piFinset, Nat.testBit_zero]
  have h2 : ∀ i, (Finset.univ.filter (fun b : Bool => Q i b = true)).card % 2 = 1 ↔
      Q i false ≠ Q i true := by
    intro i
    have : ∀ a b : Bool, (Finset.univ.filter (fun c : Bool => (bif c then b else a) = true)).card % 2 = 1 ↔
        a ≠ b := by decide
    have h3 := this (Q i false) (Q i true)
    rw [← h3]
    have h4 : (Finset.univ.filter (fun b : Bool => Q i b = true)) =
        (Finset.univ.filter (fun c : Bool => (bif c then Q i true else Q i false) = true)) :=
      Finset.filter_congr (fun c _ => by cases c <;> simp)
    rw [h4]
  have h5 : (∏ i, (Finset.univ.filter (fun b : Bool => Q i b = true)).card) % 2 = 1 ↔
      ∀ i, (Finset.univ.filter (fun b : Bool => Q i b = true)).card % 2 = 1 := by
    rw [← Nat.odd_iff, prod_odd]
    simp only [Finset.mem_univ, true_implies, Nat.odd_iff]
  simp only [h5, h2]

lemma lcnt_le_leaves {N : ℕ} (p : Fin N → Bool) (φ : DMFormula N) : lcnt p φ ≤ φ.leaves := by
  have := lcnt_split p φ
  omega

lemma bigAnd' {N : ℕ} (n : ℕ) (hn : 0 < n) (g : Fin n → DMFormula N) : ∃ F : DMFormula N,
    (∀ x, F.eval x = decide (∀ i, (g i).eval x = true)) ∧ F.leaves = ∑ i, (g i).leaves := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact bigAnd m g

lemma parity_lb (M : ℕ) (hM : 0 < M) (G : DMFormula M)
    (hG : ∀ z, G.eval z = ((Finset.univ.filter (fun j : Fin M => z j = true)).card).testBit 0) :
    M^2 ≤ G.leaves := by
  obtain ⟨h1, -⟩ := PEqualNP.Outside.L_meta_25699 M M hM id Function.surjective_id
  have h2 := h1 G (fun x _ => by
    rw [hG x]
    congr 2
    apply Finset.filter_congr
    intro j _
    simp)
  simp [Finset.filter_eq'] at h2
  exact_mod_cast h2

lemma parity_restrict {N : ℕ} (M : ℕ) (hM : 0 < M) (σ : Fin N → Bool ⊕ Fin M) (φ : DMFormula N)
    (h : ∀ z, φ.eval (expand σ z) =
      ((Finset.univ.filter (fun j : Fin M => z j = true)).card).testBit 0) :
    M^2 ≤ lcnt (fun v => (σ v).isRight) φ := by
  rcases restrict σ φ with ⟨b, hb⟩ | ⟨G, hG, hl⟩
  · exfalso
    have h0 := h (fun _ => false)
    have h1 := h (fun j => decide (j = ⟨0, hM⟩))
    rw [hb] at h0 h1
    simp [Finset.filter_eq'] at h0 h1
    rw [h0] at h1
    exact Bool.false_ne_true h1
  · exact le_trans (parity_lb M hM G (fun z => by rw [hG, h])) hl

lemma block_both (n : ℕ) (hn : 0 < n) :
    ∃ (N : ℕ) (e : Fin n × (Fin n → Bool) ≃ Fin N),
      (∀ G : DMFormula N, (∀ z, G.eval z = ((Finset.univ.filter (fun y : Fin n → Bool =>
          ∀ i : Fin n, z (e (i, y)) = true)).card).testBit 0) → n * 4^n ≤ G.leaves) ∧
      ∃ G : DMFormula N, (∀ z, G.eval z = ((Finset.univ.filter (fun y : Fin n → Bool =>
          ∀ i : Fin n, z (e (i, y)) = true)).card).testBit 0) ∧ G.leaves = n * 4^n := by
  have hc1 : Fintype.card (Fin n × (Fin n → Bool)) = n * 2^n := by simp
  have hc2 : Fintype.card (Fin n → Bool) = 2^n := by simp
  let e1 := Fintype.equivFinOfCardEq hc1
  let e2 := Fintype.equivFinOfCardEq hc2
  refine ⟨n * 2^n, e1, ?_⟩
  have hsurj : Function.Surjective (fun k : Fin (n * 2^n) => e2 (e1.symm k).2) := by
    intro j
    exact ⟨e1 (⟨0, hn⟩, e2.symm j), by simp⟩
  obtain ⟨hlow, G, hGe, -, hGl⟩ := PEqualNP.Outside.L_meta_25699 (n * 2^n) (2^n) (by positivity)
    (fun k => e2 (e1.symm k).2) hsurj
  beta_reduce at hlow hGe hGl
  have hcard : ∀ j : Fin (2^n),
      (Finset.univ.filter (fun k : Fin (n*2^n) => e2 (e1.symm k).2 = j)).card = n := by
    intro j
    have : (Finset.univ : Finset (Fin n)).card =
        (Finset.univ.filter (fun k : Fin (n*2^n) => e2 (e1.symm k).2 = j)).card := by
      apply Finset.card_bij (fun (i : Fin n) _ => e1 (i, e2.symm j))
      · intro i _
        simp
      · intro a _ b _ hab
        simpa using hab
      · intro k hk
        have hk2 : e2 (e1.symm k).2 = j := (Finset.mem_filter.mp hk).2
        refine ⟨(e1.symm k).1, Finset.mem_univ _, ?_⟩
        rw [← hk2]
        simp
    rw [← this]
    simp
  have htar : ∀ z : Fin (n*2^n) → Bool,
      (Finset.univ.filter (fun j : Fin (2^n) =>
        ∀ i ∈ Finset.univ.filter (fun k : Fin (n*2^n) => e2 (e1.symm k).2 = j), z i = true)).card =
      (Finset.univ.filter (fun y : Fin n → Bool => ∀ i : Fin n, z (e1 (i, y)) = true)).card := by
    intro z
    symm
    apply Finset.card_equiv e2
    intro y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, EmbeddingLike.apply_eq_iff_eq]
    constructor
    · intro h k hk
      have := h (e1.symm k).1
      rw [← hk] at this
      simpa using this
    · intro h i
      exact h (e1 (i, y)) (by simp)
  have hV : (∑ j : Fin (2^n), Real.sqrt (((Finset.univ.filter
      (fun k : Fin (n*2^n) => e2 (e1.symm k).2 = j)).card : ℕ) : ℝ)) = 2^n * Real.sqrt n := by
    simp only [hcard]
    simp
  have hV2 : ((2:ℝ)^n * Real.sqrt n)^2 = ((n * 4^n : ℕ) : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm n 2, pow_mul]
    push_cast
    ring
  refine ⟨fun G' hG' => ?_, G, fun z => ?_, ?_⟩
  · have h := hlow G' (fun x _ => by rw [hG' x, htar x])
    rw [hV, hV2] at h
    exact_mod_cast h
  · rw [hGe z, htar z]
  · have h := hGl ⟨fun _ => n, fun j => by rw [hV, hcard]⟩
    rw [hV, hV2] at h
    exact_mod_cast h

lemma win_inj (n w : ℕ) (hn : 0 < n) (hle : n ≤ w+1) (i : Fin n) (x y : Fin n → Bool)
    (h : win n w hn x i = win n w hn y i) : x = y := by
  funext p
  obtain ⟨j, hj⟩ := (PEqualNP.Outside.L_lib_826.shiftFin n hn i).surjective p
  have h1 := congrFun h ⟨j.val, by omega⟩
  have e : loc n hn (i.val + j.val) = p := hj
  simp only [win] at h1
  rw [e] at h1
  exact h1

def rho (n w : ℕ) (hn : 0 < n) (p : Fin n × (Fin n → Bool)) : Fin (n*2^(w+1)) :=
  enc n w (p.1, win n w hn p.2 p.1)

lemma rho_inj (n w : ℕ) (hn : 0 < n) (hle : n ≤ w+1) : Function.Injective (rho n w hn) := by
  rintro ⟨i, x⟩ ⟨i', x'⟩ h
  have h2 := congrArg (dec n w) h
  simp only [rho, dec_enc] at h2
  have h3 : i = i' := congrArg Prod.fst h2
  subst h3
  have h4 := congrArg Prod.snd h2
  simp only at h4
  rw [win_inj n w hn hle i x x' h4]

lemma part2_lb (n w : ℕ) (hn : 0 < n) (hle : n ≤ w+1) (F : DMFormula (n*2^(w+1)))
    (hF : ∀ x, F.eval x = fval n w hn x) : n * 4^n ≤ F.leaves := by
  obtain ⟨N, e, hlow, -⟩ := block_both n hn
  let σ : Fin (n*2^(w+1)) → Bool ⊕ Fin N := fun v =>
    if h : ∃ p, rho n w hn p = v then Sum.inr (e (Classical.choose h)) else Sum.inl false
  have hσ : ∀ p, σ (rho n w hn p) = Sum.inr (e p) := by
    intro p
    have h : ∃ q, rho n w hn q = rho n w hn p := ⟨p, rfl⟩
    simp only [σ, dif_pos h]
    rw [rho_inj n w hn hle (Classical.choose_spec h)]
  have hex : ∀ z p, expand σ z (rho n w hn p) = z (e p) := by
    intro z p
    simp [expand, hσ]
  have hev : ∀ z, F.eval (expand σ z) = ((Finset.univ.filter (fun y : Fin n → Bool =>
      ∀ i : Fin n, z (e (i, y)) = true)).card).testBit 0 := by
    intro z
    rw [hF, fval_enc]
    congr 2
    apply Finset.filter_congr
    intro y _
    apply forall_congr'
    intro i
    rw [← hex z (i, y)]
    rfl
  rcases restrict σ F with ⟨b, hb⟩ | ⟨G, hG, hl⟩
  · exfalso
    have h0 := hev (fun _ => false)
    have h1 := hev (fun k => decide ((e.symm k).2 = fun _ => false))
    rw [hb] at h0 h1
    have e0 : (Finset.univ.filter (fun y : Fin n → Bool =>
        ∀ i : Fin n, (fun _ : Fin N => false) (e (i, y)) = true)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro y _ hy
      exact Bool.false_ne_true (hy ⟨0, hn⟩)
    have e1 : (Finset.univ.filter (fun y : Fin n → Bool =>
        ∀ i : Fin n, (fun k : Fin N => decide ((e.symm k).2 = fun _ => false)) (e (i, y)) = true)) =
        {fun _ => false} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Equiv.symm_apply_apply, decide_eq_true_eq]
      constructor
      · intro hy
        exact hy ⟨0, hn⟩
      · intro hy _
        exact hy
    rw [e0] at h0
    rw [e1] at h1
    simp at h0 h1
    rw [h0] at h1
    exact Bool.false_ne_true h1
  · have h := hlow G (fun z => by rw [hG, hev])
    exact le_trans h (le_trans hl (lcnt_le_leaves _ F))

lemma part2_ub (n w : ℕ) (hn : 0 < n) :
    ∃ F : DMFormula (n*2^(w+1)), (∀ x, F.eval x = fval n w hn x) ∧ F.leaves = n * 4^n := by
  obtain ⟨N, e, -, G, hG, hGl⟩ := block_both n hn
  refine ⟨fmap (fun k => rho n w hn (e.symm k)) G, fun x => ?_, ?_⟩
  · rw [fmap_eval, hG, fval_enc]
    simp only [Equiv.symm_apply_apply]
    rfl
  · rw [fmap_leaves, hGl]

lemma win0 (n : ℕ) (hn : 0 < n) (x : Fin n → Bool) (i : Fin n) :
    win n 0 hn x i = fun _ => x i := by
  funext j
  have hj : j = 0 := Fin.ext (by have := j.isLt; simp only [Fin.val_zero]; omega)
  subst hj
  simp only [win]
  rw [hc_loc_zero n 0 hn i]

lemma fval0 (n : ℕ) (hn : 0 < n) (raw : Fin (n*2^(0+1)) → Bool) :
    fval n 0 hn raw = decide (∀ i : Fin n,
      raw (enc n 0 (i, fun _ => false)) ≠ raw (enc n 0 (i, fun _ => true))) := by
  rw [fval_enc]
  simp only [win0]
  exact prod_parity n (fun i b => raw (enc n 0 (i, fun _ => b)))

lemma part3_ub (n : ℕ) (hn : 0 < n) :
    ∃ F : DMFormula (n*2^(0+1)), (∀ x, F.eval x = fval n 0 hn x) ∧ F.leaves = 4 * n := by
  obtain ⟨F, hF, hl⟩ := bigAnd' n hn (fun i : Fin n =>
    (xorF (enc n 0 (i, fun _ => false)) (enc n 0 (i, fun _ => true)) : DMFormula (n*2^(0+1))))
  refine ⟨F, fun x => ?_, ?_⟩
  · rw [hF, fval0]
    simp only [xorF_eval, decide_eq_true_eq]
  · rw [hl]
    simp [xorF_leaves, Nat.mul_comm]

lemma part3_lb (n : ℕ) (hn : 0 < n) (F : DMFormula (n*2^(0+1)))
    (hF : ∀ x, F.eval x = fval n 0 hn x) : 4 * n ≤ F.leaves := by
  rw [leaves_part (fun v => (dec n 0 v).1) F]
  have key : ∀ i : Fin n, 4 ≤ lcnt (fun v => decide ((dec n 0 v).1 = i)) F := by
    intro i
    let σ : Fin (n*2^(0+1)) → Bool ⊕ Fin 2 := fun v =>
      if (dec n 0 v).1 = i then Sum.inr (if (dec n 0 v).2 0 = true then 1 else 0)
      else Sum.inl ((dec n 0 v).2 0)
    have hpar : ∀ z : Fin 2 → Bool, decide (z 0 ≠ z 1) =
        ((Finset.univ.filter (fun j : Fin 2 => z j = true)).card).testBit 0 := by decide
    have h2 := parity_restrict 2 (by norm_num) σ F (fun z => by
      rw [hF, fval0, ← hpar]
      have hx : ∀ (i' : Fin n) (b : Bool), expand σ z (enc n 0 (i', fun _ => b)) =
          if i' = i then z (if b = true then 1 else 0) else b := by
        intro i' b
        simp only [expand, σ, dec_enc]
        by_cases hi : i' = i
        · simp [hi]
        · simp [hi]
      simp only [hx]
      congr 1
      apply propext
      constructor
      · intro h
        have := h i
        simpa using this
      · intro h i'
        by_cases hi : i' = i
        · simpa [hi] using h
        · simp [hi])
    refine le_trans h2 (lcnt_mono _ _ (fun v hv => ?_) F)
    simp only [σ] at hv
    by_cases hi : (dec n 0 v).1 = i
    · simp [hi]
    · rw [if_neg hi] at hv
      exact absurd hv (by simp)
  calc 4 * n = ∑ _i : Fin n, 4 := by simp [Nat.mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => key i)

lemma part1 (n w : ℕ) (hn : 0 < n) (hw : 0 < w) (F : DMFormula (n*2^(w+1)))
    (hF : ∀ x, F.eval x = fval n w hn x) (H : ℕ)
    (hH : H = max (2^(min n (w+1))) (max ((min (2^n) (n*2^w)+63)/64) ((n-w)*2^(w-1)))) :
    (n * 2^(min n (w+1)) - H) + H^2 ≤ F.leaves := by
  obtain ⟨M, base, port, code, fixed, hJ, hK, hD, hport, hcode, hbf, hfc, -, hsol⟩ :=
    PEqualNP.Outside.L_lib_826 n w hn hw
  beta_reduce at hsol
  have hpw : 2^w = 2 * 2^(w-1) := by
    obtain ⟨k, rfl⟩ : ∃ k, w = k+1 := ⟨w-1, by omega⟩
    simp [pow_succ, Nat.mul_comm]
  have hHM : H ≤ M := by
    rw [hH]
    have h3 : (n-w)*2^(w-1) ≤ M := by
      rw [hpw] at hD
      have : 2 * ((n-w)*2^(w-1)) ≤ 2 * M := by
        calc 2 * ((n-w)*2^(w-1)) = (n-w)*(2*2^(w-1)) := by ring
          _ ≤ 2 * M := hD
      omega
    have h2 : (min (2^n) (n*2^w)+63)/64 ≤ M := by omega
    exact max_le hJ (max_le h2 h3)
  have hHpos : 0 < H := by
    rw [hH]
    exact lt_of_lt_of_le (Nat.pow_pos (by norm_num)) (le_max_left _ _)
  let port' : Fin H → Fin n × (Fin (w+1) → Bool) := fun j => port (Fin.castLE hHM j)
  have hport' : Function.Injective port' := hport.comp (Fin.castLE_injective hHM)
  let σ : Fin (n*2^(w+1)) → Bool ⊕ Fin H := fun v =>
    if h : ∃ j : Fin H, enc n w (port' j) = v then Sum.inr (Classical.choose h)
    else Sum.inl (base (dec n w v))
  have henc_inj : ∀ s t, enc n w s = enc n w t → s = t := by
    intro s t h
    have := congrArg (dec n w) h
    simpa only [dec_enc] using this
  have hσ1 : ∀ j, σ (enc n w (port' j)) = Sum.inr j := by
    intro j
    have h : ∃ k : Fin H, enc n w (port' k) = enc n w (port' j) := ⟨j, rfl⟩
    simp only [σ, dif_pos h]
    rw [hport' (henc_inj _ _ (Classical.choose_spec h))]
  have hσ2 : ∀ s, (¬ ∃ j : Fin H, port' j = s) → σ (enc n w s) = Sum.inl (base s) := by
    intro s hs
    have h : ¬ ∃ k : Fin H, enc n w (port' k) = enc n w s := by
      rintro ⟨k, hk⟩
      exact hs ⟨k, henc_inj _ _ hk⟩
    simp only [σ, dif_neg h, dec_enc]
  have hev : ∀ z, F.eval (expand σ z) =
      ((Finset.univ.filter (fun j : Fin H => z j = true)).card).testBit 0 := by
    intro z
    rw [hF, fval_enc]
    let enabled : Finset (Fin M) := (Finset.univ.filter (fun j : Fin H => z j = true)).map
      ⟨Fin.castLE hHM, Fin.castLE_injective hHM⟩
    have hs := hsol enabled
    have htab : ∀ s, expand σ z (enc n w s) = (base s || decide (s ∈ enabled.image port)) := by
      intro s
      by_cases hsp : ∃ j : Fin H, port' j = s
      · obtain ⟨j, rfl⟩ := hsp
        have hb : base (port' j) = false := (hbf _).1
        simp only [expand, hσ1, Sum.elim_inr, hb, Bool.false_or]
        by_cases hz : z j = true
        · rw [hz]
          symm
          rw [decide_eq_true_eq]
          exact Finset.mem_image.mpr ⟨Fin.castLE hHM j,
            Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩, rfl⟩
        · have hz' : z j = false := by simpa using hz
          rw [hz']
          symm
          rw [decide_eq_false_iff_not]
          intro hmem
          obtain ⟨k, hk, hk2⟩ := Finset.mem_image.mp hmem
          obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hk
          have : j' = j := hport' hk2
          subst this
          exact hz (Finset.mem_filter.mp hj').2
      · simp only [expand, hσ2 s hsp, Sum.elim_inl]
        have : decide (s ∈ enabled.image port) = false := by
          rw [decide_eq_false_iff_not]
          intro hmem
          obtain ⟨k, hk, hk2⟩ := Finset.mem_image.mp hmem
          obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hk
          exact hsp ⟨j', hk2⟩
        rw [this, Bool.or_false]
    have hfil : (Finset.univ.filter (fun x : Fin n → Bool =>
        ∀ i : Fin n, expand σ z (enc n w (i, win n w hn x i)) = true)) =
        fixed ∪ enabled.image code := by
      rw [← hs]
      apply Finset.filter_congr
      intro x _
      apply forall_congr'
      intro i
      rw [htab]
      rfl
    have hdisj : Disjoint fixed (enabled.image code) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
      exact (hbf k).2 ha
    rw [hfil, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hcode,
      Finset.card_map, Nat.testBit_zero, Nat.testBit_zero]
    rcases hfc with h0 | h0
    · rw [h0, Nat.zero_add]
    · rw [h0, hpw, Nat.mul_add_mod]
  let Dep : Finset (Fin (n*2^(w+1))) := (Finset.univ : Finset (Fin (n*2^(w+1)))).filter (fun i =>
      ∃ x : Fin (n*2^(w+1)) → Bool,
        fval n w hn (Function.update x i false) ≠ fval n w hn (Function.update x i true))
  have hdep : n * 2^(min n (w+1)) ≤ Dep.card := dep_count n w hn
  let Ports : Finset (Fin (n*2^(w+1))) := Finset.univ.image (fun j : Fin H => enc n w (port' j))
  have hP : Ports.card ≤ H := by
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin H)))
      (f := fun j : Fin H => enc n w (port' j))
    simpa using this
  have hT : n * 2^(min n (w+1)) - H ≤ (Dep \ Ports).card := by
    have := Finset.le_card_sdiff Ports Dep
    omega
  have h1 := lcnt_card (Dep \ Ports) F (fun v hv => by
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
    exact ⟨x, by rw [hF, hF]; exact hx⟩)
  have h2 : lcnt (fun u => decide (u ∈ Dep \ Ports)) F ≤ lcnt (fun v => !(σ v).isRight) F := by
    apply lcnt_mono
    intro v hv
    have hv' : v ∉ Ports := (Finset.mem_sdiff.mp (of_decide_eq_true hv)).2
    have h : ¬ ∃ j : Fin H, enc n w (port' j) = v := by
      rintro ⟨j, hj⟩
      exact hv' (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
    simp only [σ, dif_neg h]
    rfl
  have h3 := parity_restrict H hHpos σ F hev
  have h4 := lcnt_split (fun v => (σ v).isRight) F
  omega

end PEqualNP.Outside.L_clb_122

theorem PEqualNP.Outside.L_clb_122 : (∀ (n w : Nat) (hn : 0 < n),
  let P := 2^(w+1)
  let J := 2^(min n (w+1))
  let E := n*J
  let I := n*P
  let loc := fun k : Nat => (⟨k % n, Nat.mod_lt _ hn⟩ : Fin n)
  let total := fun (raw : Fin I → Bool) =>
    ((Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ i : Fin n,
      let pat := ∑ j : Fin (w+1), if x (loc (i.val+j.val)) then 2^j.val else 0
      (List.ofFn raw).getD (i.val*P+pat) false = true)).card
  let fits := fun (F : PEqualNP.MetaComplexity.DMFormula I) =>
    ∀ x : Fin I → Bool, F.eval x = (total x).testBit 0
  let H := max J (max ((min (2^n) (n*2^w)+63)/64) ((n-w)*2^(w-1)))
  (0 < w → ∀ F, fits F → (E-H)+H^2 ≤ F.leaves) ∧
    (n ≤ w+1 → (∀ F, fits F → n*4^n ≤ F.leaves) ∧
      ∃ F, fits F ∧ F.leaves = n*4^n) ∧
    (w = 0 → (∀ F, fits F → 4*n ≤ F.leaves) ∧
      ∃ F, fits F ∧ F.leaves = 4*n)) := by
  intro n w hn P J E I loc total fits H
  refine ⟨fun hw F hF => ?_, fun hle => ⟨fun F hF => ?_, ?_⟩, fun hw0 => ?_⟩
  · exact PEqualNP.Outside.L_clb_122.part1 n w hn hw F hF H rfl
  · exact PEqualNP.Outside.L_clb_122.part2_lb n w hn hle F hF
  · obtain ⟨F, hF, hl⟩ := PEqualNP.Outside.L_clb_122.part2_ub n w hn
    exact ⟨F, hF, hl⟩
  · subst hw0
    refine ⟨fun F hF => PEqualNP.Outside.L_clb_122.part3_lb n hn F hF, ?_⟩
    obtain ⟨F, hF, hl⟩ := PEqualNP.Outside.L_clb_122.part3_ub n hn
    exact ⟨F, hF, hl⟩

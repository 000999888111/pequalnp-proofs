import PEqualNP.Defs
import PEqualNP.Outside.L_lib_826
import PEqualNP.Outside.L_clb_045

namespace PEqualNP.Outside.L_clb_118_aux

open scoped BigOperators

namespace FacetACore

lemma ofBits_eq_sum {m : Nat} (b : Fin m → Bool) :
    Nat.ofBits b = ∑ j : Fin m, if b j then 2 ^ j.val else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.ofBits_succ, ih, Fin.sum_univ_succ, Finset.mul_sum, Nat.add_comm]
    congr 1
    · cases b 0 <;> simp
    · apply Finset.sum_congr rfl
      intro j _
      cases h : b j.succ <;> simp [h, pow_succ']

lemma pat_lt {m : Nat} (b : Fin m → Bool) :
    (∑ j : Fin m, if b j then 2 ^ j.val else 0) < 2 ^ m := by
  rw [← ofBits_eq_sum]
  exact Nat.ofBits_lt_two_pow b

def window (n w : Nat) (hn : 0 < n) (x : Fin n → Bool) (i : Fin n) : Fin (w+1) → Bool :=
  fun j => x ⟨(i.val + j.val) % n, Nat.mod_lt _ hn⟩

lemma short_pos (n w : Nat) (hn : 0 < n) (j : Fin (w+1)) :
    j.val % n < min n (w+1) :=
  lt_min (Nat.mod_lt _ hn) (lt_of_le_of_lt (Nat.mod_le _ _) j.isLt)

def expand (n w : Nat) (_hn : 0 < n) (p : Fin (2 ^ min n (w+1))) : Fin (w+1) → Bool :=
  fun j => p.val.testBit (j.val % n)

lemma window_expand (n w : Nat) (hn : 0 < n) (x : Fin n → Bool) (i : Fin n) :
    ∃ p, expand n w hn p = window n w hn x i := by
  let b : Fin (min n (w+1)) → Bool := fun r => x ⟨(i.val + r.val) % n, Nat.mod_lt _ hn⟩
  refine ⟨⟨Nat.ofBits b, Nat.ofBits_lt_two_pow b⟩, ?_⟩
  funext j
  unfold expand window
  rw [Nat.testBit_ofBits_lt b _ (short_pos n w hn j)]
  unfold b
  have he : (i.val + j.val % n) % n = (i.val + j.val) % n := by
    conv_lhs => rw [Nat.add_mod, Nat.mod_mod]
    rw [← Nat.add_mod]
  exact congrArg x (Fin.ext he)

lemma slot_lt {n m : Nat} (i : Fin n) (p : Fin (2 ^ m)) :
    i.val * 2 ^ m + p.val < n * 2 ^ m := by
  calc
    i.val * 2 ^ m + p.val < (i.val + 1) * 2 ^ m := by rw [Nat.add_mul, one_mul]; omega
    _ ≤ n * 2 ^ m := Nat.mul_le_mul_right _ i.isLt

lemma insert_threshold (s k : Nat) (_hk : 0 < k) (b : Bool) :
    decide (k ≤ s + b.toNat) = (decide (k ≤ s) || (b && decide (k - 1 ≤ s))) := by
  cases b <;> simp
  omega

lemma fold_threshold (s p k : Nat) :
    decide (k ≤ (if p ≤ s then s - p else s)) =
      ((decide (k ≤ s) && !decide (p ≤ s)) || decide (p + k ≤ s)) := by
  by_cases h : p ≤ s
  · simp [h]; omega
  · have h' : ¬ p + k ≤ s := by omega
    simp [h, h']

lemma split_msb {s t : Nat} (h : s < 2 ^ (t+1)) :
    s.testBit t = decide (2 ^ t ≤ s) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, pow_succ] at *
  have hp := Nat.two_pow_pos t
  by_cases h' : 2 ^ t ≤ s
  · have hd : s / 2 ^ t = 1 := by
      have h1 : 1 ≤ s / 2 ^ t := (Nat.le_div_iff_mul_le hp).2 (by simpa using h')
      have h2 : s / 2 ^ t < 2 := (Nat.div_lt_iff_lt_mul hp).2 (by simpa [mul_comm] using h)
      omega
    simp [hd, h']
  · simp [Nat.div_eq_of_lt (Nat.lt_of_not_ge h'), h']

lemma remainder_eq_mod {s p : Nat} (h : s < p * 2) :
    (if p ≤ s then s - p else s) = s % p := by
  by_cases h' : p ≤ s
  · rw [ite_eq_left h', Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right h', Nat.mod_eq_of_lt (by omega)]

lemma split_low {s t j : Nat} (h : s < 2 ^ (t+1)) (hj : j < t) :
    (if 2 ^ t ≤ s then s - 2 ^ t else s).testBit j = s.testBit j := by
  rw [remainder_eq_mod (by simpa [pow_succ] using h), Nat.testBit_mod_two_pow]
  simp [hj]

lemma complement_step (s : Nat) (b : Bool) :
    decide (s + b.toNat ≤ s) = !b := by cases b <;> simp

lemma finite_weight_digits {a b k : Nat} (ha : a < 2^k) (hb : b < 2^k) :
    (∀ j : Fin k, a.testBit j.val = b.testBit j.val) ↔ a = b := by
  constructor
  · intro h
    have he : Nat.ofBits (fun j : Fin k => a.testBit j.val) =
        Nat.ofBits (fun j : Fin k => b.testBit j.val) := congrArg Nat.ofBits (funext h)
    rwa [Nat.ofBits_testBit, Nat.ofBits_testBit, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at he
  · rintro rfl _
    rfl

lemma complement_from_rows {cap s : Nat} (b : Bool) (hs : s + b.toNat ≤ cap) :
    decide (∃ r : Fin (cap+1), r.val = s + b.toNat ∧ r.val ≤ s) = !b := by
  have h : (∃ r : Fin (cap+1), r.val = s + b.toNat ∧ r.val ≤ s) ↔ s + b.toNat ≤ s := by
    constructor
    · rintro ⟨r, hr, hr'⟩
      exact hr ▸ hr'
    · intro h
      exact ⟨⟨s+b.toNat, by omega⟩, rfl, h⟩
  rw [← complement_step]
  rw [Bool.eq_iff_iff]
  simpa only [decide_eq_true_eq] using h

lemma clog_two_pow_le (x : Nat) (hx : 0 < x) : 2 ^ Nat.clog 2 (x+1) ≤ 2*x := by
  let k := Nat.clog 2 (x+1)
  have hk : ¬ k ≤ 0 := by
    dsimp [k]
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), pow_zero]
    omega
  have h' : ¬ k ≤ k-1 := by omega
  change ¬ Nat.clog 2 (x+1) ≤ k-1 at h'
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)] at h'
  change 2 ^ k ≤ _
  have hpow : 2 ^ k = 2 * 2^(k-1) := by
    conv_lhs => rw [show k = (k-1)+1 by omega, pow_succ']
  omega

lemma clog_le_self (x : Nat) : Nat.clog 2 (x+1) ≤ x := by
  apply Nat.clog_le_of_le_pow
  induction x with
  | zero => decide
  | succ x ih => rw [pow_succ']; omega

lemma compiler_cost (n E : Nat) :
    6+2*(E+1)*E^2+5*E+3*E*(E+1)+32*(n+1)^2*E^2 ≤ 4096*(n+E+1)^4 := by
  let X := n+E+1
  have h0 : 1 ≤ X := by dsimp [X]; omega
  have hn : n+1 ≤ X := by dsimp [X]; omega
  have hE : E+1 ≤ X := by dsimp [X]; omega
  have h1 : 1 ≤ X^4 := one_le_pow₀ h0
  have h4 (i : Nat) (hi : i ≤ 4) : X^i ≤ X^4 := pow_le_pow_right₀ h0 hi
  have hEn : E ≤ X := by omega
  have hc2 : (E+1)*E^2 ≤ X^3 := by
    rw [show X^3 = X*X^2 by ring]
    gcongr
  have hc3 : E*(E+1) ≤ X^2 := by rw [pow_two]; gcongr
  have hc4 : (n+1)^2*E^2 ≤ X^4 := by
    rw [show (4 : Nat) = 2+2 by decide, pow_add]
    gcongr
  have hx : E ≤ X^4 := hEn.trans (by simpa using h4 1 (by decide))
  change 6+2*(E+1)*E^2+5*E+3*E*(E+1)+32*(n+1)^2*E^2 ≤ 4096*X^4
  have h2 := hc2.trans (h4 3 (by decide))
  have h3 := hc3.trans (h4 2 (by decide))
  simp only [mul_assoc] at *
  omega

lemma enumeration_small {n E : Nat} (hn : 0 < n) (h : n ≤ Nat.clog 2 (E+1)) :
    2 ^ n ≤ 2 * E := by
  have h' : ¬ Nat.clog 2 (E+1) ≤ n-1 := by omega
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)] at h'
  have hn' : n = (n-1)+1 := by omega
  conv_lhs => rw [hn', pow_succ']
  omega

lemma first_half_top {n w : Nat} (hn : 0 < n) :
    min n (w+1) = min w (n-1) + 1 := by omega

lemma imported_size {n w : Nat} (hn : 0 < n) :
    let E := n * 2 ^ min n (w+1)
    let d := min w (n-1)
    16 * (n+1)^2 * 2^(d + (n+d-n)) + 2 ≤ 16 * (n+1)^2 * E^2 + 2 := by
  intro E d
  have hd : d ≤ min n (w+1) := by dsimp [d]; omega
  have hJ : 2 ^ d ≤ E := (Nat.pow_le_pow_right (by decide) hd).trans (by
    dsimp [E]
    exact Nat.le_mul_of_pos_left _ hn)
  rw [show n+d-n = d by omega, pow_add, pow_two E]
  gcongr

noncomputable section
open PEqualNP PEqualNP.CircuitLowerBounds

def wordEquiv (n : Nat) : (Fin n → Bool) ≃ Fin (2^n) where
  toFun x := ⟨Nat.ofBits x, Nat.ofBits_lt_two_pow x⟩
  invFun z j := z.val.testBit j.val
  left_inv x := by funext j; exact Nat.testBit_ofBits_lt x _ j.isLt
  right_inv z := Fin.ext (by exact (Nat.ofBits_testBit z.val n).trans (Nat.mod_eq_of_lt z.isLt))

def tableOf {n w : Nat} (raw : Fin (n * 2^(w+1)) → Bool)
    (i : Fin n) (b : Fin (w+1) → Bool) : Bool :=
  (List.ofFn raw).getD (i.val * 2^(w+1) + ∑ j : Fin (w+1), if b j then 2^j.val else 0) false

def tableAddress {n w : Nat} (i : Fin n) (b : Fin (w+1) → Bool) : Fin (n * 2^(w+1)) :=
  ⟨i.val * 2^(w+1) + ∑ j : Fin (w+1), if b j then 2^j.val else 0,
    slot_lt i ⟨_, pat_lt b⟩⟩

lemma tableOf_eq_raw {n w : Nat} (raw : Fin (n * 2^(w+1)) → Bool)
    (i : Fin n) (b : Fin (w+1) → Bool) : tableOf raw i b = raw (tableAddress i b) := by
  have h : (tableAddress i b).val < (List.ofFn raw).length := by simp
  change (List.ofFn raw).getD (tableAddress i b).val false = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  simp

def effectiveAddress {n w : Nat} (hn : 0 < n) (s : Fin n × Fin (2 ^ min n (w+1))) :
    Fin (n * 2^(w+1)) := tableAddress s.1 (expand n w hn s.2)

def total (n w : Nat) (hn : 0 < n) (raw : Fin (n * 2^(w+1)) → Bool) : Nat :=
  (Finset.univ.filter (fun x : Fin n → Bool => ∀ i : Fin n,
    tableOf raw i (window n w hn x i) = true)).card

lemma total_eq_indicators (n w : Nat) (hn : 0 < n) (raw : Fin (n * 2^(w+1)) → Bool) :
    total n w hn raw = ∑ x : Fin n → Bool,
      (decide (∀ i : Fin n, raw (tableAddress i (window n w hn x i)) = true)).toNat := by
  unfold total
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  simp only [tableOf_eq_raw]
  split <;> simp_all only [forall_true_iff, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false]

def paredTable {n w : Nat} (hn : 0 < n) (raw : Fin (n * 2^(w+1)) → Bool)
    (i : Fin n) (b : Fin (w+1) → Bool) : Bool :=
  if ∃ p, expand n w hn p = b then tableOf raw i b else false

lemma paredTable_window {n w : Nat} (hn : 0 < n) (raw : Fin (n * 2^(w+1)) → Bool)
    (x : Fin n → Bool) (i : Fin n) :
    paredTable hn raw i (window n w hn x i) = tableOf raw i (window n w hn x i) := by
  simp [paredTable, window_expand n w hn x i]

def simulatedInput {n w : Nat} (hn : 0 < n) (raw : Fin (n * 2^(w+1)) → Bool) : List Bool :=
  List.ofFn (fun a : Fin (n * 2^(w+1) + 2*n) =>
    if a.val < n * 2^(w+1) then
      paredTable hn raw ⟨(a.val / 2^(w+1)) % n, Nat.mod_lt _ hn⟩
        (fun b => (a.val % 2^(w+1)).testBit b.val)
    else true)

def inputMap {n w : Nat} (hn : 0 < n) (a : Fin (n * 2^(w+1) + 2*n)) :
    Bool ⊕ (Fin n × Fin (2 ^ min n (w+1))) :=
  if a.val < n * 2^(w+1) then
    let i : Fin n := ⟨(a.val / 2^(w+1)) % n, Nat.mod_lt _ hn⟩
    let b : Fin (w+1) → Bool := fun j => (a.val % 2^(w+1)).testBit j.val
    if h : ∃ p, expand n w hn p = b then .inr (i, Classical.choose h) else .inl false
  else .inl true

lemma simulatedInput_map {n w : Nat} (hn : 0 < n) (raw : Fin (n * 2^(w+1)) → Bool) :
    simulatedInput hn raw = List.ofFn (fun a =>
      (inputMap hn a).elim id (fun s => raw (effectiveAddress hn s))) := by
  unfold simulatedInput
  congr 1
  funext a
  unfold inputMap
  by_cases ha : a.val < n * 2^(w+1)
  · simp only [ha, ↓reduceIte, paredTable]
    by_cases hb : ∃ p, expand n w hn p = fun j => (a.val % 2^(w+1)).testBit j.val
    · simp only [hb, ↓reduceDIte, ↓reduceIte, Sum.elim_inr, effectiveAddress,
        Classical.choose_spec hb, tableOf_eq_raw]
    · simp only [hb, ↓reduceDIte, ↓reduceIte, Sum.elim_inl, id_eq]
  · simp [ha]

lemma padded_count_eq (n w : Nat) (hn : 0 < n) (raw : Fin (n * 2^(w+1)) → Bool) :
    (Finset.univ.filter (fun z : Fin (2^n) => ∀ i : Fin n,
      paredTable hn raw i (fun p => z.val.testBit ((i.val+p.val)%n)) = true)).card =
    total n w hn raw := by
  unfold total
  refine Finset.card_bij (fun z _ => (wordEquiv n).symm z) ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    intro i
    rw [← paredTable_window hn raw]
    exact hz i
  · intro z₁ _ z₂ _ he
    exact (wordEquiv n).symm.injective he
  · intro x hx
    refine ⟨wordEquiv n x, ?_, (wordEquiv n).symm_apply_apply x⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    intro i
    have hwin : (fun p : Fin (w+1) => (wordEquiv n x).val.testBit ((i.val+p.val)%n)) =
        window n w hn x i := by
      funext p
      exact Nat.testBit_ofBits_lt x _ (Nat.mod_lt _ hn)
    rw [hwin, paredTable_window]
    exact hx i

theorem import_bridge (n w : Nat) (hn : 0 < n) :
    ∃ (C : Circuit) (out : Fin (n+1) → Nat), MetaComplexity.FanInTwo C ∧
      MetaComplexity.NestedCover.ReadsBack (n * 2^(w+1) + 2*n) C ∧
      C.size ≤ 16 * (n+1)^2 * (n * 2^min n (w+1))^2 + 2 ∧
      C.output = out 0 ∧ (∀ j, out j < n * 2^(w+1) + 2*n + C.size) ∧
      ∀ raw j, (C.wires (simulatedInput hn raw)).getD (out j) false =
        (total n w hn raw).testBit j.val := by
  obtain ⟨C, out, hb, hr, hs, ho, hot, hv⟩ := PEqualNP.Outside.L_clb_045 n n w hn hn le_rfl
  refine ⟨C, out, hb, hr, hs.trans (imported_size hn), ho, hot, ?_⟩
  intro raw j
  have h := hv (paredTable hn raw) (fun _ _ => true) j
  simpa only [Bool.true_eq, forall_true_iff, true_and, simulatedInput, padded_count_eq] using h

lemma unary_product {n : Nat} (f : Fin n → Bool → Bool) :
    ((Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ i, f i (x i) = true)).card =
      ∏ i : Fin n, ((f i false).toNat + (f i true).toNat) := by
  classical
  let A := (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ i, f i (x i) = true)
  let e : A ≃ (∀ i : Fin n, {b : Bool // f i b = true}) := {
    toFun x i := ⟨x.val i, (Finset.mem_filter.mp x.property).2 i⟩
    invFun g := ⟨fun i => (g i).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (g i).property⟩⟩
    left_inv x := by rfl
    right_inv g := by rfl }
  have hA := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_pi] at hA
  change A.card = _
  rw [hA]
  apply Finset.prod_congr rfl
  intro i _
  let S := (Finset.univ : Finset Bool).filter (fun b => f i b = true)
  let eS : {b : Bool // f i b = true} ≃ S := {
    toFun b := ⟨b.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.property⟩⟩
    invFun b := ⟨b.val, (Finset.mem_filter.mp b.property).2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [Fintype.card_congr eS, Fintype.card_coe]
  have hu : (Finset.univ : Finset Bool) = {false, true} := by decide
  dsimp only [S]
  rw [hu]
  rcases Bool.eq_false_or_eq_true (f i false) with h0 | h0 <;>
    rcases Bool.eq_false_or_eq_true (f i true) with h1 | h1 <;>
      simp [Finset.filter_insert, Finset.filter_singleton, h0, h1]

lemma unary_value {n : Nat} (f : Fin n → Bool → Bool) :
    (∏ i : Fin n, ((f i false).toNat + (f i true).toNat)) =
    if ∀ i, (f i false || f i true) = true then
      2 ^ ((Finset.univ : Finset (Fin n)).filter (fun i => (f i false && f i true) = true)).card
    else 0 := by
  classical
  let p : Fin n → Prop := fun i => (f i false && f i true) = true
  let g : Fin n → Nat := fun i => (f i false).toNat + (f i true).toNat
  by_cases h : ∀ i, (f i false || f i true) = true
  · rw [ite_eq_left h]
    change ∏ i, g i = 2^((Finset.univ : Finset (Fin n)).filter p).card
    have hp : ∀ i, g i = if p i then 2 else 1 := by
      intro i
      have hi := h i
      rcases Bool.eq_false_or_eq_true (f i false) with h0 | h0 <;>
        rcases Bool.eq_false_or_eq_true (f i true) with h1 | h1 <;> simp [p, g, h0, h1] at hi ⊢
    simp_rw [hp, ← Finset.prod_filter]
    simp
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases h0 : f i false <;> cases h1 : f i true <;> simp [h0, h1] at hi ⊢

lemma zero_width_digits (n : Nat) (hn : 0 < n) (raw : Fin (n * 2^(0+1)) → Bool) (j : Nat) :
    (total n 0 hn raw).testBit j =
      (decide (∀ i : Fin n, (tableOf raw i (fun _ => false) || tableOf raw i (fun _ => true)) = true) &&
       decide (j = ((Finset.univ : Finset (Fin n)).filter (fun i =>
         (tableOf raw i (fun _ => false) && tableOf raw i (fun _ => true)) = true)).card)) := by
  let f := fun (i : Fin n) (b : Bool) => tableOf raw i (fun _ => b)
  have hw : ∀ x i, window n 0 hn x i = fun _ => x i := by
    intro x i
    funext p
    have hp : p.val = 0 := by have := p.isLt; omega
    unfold window
    simp only [hp, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
  have ht : total n 0 hn raw = ((Finset.univ : Finset (Fin n → Bool)).filter
      (fun x => ∀ i, f i (x i) = true)).card := by
    unfold total
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw, f]
  rw [ht, unary_product f, unary_value f]
  change (if ∀ i, (f i false || f i true) = true then
      2 ^ ((Finset.univ : Finset (Fin n)).filter (fun i => (f i false && f i true) = true)).card
    else 0).testBit j = (decide (∀ i, (f i false || f i true) = true) &&
      decide (j = ((Finset.univ : Finset (Fin n)).filter (fun i => (f i false && f i true) = true)).card))
  by_cases h : ∀ i, (f i false || f i true) = true
  · simp [h, Nat.testBit_two_pow]
    exact eq_comm
  · simp only [h, ↓reduceIte, decide_false, Bool.false_and, Nat.zero_testBit]

end

end FacetACore

open PEqualNP.CircuitLowerBounds
open PEqualNP

namespace Lclb118B
open scoped Classical
local instance : DecidableEq GateOp := lineDegreeGateOpDecEq

private def score (p : Prop) [Decidable p] : Nat := if p then 1 else 0
private def fall (x y : Bool) : Prop := x = true ∧ y = false
private def rise (x y : Bool) : Prop := x = false ∧ y = true
private instance (x y : Bool) : Decidable (fall x y) := inferInstanceAs (Decidable (_ ∧ _))
private instance (x y : Bool) : Decidable (rise x y) := inferInstanceAs (Decidable (_ ∧ _))

private lemma score_mono {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
    score p ≤ score q := by by_cases hp : p <;> simp [score, hp, h]

private lemma edge_identity (x y : Bool) :
    score (rise x y) + x.toNat = score (fall x y) + y.toNat := by
  cases x <;> cases y <;> decide

private lemma rise_fall (M : Nat) (f : Nat → Bool) :
    (∑ j ∈ Finset.range M, score (rise (f j) (f (j+1)))) + (f 0).toNat =
    (∑ j ∈ Finset.range M, score (fall (f j) (f (j+1)))) + (f M).toNat := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h := edge_identity (f M) (f (M+1))
    omega

private def bad (v : Nat → List Bool) (j : Nat) : Prop :=
    ∃ k, fall ((v j).getD k false) ((v (j+1)).getD k false)

private noncomputable def badCount (M : Nat) (v : Nat → List Bool) : Nat := by
  classical exact ∑ j ∈ Finset.range M, score (bad v j)

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private lemma getD_step (w : List Bool) (g : Gate) (k : Nat) :
    (step w g).getD k false = if k = w.length then
      g.op.eval (g.inputs.map fun i => w.getD i false) else w.getD k false := by
  unfold step
  split
  · next h => subst k; simp
  · next h =>
    by_cases hk : k < w.length
    · exact List.getD_append _ _ _ _ hk
    · rw [List.getD_eq_default w false (by omega), List.getD_eq_default _ false (by simp; omega)]

private lemma all_any_no_drop (g : Gate) (x y : List Bool)
    (hg : g.op = .and ∨ g.op = .or)
    (h : ∀ k, (x.getD k false = true) → y.getD k false = true) :
    ¬ fall (g.op.eval (g.inputs.map fun i => x.getD i false))
       (g.op.eval (g.inputs.map fun i => y.getD i false)) := by
  rintro ⟨hx, hy⟩
  rcases hg with hg | hg <;> rw [hg] at hx hy
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq] at hx
    have H : (List.map (fun i => y.getD i false) g.inputs).all id = true := by
      simp only [List.all_eq_true, List.mem_map, id_eq]
      rintro _ ⟨k, hk, rfl⟩
      exact h k (hx _ ⟨k, hk, rfl⟩)
    exact Bool.noConfusion (H.symm.trans hy)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at hx
    obtain ⟨_, ⟨k, hk, rfl⟩, hkx⟩ := hx
    have H : (List.map (fun i => y.getD i false) g.inputs).any id = true := by
      simp only [List.any_eq_true, List.mem_map, id_eq]
      exact ⟨_, ⟨k, hk, rfl⟩, h k hkx⟩
    exact Bool.noConfusion (H.symm.trans hy)

private lemma step_bad (v : Nat → List Bool) (g : Gate) (j : Nat)
    (hl : (v j).length = (v (j+1)).length) :
    bad (fun t => step (v t) g) j →
      bad v j ∨ fall (g.op.eval (g.inputs.map fun i => (v j).getD i false))
        (g.op.eval (g.inputs.map fun i => (v (j+1)).getD i false)) := by
  rintro ⟨k, hk⟩
  simp only [getD_step, ← hl] at hk
  split at hk
  · exact Or.inr hk
  · exact Or.inl ⟨k, hk⟩

private lemma badCount_mono_step (M : Nat) (v : Nat → List Bool) (g : Gate)
    (hl : ∀ j, (v j).length = (v (j+1)).length)
    (hg : g.op = .and ∨ g.op = .or) : badCount M (fun j => step (v j) g) ≤ badCount M v := by
  classical
  unfold badCount
  apply Finset.sum_le_sum
  intro j _
  apply score_mono
  intro hj
  by_contra hb
  have h : ∀ k, (v j).getD k false = true → (v (j+1)).getD k false = true := by
    intro k hk
    by_contra hnk
    exact hb ⟨k, hk, Bool.eq_false_of_not_eq_true hnk⟩
  exact (step_bad v g j (hl j) hj).elim hb (all_any_no_drop g _ _ hg h)

private lemma badCount_not_step (M : Nat) (v : Nat → List Bool) (g : Gate)
    (hl : ∀ j, (v j).length = (v (j+1)).length)
    (hg : g.op = .not) : badCount M (fun j => step (v j) g) ≤ 2 * badCount M v + 1 := by
  classical
  cases hh : g.inputs with
  | nil =>
    have hbad : ∀ j, bad (fun t => step (v t) g) j → bad v j := by
      intro j hj
      rcases step_bad v g j (hl j) hj with h | h
      · exact h
      · simp [hh, hg, GateOp.eval, fall] at h
    unfold badCount
    have h := Finset.sum_le_sum (s := Finset.range M) (fun j _ => score_mono (hbad j))
    omega
  | cons p ps =>
    let f := fun j => (v j).getD p false
    have hbad : ∀ j, bad (fun t => step (v t) g) j → bad v j ∨ rise (f j) (f (j+1)) := by
      intro j hj
      rcases step_bad v g j (hl j) hj with h | h
      · exact Or.inl h
      · exact Or.inr (by simpa [hh, hg, GateOp.eval, fall, rise, f] using h)
    have hf : ∀ j, fall (f j) (f (j+1)) → bad v j := fun j h => ⟨p, h⟩
    have h₁ : badCount M (fun t => step (v t) g) ≤
        badCount M v + ∑ j ∈ Finset.range M, score (rise (f j) (f (j+1))) := by
      unfold badCount
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      by_cases hv : bad v j <;> by_cases hr : rise (f j) (f (j+1))
      all_goals
        by_cases hs : bad (fun t => step (v t) g) j <;> simp [score, hv, hr, hs]
      exact (hbad j hs).elim hv hr
    have h₂ := Finset.sum_le_sum (s := Finset.range M) (fun j _ => score_mono (hf j))
    have he := rise_fall M f
    have hb : (f M).toNat ≤ 1 := by cases (f M) <;> decide
    unfold badCount at h₁ ⊢
    omega

private lemma fold_bad (M : Nat) (gs : List Gate) (v : Nat → List Bool)
    (hl : ∀ j, (v j).length = (v (j+1)).length)
    (hg : ∀ g ∈ gs, g.op = .and ∨ g.op = .or ∨ g.op = .not) :
    badCount M (fun j => gs.foldl step (v j)) + 1 ≤
      2 ^ (gs.filter (fun g => decide (g.op = .not))).length * (badCount M v + 1) := by
  induction gs generalizing v with
  | nil => simp
  | cons g gs ih =>
    have h₀ := hg g List.mem_cons_self
    have htail := ih (fun j => step (v j) g)
      (fun j => by simp [step, hl j]) (fun g hg' => hg g (List.mem_cons_of_mem _ hg'))
    rcases h₀ with ha | ho | hn
    · have hh := badCount_mono_step M v g hl (Or.inl ha)
      simpa [ha] using htail.trans (Nat.mul_le_mul_left _ (by omega :
        badCount M (fun j => step (v j) g) + 1 ≤ badCount M v + 1))
    · have hh := badCount_mono_step M v g hl (Or.inr ho)
      simpa [ho] using htail.trans (Nat.mul_le_mul_left _ (by omega :
        badCount M (fun j => step (v j) g) + 1 ≤ badCount M v + 1))
    · have hh := badCount_not_step M v g hl hn
      have hh' := htail.trans (Nat.mul_le_mul_left _ (by omega :
        badCount M (fun j => step (v j) g) + 1 ≤ 2 * (badCount M v + 1)))
      simpa [hn, pow_succ, Nat.mul_assoc] using hh'

private theorem inversion_chain (M : Nat) (C : Circuit) (v : Nat → List Bool)
    (hC : MetaComplexity.FanInTwo C)
    (hl : ∀ j, (v j).length = (v (j+1)).length)
    (hm : ∀ j k, (v j).getD k false = true → (v (j+1)).getD k false = true) :
    (∑ j ∈ Finset.range M, score (fall (C.eval (v j)) (C.eval (v (j+1))))) + 1 ≤
      2 ^ NotBracket.notCount C := by
  classical
  have hb : badCount M v = 0 := by
    unfold badCount
    apply Finset.sum_eq_zero
    intro j _
    apply ite_eq_right
    rintro ⟨k, hk, hk'⟩
    exact Bool.noConfusion ((hm j k hk).symm.trans hk')
  have hi := fold_bad M C.gates v hl (fun g hg => by
    simpa using (hC g hg).1)
  have hs : (∑ j ∈ Finset.range M, score (fall (C.eval (v j)) (C.eval (v (j+1))))) ≤
      badCount M (fun j => C.gates.foldl step (v j)) := by
    unfold badCount
    exact Finset.sum_le_sum (fun _ _ => score_mono (fun h => ⟨C.output, h⟩))
  exact (Nat.add_le_add_right hs 1).trans (by simpa [hb, NotBracket.notCount] using hi)

private def enc {m : Nat} (x : Fin m → Bool) : Nat :=
  ∑ j : Fin m, if x j then 2^j.val else 0

private lemma enc_eq_ofBits {m : Nat} (x : Fin m → Bool) : enc x = Nat.ofBits x := by
  induction m with
  | zero => simp [enc, Nat.ofBits]
  | succ m ih =>
    change enc x = Fin.foldr (m+1) (fun i v => 2*v + (x i).toNat) 0
    rw [Fin.foldr_succ]
    change enc x = 2 * Nat.ofBits (fun i : Fin m => x i.succ) + (x 0).toNat
    rw [← ih]
    unfold enc
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ]
    rw [Nat.add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      by_cases h : x j.succ = true <;> simp [h, Nat.mul_comm]
    · cases h : x 0 <;> simp

private lemma enc_inj {m : Nat} : Function.Injective (enc (m := m)) := by
  intro x y h
  rw [enc_eq_ofBits, enc_eq_ofBits] at h
  funext j
  have eq := congrArg (fun k : Nat => k.testBit j.val) h
  simpa [Nat.testBit_ofBits, j.isLt] using eq

private def slotIndex {n m : Nat} (s : Fin n × (Fin m → Bool)) : Fin (n * 2^m) :=
  ⟨s.1.val * 2^m + enc s.2, by
    have h := Nat.ofBits_lt_two_pow s.2
    rw [← enc_eq_ofBits] at h
    calc
      s.1.val * 2^m + enc s.2 < (s.1.val+1) * 2^m := by rw [Nat.add_mul]; omega
      _ ≤ n * 2^m := Nat.mul_le_mul_right _ s.1.isLt⟩

private lemma slotIndex_inj {n m : Nat} : Function.Injective (slotIndex (n := n) (m := m)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have e := congrArg Fin.val h
  change i.val * 2^m + enc x = j.val * 2^m + enc y at e
  have hx := Nat.ofBits_lt_two_pow x
  have hy := Nat.ofBits_lt_two_pow y
  rw [← enc_eq_ofBits] at hx hy
  have hd := congrArg (fun t : Nat => t / 2^m) e
  have hm := congrArg (fun t : Nat => t % 2^m) e
  simp only [Nat.mul_comm _ (2^m)] at hd hm
  simp only [Nat.mul_add_div (by positivity : 0 < 2^m), Nat.div_eq_of_lt hx,
    Nat.div_eq_of_lt hy, Nat.add_zero] at hd
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hm
  exact Prod.ext (Fin.ext hd) (enc_inj hm)

private noncomputable def flatten {n m : Nat} (tab : Fin n × (Fin m → Bool) → Bool) :
    Fin (n*2^m) → Bool := fun k =>
  if h : ∃ s, slotIndex s = k then tab (Classical.choose h) else false

private lemma flatten_apply {n m : Nat} (tab : Fin n × (Fin m → Bool) → Bool) (s) :
    flatten tab (slotIndex s) = tab s := by
  unfold flatten
  have h : ∃ t, slotIndex t = slotIndex s := ⟨s,rfl⟩
  rw [dite_eq_left h]
  exact congrArg tab (slotIndex_inj (Classical.choose_spec h))

private lemma flatten_mono {n m : Nat} {tab₁ tab₂ : Fin n × (Fin m → Bool) → Bool}
    (h : ∀ s, tab₁ s = true → tab₂ s = true) (k) :
    flatten tab₁ k = true → flatten tab₂ k = true := by
  unfold flatten
  split <;> simp_all

private lemma getD_ofFn_in {m : Nat} (x : Fin m → Bool) {k : Nat} (hk : k < m) :
    (List.ofFn x).getD k false = x ⟨k,hk⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_ofFn]

private lemma getD_ofFn_mono {m : Nat} {x y : Fin m → Bool}
    (h : ∀ k, x k = true → y k = true) (k : Nat) :
    (List.ofFn x).getD k false = true → (List.ofFn y).getD k false = true := by
  by_cases hk : k < m
  · simpa only [getD_ofFn_in _ hk] using h ⟨k,hk⟩
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    exact id

private def initial (M k : Nat) : Finset (Fin M) :=
  Finset.univ.filter fun i : Fin M => i.val < k

private lemma initial_card (M k : Nat) (hk : k ≤ M) : (initial M k).card = k := by
  rcases lt_or_eq_of_le hk with hk | rfl
  · have h : initial M k = Finset.Iio (⟨k,hk⟩ : Fin M) := by
      ext i; simp [initial, Fin.lt_def]
    simpa only [h] using Fin.card_Iio (⟨k,hk⟩ : Fin M)
  · simp [initial]

private lemma initial_step (M k : Nat) : initial M k ⊆ initial M (k+1) := by
  intro i h
  simp only [initial, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  omega

private lemma falls_alternating (a M : Nat) : M/2 ≤
    ∑ j ∈ Finset.range M, score (fall ((a+j).testBit 0) ((a+(j+1)).testBit 0)) := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    rcases M with _ | _ | M
    · simp
    · simp
    · rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hi := ih M (by omega)
      have hpair :
          score (fall ((a+M).testBit 0) ((a+(M+1)).testBit 0)) +
            score (fall ((a+(M+1)).testBit 0) ((a+(M+1+1)).testBit 0)) = 1 := by
        simp only [score, fall, Nat.testBit_zero, decide_eq_true_eq, decide_eq_false_iff_not]
        split <;> split <;> omega
      omega

private lemma chain_bound {M I : Nat} (a : Nat) (C : Circuit) (hC : MetaComplexity.FanInTwo C)
    (raw : Nat → Fin I → Bool)
    (hm : ∀ j k, raw j k = true → raw (j+1) k = true)
    (he : ∀ j ≤ M, C.eval (List.ofFn (raw j)) = (a+j).testBit 0) :
    M < 2^(NotBracket.notCount C + 1) := by
  have hi := inversion_chain M C (fun j => List.ofFn (raw j)) hC
    (fun j => by simp) (fun j k => getD_ofFn_mono (hm j) k)
  have hh : (∑ j ∈ Finset.range M, score (fall ((a+j).testBit 0) ((a+(j+1)).testBit 0))) =
      ∑ j ∈ Finset.range M, score (fall (C.eval (List.ofFn (raw j))) (C.eval (List.ofFn (raw (j+1))))) := by
    apply Finset.sum_congr rfl
    intro j hj
    have h := Finset.mem_range.mp hj
    rw [he j (by omega), he (j+1) (by omega)]
  have hb := falls_alternating a M
  rw [hh] at hb
  rw [pow_succ]
  omega

private def window {n : Nat} (m : Nat) (hn : 0 < n) (x : Fin n → Bool) (i : Fin n) : Fin m → Bool :=
  fun j => x ⟨(i.val+j.val) % n, Nat.mod_lt _ hn⟩

private noncomputable def total (n w : Nat) (hn : 0 < n) (raw : Fin (n*2^(w+1)) → Bool) : Nat :=
  ((Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ i : Fin n,
    (List.ofFn raw).getD (i.val * 2^(w+1) + enc (window (w+1) hn x i)) false = true)).card

private noncomputable def solutions {n m : Nat} (hn : 0 < n)
    (tab : Fin n × (Fin m → Bool) → Bool) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => ∀ i : Fin n, tab (i, window m hn x i) = true

private lemma total_flatten (n w : Nat) (hn : 0 < n)
    (tab : Fin n × (Fin (w+1) → Bool) → Bool) :
    total n w hn (flatten tab) = (solutions hn tab).card := by
  unfold total solutions
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  apply forall_congr'
  intro i
  let t := slotIndex (i, window (w+1) hn x i)
  change (List.ofFn (flatten tab)).getD t.val false = true ↔ _
  rw [getD_ofFn_in _ t.isLt]
  change flatten tab t = true ↔ _
  simp only [t, flatten_apply]

private lemma ports_bound (n w : Nat) (hn : 0 < n) (C : Circuit) (hC : MetaComplexity.FanInTwo C)
    (he : ∀ raw, C.eval (List.ofFn raw) = (total n w hn raw).testBit 0)
    (M : Nat) (base : Fin n × (Fin (w+1) → Bool) → Bool)
    (port : Fin M → Fin n × (Fin (w+1) → Bool)) (code : Fin M → (Fin n → Bool))
    (fixed : Finset (Fin n → Bool)) (hcode : Function.Injective code)
    (hfixed : ∀ i, code i ∉ fixed)
    (hs : ∀ enabled : Finset (Fin M),
      solutions hn (fun slot => base slot || decide (slot ∈ Finset.image port enabled)) =
        fixed ∪ Finset.image code enabled) :
    M < 2^(NotBracket.notCount C + 1) := by
  classical
  let tab (j : Nat) (slot : Fin n × (Fin (w+1) → Bool)) :=
    base slot || decide (slot ∈ Finset.image port (initial M j))
  apply chain_bound fixed.card C hC (fun j => flatten (tab j))
  · intro j k
    apply flatten_mono _ k
    intro s
    simp only [tab, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.imp_right (fun h => Finset.image_subset_image (f := port) (initial_step M j) h)
  · intro j hj
    have hd : Disjoint fixed (Finset.image code (initial M j)) := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hx'
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx'
      exact hfixed i hx
    rw [he, total_flatten, show solutions hn (tab j) = _ from hs (initial M j),
      Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hcode, initial_card _ _ hj]

private lemma positive_bound (n w : Nat) (hn : 0 < n) (C : Circuit) (hC : MetaComplexity.FanInTwo C)
    (he : ∀ raw, C.eval (List.ofFn raw) = (total n w hn raw).testBit 0) (hw : 0 < w) :
    min n (Nat.clog 2 (n*2^(min n (w+1))+1)) ≤ NotBracket.notCount C+8 := by
  classical
  obtain ⟨M, base, port, code, fixed, _, hK, _, _, hcode, hfixed, _, _, hs⟩ := L_lib_826 n w hn hw
  have hM := ports_bound n w hn C hC he M base port code fixed hcode
    (fun i => (hfixed i).2) hs
  let k := NotBracket.notCount C
  change M < 2^(k+1) at hM
  have scale (t : Nat) : 2^t*M < 2^(k+1+t) := by
    rw [pow_add, Nat.mul_comm (2^(k+1))]
    exact Nat.mul_lt_mul_of_pos_left hM (by positivity)
  rcases le_total (2^n) (n*2^w) with h | h
  · rw [Nat.min_eq_left h] at hK
    have hp : 2^n < 2^(k+1+6) := hK.trans_lt (scale 6)
    have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hp
    exact (Nat.min_le_left _ _).trans (by omega)
  · rw [Nat.min_eq_right h] at hK
    have hE : n*2^(min n (w+1)) ≤ 2*(n*2^w) := calc
      _ ≤ n*2^(w+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _))
      _ = _ := by rw [pow_succ]; ac_rfl
    have h64 := Nat.mul_le_mul_left 2 hK
    have h128 : n*2^(min n (w+1)) ≤ 128*M := hE.trans (by simpa [← Nat.mul_assoc] using h64)
    have hp : n*2^(min n (w+1)) < 2^(k+1+7) := h128.trans_lt (scale 7)
    apply (Nat.min_le_right _ _).trans
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    exact hp

private lemma full_bound (n w : Nat) (hn : 0 < n) (C : Circuit) (hC : MetaComplexity.FanInTwo C)
    (he : ∀ raw, C.eval (List.ofFn raw) = (total n w hn raw).testBit 0) (hw : n ≤ w+1) :
    n ≤ NotBracket.notCount C := by
  classical
  let i₀ : Fin n := ⟨0, hn⟩
  let code : Fin (2^n) ≃ (Fin n → Bool) := Fintype.equivOfCardEq (by simp)
  let port (j : Fin (2^n)) : Fin n × (Fin (w+1) → Bool) := (i₀, window (w+1) hn (code j) i₀)
  let base (s : Fin n × (Fin (w+1) → Bool)) : Bool := decide (s.1 ≠ i₀)
  have hi : Function.Injective (fun x : Fin n → Bool => window (w+1) hn x i₀) := by
    intro x y h
    funext j
    let j' : Fin (w+1) := ⟨j.val, j.isLt.trans_le hw⟩
    have hh := congrFun h j'
    simpa [window, i₀, j', Nat.mod_eq_of_lt j.isLt] using hh
  have hm := ports_bound n w hn C hC he (2^n) base port code ∅ code.injective (by simp) ?_
  · have hl := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hm
    omega
  · intro enabled
    ext x
    simp only [solutions, Finset.mem_filter, Finset.mem_univ, true_and, Finset.empty_union]
    constructor
    · intro h
      have hh := h i₀
      simp [base] at hh
      obtain ⟨j, hj, hj'⟩ := hh
      exact Finset.mem_image.mpr ⟨j, hj, hi (congrArg Prod.snd hj')⟩
    · intro h i
      by_cases hi : i = i₀
      · subst i
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
        have hm : port j ∈ Finset.image port enabled := Finset.mem_image_of_mem port hj
        simp [base, ← show port j = (i₀, window (w+1) hn (code j) i₀) from rfl, hm]
      · simp [base, hi]

theorem parityLower : ∀ (n w : Nat) (hn : 0 < n),
  let P := 2^(w+1)
  let J := 2^(min n (w+1))
  let E := n*J
  let I := n*P
  let loc := fun k : Nat => (⟨k % n, Nat.mod_lt _ hn⟩ : Fin n)
  let total := fun (raw : Fin I → Bool) =>
    ((Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ i : Fin n,
      let pat := ∑ j : Fin (w+1), if x (loc (i.val+j.val)) then 2^j.val else 0
      (List.ofFn raw).getD (i.val*P+pat) false = true)).card
  let U := min n (Nat.clog 2 (E+1))
  let inv := PEqualNP.NotBracket.notCount
  let basis := PEqualNP.MetaComplexity.FanInTwo
  let parity := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    ∀ raw : Fin I → Bool, C.eval (List.ofFn raw) = (total raw).testBit 0
  ∀ C, basis C → parity C → (0 < w → U ≤ inv C+8) ∧ (n ≤ w+1 → n ≤ inv C) := by
  intro n w hn
  dsimp only
  intro C hC he
  exact ⟨positive_bound n w hn C hC he, full_bound n w hn C hC he⟩

end Lclb118B

namespace Clb118FacetC.Markov

open scoped Classical
open PEqualNP.CircuitLowerBounds (Circuit Gate GateOp)

lemma bool_true_le_eq {b : Bool} (h : true ≤ b) : b = true := by
  cases b
  · exact absurd h (by decide)
  · rfl

lemma bool_le_false_eq {b : Bool} (h : b ≤ false) : b = false := by
  cases b
  · rfl
  · exact absurd h (by decide)

lemma bool_eq_of_le_not {a b : Bool} (h1 : a ≤ b) (h2 : (!a) ≤ (!b)) : a = b := by
  revert h1 h2
  cases a <;> cases b <;> decide

def evalWires (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

def isNotOp : GateOp → Bool
  | GateOp.not => true
  | _ => false

lemma isNotOp_eq_decide (op : GateOp) : isNotOp op = decide (op = GateOp.not) := by
  cases op <;> simp [isNotOp]

def notCountL (gs : List Gate) : ℕ :=
  (gs.filter fun g => isNotOp g.op).length

lemma notCountL_eq_notCount (C : Circuit) :
    notCountL C.gates = PEqualNP.NotBracket.notCount C := by
  unfold notCountL PEqualNP.NotBracket.notCount
  congr 1
  apply List.filter_congr
  intro g _
  cases g.op <;> simp [isNotOp]

def notCode : List Gate → List Bool → ℕ
  | [], _ => 0
  | g :: gs, w =>
    let val := g.op.eval (g.inputs.map fun i => w.getD i false)
    let rest := notCode gs (w ++ [val])
    if isNotOp g.op then
      (if val then 1 else 0) * 2 ^ (notCountL gs) + rest
    else
      rest

lemma notCountL_cons_not (g : Gate) (gs : List Gate) (h : isNotOp g.op = true) :
    notCountL (g :: gs) = notCountL gs + 1 := by
  simp [notCountL, h]

lemma notCountL_cons_ne (g : Gate) (gs : List Gate) (h : isNotOp g.op = false) :
    notCountL (g :: gs) = notCountL gs := by
  simp [notCountL, h]

lemma notCountL_append (gs1 gs2 : List Gate) :
    notCountL (gs1 ++ gs2) = notCountL gs1 + notCountL gs2 := by
  simp [notCountL, List.filter_append]

lemma notCode_lt : ∀ (gs : List Gate) (w : List Bool), notCode gs w < 2 ^ notCountL gs
  | [], _ => by simp [notCode, notCountL]
  | g :: gs, w => by
    have ih := notCode_lt gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    dsimp only [notCode]
    cases h : isNotOp g.op
    · simp only [Bool.false_eq_true, ↓reduceIte, notCountL_cons_ne g gs h]
      exact ih
    · simp only [↓reduceIte, notCountL_cons_not g gs h, pow_succ]
      generalize g.op.eval (g.inputs.map fun i => w.getD i false) = v at ih ⊢
      cases v <;> simp <;> omega

lemma getD_append_singleton {α : Type*} (w : List α) (a d : α) (i : ℕ) :
    (w ++ [a]).getD i d = if i < w.length then w.getD i d else if i = w.length then a else d := by
  by_cases h1 : i < w.length
  · rw [if_pos h1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left h1]
  · rw [if_neg h1]
    have hge : w.length ≤ i := Nat.le_of_not_lt h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge]
    by_cases h2 : i = w.length
    · subst h2; simp
    · rw [if_neg h2]
      have hgt : 1 ≤ i - w.length := by omega
      rw [List.getElem?_eq_none (by simp; omega)]
      rfl

lemma getD_append_le {wa wb : List Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false ≤ wb.getD i false) {va vb : Bool} (hv : va ≤ vb) :
    ∀ i, (wa ++ [va]).getD i false ≤ (wb ++ [vb]).getD i false := by
  intro i
  rw [getD_append_singleton, getD_append_singleton, hlen]
  by_cases h1 : i < wb.length
  · rw [if_pos h1, if_pos h1]; exact hle i
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : i = wb.length
    · rw [if_pos h2, if_pos h2]; exact hv
    · rw [if_neg h2, if_neg h2]

lemma eval_and_mono (l : List ℕ) (wa wb : List Bool)
    (hle : ∀ i, wa.getD i false ≤ wb.getD i false) :
    GateOp.and.eval (l.map fun i => wa.getD i false) ≤
    GateOp.and.eval (l.map fun i => wb.getD i false) := by
  dsimp only [GateOp.eval]
  cases ha : (l.map fun i => wa.getD i false).all id
  · exact Bool.false_le _
  · have hb : (l.map fun i => wb.getD i false).all id = true := by
      rw [List.all_eq_true] at ha ⊢
      intro x hx
      rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
      have h1 : wa.getD i false = true := ha (wa.getD i false) (List.mem_map.mpr ⟨i, hi, rfl⟩)
      exact bool_true_le_eq (h1 ▸ hle i)
    rw [hb]

lemma eval_or_mono (l : List ℕ) (wa wb : List Bool)
    (hle : ∀ i, wa.getD i false ≤ wb.getD i false) :
    GateOp.or.eval (l.map fun i => wa.getD i false) ≤
    GateOp.or.eval (l.map fun i => wb.getD i false) := by
  dsimp only [GateOp.eval]
  cases ha : (l.map fun i => wa.getD i false).any id
  · exact Bool.false_le _
  · have hb : (l.map fun i => wb.getD i false).any id = true := by
      rw [List.any_eq_true] at ha ⊢
      rcases ha with ⟨x, hx, hxt⟩
      rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
      refine ⟨wb.getD i false, List.mem_map.mpr ⟨i, hi, rfl⟩, ?_⟩
      exact bool_true_le_eq (hxt ▸ hle i)
    rw [hb]

lemma eval_not_anti (l : List ℕ) (wa wb : List Bool)
    (hle : ∀ i, wa.getD i false ≤ wb.getD i false) :
    GateOp.not.eval (l.map fun i => wb.getD i false) ≤
    GateOp.not.eval (l.map fun i => wa.getD i false) := by
  cases l with
  | nil => simp [GateOp.eval]
  | cons i _ =>
    simp only [GateOp.eval, List.map_cons, List.headD_cons]
    have h := hle i
    generalize wa.getD i false = a at h ⊢
    generalize wb.getD i false = b at h ⊢
    revert h
    cases a <;> cases b <;> decide

lemma notCode_step : ∀ (gs : List Gate),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) →
    ∀ (wa wb : List Bool), wa.length = wb.length →
    (∀ i, wa.getD i false ≤ wb.getD i false) →
    (notCode gs wb < notCode gs wa) ∨
    (notCode gs wb = notCode gs wa ∧
      ∀ i, (evalWires gs wa).getD i false ≤ (evalWires gs wb).getD i false)
  | [], _, wa, wb, _, hle => Or.inr ⟨rfl, hle⟩
  | g :: gs, hfit, wa, wb, hlen, hle => by
    have hg : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := by
      have hm := hfit g (List.mem_cons_self ..)
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hm
    have hfit' : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
      fun g' hg' => hfit g' (List.mem_cons_of_mem g hg')
    set va := g.op.eval (g.inputs.map fun i => wa.getD i false)
    set vb := g.op.eval (g.inputs.map fun i => wb.getD i false)
    have hlen' : (wa ++ [va]).length = (wb ++ [vb]).length := by simp [hlen]
    rcases hg with hand | hor | hnot
    · have hv : va ≤ vb := by
        dsimp only [va, vb]; rw [hand]; exact eval_and_mono g.inputs wa wb hle
      have hle' := getD_append_le hlen hle hv
      have hne : isNotOp g.op = false := by rw [hand]; rfl
      have ih := notCode_step gs hfit' (wa ++ [va]) (wb ++ [vb]) hlen' hle'
      simpa [notCode, evalWires, hne, va, vb] using ih
    · have hv : va ≤ vb := by
        dsimp only [va, vb]; rw [hor]; exact eval_or_mono g.inputs wa wb hle
      have hle' := getD_append_le hlen hle hv
      have hne : isNotOp g.op = false := by rw [hor]; rfl
      have ih := notCode_step gs hfit' (wa ++ [va]) (wb ++ [vb]) hlen' hle'
      simpa [notCode, evalWires, hne, va, vb] using ih
    · have hv_anti : vb ≤ va := by
        dsimp only [va, vb]; rw [hnot]; exact eval_not_anti g.inputs wa wb hle
      have hyes : isNotOp g.op = true := by rw [hnot]; rfl
      by_cases heq : va = vb
      · have hle' := getD_append_le hlen hle (le_of_eq heq)
        have ih := notCode_step gs hfit' (wa ++ [va]) (wb ++ [vb]) hlen' hle'
        dsimp only [notCode]
        rw [hyes]
        change (if vb then 1 else 0) * 2 ^ notCountL gs + notCode gs (wb ++ [vb]) <
            (if va then 1 else 0) * 2 ^ notCountL gs + notCode gs (wa ++ [va]) ∨
            ((if vb then 1 else 0) * 2 ^ notCountL gs + notCode gs (wb ++ [vb]) =
              (if va then 1 else 0) * 2 ^ notCountL gs + notCode gs (wa ++ [va]) ∧
              ∀ i, (evalWires gs (wa ++ [va])).getD i false ≤ (evalWires gs (wb ++ [vb])).getD i false)
        rw [heq] at ih ⊢
        rcases ih with hlt | ⟨heq', hw⟩
        · exact Or.inl (Nat.add_lt_add_left hlt _)
        · exact Or.inr ⟨by rw [heq'], hw⟩
      · have hva : va = true := by
          revert hv_anti heq; cases va <;> cases vb <;> decide
        have hvb : vb = false := by
          revert hv_anti heq; cases va <;> cases vb <;> decide
        left
        dsimp only [notCode]
        rw [hyes]
        change (if vb then 1 else 0) * 2 ^ notCountL gs + notCode gs (wb ++ [vb]) <
            (if va then 1 else 0) * 2 ^ notCountL gs + notCode gs (wa ++ [va])
        rw [hva, hvb]
        have hltb := notCode_lt gs (wb ++ [false])
        simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, one_mul]
        omega
theorem rank_drop {C : Circuit} (hC : PEqualNP.MetaComplexity.FanInTwo C)
    {a b : List Bool} (hlen : a.length = b.length)
    (hle : ∀ i, a.getD i false ≤ b.getD i false) {i : Nat}
    (ha : (C.wires a).getD i false = true) (hb : (C.wires b).getD i false = false) :
    notCode C.gates b < notCode C.gates a := by
  rcases notCode_step C.gates (fun g hg => (hC g hg).1) a b hlen hle with h | ⟨_, h⟩
  · exact h
  · have h' := h i
    rw [show evalWires C.gates a = C.wires a from rfl,
      show evalWires C.gates b = C.wires b from rfl, ha, hb] at h'
    exact (by decide : ¬ true ≤ false) h' |>.elim

theorem chain_bound {C : Circuit} (hC : PEqualNP.MetaComplexity.FanInTwo C)
    (x : Nat → List Bool) (k : Nat)
    (hlen : ∀ t < k, (x t).length = (x (t+1)).length)
    (hle : ∀ t < k, ∀ i, (x t).getD i false ≤ (x (t+1)).getD i false)
    (hdrop : ∀ t < k, ∃ i, (C.wires (x t)).getD i false = true ∧
      (C.wires (x (t+1))).getD i false = false) :
    Nat.clog 2 (k+1) ≤ PEqualNP.NotBracket.notCount C := by
  have h : ∀ t ≤ k, t + notCode C.gates (x t) ≤ notCode C.gates (x 0) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro ht
      have ht' : t < k := by omega
      obtain ⟨i, ha, hb⟩ := hdrop t ht'
      have hdec := rank_drop hC (hlen t ht') (hle t ht') ha hb
      have hprev := ih (by omega)
      omega
  have hpow := notCode_lt C.gates (x 0)
  rw [notCountL_eq_notCount] at hpow
  have hk := h k le_rfl
  exact Nat.clog_le_of_le_pow (by omega)

theorem chain_bound_sparse {C : Circuit} (hC : PEqualNP.MetaComplexity.FanInTwo C)
    (x : Nat → List Bool) (k : Nat) (S : Finset Nat) (hS : S ⊆ Finset.range k)
    (hlen : ∀ t < k, (x t).length = (x (t+1)).length)
    (hle : ∀ t < k, ∀ i, (x t).getD i false ≤ (x (t+1)).getD i false)
    (hdrop : ∀ t ∈ S, ∃ i, (C.wires (x t)).getD i false = true ∧
      (C.wires (x (t+1))).getD i false = false) :
    S.card < 2 ^ PEqualNP.NotBracket.notCount C := by
  let score := fun t => ∑ j ∈ Finset.range t, (if j ∈ S then (1 : Nat) else 0)
  have h : ∀ t ≤ k, score t + notCode C.gates (x t) ≤ notCode C.gates (x 0) := by
    intro t
    induction t with
    | zero => simp [score]
    | succ t ih =>
      intro ht
      have htk : t < k := by omega
      have hp := ih (by omega)
      have hr : notCode C.gates (x (t+1)) ≤ notCode C.gates (x t) := by
        rcases notCode_step C.gates (fun g hg => (hC g hg).1) _ _ (hlen t htk) (hle t htk) with h | ⟨h,_⟩
        · omega
        · omega
      change (∑ j ∈ Finset.range (t+1), (if j ∈ S then (1 : Nat) else 0)) + _ ≤ _
      rw [Finset.sum_range_succ]
      change score t + (if t ∈ S then (1 : Nat) else 0) + _ ≤ _
      by_cases hts : t ∈ S
      · obtain ⟨i, hai, hbi⟩ := hdrop t hts
        have hr' := rank_drop hC (hlen t htk) (hle t htk) hai hbi
        simp only [hts, ↓reduceIte]
        omega
      · simp only [hts, ↓reduceIte, Nat.add_zero]
        omega
  have heq : score k = S.card := by
    dsimp [score]
    rw [← Finset.card_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hj => ⟨hS hj, hj⟩⟩
  have hpow := notCode_lt C.gates (x 0)
  rw [notCountL_eq_notCount] at hpow
  have hk := h k le_rfl
  omega

end Clb118FacetC.Markov

namespace Clb118FacetC
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.NotBracket
open scoped BigOperators

private lemma inputD {n : ℕ} (x : Fin n → Bool) (i : Nat) :
    (List.ofFn x).getD i false = if h : i < n then x ⟨i, h⟩ else false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split <;> rfl

private def pairWire {n : ℕ} (i : Fin n) (b : Bool) : Fin (n * 2) :=
  ⟨i.val * 2 + b.toNat, by have := i.isLt; cases b <;> simp <;> omega⟩

noncomputable def total0 (n : ℕ) (hn : 0 < n) (raw : Fin (n * 2) → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ i : Fin n,
      let pat := ∑ j : Fin (0+1), if x (⟨(i.val+j.val) % n, Nat.mod_lt _ hn⟩ : Fin n) then 2^j.val else 0
      (List.ofFn raw).getD (i.val*2^(0+1)+pat) false = true)).card

private lemma total0_eq_prod (n : ℕ) (hn : 0 < n) (raw : Fin (n * 2) → Bool) :
    total0 n hn raw = ∏ i : Fin n, ((raw (pairWire i false)).toNat + (raw (pairWire i true)).toNat) := by
  classical
  have hAt (x : Fin n → Bool) (i : Fin n) :
      (List.ofFn raw).getD (i.val*2^(0+1) + (∑ j : Fin (0+1),
          if x (⟨(i.val+j.val) % n, Nat.mod_lt _ hn⟩ : Fin n) then 2^j.val else 0)) false =
      raw (pairWire i (x i)) := by
    have hidx : (⟨(i.val + 0) % n, Nat.mod_lt _ hn⟩ : Fin n) = i :=
      Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
    have hbit : (if x i then (1 : Nat) else 0) = (x i).toNat := by cases x i <;> rfl
    rw [Fin.sum_univ_one]
    change (List.ofFn raw).getD (i.val * 2 + (if x ⟨(i.val+0)%n, _⟩ then 1 else 0)) false = _
    rw [hidx, hbit, inputD]
    exact dite_eq_left (pairWire i (x i)).isLt
  unfold total0
  simp only [hAt]
  rw [← Fintype.card_subtype,
    Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun i (b : Bool) => raw (pairWire i b) = true)),
    Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_bool]
  cases raw (pairWire i false) <;> cases raw (pairWire i true) <;> decide

private lemma prodOdd {α : Type*} (s : Finset α) (f : α → Nat) :
    Odd (∏ i ∈ s, f i) ↔ ∀ i ∈ s, Odd (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => simp [Finset.prod_insert h, Nat.odd_mul, ih]

private lemma total0_parity (n : Nat) (hn : 0 < n) (raw : Fin (n * 2) → Bool) :
    (total0 n hn raw).testBit 0 = true ↔ ∀ i : Fin n,
      (raw (pairWire i false) || raw (pairWire i true)) = true ∧
      (raw (pairWire i false) && raw (pairWire i true)) = false := by
  rw [total0_eq_prod, Nat.testBit_zero, decide_eq_true_eq, ← Nat.odd_iff, prodOdd]
  simp only [Finset.mem_univ, true_implies]
  apply forall_congr'
  intro i
  cases raw (pairWire i false) <;> cases raw (pairWire i true) <;> simp [Nat.odd_iff]

private def rawChain (n t : Nat) : Fin (n*2) → Bool :=
  fun p => decide (p.val % 2 = 0 ∨ p.val / 2 < t)

private lemma chainMono (n t p : Nat) :
    (List.ofFn (rawChain n t)).getD p false ≤ (List.ofFn (rawChain n (t+1))).getD p false := by
  rw [inputD, inputD]
  split
  · simp only [rawChain]
    by_cases h : p % 2 = 0 ∨ p / 2 < t
    · have h' : p % 2 = 0 ∨ p / 2 < t + 1 := by omega
      rw [decide_eq_true h, decide_eq_true h']
    · simp [h]
  · exact le_rfl

private lemma chainTotal (n t : Nat) (hn : 0 < n) (ht : t ≤ n) :
    total0 n hn (rawChain n t) = 2^t := by
  rw [total0_eq_prod]
  have h (i : Fin n) : (rawChain n t (pairWire i false)).toNat +
      (rawChain n t (pairWire i true)).toNat = if i.val < t then 2 else 1 := by
    have h0 : rawChain n t (pairWire i false) = true := by
      simp [rawChain, pairWire]
    have h1 : rawChain n t (pairWire i true) = decide (i.val < t) := by
      show decide ((i.val*2+1)%2 = 0 ∨ (i.val*2+1)/2 < t) = _
      have hm : (i.val*2+1)%2 = 1 := by omega
      have hd : (i.val*2+1)/2 = i.val := by omega
      simp [hm, hd]
    rw [h0, h1]
    split <;> rename_i h <;> simp [h]
  simp only [h]
  rw [← Finset.prod_filter, Finset.prod_const]
  congr 1
  symm
  calc
    t = (Finset.univ : Finset (Fin t)).card := by simp
    _ = (Finset.univ.filter (fun i : Fin n => i.val < t)).card := by
      apply Finset.card_bij (fun j _ => ⟨j.val, lt_of_lt_of_le j.isLt ht⟩)
      · intro j _; simp [j.isLt]
      · intro j _ k _ heq; exact Fin.ext (congrArg (fun v : Fin n => v.val) heq)
      · intro i hi
        have hit := (Finset.mem_filter.mp hi).2
        exact ⟨⟨i.val, hit⟩, Finset.mem_univ _, rfl⟩

theorem zero_multi_lower (n : Nat) (hn : 0 < n) (C : Circuit) (out : Fin (n+1) → Nat)
    (hb : FanInTwo C)
    (hd : ∀ (raw : Fin (n*2) → Bool) (digit : Fin (n+1)),
      (C.wires (List.ofFn raw)).getD (out digit) false = (total0 n hn raw).testBit digit.val) :
    Nat.clog 2 (n+1) ≤ notCount C := by
  apply Markov.chain_bound hb (fun t => List.ofFn (rawChain n t)) n
    (by intros; simp) (fun t _ i => chainMono n t i)
  intro t ht
  let d : Fin (n+1) := ⟨t, by omega⟩
  refine ⟨out d, ?_, ?_⟩
  · rw [hd, chainTotal n t hn (by omega), Nat.testBit_two_pow]; exact decide_eq_true rfl
  · rw [hd, chainTotal n (t+1) hn (by omega), Nat.testBit_two_pow]
    exact decide_eq_false (by dsimp [d]; omega)

theorem zero_parity_lower (n : Nat) (hn : 0 < n) (C : Circuit) (hb : FanInTwo C)
    (hp : ∀ raw : Fin (n*2) → Bool, C.eval (List.ofFn raw) = (total0 n hn raw).testBit 0) :
    1 ≤ notCount C := by
  have h := Markov.chain_bound hb (fun t => List.ofFn (rawChain n t)) 1
    (by intros; simp) (fun t _ i => chainMono n t i) (by
      intro t ht
      have ht0 : t = 0 := by omega
      subst t
      refine ⟨C.output, ?_, ?_⟩
      · change C.eval _ = _
        rw [hp, chainTotal n 0 hn (by omega)]; rfl
      · change C.eval _ = _
        rw [hp, chainTotal n 1 hn hn]; rfl)
  exact h

private def val (x : List Bool) (gs : List Gate) (a : Nat) := (Markov.evalWires gs x).getD a false

private lemma wireLen (x : List Bool) (gs : List Gate) :
    (Markov.evalWires gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [Markov.evalWires]
  | cons g gs ih =>
    simp only [Markov.evalWires, List.foldl_cons, List.length_cons] at ih ⊢
    rw [ih]; simp; omega

private lemma keepVal {x : List Bool} {gs : List Gate} (g : Gate) {i : Nat}
    (h : i < x.length + gs.length) : val x (gs ++ [g]) i = val x gs i := by
  simp only [val, Markov.evalWires, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact List.getD_append _ _ _ _ (by simpa [Markov.evalWires] using (wireLen x gs ▸ h))

private lemma newVal (x : List Bool) (gs : List Gate) (g : Gate) :
    val x (gs ++ [g]) (x.length + gs.length) = g.op.eval (g.inputs.map (val x gs)) := by
  rw [← wireLen x gs]
  unfold val
  simp [Markov.evalWires, List.foldl_append, List.getD_eq_getElem?_getD]

private lemma inputVal (x : List Bool) (gs : List Gate) (i : Nat) (h : i < x.length) :
    val x gs i = x.getD i false := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih => rw [keepVal g (by omega), ih]

private abbrev NoNot (gs : List Gate) :=
  ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2

private lemma noNotAdd {gs : List Gate} (h : NoNot gs) (g : Gate)
    (hg : (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) : NoNot (gs ++ [g]) := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact h a ha
  · simpa using (List.mem_singleton.mp ha).symm ▸ hg

private lemma pairAgg (n t : Nat) (ht : t ≤ n) :
    ∃ (gs : List Gate) (a b : Nat), NoNot gs ∧ a < n*2+gs.length ∧ b < n*2+gs.length ∧
      ∀ raw : Fin (n*2) → Bool,
        (val (List.ofFn raw) gs a = true ↔ ∀ i : Fin n, i.val < t →
          (raw (pairWire i false) || raw (pairWire i true)) = true) ∧
        (val (List.ofFn raw) gs b = false ↔ ∀ i : Fin n, i.val < t →
          (raw (pairWire i false) && raw (pairWire i true)) = false) := by
  induction t with
  | zero =>
    refine ⟨[⟨.and, []⟩, ⟨.or, []⟩], n*2, n*2+1, ?_, by simp, by simp, ?_⟩
    · intro g hg
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
      rcases hg with rfl | rfl <;> simp
    · intro raw
      have xlen : (List.ofFn raw).length = n*2 := by simp
      have ha := newVal (List.ofFn raw) [] ⟨.and, []⟩
      have hb := newVal (List.ofFn raw) [⟨.and, []⟩] ⟨.or, []⟩
      have hk := keepVal (x := List.ofFn raw) (gs := [⟨.and, []⟩]) ⟨.or, []⟩ (i := n*2) (by simp)
      simp only [xlen, List.length_nil, List.length_singleton, Nat.add_zero,
        List.nil_append, List.singleton_append] at ha hb hk
      rw [hk, ha, hb]
      simp [GateOp.eval]
  | succ t ih =>
    obtain ⟨gs, a, b, hg, ha, hb, hv⟩ := ih (by omega)
    let p := n*2+gs.length
    let i : Fin n := ⟨t, by omega⟩
    let l := (pairWire i false).val
    let r := (pairWire i true).val
    let g₀ : Gate := ⟨.or, [l,r]⟩
    let g₁ : Gate := ⟨.and, [l,r]⟩
    let g₂ : Gate := ⟨.and, [a,p]⟩
    let g₃ : Gate := ⟨.or, [b,p+1]⟩
    let s₁ := gs ++ [g₀]
    let s₂ := s₁ ++ [g₁]
    let s₃ := s₂ ++ [g₂]
    let s₄ := s₃ ++ [g₃]
    have h₁ : s₁.length = gs.length+1 := by simp [s₁]
    have h₂ : s₂.length = gs.length+2 := by simp [s₂,h₁]
    have h₃ : s₃.length = gs.length+3 := by simp [s₃,h₂]
    have h₄ : s₄.length = gs.length+4 := by simp [s₄,h₃]
    refine ⟨s₄, p+2, p+3, ?_, by omega, by omega, ?_⟩
    · exact noNotAdd (noNotAdd (noNotAdd (noNotAdd hg g₀ (by simp [g₀])) g₁ (by simp [g₁]))
          g₂ (by simp [g₂])) g₃ (by simp [g₃])
    · intro raw
      let x := List.ofFn raw
      change (val x s₄ (p+2) = true ↔ _) ∧ (val x s₄ (p+3) = false ↔ _)
      have hx : x.length = n*2 := List.length_ofFn
      have hl : l < n*2 := (pairWire i false).isLt
      have hr : r < n*2 := (pairWire i true).isLt
      have hl' : x.getD l false = raw (pairWire i false) := by
        rw [show x = List.ofFn raw from rfl, inputD]; exact dite_eq_left hl
      have hr' : x.getD r false = raw (pairWire i true) := by
        rw [show x = List.ofFn raw from rfl, inputD]; exact dite_eq_left hr
      have v₀ : val x s₁ p = (raw (pairWire i false) || raw (pairWire i true)) := by
        have H := newVal x gs g₀
        rw [hx] at H
        change val x s₁ p = _ at H
        rw [H]
        simp only [g₀, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, id_eq,
          List.any_nil, Bool.or_false, inputVal x gs l (by omega), inputVal x gs r (by omega), hl', hr']
      have v₁ : val x s₂ (p+1) = (raw (pairWire i false) && raw (pairWire i true)) := by
        have H := newVal x s₁ g₁
        rw [hx, h₁, ← Nat.add_assoc] at H
        change val x s₂ (p+1) = _ at H
        rw [H]
        simp only [g₁, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, id_eq,
          List.all_nil, Bool.and_true, inputVal x s₁ l (by omega), inputVal x s₁ r (by omega), hl', hr']
      have v₂ : val x s₄ (p+2) = (val x gs a && (raw (pairWire i false) || raw (pairWire i true))) := by
        have H := newVal x s₂ g₂
        rw [hx,h₂, ← Nat.add_assoc] at H
        change val x s₃ (p+2) = _ at H
        rw [keepVal (gs := s₃) g₃ (by omega), H]
        simp only [g₂, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, id_eq,
          List.all_nil, Bool.and_true]
        rw [keepVal (gs := s₁) g₁ (i := a) (by omega), keepVal (gs := gs) g₀ (by omega),
          keepVal (gs := s₁) g₁ (i := p) (by omega), v₀]
      have v₃ : val x s₄ (p+3) = (val x gs b || (raw (pairWire i false) && raw (pairWire i true))) := by
        have H := newVal x s₃ g₃
        rw [hx,h₃, ← Nat.add_assoc] at H
        change val x s₄ (p+3) = _ at H
        rw [H]
        simp only [g₃, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, id_eq,
          List.any_nil, Bool.or_false]
        rw [keepVal (gs := s₂) g₂ (i := b) (by omega), keepVal (gs := s₁) g₁ (by omega),
          keepVal (gs := gs) g₀ (by omega), keepVal (gs := s₂) g₂ (i := p+1) (by omega), v₁]
      have hor (u v : Bool) : (u || v) = false ↔ u = false ∧ v = false := by cases u <;> cases v <;> decide
      rw [v₂,v₃, Bool.and_eq_true, hor, (hv raw).1, (hv raw).2]
      have splitAt (q : Fin n → Prop) : ((∀ j, j.val < t → q j) ∧ q i) ↔ ∀ j, j.val < t+1 → q j := by
        constructor
        · rintro ⟨hprev, hnew⟩ j hj
          by_cases h : j.val < t
          · exact hprev j h
          · have hj' : j = i := Fin.ext (by dsimp [i]; omega)
            exact hj'.symm ▸ hnew
        · intro h
          exact ⟨fun j hj => h j (by omega), h i (by simp [i])⟩
      exact ⟨splitAt _, splitAt _⟩

theorem zero_parity_upper (n : Nat) (hn : 0 < n) :
    ∃ C : Circuit, FanInTwo C ∧
      (∀ raw : Fin (n*2) → Bool, C.eval (List.ofFn raw) = (total0 n hn raw).testBit 0) ∧
      notCount C = 1 := by
  obtain ⟨gs, a, b, hg, ha, hb, hv⟩ := pairAgg n n le_rfl
  let p := n*2+gs.length
  let ng : Gate := ⟨.not, [b]⟩
  let ag : Gate := ⟨.and, [a,p]⟩
  let s := gs ++ [ng]
  refine ⟨⟨s ++ [ag], p+1⟩, ?_, ?_, ?_⟩
  · intro g hm
    change g ∈ (gs ++ [ng]) ++ [ag] at hm
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨h,hl⟩ := hg g hm
        rcases h with h | h <;> simp [h, hl]
      · rw [List.mem_singleton.mp hm]; simp [ng]
    · rw [List.mem_singleton.mp hm]; simp [ag]
  · intro raw
    let x := List.ofFn raw
    have hx : x.length = n*2 := List.length_ofFn
    have hs : s.length = gs.length+1 := by simp [s]
    change val x (s ++ [ag]) (p+1) = _
    have h₁ := newVal x gs ng
    rw [hx] at h₁
    have h₂ := newVal x s ag
    rw [hx, hs, ← Nat.add_assoc] at h₂
    rw [h₂]
    simp only [ag, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, id_eq,
      List.all_nil, Bool.and_true]
    rw [keepVal (gs := gs) ng (by omega), h₁]
    simp only [ng, GateOp.eval, List.map_cons, List.map_nil, List.headD_cons]
    rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true', (hv raw).1, (hv raw).2, total0_parity]
    simp [forall_and]
  · have hf : (gs.filter (fun g => Markov.isNotOp g.op)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro g hm
      rcases (hg g hm).1 with h | h <;> simp [h, Markov.isNotOp]
    rw [← Markov.notCountL_eq_notCount]
    change (((gs ++ [ng]) ++ [ag]).filter (fun g => Markov.isNotOp g.op)).length = 1
    rw [List.filter_append, List.filter_append, hf]
    rfl

end Clb118FacetC

theorem Clb118FacetC.literal_zero_facet : (∀ (n w : Nat) (hn : 0 < n),
  let P := 2^(w+1)
  let J := 2^(min n (w+1))
  let E := n*J
  let I := n*P
  let loc := fun k : Nat => (⟨k % n, Nat.mod_lt _ hn⟩ : Fin n)
  let total := fun (raw : Fin I → Bool) =>
    ((Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ i : Fin n,
      let pat := ∑ j : Fin (w+1), if x (loc (i.val+j.val)) then 2^j.val else 0
      (List.ofFn raw).getD (i.val*P+pat) false = true)).card
  let U := min n (Nat.clog 2 (E+1))
  let price := if w = 0 then Nat.clog 2 (n+1) else U
  let inv := PEqualNP.NotBracket.notCount
  let basis := PEqualNP.MetaComplexity.FanInTwo
  let parity := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    ∀ raw : Fin I → Bool, C.eval (List.ofFn raw) = (total raw).testBit 0
  let digits := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (out : Fin (n+1) → Nat) =>
    C.output = out 0 ∧ (∀ pos, out pos < I+C.size) ∧ ∀ (raw : Fin I → Bool) (digit : Fin (n+1)),
      (C.wires (List.ofFn raw)).getD (out digit) false = (total raw).testBit digit.val
  (∀ C, basis C → parity C → w=0 → 1 ≤ inv C) ∧
  (w=0 → (∃ C, basis C ∧ parity C ∧ inv C = 1) ∧
      ∀ C out, basis C → digits C out → price ≤ inv C)) := by
  intro n w hn P J E I loc total U price inv basis parity digits
  constructor
  · intro C hC hp hw
    subst w
    exact Clb118FacetC.zero_parity_lower n hn C hC hp
  · intro hw
    subst w
    refine ⟨Clb118FacetC.zero_parity_upper n hn, ?_⟩
    intro C out hC hd
    exact Clb118FacetC.zero_multi_lower n hn C out hC hd.2.2

def LocalClb118Upper : Prop :=
∀ (n w : Nat) (hn : 0 < n),
  let P := 2^(w+1)
  let J := 2^(min n (w+1))
  let E := n*J
  let I := n*P
  let loc := fun k : Nat => (⟨k % n, Nat.mod_lt _ hn⟩ : Fin n)
  let total := fun (raw : Fin I → Bool) =>
    ((Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ i : Fin n,
      let pat := ∑ j : Fin (w+1), if x (loc (i.val+j.val)) then 2^j.val else 0
      (List.ofFn raw).getD (i.val*P+pat) false = true)).card
  let U := min n (Nat.clog 2 (E+1))
  let price := if w = 0 then Nat.clog 2 (n+1) else U
  let inv := PEqualNP.NotBracket.notCount
  let basis := PEqualNP.MetaComplexity.FanInTwo
  let parity := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    ∀ raw : Fin I → Bool, C.eval (List.ofFn raw) = (total raw).testBit 0
  let digits := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (out : Fin (n+1) → Nat) =>
    C.output = out 0 ∧ (∀ pos, out pos < I+C.size) ∧ ∀ (raw : Fin I → Bool) (digit : Fin (n+1)),
      (C.wires (List.ofFn raw)).getD (out digit) false = (total raw).testBit digit.val
  (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (out : Fin (n+1) → Nat),
      basis C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack I C ∧ digits C out ∧
      inv C ≤ price ∧ C.size ≤ 4096*(n+E+1)^4)

theorem localClb118Assemble (upper : LocalClb118Upper) : (∀ (n w : Nat) (hn : 0 < n),
  let P := 2^(w+1)
  let J := 2^(min n (w+1))
  let E := n*J
  let I := n*P
  let loc := fun k : Nat => (⟨k % n, Nat.mod_lt _ hn⟩ : Fin n)
  let total := fun (raw : Fin I → Bool) =>
    ((Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ i : Fin n,
      let pat := ∑ j : Fin (w+1), if x (loc (i.val+j.val)) then 2^j.val else 0
      (List.ofFn raw).getD (i.val*P+pat) false = true)).card
  let U := min n (Nat.clog 2 (E+1))
  let price := if w = 0 then Nat.clog 2 (n+1) else U
  let inv := PEqualNP.NotBracket.notCount
  let basis := PEqualNP.MetaComplexity.FanInTwo
  let parity := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    ∀ raw : Fin I → Bool, C.eval (List.ofFn raw) = (total raw).testBit 0
  let digits := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (out : Fin (n+1) → Nat) =>
    C.output = out 0 ∧ (∀ pos, out pos < I+C.size) ∧ ∀ (raw : Fin I → Bool) (digit : Fin (n+1)),
      (C.wires (List.ofFn raw)).getD (out digit) false = (total raw).testBit digit.val
  (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (out : Fin (n+1) → Nat),
      basis C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack I C ∧ digits C out ∧
      inv C ≤ price ∧ C.size ≤ 4096*(n+E+1)^4) ∧
    (∀ C, basis C → parity C →
      (0 < w → U ≤ inv C+8) ∧ (n ≤ w+1 → n ≤ inv C) ∧ (w=0 → 1 ≤ inv C)) ∧
    (w=0 → (∃ C, basis C ∧ parity C ∧ inv C = 1) ∧
      ∀ C out, basis C → digits C out → price ≤ inv C)) := by
  intro n w hn
  dsimp only
  have hB := Lclb118B.parityLower n w hn
  have hC := Clb118FacetC.literal_zero_facet n w hn
  refine ⟨upper n w hn, ?_, hC.2⟩
  intro C hb hp
  exact ⟨(hB C hb hp).1, (hB C hb hp).2, hC.1 C hb hp⟩

namespace FacetA1
open PEqualNP PEqualNP.CircuitLowerBounds

def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def evalW (x : List Bool) (gs : List Gate) : List Bool :=
  gs.foldl stepWire x

def wireVal (x : List Bool) (gs : List Gate) (idx : Nat) : Bool :=
  (evalW x gs).getD idx false

def GoodGates (inputs : Nat) (gs : List Gate) : Prop :=
  (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
  (∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < inputs + j)

def Extends (gs gs' : List Gate) : Prop :=
  ∃ ext, gs' = gs ++ ext

theorem Extends_refl (gs : List Gate) : Extends gs gs :=
  ⟨[], by simp⟩

theorem Extends_trans {a b c : List Gate} (h1 : Extends a b) (h2 : Extends b c) :
    Extends a c := by
  rcases h1 with ⟨e1, rfl⟩
  rcases h2 with ⟨e2, rfl⟩
  exact ⟨e1 ++ e2, by simp [List.append_assoc]⟩

theorem Extends_len {a b : List Gate} (h : Extends a b) : a.length ≤ b.length := by
  rcases h with ⟨e, rfl⟩
  simp

theorem evalW_len (x : List Bool) (gs : List Gate) :
    (evalW x gs).length = x.length + gs.length := by
  unfold evalW
  induction gs generalizing x with
  | nil => simp
  | cons g tl ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (stepWire x g)]
    simp [stepWire]
    omega

theorem evalW_append (x : List Bool) (gs1 gs2 : List Gate) :
    evalW x (gs1 ++ gs2) = evalW (evalW x gs1) gs2 := by
  unfold evalW
  rw [List.foldl_append]

theorem stepWire_getD_lt (w : List Bool) (g : Gate) {i : Nat} (hi : i < w.length) :
    (stepWire w g).getD i false = w.getD i false := by
  simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem stepWire_getD_self (w : List Bool) (g : Gate) :
    (stepWire w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [stepWire, List.getD_eq_getElem?_getD]

theorem wireVal_extends {x : List Bool} {gs1 gs2 : List Gate} {idx : Nat}
    (hext : Extends gs1 gs2) (hidx : idx < x.length + gs1.length) :
    wireVal x gs2 idx = wireVal x gs1 idx := by
  rcases hext with ⟨ext, rfl⟩
  unfold wireVal
  rw [evalW_append]
  have hlen : idx < (evalW x gs1).length := by rw [evalW_len]; exact hidx
  generalize evalW x gs1 = w at hlen ⊢
  unfold evalW
  induction ext generalizing w with
  | nil => rfl
  | cons g tl ih =>
    simp only [List.foldl_cons]
    have hlen' : idx < (stepWire w g).length := by simp [stepWire]; omega
    rw [ih (stepWire w g) hlen', stepWire_getD_lt w g hlen]

theorem wireVal_snoc_self (x : List Bool) (gs : List Gate) (g : Gate) :
    wireVal x (gs ++ [g]) (x.length + gs.length) =
      g.op.eval (g.inputs.map (wireVal x gs)) := by
  unfold wireVal
  rw [evalW_append]
  unfold evalW
  simp only [List.foldl_cons, List.foldl_nil]
  have hlen : x.length + gs.length = (gs.foldl stepWire x).length := (evalW_len x gs).symm
  rw [hlen, stepWire_getD_self]

theorem GoodGates_nil (inputs : Nat) : GoodGates inputs [] :=
  ⟨fun _ h => (by cases h), fun _ h => (by simp at h)⟩

theorem GoodGates_snoc {inputs : Nat} {gs : List Gate} {g : Gate}
    (hg : GoodGates inputs gs)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2)
    (hback : ∀ i ∈ g.inputs, i < inputs + gs.length) :
    GoodGates inputs (gs ++ [g]) := by
  refine ⟨?_, ?_⟩
  · intro g' hg'
    rcases List.mem_append.mp hg' with h1 | h2
    · exact hg.1 g' h1
    · rw [List.mem_singleton.mp h2]
      exact ⟨hop, hlen⟩
  · intro j hj i hi
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · have hget : (gs ++ [g]).getD j ⟨GateOp.or, []⟩ = gs.getD j ⟨GateOp.or, []⟩ := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      rw [hget] at hi
      exact hg.2 j hlt i hi
    · have heq : j = gs.length := by omega
      subst heq
      have hget : (gs ++ [g]).getD gs.length ⟨GateOp.or, []⟩ = g := by
        simp [List.getD_eq_getElem?_getD]
      rw [hget] at hi
      exact hback i hi

def addFalse (inputs : Nat) (gs : List Gate) : List Gate × Nat :=
  (gs ++ [⟨.or, []⟩], inputs + gs.length)

def addTrue (inputs : Nat) (gs : List Gate) : List Gate × Nat :=
  (gs ++ [⟨.and, []⟩], inputs + gs.length)

def addAnd (inputs : Nat) (gs : List Gate) (a b : Nat) : List Gate × Nat :=
  (gs ++ [⟨.and, [a, b]⟩], inputs + gs.length)

def addOr (inputs : Nat) (gs : List Gate) (a b : Nat) : List Gate × Nat :=
  (gs ++ [⟨.or, [a, b]⟩], inputs + gs.length)

def addNot (inputs : Nat) (gs : List Gate) (a : Nat) : List Gate × Nat :=
  (gs ++ [⟨.not, [a]⟩], inputs + gs.length)

theorem addFalse_spec {inputs : Nat} {gs : List Gate} (hg : GoodGates inputs gs) :
    let r := addFalse inputs gs
    Extends gs r.1 ∧ r.1.length = gs.length + 1 ∧ GoodGates inputs r.1 ∧ r.2 < inputs + r.1.length ∧
    ∀ x : List Bool, x.length = inputs → wireVal x r.1 r.2 = false := by
  refine ⟨⟨[⟨.or, []⟩], rfl⟩, by simp [addFalse],
    GoodGates_snoc hg (by simp) (by simp) (fun _ h => by simp at h),
    by simp [addFalse], ?_⟩
  intro x hx
  dsimp only [addFalse]
  rw [← hx, wireVal_snoc_self]
  rfl

theorem addTrue_spec {inputs : Nat} {gs : List Gate} (hg : GoodGates inputs gs) :
    let r := addTrue inputs gs
    Extends gs r.1 ∧ r.1.length = gs.length + 1 ∧ GoodGates inputs r.1 ∧ r.2 < inputs + r.1.length ∧
    ∀ x : List Bool, x.length = inputs → wireVal x r.1 r.2 = true := by
  refine ⟨⟨[⟨.and, []⟩], rfl⟩, by simp [addTrue],
    GoodGates_snoc hg (by simp) (by simp) (fun _ h => by simp at h),
    by simp [addTrue], ?_⟩
  intro x hx
  dsimp only [addTrue]
  rw [← hx, wireVal_snoc_self]
  rfl

theorem addAnd_spec {inputs : Nat} {gs : List Gate} {a b : Nat}
    (hg : GoodGates inputs gs) (ha : a < inputs + gs.length) (hb : b < inputs + gs.length) :
    let r := addAnd inputs gs a b
    Extends gs r.1 ∧ r.1.length = gs.length + 1 ∧ GoodGates inputs r.1 ∧ r.2 < inputs + r.1.length ∧
    ∀ x : List Bool, x.length = inputs →
      wireVal x r.1 r.2 = (wireVal x gs a && wireVal x gs b) := by
  refine ⟨⟨[⟨.and, [a, b]⟩], rfl⟩, by simp [addAnd],
    GoodGates_snoc hg (by simp) (by simp) (fun i hi => by simp at hi; rcases hi with rfl | rfl <;> omega),
    by simp [addAnd], ?_⟩
  intro x hx
  dsimp only [addAnd]
  rw [← hx, wireVal_snoc_self]
  simp [GateOp.eval]

theorem addOr_spec {inputs : Nat} {gs : List Gate} {a b : Nat}
    (hg : GoodGates inputs gs) (ha : a < inputs + gs.length) (hb : b < inputs + gs.length) :
    let r := addOr inputs gs a b
    Extends gs r.1 ∧ r.1.length = gs.length + 1 ∧ GoodGates inputs r.1 ∧ r.2 < inputs + r.1.length ∧
    ∀ x : List Bool, x.length = inputs →
      wireVal x r.1 r.2 = (wireVal x gs a || wireVal x gs b) := by
  refine ⟨⟨[⟨.or, [a, b]⟩], rfl⟩, by simp [addOr],
    GoodGates_snoc hg (by simp) (by simp) (fun i hi => by simp at hi; rcases hi with rfl | rfl <;> omega),
    by simp [addOr], ?_⟩
  intro x hx
  dsimp only [addOr]
  rw [← hx, wireVal_snoc_self]
  simp [GateOp.eval]

theorem addNot_spec {inputs : Nat} {gs : List Gate} {a : Nat}
    (hg : GoodGates inputs gs) (ha : a < inputs + gs.length) :
    let r := addNot inputs gs a
    Extends gs r.1 ∧ r.1.length = gs.length + 1 ∧ GoodGates inputs r.1 ∧ r.2 < inputs + r.1.length ∧
    ∀ x : List Bool, x.length = inputs →
      wireVal x r.1 r.2 = !(wireVal x gs a) := by
  refine ⟨⟨[⟨.not, [a]⟩], rfl⟩, by simp [addNot],
    GoodGates_snoc hg (by simp) (by simp) (fun i hi => by simp at hi; subst hi; exact ha),
    by simp [addNot], ?_⟩
  intro x hx
  dsimp only [addNot]
  rw [← hx, wireVal_snoc_self]
  simp [GateOp.eval]

lemma insert_threshold (s k : Nat) (_hk : 0 < k) (b : Bool) :
    decide (k ≤ s + b.toNat) = (decide (k ≤ s) || (b && decide (k - 1 ≤ s))) := by
  cases b <;> simp
  omega

lemma fold_threshold (s p k : Nat) :
    decide (k ≤ (if p ≤ s then s - p else s)) =
      ((decide (k ≤ s) && !decide (p ≤ s)) || decide (p + k ≤ s)) := by
  by_cases h : p ≤ s
  · simp [h]; omega
  · have h' : ¬ p + k ≤ s := by omega
    simp [h, h']

lemma split_msb {s t : Nat} (h : s < 2 ^ (t+1)) :
    s.testBit t = decide (2 ^ t ≤ s) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, pow_succ] at *
  have hp := Nat.two_pow_pos t
  by_cases h' : 2 ^ t ≤ s
  · have hd : s / 2 ^ t = 1 := by
      have h1 : 1 ≤ s / 2 ^ t := (Nat.le_div_iff_mul_le hp).2 (by simpa using h')
      have h2 : s / 2 ^ t < 2 := (Nat.div_lt_iff_lt_mul hp).2 (by simpa [mul_comm] using h)
      omega
    simp [hd, h']
  · simp [Nat.div_eq_of_lt (Nat.lt_of_not_ge h'), h']

lemma remainder_eq_mod {s p : Nat} (h : s < p * 2) :
    (if p ≤ s then s - p else s) = s % p := by
  by_cases h' : p ≤ s
  · rw [ite_eq_left h', Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right h', Nat.mod_eq_of_lt (by omega)]

lemma split_low {s t j : Nat} (h : s < 2 ^ (t+1)) (hj : j < t) :
    (if 2 ^ t ≤ s then s - 2 ^ t else s).testBit j = s.testBit j := by
  rw [remainder_eq_mod (by simpa [pow_succ] using h), Nat.testBit_mod_two_pow]
  simp [hj]

def negs (gs : List Gate) : Nat := NotBracket.notCount ⟨gs, 0⟩

theorem negs_append (a b : List Gate) : negs (a ++ b) = negs a + negs b := by
  simp [negs, NotBracket.notCount]

theorem negs_pair (N : Nat) (gs : List Gate) (a b c : Nat) :
    negs (addOr N (addAnd N gs a b).1 (addAnd N gs a b).2 c).1 = negs gs := by
  simp [addAnd, addOr, negs, NotBracket.notCount]

theorem negs_not (N : Nat) (gs : List Gate) (a : Nat) :
    negs (addNot N gs a).1 = negs gs + 1 := by
  rw [addNot, negs_append]
  rfl

theorem GoodGates_circuit {N : Nat} {gs : List Gate} (h : GoodGates N gs) (out : Nat) :
    MetaComplexity.FanInTwo (⟨gs, out⟩ : Circuit) ∧
      MetaComplexity.NestedCover.ReadsBack N (⟨gs, out⟩ : Circuit) := h

theorem wireVal_circuit (x : List Bool) (gs : List Gate) (out j : Nat) :
    ((⟨gs, out⟩ : Circuit).wires x).getD j false = wireVal x gs j := rfl

def emitRow (N : Nat) (gs : List Gate) (a b c : Nat → Nat) : Nat → List Gate
  | 0 => gs
  | m+1 =>
    let cur := emitRow N gs a b c m
    let t := addAnd N cur (a m) (b m)
    (addOr N t.1 t.2 (c m)).1

def rowTap (N : Nat) (gs : List Gate) (j : Nat) : Nat := N + gs.length + 2*j + 1

theorem emitRow_len (N : Nat) (gs : List Gate) (a b c : Nat → Nat) (m : Nat) :
    (emitRow N gs a b c m).length = gs.length + 2*m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [emitRow, addAnd, addOr, ih]; omega

theorem emitRow_ext (N : Nat) (gs : List Gate) (a b c : Nat → Nat) (m : Nat) :
    Extends gs (emitRow N gs a b c m) := by
  induction m with
  | zero => exact Extends_refl _
  | succ m ih => exact Extends_trans ih ⟨[⟨.and, [a m,b m]⟩, ⟨.or, [N + (emitRow N gs a b c m).length,c m]⟩], by simp [emitRow, addAnd, addOr]⟩

theorem emitRow_negs (N : Nat) (gs : List Gate) (a b c : Nat → Nat) (m : Nat) :
    negs (emitRow N gs a b c m) = negs gs := by
  induction m with
  | zero => rfl
  | succ m ih => rw [emitRow, negs_pair, ih]

theorem rowTap_lt {N : Nat} {gs : List Gate} {a b c : Nat → Nat} {m j : Nat}
    (hj : j < m) : rowTap N gs j < N + (emitRow N gs a b c m).length := by
  rw [emitRow_len, rowTap]; omega

theorem emitRow_spec {N : Nat} {gs : List Gate} {a b c : Nat → Nat} {m : Nat}
    (hg : GoodGates N gs)
    (habc : ∀ j < m, a j < N+gs.length ∧ b j < N+gs.length ∧ c j < N+gs.length) :
    GoodGates N (emitRow N gs a b c m) ∧ ∀ x : List Bool, x.length = N → ∀ j < m,
      wireVal x (emitRow N gs a b c m) (rowTap N gs j) =
        ((wireVal x gs (a j) && wireVal x gs (b j)) || wireVal x gs (c j)) := by
  induction m with
  | zero => exact ⟨hg, fun _ _ _ hj => by omega⟩
  | succ m ih =>
    obtain ⟨hG, hSem⟩ := ih fun j hj => habc j (by omega)
    let cur := emitRow N gs a b c m
    have he : Extends gs cur := emitRow_ext N gs a b c m
    have hl := Extends_len he
    obtain ⟨ha, hb, hc⟩ := habc m (by omega)
    let t := addAnd N cur (a m) (b m)
    obtain ⟨et, lt, gt, bt, st⟩ := addAnd_spec hG (show a m < N+cur.length by omega) (show b m < N+cur.length by omega)
    obtain ⟨eu, lu, gu, bu, su⟩ := addOr_spec gt bt (show c m < N+t.1.length by simp [t, addAnd]; omega)
    refine ⟨gu, fun x hx j hj => ?_⟩
    change wireVal x (addOr N t.1 t.2 (c m)).1 _ = _
    by_cases hjm : j < m
    · rw [wireVal_extends (Extends_trans et eu) (by rw [hx]; exact rowTap_lt hjm)]
      exact hSem x hx j hjm
    · have hje : j = m := by omega
      subst j
      have hh : rowTap N gs m = (addOr N t.1 t.2 (c m)).2 := by
        dsimp [rowTap, addOr, t, addAnd, cur]
        simp [emitRow_len]; omega
      rw [hh, su x hx, st x hx, wireVal_extends (Extends_trans he et) (by omega),
        wireVal_extends he (by omega), wireVal_extends he (by omega)]

def tapRow (N : Nat) (gs : List Gate) (yes no cap : Nat) (j : Nat) : Nat :=
  if j = 0 then yes else if j ≤ cap then rowTap N gs (j-1) else no

theorem tapRow_valid {N : Nat} {gs : List Gate} {yes no cap : Nat} {a b c : Nat → Nat}
    (hy : yes < N+gs.length) (hn : no < N+gs.length) (j : Nat) :
    tapRow N gs yes no cap j < N+(emitRow N gs a b c cap).length := by
  have hl := Extends_len (emitRow_ext N gs a b c cap)
  unfold tapRow
  split
  · omega
  · split
    · exact rowTap_lt (by omega)
    · omega

def RowSpec (N : Nat) (gs : List Gate) (r : Nat → Nat) (s : List Bool → Nat) : Prop :=
  (∀ j, r j < N+gs.length) ∧ ∀ x : List Bool, x.length = N → ∀ j,
    wireVal x gs (r j) = decide (j ≤ s x)

theorem buildRow_spec {N : Nat} {gs : List Gate} {yes no cap : Nat} {a b c : Nat → Nat}
    {s : List Bool → Nat} (hg : GoodGates N gs) (hy : yes < N+gs.length) (hn : no < N+gs.length)
    (hconst : ∀ x : List Bool, x.length = N → wireVal x gs yes = true ∧ wireVal x gs no = false)
    (habc : ∀ j < cap, a j < N+gs.length ∧ b j < N+gs.length ∧ c j < N+gs.length)
    (hcap : ∀ x : List Bool, x.length = N → s x ≤ cap)
    (hcell : ∀ x : List Bool, x.length = N → ∀ j < cap,
      ((wireVal x gs (a j) && wireVal x gs (b j)) || wireVal x gs (c j)) = decide (j+1 ≤ s x)) :
    GoodGates N (emitRow N gs a b c cap) ∧
    RowSpec N (emitRow N gs a b c cap) (tapRow N gs yes no cap) s := by
  obtain ⟨hg', hval⟩ := emitRow_spec hg habc
  refine ⟨hg', fun j => tapRow_valid hy hn j, fun x hx j => ?_⟩
  have he := emitRow_ext N gs a b c cap
  unfold tapRow
  split
  · rename_i hz
    rw [hz, wireVal_extends he (by omega), (hconst x hx).1]
    simp
  · rename_i hz
    split
    · rename_i hj
      have hj' : j-1 < cap := by omega
      rw [hval x hx _ hj', hcell x hx _ hj', show j-1+1 = j by omega]
    · rename_i hj
      rw [wireVal_extends he (by omega), (hconst x hx).2, decide_eq_false (by have := hcap x hx; omega)]

def weight (x : List Bool) (gs : List Gate) : List Nat → Nat
  | [] => 0
  | a :: as => weight x gs as + (wireVal x gs a).toNat

theorem weight_le (x : List Bool) (gs : List Gate) (as : List Nat) : weight x gs as ≤ as.length := by
  induction as with
  | nil => simp [weight]
  | cons a as ih => cases h : wireVal x gs a <;> simp [weight, h] <;> omega

def threshold (N : Nat) (gs : List Gate) (yes no : Nat) : List Nat → List Gate × (Nat → Nat)
  | [] => (gs, fun j => if j = 0 then yes else no)
  | a :: as =>
    let prev := threshold N gs yes no as
    (emitRow N prev.1 (fun _ => a) prev.2 (fun j => prev.2 (j+1)) (as.length+1),
      tapRow N prev.1 yes no (as.length+1))

theorem threshold_spec {N : Nat} {gs : List Gate} {yes no : Nat} (as : List Nat)
    (hg : GoodGates N gs) (hy : yes < N+gs.length) (hn : no < N+gs.length)
    (hconst : ∀ x : List Bool, x.length = N → wireVal x gs yes = true ∧ wireVal x gs no = false)
    (has : ∀ a ∈ as, a < N+gs.length) :
    let r := threshold N gs yes no as
    Extends gs r.1 ∧ r.1.length = gs.length + as.length*(as.length+1) ∧ negs r.1 = negs gs ∧
      GoodGates N r.1 ∧ RowSpec N r.1 r.2 (fun x => weight x gs as) := by
  induction as with
  | nil =>
    refine ⟨Extends_refl _, by simp [threshold], rfl, hg, ?_, ?_⟩
    · intro j; dsimp [threshold]; split <;> assumption
    · intro x hx j; dsimp [threshold, weight]; split <;> rename_i hj <;> simp [hj, (hconst x hx).1, (hconst x hx).2]
  | cons a as ih =>
    obtain ⟨ep, lp, np, gp, vp, sp⟩ := ih (fun b hb => has b (List.mem_cons_of_mem _ hb))
    let p := threshold N gs yes no as
    have hl := Extends_len ep
    have ha := has a (List.mem_cons_self ..)
    have hey : yes < N+p.1.length := by dsimp [p]; omega
    have hen : no < N+p.1.length := by dsimp [p]; omega
    have hpc : ∀ x : List Bool, x.length = N → wireVal x p.1 yes = true ∧ wireVal x p.1 no = false := by
      intro x hx
      rw [wireVal_extends ep (by omega), wireVal_extends ep (by omega)]
      exact hconst x hx
    obtain ⟨gr, sr⟩ := buildRow_spec (s := fun x => weight x gs (a::as)) (cap := as.length+1)
      (a := fun _ => a) (b := p.2) (c := fun j => p.2 (j+1)) gp hey hen hpc
      (fun j _ => ⟨by omega, vp j, vp (j+1)⟩) (fun x _ => weight_le x gs (a::as)) (by
        intro x hx j _
        rw [wireVal_extends ep (by omega), sp x hx j, sp x hx (j+1)]
        rw [weight, insert_threshold _ _ (by omega)]
        simp [Bool.or_comm])
    dsimp only [threshold]
    refine ⟨Extends_trans ep (emitRow_ext ..), ?_, (emitRow_negs ..).trans np, gr, sr⟩
    rw [emitRow_len, lp, List.length_cons]
    ring

theorem weight_ext {gs gs' : List Gate} (x : List Bool) (as : List Nat)
    (he : Extends gs gs') (ha : ∀ a ∈ as, a < x.length+gs.length) :
    weight x gs' as = weight x gs as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [weight, weight, wireVal_extends he (ha a (List.mem_cons_self ..)),
      ih (fun b hb => ha b (List.mem_cons_of_mem _ hb))]

def hamming (N : Nat) (gs : List Gate) (as : List Nat) : List Gate × (Nat → Nat) :=
  let z := addFalse N gs
  let o := addTrue N z.1
  threshold N o.1 o.2 z.2 as

theorem hamming_spec {N : Nat} {gs : List Gate} (as : List Nat) (hg : GoodGates N gs)
    (has : ∀ a ∈ as, a < N+gs.length) :
    let r := hamming N gs as
    Extends gs r.1 ∧ r.1.length = gs.length + 2 + as.length*(as.length+1) ∧ negs r.1 = negs gs ∧
      GoodGates N r.1 ∧ RowSpec N r.1 r.2 (fun x => weight x gs as) := by
  obtain ⟨ej, lj, gj, vj, sj⟩ := addFalse_spec hg
  obtain ⟨ek, lk, gk, vk, sk⟩ := addTrue_spec gj
  have ee := Extends_trans ej ek
  have hl := Extends_len ee
  obtain ⟨er, lr, nr, gr, vr, sr⟩ := threshold_spec (no := (addFalse N gs).2) as gk vk (by omega) (by
    intro x hx
    exact ⟨sk x hx, (wireVal_extends ek (by omega)).trans (sj x hx)⟩) (by
    intro a ha
    have := has a ha
    omega)
  dsimp only [hamming]
  refine ⟨Extends_trans ee er, by omega, ?_, gr, vr, fun x hx j => ?_⟩
  · exact nr.trans (by simp [addTrue, addFalse, negs, NotBracket.notCount])
  · rw [sr x hx j]
    dsimp only
    exact congrArg (fun s : Nat => decide (j ≤ s)) (weight_ext x as ee (by simpa [hx] using has))

def lowRow (N : Nat) (gs : List Gate) (yes no p : Nat) (r : Nat → Nat) : List Gate × (Nat → Nat) :=
  let neg := addNot N gs (r p)
  (emitRow N neg.1 (fun j => r (j+1)) (fun _ => neg.2) (fun j => r (p+(j+1))) (p-1),
    tapRow N neg.1 yes no (p-1))

theorem lowRow_spec {N : Nat} {gs : List Gate} {yes no p : Nat} {r : Nat → Nat} {s : List Bool → Nat}
    (hg : GoodGates N gs) (hy : yes < N+gs.length) (hn : no < N+gs.length)
    (hc : ∀ x : List Bool, x.length = N → wireVal x gs yes = true ∧ wireVal x gs no = false)
    (hr : RowSpec N gs r s) (hb : ∀ x : List Bool, x.length = N → s x < p*2) (hp : 0 < p) :
    let u := lowRow N gs yes no p r
    Extends gs u.1 ∧ u.1.length = gs.length + 1 + 2*(p-1) ∧ negs u.1 = negs gs+1 ∧
      GoodGates N u.1 ∧ RowSpec N u.1 u.2 (fun x => if p ≤ s x then s x-p else s x) := by
  obtain ⟨e, l, g, v, sn⟩ := addNot_spec hg (hr.1 p)
  obtain ⟨g', h⟩ := buildRow_spec (cap := p-1) (yes := yes) (no := no)
      (s := fun x => if p ≤ s x then s x-p else s x)
      (a := fun j => r (j+1)) (b := fun _ => (addNot N gs (r p)).2) (c := fun j => r (p+(j+1)))
      g (by omega) (by omega) (by
        intro x hx; rw [wireVal_extends e (by omega), wireVal_extends e (by omega)]; exact hc x hx)
      (by intro j _; have h1 := hr.1 (j+1); have h2 := hr.1 (p+(j+1)); exact ⟨by omega, v, by omega⟩)
      (by intro x hx; have hh := hb x hx; split <;> omega)
      (by
        intro x hx j _
        rw [sn x hx, wireVal_extends e (by rw [hx]; exact hr.1 (j+1)),
          wireVal_extends e (by rw [hx]; exact hr.1 (p+(j+1))), hr.2 x hx (j+1), hr.2 x hx p, hr.2 x hx (p+(j+1))]
        exact (fold_threshold (s x) p (j+1)).symm)
  dsimp only [lowRow]
  exact ⟨Extends_trans e (emitRow_ext ..), by rw [emitRow_len, l],
    (emitRow_negs ..).trans (negs_not ..), g', h⟩

def digits (N yes no : Nat) (both : Bool) : Nat → List Gate → (Nat → Nat) → List Gate × (Nat → Nat × Nat)
  | 0, gs, _ => (gs, fun _ => (no,yes))
  | t+1, gs, r =>
    let p := 2^t
    if t = 0 ∧ both = false then (gs, fun _ => (r p, no)) else
      let u := lowRow N gs yes no p r
      let d := digits N yes no both t u.1 u.2
      (d.1, fun j => if j < t then d.2 j else (r p, (addNot N gs (r p)).2))

def digitNegs (both : Bool) (k : Nat) : Nat := if both then k else k-1

theorem digitNegs_step (both : Bool) (t : Nat) (h : ¬(t = 0 ∧ both = false)) :
    digitNegs both (t+1) = 1 + digitNegs both t := by
  cases both <;> simp [digitNegs] at * <;> omega

theorem digits_spec {N yes no : Nat} (both : Bool) (k : Nat) {gs : List Gate}
    {r : Nat → Nat} {s : List Bool → Nat} (hg : GoodGates N gs)
    (hy : yes < N+gs.length) (hn : no < N+gs.length)
    (hc : ∀ x : List Bool, x.length = N → wireVal x gs yes = true ∧ wireVal x gs no = false)
    (hr : RowSpec N gs r s) (hb : ∀ x : List Bool, x.length = N → s x < 2^k) :
    let d := digits N yes no both k gs r
    Extends gs d.1 ∧ d.1.length ≤ gs.length + 2*(2^k-1) + digitNegs both k ∧
      negs d.1 = negs gs + digitNegs both k ∧ GoodGates N d.1 ∧
      (∀ j < k, (d.2 j).1 < N+d.1.length ∧ (d.2 j).2 < N+d.1.length) ∧
      ∀ x : List Bool, x.length = N → ∀ j < k,
        wireVal x d.1 (d.2 j).1 = (s x).testBit j ∧
        (both = true → wireVal x d.1 (d.2 j).2 = !(s x).testBit j) := by
  induction k generalizing gs r s with
  | zero => exact ⟨Extends_refl _, by simp [digits], by cases both <;> simp [digits, digitNegs], hg,
      fun _ hj => by omega, fun _ _ _ hj => by omega⟩
  | succ t ih =>
    by_cases hstop : t = 0 ∧ both = false
    · obtain ⟨rfl, rfl⟩ := hstop
      simp only [digits, and_self, ↓reduceIte, digitNegs, Bool.false_eq_true]
      refine ⟨Extends_refl _, by omega, by omega, hg, fun j hj => ⟨hr.1 _, hn⟩, ?_⟩
      intro x hx j hj
      have hj' : j = 0 := by omega
      subst j
      exact ⟨(hr.2 x hx _).trans (split_msb (hb x hx)).symm, by simp⟩
    · let p := 2^t
      have hp : 0 < p := Nat.two_pow_pos _
      let u := lowRow N gs yes no p r
      let z := fun x : List Bool => if p ≤ s x then s x-p else s x
      have hbound (x : List Bool) (hx : x.length = N) : s x < p*2 := by simpa [p, pow_succ] using hb x hx
      obtain ⟨eu, lu, nu, gu, ru⟩ := lowRow_spec hg hy hn hc hr hbound hp
      change Extends gs u.1 at eu
      change u.1.length = _ at lu
      change negs u.1 = _ at nu
      change RowSpec N u.1 u.2 z at ru
      have leu := Extends_len eu
      obtain ⟨ed, ld, nd, gd, vd, sd⟩ := ih (gs := u.1) (r := u.2) (s := z) gu (by omega) (by omega) (by
        intro x hx
        rw [wireVal_extends eu (by omega), wireVal_extends eu (by omega)]
        exact hc x hx) ru (by
        intro x hx
        have h := hbound x hx
        dsimp only [z]
        split <;> omega)
      have ee := Extends_trans eu ed
      obtain ⟨ea, la, ga, va, sa⟩ := addNot_spec hg (hr.1 p)
      have ead : Extends (addNot N gs (r p)).1 (digits N yes no both t u.1 u.2).1 :=
        Extends_trans (emitRow_ext ..) ed
      have la' := Extends_len ead
      have ld' := Extends_len ee
      simp only [digits, hstop, ↓reduceIte]
      refine ⟨ee, ?_, ?_, gd, ?_, ?_⟩
      · change (digits N yes no both t u.1 u.2).1.length ≤ _
        rw [digitNegs_step both t hstop, pow_succ]
        change (digits N yes no both t u.1 u.2).1.length ≤ gs.length + 2*(p*2-1) + (1+digitNegs both t)
        change (digits N yes no both t u.1 u.2).1.length ≤ u.1.length+2*(p-1)+digitNegs both t at ld
        omega
      · change negs (digits N yes no both t u.1 u.2).1 = _
        rw [nd, nu, digitNegs_step both t hstop]; omega
      · intro j hj
        by_cases h : j < t
        · simpa only [ite_eq_left h] using vd j h
        · simp only [ite_eq_right h]
          change r p < N+(digits N yes no both t u.1 u.2).1.length ∧
            (addNot N gs (r p)).2 < N+(digits N yes no both t u.1 u.2).1.length
          have hrp := hr.1 p
          change (addNot N gs (r p)).2 < _ at va
          exact ⟨by omega, by omega⟩
      · intro x hx j hj
        by_cases h : j < t
        · simp only [ite_eq_left h]
          have he : (z x).testBit j = (s x).testBit j := split_low (hb x hx) h
          simpa only [he] using sd x hx j h
        · have hjt : j = t := by omega
          subst j
          simp only [Nat.lt_irrefl, ↓reduceIte]
          change wireVal x (digits N yes no both t u.1 u.2).1 (r p) = (s x).testBit t ∧
            (both = true → wireVal x (digits N yes no both t u.1 u.2).1 (addNot N gs (r p)).2 = !(s x).testBit t)
          have hp' := hr.1 p
          have he := split_msb (hb x hx)
          exact ⟨(wireVal_extends ee (by omega)).trans ((hr.2 x hx _).trans he.symm), fun _ =>
            (wireVal_extends ead (by omega)).trans ((sa x hx).trans (congrArg Bool.not ((hr.2 x hx _).trans he.symm)))⟩

def hammingDigits (N : Nat) (gs : List Gate) (as : List Nat) (both : Bool) (k : Nat) :
    List Gate × (Nat → Nat × Nat) :=
  let h := hamming N gs as
  digits N (h.2 0) (h.2 (as.length+1)) both k h.1 h.2

theorem hammingDigits_spec {N : Nat} {gs : List Gate} (as : List Nat) (both : Bool) (k : Nat)
    (hg : GoodGates N gs) (has : ∀ a ∈ as, a < N+gs.length) (hk : as.length < 2^k) :
    let d := hammingDigits N gs as both k
    Extends gs d.1 ∧ d.1.length ≤ gs.length + 2 + as.length*(as.length+1) + 2*(2^k-1) + digitNegs both k ∧
      negs d.1 = negs gs + digitNegs both k ∧ GoodGates N d.1 ∧
      (∀ j < k, (d.2 j).1 < N+d.1.length ∧ (d.2 j).2 < N+d.1.length) ∧
      ∀ x : List Bool, x.length = N → ∀ j < k,
        wireVal x d.1 (d.2 j).1 = (weight x gs as).testBit j ∧
        (both = true → wireVal x d.1 (d.2 j).2 = !(weight x gs as).testBit j) := by
  obtain ⟨e, l, n, g, v, s⟩ := hamming_spec as hg has
  obtain ⟨e', l', n', g', v', s'⟩ := digits_spec both k g (v 0) (v (as.length+1)) (by
    intro x hx
    rw [s x hx 0, s x hx (as.length+1)]
    have h := weight_le x gs as
    exact ⟨by simp, decide_eq_false (by dsimp only; omega)⟩)
    (show RowSpec N (hamming N gs as).1 (hamming N gs as).2 (fun x => weight x gs as) from ⟨v,s⟩)
    (fun x _ => (weight_le x gs as).trans_lt hk)
  dsimp only [hammingDigits]
  refine ⟨Extends_trans e e', ?_, n'.trans (congrArg (· + digitNegs both k) n), g', v', s'⟩
  rw [← l]
  exact l'

theorem weight_eq_sum (x : List Bool) (gs : List Gate) (as : List Nat) :
    weight x gs as = (as.map (fun a => (wireVal x gs a).toNat)).sum := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [weight, ih, Nat.add_comm]

theorem hammingDigits_witness {N k : Nat} {gs : List Gate} (as : List Nat) (both : Bool)
    (hg : GoodGates N gs) (has : ∀ a ∈ as, a < N+gs.length) (hk : as.length < 2^k) :
    ∃ (C : Circuit) (out : Nat → Nat × Nat), Extends gs C.gates ∧
      MetaComplexity.FanInTwo C ∧ MetaComplexity.NestedCover.ReadsBack N C ∧ C.output = (out 0).1 ∧
      C.size ≤ gs.length + 2 + as.length*(as.length+1) + 2*(2^k-1) + digitNegs both k ∧
      NotBracket.notCount C = negs gs + digitNegs both k ∧
      (∀ j < k, (out j).1 < N+C.size ∧ (out j).2 < N+C.size) ∧
      ∀ x : List Bool, x.length = N → ∀ j < k,
        (C.wires x).getD (out j).1 false = (weight x gs as).testBit j ∧
        (both = true → (C.wires x).getD (out j).2 false = !(weight x gs as).testBit j) := by
  obtain ⟨e, l, n, g, v, s⟩ := hammingDigits_spec as both k hg has hk
  let d := hammingDigits N gs as both k
  obtain ⟨g1, g2⟩ := GoodGates_circuit g (d.2 0).1
  exact ⟨⟨d.1, (d.2 0).1⟩, d.2, e, g1, g2, rfl, l, n, v, s⟩

end FacetA1

open PEqualNP CircuitLowerBounds
open MetaComplexity MetaComplexity.NestedCover

namespace FacetA2

private abbrev circ (G : List Gate) : Circuit := ⟨G, 0⟩
private abbrev B (G : List Gate) := FanInTwo (circ G)
private abbrev R (n : Nat) (G : List Gate) := ReadsBack n (circ G)
private abbrev W (G : List Gate) (x : List Bool) := (circ G).wires x
private abbrev v (w : List Bool) (i : Nat) := w.getD i false
private abbrev step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map (v w))]
private abbrev M (G : List Gate) := ∀ g ∈ G,
  (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2

private theorem len (G : List Gate) (x : List Bool) : (W G x).length = x.length+G.length := by
  induction G generalizing x with
  | nil => simp [Circuit.wires]
  | cons g G ih =>
    change (W G (step x g)).length = _
    rw [ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private theorem eval_append (P Q : List Gate) (x : List Bool) :
    W (P++Q) x = W Q (W P x) := List.foldl_append

private theorem preserve (P Q : List Gate) (x : List Bool) {i : Nat}
    (hi : i < x.length+P.length) : v (W (P++Q) x) i = v (W P x) i := by
  have h (G : List Gate) (w : List Bool) : ∃ z, W G w = w ++ z := by
    induction G generalizing w with
    | nil => exact ⟨[], by simp [Circuit.wires]⟩
    | cons g G ih =>
      obtain ⟨z, hz⟩ := ih (step w g)
      refine ⟨g.op.eval (g.inputs.map (v w)) :: z, ?_⟩
      change W G (step w g) = _
      rw [hz]
      exact List.append_assoc w [_] z
  obtain ⟨z,hz⟩ := h Q (W P x)
  rw [eval_append, hz]
  apply List.getD_append
  rwa [len]

private theorem appendR (P Q : List Gate) (n : Nat) :
    R n (P++Q) ↔ R n P ∧ R (n+P.length) Q := by
  simp only [ReadsBack, gateAt]

  constructor
  · intro h
    constructor
    · intro j hj i hi
      exact h j (by simp; omega) i (by rwa [List.getD_append _ _ _ _ hj])
    · intro j hj i hi
      have hh := h (P.length+j) (by simp; omega) i
      rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left] at hh
      have := hh hi
      omega
  · rintro ⟨hp,hq⟩ j hj i hi
    by_cases h : j < P.length
    · exact hp j h i (by simpa only [List.getD_append _ _ _ _ h] using hi)
    · rw [List.getD_append_right _ _ _ _ (by omega)] at hi
      have := hq (j-P.length) (by simp at hj; omega) i hi
      omega

private theorem notBoth (u : List Bool) :
    (!(u.all id)) = (u.map (!·)).any id ∧ (!(u.any id)) = (u.map (!·)).all id := by
  induction u with
  | nil => decide
  | cons x xs ih =>
    simp only [List.all_cons, List.any_cons, List.map_cons, id_eq, Bool.not_and, Bool.not_or]
    rw [ih.1, ih.2]
    exact ⟨rfl, rfl⟩

private abbrev Fits (n : Nat) (r : Nat × Nat) := r.1 < n ∧ r.2 < n
private abbrev Values (w : List Bool) (r : Nat × Nat) (b : Bool) :=
  v w r.1 = b ∧ v w r.2 = !b

private theorem pair (n : Nat) (P : List Gate) (p q : List Nat) (op dual : GateOp)
    (ho : op = .and ∨ op = .or) (hd : dual = .and ∨ dual = .or)
    (hp : p.length ≤ 2) (hq : q.length ≤ 2)
    (hpr : ∀ i ∈ p, i < n+P.length) (hqr : ∀ i ∈ q, i < n+P.length) :
    let Q : List Gate := [⟨op,p⟩,⟨dual,q⟩]
    let r := (n+P.length, n+P.length+1)
    M Q ∧ R (n+P.length) Q ∧ Fits (n+(P++Q).length) r ∧
    ∀ x : List Bool, x.length = n →
      v (W (P++Q) x) r.1 = op.eval (p.map (v (W P x))) ∧
      v (W (P++Q) x) r.2 = dual.eval (q.map (v (W P x))) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ⟨ho,hp⟩
    · exact ⟨hd,hq⟩
  · intro j hj i hi
    change j < 2 at hj
    change i ∈ (([⟨op,p⟩,⟨dual,q⟩] : List Gate).getD j ⟨.or,[]⟩).inputs at hi
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · exact hpr i hi
    · have := hqr i hi
      omega
  · simp only [Fits, List.length_append, List.length_cons, List.length_nil]
    omega
  · intro x hx
    let w := W P x
    let a := op.eval (p.map (v w))
    have hw : w.length = n+P.length := by simp [w,len,hx]
    have hq' : q.map (v (w++[a])) = q.map (v w) := by
      apply List.map_congr_left
      intro i hi
      exact List.getD_append _ _ _ _ (hw.symm ▸ hqr i hi)
    rw [eval_append]
    change v ((w++[a])++[_]) (n+P.length) = a ∧
      v ((w++[a])++[_]) (n+P.length+1) = dual.eval (q.map (v w))
    rw [hq', ← hw, List.append_assoc]
    simp only [v]
    constructor <;> rw [List.getD_append_right _ _ _ _ (by omega)] <;> simp

private theorem advance {α : Type*} {n m : Nat} (P : List Gate)
    (x y : α → List Bool) (hx : ∀ a, (x a).length = n)
    (r : Nat → Nat × Nat)
    (hr : ∀ i < m, Fits (n+P.length) (r i))
    (hv : ∀ a i, i < m → Values (W P (x a)) (r i) (v (y a) i))
    (g : Gate) (hg : g.op = .and ∨ g.op = .or ∨ g.op = .not)
    (hg2 : g.inputs.length ≤ 2) (hgr : ∀ i ∈ g.inputs, i < m) :
    ∃ (Q : List Gate) (b : Nat × Nat), M Q ∧ R (n+P.length) Q ∧ Q.length ≤ 2 ∧
      Fits (n+(P++Q).length) b ∧
      ∀ a, Values (W (P++Q) (x a)) b (g.op.eval (g.inputs.map (v (y a)))) := by
  have both (op dual : GateOp) (ho : op = .and ∨ op = .or)
      (hd : dual = .and ∨ dual = .or)
      (hev : ∀ l : List Bool,
        op.eval l = g.op.eval l ∧ dual.eval (l.map (!·)) = !(g.op.eval l)) :
      ∃ (Q : List Gate) (b : Nat × Nat), M Q ∧ R (n+P.length) Q ∧ Q.length ≤ 2 ∧
        Fits (n+(P++Q).length) b ∧
        ∀ a, Values (W (P++Q) (x a)) b (g.op.eval (g.inputs.map (v (y a)))) := by
    let p := g.inputs.map (fun i => (r i).1)
    let q := g.inputs.map (fun i => (r i).2)
    have hp : ∀ i ∈ p, i < n+P.length := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact (hr j (hgr j hj)).1
    have hq : ∀ i ∈ q, i < n+P.length := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact (hr j (hgr j hj)).2
    obtain ⟨hm, hb, hf, he⟩ := pair n P p q op dual ho hd
      (by simpa [p] using hg2) (by simpa [q] using hg2) hp hq
    refine ⟨_, _, hm, hb, Nat.le_refl 2, hf, ?_⟩
    intro a
    have hpos : p.map (v (W P (x a))) = g.inputs.map (v (y a)) := by
      simp only [p, List.map_map]
      exact List.map_congr_left (fun i hi => (hv a i (hgr i hi)).1)
    have hneg : q.map (v (W P (x a))) = (g.inputs.map (v (y a))).map (!·) := by
      simp only [q, List.map_map]
      exact List.map_congr_left (fun i hi => (hv a i (hgr i hi)).2)
    have h := he (x a) (hx a)
    rw [hpos, hneg] at h
    exact ⟨h.1.trans (hev _).1, h.2.trans (hev _).2⟩
  rcases hg with ho | ho | ho
  · exact both .and .or (Or.inl rfl) (Or.inr rfl)
      (fun l => by rw [ho]; exact ⟨rfl,(notBoth l).1.symm⟩)
  · exact both .or .and (Or.inr rfl) (Or.inl rfl)
      (fun l => by rw [ho]; exact ⟨rfl,(notBoth l).2.symm⟩)
  · cases hi : g.inputs with
    | nil =>
      obtain ⟨hm,hb,hf,he⟩ := pair n P [] [] .and .or (Or.inl rfl) (Or.inr rfl)
        (by decide) (by decide) (by simp) (by simp)
      exact ⟨_,_,hm,hb,by decide,hf,fun a => by simpa [Values,ho,hi,GateOp.eval] using he (x a) (hx a)⟩
    | cons i is =>
      have hil := hgr i (by simp [hi])
      refine ⟨[], ((r i).2,(r i).1), ?_, ?_, by decide, ?_, ?_⟩
      · intro g hg
        exact False.elim (List.not_mem_nil hg)
      · intro j hj
        exact False.elim (Nat.not_lt_zero j hj)
      · simpa using And.intro (hr i hil).2 (hr i hil).1
      · intro a
        simpa [Values,ho,hi,GateOp.eval] using And.intro (hv a i hil).2 (hv a i hil).1

private theorem recurse {α : Type*} {n : Nat} (S : List Gate) :
    ∀ (P : List Gate) (m : Nat) (x y : α → List Bool),
    (∀ a, (x a).length = n) → (∀ a, (y a).length = m) → B S → R m S →
    ∀ (r : Nat → Nat × Nat),
    (∀ i < m, Fits (n+P.length) (r i)) →
    (∀ a i, i < m → Values (W P (x a)) (r i) (v (y a) i)) →
    ∃ (Q : List Gate) (out : Nat → Nat × Nat),
      M Q ∧ R (n+P.length) Q ∧ Q.length ≤ 2*S.length ∧
      (∀ i < m+S.length, Fits (n+(P++Q).length) (out i)) ∧
      ∀ a i, i < m+S.length → Values (W (P++Q) (x a)) (out i) (v (W S (y a)) i) := by
  induction S with
  | nil =>
    intro P m x y hx hy hs hrs r hr hv
    refine ⟨[],r,fun _ h => False.elim (List.not_mem_nil h),
      fun j hj => False.elim (Nat.not_lt_zero j hj),by simp,?_,?_⟩
    · simpa using hr
    · simpa [Circuit.wires] using hv
  | cons g S ih =>
    intro P m x y hx hy hs hrs r hr hv
    have hg := hs g (by simp)
    have hop : g.op = .and ∨ g.op = .or ∨ g.op = .not := by
      simpa using hg.1
    have hb : B S := fun g' hg' => hs g' (by simp [hg'])
    have hsplit := (appendR [g] S m).mp hrs
    have hread : ∀ i ∈ g.inputs, i < m := by
      intro i hi
      exact Nat.lt_of_lt_of_le (hsplit.1 0 (Nat.zero_lt_succ 0) i hi) (by omega)
    obtain ⟨Q,b,hQ,hQr,hQl,hbfit,hbv⟩ := advance P x y hx r hr hv g hop hg.2 hread
    let r' (i : Nat) := if i < m then r i else b
    have hr' : ∀ i < m+1, Fits (n+(P++Q).length) (r' i) := by
      intro i hi
      by_cases h : i < m
      · obtain ⟨h1,h2⟩ := hr i h
        simp only [r', ite_eq_left h, List.length_append]
        exact ⟨by omega,by omega⟩
      · simpa [r',h] using hbfit
    have hv' : ∀ a i, i < m+1 → Values (W (P++Q) (x a)) (r' i) (v (step (y a) g) i) := by
      intro a i hi
      have hy' := hy a
      by_cases h : i < m
      · obtain ⟨h1,h2⟩ := hr i h
        have hx' := hx a
        simp only [Values, r', ite_eq_left h, List.getD_append _ _ _ _ (hy'.symm ▸ h)]
        rw [show v (W (P++Q) (x a)) (r i).1 = v (W P (x a)) (r i).1 from
          preserve P Q _ (by omega),
          show v (W (P++Q) (x a)) (r i).2 = v (W P (x a)) (r i).2 from
          preserve P Q _ (by omega)]
        exact hv a i h
      · have he : i = (y a).length := by omega
        simp only [Values, r', ite_eq_right h, v, step]
        rw [List.getD_append_right _ _ _ _ (by omega), he, Nat.sub_self, List.getD_cons_zero]
        exact hbv a
    obtain ⟨U,out,hU,hUr,hUl,hout,hvout⟩ := ih (P++Q) (m+1) x (fun a => step (y a) g)
      hx (fun a => by simp [hy]) hb (by simpa using hsplit.2) r' hr' hv'
    refine ⟨Q++U,out,?_,?_,?_,?_,?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact hQ t ht
      · exact hU t ht
    · apply (appendR Q U (n+P.length)).mpr
      exact ⟨hQr,by simpa only [List.length_append,Nat.add_assoc] using hUr⟩
    · simp only [List.length_append, List.length_cons]; omega
    · intro i hi
      rw [← List.append_assoc]
      exact hout i (by simp only [List.length_cons] at hi; omega)
    · intro a i hi
      rw [← List.append_assoc]
      exact hvout a i (by simp only [List.length_cons] at hi; omega)

theorem compile {α : Type*} {n m : Nat} (S : Circuit) (P : List Gate)
    (x : α → Fin n → Bool) (y : α → Fin m → Bool) (r : Fin m → Nat × Nat)
    (hs : FanInTwo S) (hrs : ReadsBack m S)
    (hp : FanInTwo ⟨P,0⟩) (hrp : ReadsBack n ⟨P,0⟩)
    (hr : ∀ i, (r i).1 < n+P.length ∧ (r i).2 < n+P.length)
    (hv : ∀ a i,
      ((⟨P,0⟩ : Circuit).wires (List.ofFn (x a))).getD (r i).1 false = y a i ∧
      ((⟨P,0⟩ : Circuit).wires (List.ofFn (x a))).getD (r i).2 false = !(y a i)) :
    ∃ (Q : List Gate) (out : Fin (m+S.size) → Nat × Nat),
      FanInTwo ⟨P++Q,0⟩ ∧ ReadsBack n ⟨P++Q,0⟩ ∧
      NotBracket.notCount ⟨P++Q,0⟩ = NotBracket.notCount ⟨P,0⟩ ∧
      Q.length ≤ 2*S.size ∧
      (∀ i, (out i).1 < n+(P++Q).length ∧ (out i).2 < n+(P++Q).length) ∧
      ∀ a i,
        ((⟨P++Q,0⟩ : Circuit).wires (List.ofFn (x a))).getD (out i).1 false =
          (S.wires (List.ofFn (y a))).getD i.val false ∧
        ((⟨P++Q,0⟩ : Circuit).wires (List.ofFn (x a))).getD (out i).2 false =
          !((S.wires (List.ofFn (y a))).getD i.val false) := by
  let rr (i : Nat) := if h : i < m then r ⟨i,h⟩ else (0,0)
  have hrr : ∀ i < m, Fits (n+P.length) (rr i) := by
    intro i hi
    simpa [rr,hi] using hr ⟨i,hi⟩
  have hvv : ∀ a i, i < m → Values (W P (List.ofFn (x a))) (rr i) (v (List.ofFn (y a)) i) := by
    intro a i hi
    have hh : i < (List.ofFn (y a)).length := by simpa
    simpa [Values,rr,hi,List.getD_eq_getElem _ _ hh] using hv a ⟨i,hi⟩
  obtain ⟨Q,out,hQ,hQr,hQl,hout,hvout⟩ := recurse S.gates P m
    (fun a => List.ofFn (x a)) (fun a => List.ofFn (y a))
    (by simp) (by simp) hs hrs rr hrr hvv
  refine ⟨Q,fun i => out i.val,?_,(appendR P Q n).mpr ⟨hrp,hQr⟩,?_,hQl,?_,?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hp g hg
    · obtain ⟨ho,hl⟩ := hQ g hg
      exact ⟨by simpa using ho.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inl h)),hl⟩
  · simp [NotBracket.notCount,List.filter_append]
    intro g hg
    rcases (hQ g hg).1 with ho | ho <;> simp [ho]
  · intro i
    exact hout i.val i.isLt
  · intro a i
    exact hvout a i.val i.isLt

end FacetA2

open PEqualNP PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover PEqualNP.NotBracket FacetACore
open scoped BigOperators

namespace FacetA3

abbrev circ (gs : List Gate) : Circuit := ⟨gs, 0⟩
abbrev wire {I : Nat} (gs : List Gate) (raw : Fin I → Bool) (a : Nat) : Bool :=
  ((circ gs).wires (List.ofFn raw)).getD a false
abbrev Legal (I : Nat) (gs : List Gate) : Prop := FanInTwo (circ gs) ∧ ReadsBack I (circ gs)

def Prefix (gs hs : List Gate) : Prop := ∃ tail, hs = gs ++ tail

lemma prefix_refl (gs : List Gate) : Prefix gs gs := ⟨[], by simp⟩
lemma prefix_trans {gs hs ks : List Gate} (h : Prefix gs hs) (h' : Prefix hs ks) : Prefix gs ks := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨y, rfl⟩ := h'
  exact ⟨x ++ y, List.append_assoc ..⟩
lemma prefix_length {gs hs : List Gate} (h : Prefix gs hs) : gs.length ≤ hs.length := by
  obtain ⟨x, rfl⟩ := h
  simp

lemma wires_length (gs : List Gate) (xs : List Bool) :
    ((circ gs).wires xs).length = xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp [Circuit.wires]
  | cons g gs ih =>
    change ((circ gs).wires (xs ++ [_])).length = _
    rw [ih]; simp; omega

lemma wires_snoc (gs : List Gate) (g : Gate) (xs : List Bool) :
    (circ (gs ++ [g])).wires xs = (circ gs).wires xs ++
      [g.op.eval (g.inputs.map (fun a => ((circ gs).wires xs).getD a false))] := by
  simp [Circuit.wires, List.foldl_append]

lemma getD_left {α : Type} (xs ys : List α) (d : α) {a : Nat} (ha : a < xs.length) :
    (xs ++ ys).getD a d = xs.getD a d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left ha]

lemma getD_last {α : Type} (xs : List α) (x d : α) :
    (xs ++ [x]).getD xs.length d = x := by
  simp [List.getD_eq_getElem?_getD]

lemma wire_prefix {I : Nat} {gs hs : List Gate} (h : Prefix gs hs) (raw : Fin I → Bool)
    {a : Nat} (ha : a < I + gs.length) : wire hs raw a = wire gs raw a := by
  obtain ⟨tail, rfl⟩ := h
  induction tail using List.reverseRecOn with
  | nil => simp
  | append_singleton tail g ih =>
    rw [← List.append_assoc, wire, wires_snoc, getD_left, ← wire, ih]
    rw [wires_length]; simp; omega

lemma raw_wire {I : Nat} (gs : List Gate) (raw : Fin I → Bool) (a : Fin I) :
    wire gs raw a.val = raw a := by
  rw [wire_prefix (gs := []) ⟨gs, by simp⟩ raw (a := a.val) (by simp)]
  simp [wire, Circuit.wires, List.getD_eq_getElem?_getD, a.isLt]

lemma legal_snoc {I : Nat} {gs : List Gate} {g : Gate} (h : Legal I gs)
    (hop : g.op = .and ∨ g.op = .or ∨ g.op = .not) (ht : g.inputs.length ≤ 2)
    (hr : ∀ a ∈ g.inputs, a < I + gs.length) : Legal I (gs ++ [g]) := by
  refine ⟨?_, ?_⟩
  · intro q hq
    change q ∈ gs ++ [g] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact h.1 q hq
    · simp only [List.mem_singleton] at hq
      subst q
      exact ⟨by simpa using hop, ht⟩
  · intro j hj a ha
    change j < (gs ++ [g]).length at hj
    change a ∈ ((gs ++ [g]).getD j ⟨.or, []⟩).inputs at ha
    by_cases hlt : j < gs.length
    · rw [getD_left _ _ _ hlt] at ha
      exact h.2 j hlt a ha
    · have he : j = gs.length := by simp at hj; omega
      subst j
      rw [getD_last] at ha
      exact hr a ha

lemma wire_snoc_new {I : Nat} (gs : List Gate) (g : Gate) (raw : Fin I → Bool) :
    wire (gs ++ [g]) raw (I + gs.length) = g.op.eval (g.inputs.map (wire gs raw)) := by
  unfold wire
  rw [wires_snoc]
  have h := wires_length gs (List.ofFn raw)
  simp only [List.length_ofFn] at h
  rw [← h, getD_last]

lemma not_snoc_and {gs : List Gate} {op : GateOp} (ins : List Nat) (hop : op = .and ∨ op = .or) :
    notCount (circ (gs ++ [⟨op, ins⟩])) = notCount (circ gs) := by
  rcases hop with rfl | rfl <;> simp [notCount, List.filter_append]

def EvalFold (isAnd : Bool) (bs : List Bool) : Bool := if isAnd then bs.all id else bs.any id

def bop (isAnd : Bool) : GateOp := if isAnd then .and else .or

lemma bop_ok (b : Bool) : bop b = .and ∨ bop b = .or := by cases b <;> simp [bop]

lemma foldGate {I : Nat} (b : Bool) (gs : List Gate) (hg : Legal I gs) (ins : List Nat)
    (hi : ∀ a ∈ ins, a < I + gs.length) :
    ∃ hs a, Prefix gs hs ∧ Legal I hs ∧ hs.length ≤ gs.length + ins.length + 1 ∧
      notCount (circ hs) = notCount (circ gs) ∧ a < I + hs.length ∧
      ∀ raw : Fin I → Bool, wire hs raw a = EvalFold b (ins.map (wire gs raw)) := by
  induction ins with
  | nil =>
    refine ⟨gs ++ [⟨bop b, []⟩], I + gs.length, ⟨_, rfl⟩,
      legal_snoc hg ((bop_ok b).imp_right Or.inl) (by simp) (by simp), by simp,
      not_snoc_and [] (bop_ok b), by simp, ?_⟩
    intro raw
    rw [wire_snoc_new]
    cases b <;> rfl
  | cons i is ih =>
    have h_i := hi i (by simp)
    obtain ⟨hs, a, hp, hl, hlen, hnot, ha, hev⟩ := ih (fun j hj => hi j (by simp [hj]))
    have h_i' : i < I + hs.length := by have := prefix_length hp; omega
    refine ⟨hs ++ [⟨bop b, [i, a]⟩], I + hs.length, prefix_trans hp ⟨_, rfl⟩,
      legal_snoc hl ((bop_ok b).imp_right Or.inl) (by simp) ?_, ?_,
      (not_snoc_and [i, a] (bop_ok b)).trans hnot, by simp, ?_⟩
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> assumption
    · simp; omega
    · intro raw
      rw [wire_snoc_new]
      simp only [List.map_cons, List.map_nil, wire_prefix hp raw h_i, hev raw]
      cases b <;> simp [bop, GateOp.eval, EvalFold]

lemma folds {I m : Nat} (b : Bool) (gs : List Gate) (hg : Legal I gs)
    (row : Fin m → List Nat) (K : Nat) (hK : ∀ j, (row j).length + 1 ≤ K)
    (hrow : ∀ j a, a ∈ row j → a < I + gs.length) :
    ∃ (hs : List Gate) (tap : Fin m → Nat), Prefix gs hs ∧ Legal I hs ∧ hs.length ≤ gs.length + m*K ∧
      notCount (circ hs) = notCount (circ gs) ∧ (∀ j, tap j < I + hs.length) ∧
      ∀ raw : Fin I → Bool, ∀ j, wire hs raw (tap j) = EvalFold b ((row j).map (wire gs raw)) := by
  induction m with
  | zero => exact ⟨gs, Fin.elim0, prefix_refl _, hg, by simp, rfl,
      fun j => Fin.elim0 j, fun _ j => Fin.elim0 j⟩
  | succ m ih =>
    obtain ⟨hs, tap, hp, hl, hsz, hn, hb, hv⟩ := ih (fun j => row j.succ)
      (fun j => hK j.succ) (fun j => hrow j.succ)
    obtain ⟨ks, a, hp', hl', hs', hn', hb', hv'⟩ := foldGate b _ hl (row 0) (fun a ha => by
      have := hrow 0 a ha
      have := prefix_length hp
      omega)
    refine ⟨ks, Fin.cases a tap, prefix_trans hp hp', hl', ?_, hn'.trans hn, ?_, ?_⟩
    · rw [Nat.succ_mul]
      have := hK 0
      omega
    · intro j
      refine Fin.cases hb' (fun j => ?_) j
      show tap j < _
      have := hb j
      have := prefix_length hp'
      omega
    · intro raw j
      refine Fin.cases ?_ (fun k => ?_) j
      · change wire ks raw a = _
        rw [hv']
        congr 1
        exact List.map_congr_left (fun t ht => wire_prefix hp raw (hrow 0 t ht))
      · change wire ks raw (tap k) = _
        rw [wire_prefix hp' raw (hb k), hv]

def WeightEmitter : Prop := ∀ (I m b : Nat) (signed : Bool) (gs : List Gate),
  Legal I gs → ∀ (ins : Fin m → Nat), (∀ j, ins j < I + gs.length) → m < 2^b →
    ∃ (hs : List Gate) (pos neg : Fin b → Nat), Prefix gs hs ∧ Legal I hs ∧
      hs.length ≤ gs.length + (2 + 2*m^2 + 2*2^b + b) ∧
      notCount (circ hs) ≤ notCount (circ gs) + (if signed then b else b-1) ∧
      (∀ j, pos j < I + hs.length) ∧ (signed = true → ∀ j, neg j < I + hs.length) ∧
      (∀ (raw : Fin I → Bool) j, wire hs raw (pos j) =
        (∑ k : Fin m, (wire gs raw (ins k)).toNat).testBit j.val) ∧
      (signed = true → ∀ (raw : Fin I → Bool) j, wire hs raw (neg j) =
        !(∑ k : Fin m, (wire gs raw (ins k)).toNat).testBit j.val)

abbrev Result (n w : Nat) (hn : 0 < n) (budget : Nat) : Prop :=
  let I := n * 2^(w+1)
  let E := n * 2^min n (w+1)
  ∃ (C : Circuit) (out : Fin (n+1) → Nat), FanInTwo C ∧ ReadsBack I C ∧
    (C.output = out 0 ∧ (∀ j, out j < I+C.size) ∧ ∀ raw j,
      (C.wires (List.ofFn raw)).getD (out j) false = (total n w hn raw).testBit j.val) ∧
    notCount C ≤ budget ∧ C.size ≤ 4096*(n+E+1)^4

lemma high_cost {n E N : Nat} (hN : N ≤ 2*E) :
    N*(n+1) + (2 + 2*N^2 + 2*(N*2) + (n+1)) ≤ 4096*(n+E+1)^4 := by
  let X := n+E+1
  have hX : 1 ≤ X := by dsimp [X]; omega
  have hn : n+1 ≤ X := by dsimp [X]; omega
  have hN' : N ≤ 2*X := by dsimp [X]; omega
  have h1 : 1 ≤ X^4 := one_le_pow₀ hX
  have h2 : X^2 ≤ X^4 := pow_le_pow_right₀ hX (by decide)
  have h3 : X ≤ X^4 := by simpa using pow_le_pow_right₀ hX (show 1 ≤ 4 by decide)
  have h4 : N*(n+1) ≤ 2*X^2 := by
    calc _ ≤ (2*X)*X := Nat.mul_le_mul hN' hn
         _ = _ := by ring
  have h5 : N^2 ≤ 4*X^2 := by
    calc _ ≤ (2*X)^2 := Nat.pow_le_pow_left hN' _
         _ = _ := by ring
  change _ ≤ 4096*X^4
  omega

lemma sum_wordEquiv {n : Nat} (f : (Fin n → Bool) → Nat) :
    (∑ j : Fin (2^n), f ((wordEquiv n).symm j)) = ∑ x : Fin n → Bool, f x :=
  (wordEquiv n).symm.sum_comp f

theorem highCap (emit : WeightEmitter) (n w : Nat) (hn : 0 < n)
    (hcap : n ≤ Nat.clog 2 (n * 2^min n (w+1) + 1)) : Result n w hn n := by
  let I := n * 2^(w+1)
  let N := 2^n
  let row (j : Fin N) : List Nat := List.ofFn (fun i =>
    (tableAddress i (window n w hn ((wordEquiv n).symm j) i)).val)
  have hl : Legal I [] := by constructor <;> simp [FanInTwo, ReadsBack]
  obtain ⟨gs, taps, _, hg, hgsize, hgn, hgt, hgv⟩ := folds true [] hl row (n+1)
    (by intro j; simp [row]) (by
      intro j a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact (tableAddress i (window n w hn ((wordEquiv n).symm j) i)).isLt.trans_le (Nat.le_add_right I _))
  have hgv' (raw : Fin I → Bool) (j : Fin N) : wire gs raw (taps j) =
      decide (∀ i, raw (tableAddress i (window n w hn ((wordEquiv n).symm j) i)) = true) := by
    rw [hgv, Bool.eq_iff_iff]
    simp only [EvalFold, ↓reduceIte, row, List.all_map, List.all_eq_true, List.mem_ofFn,
      decide_eq_true_eq]
    constructor
    · intro h i
      exact (raw_wire [] raw _).symm ▸ h _ ⟨i, rfl⟩
    · rintro h a ⟨i, rfl⟩
      exact (raw_wire [] raw _).trans (h i)
  obtain ⟨hs, pos, _, _, hh, hhs, hhn, hhp, _, hhv, _⟩ := emit I N (n+1) false gs hg taps hgt (by
    dsimp [N]; rw [pow_succ]; have := Nat.two_pow_pos n; omega)
  let C : Circuit := ⟨hs, pos 0⟩
  refine ⟨C, pos, hh.1, hh.2, ⟨rfl, hhp, ?_⟩, ?_, ?_⟩
  · intro raw j
    change wire hs raw (pos j) = _
    rw [hhv, total_eq_indicators]
    simp_rw [hgv']
    exact congrArg (fun a : Nat => a.testBit j.val) (sum_wordEquiv (fun x =>
      (decide (∀ i, raw (tableAddress i (window n w hn x i)) = true)).toNat))
  · change notCount (circ hs) ≤ n
    rw [hgn] at hhn
    simpa [notCount] using hhn
  · change hs.length ≤ _
    have h := high_cost (n := n) (enumeration_small hn hcap)
    rw [pow_succ] at hhs
    simp at hgsize
    exact (hhs.trans (Nat.add_le_add_right hgsize _)).trans h

lemma zero_cost {n k E : Nat} (hk : k ≤ n) (hp : 2^k ≤ 2*n) :
    3*n + 3*n + (2 + 2*n^2 + 2*2^k + k) + (n+1)*(n+k+1) ≤
      4096*(n+E+1)^4 := by
  let X := n+E+1
  have hX : 1 ≤ X := by dsimp [X]; omega
  have hn : n+1 ≤ X := by dsimp [X]; omega
  have h1 : 1 ≤ X^4 := one_le_pow₀ hX
  have h2 : X^2 ≤ X^4 := pow_le_pow_right₀ hX (by decide)
  have h3 : X ≤ X^4 := by simpa using pow_le_pow_right₀ hX (show 1 ≤ 4 by decide)
  have h4 : (n+1)*(n+k+1) ≤ 2*X^2 := by
    calc _ ≤ X*(2*X) := Nat.mul_le_mul hn (by omega)
         _ = _ := by ring
  have h5 : n^2 ≤ X^2 := Nat.pow_le_pow_left (by omega) _
  change _ ≤ 4096*X^4
  omega

lemma sum_card {n : Nat} (f : Fin n → Bool) :
    (∑ i, (f i).toNat) = (Finset.univ.filter (fun i => f i = true)).card := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases f i <;> simp

lemma raw_pair {n : Nat} (b : Bool) (gs : List Gate) (raw : Fin (n*2^(0+1)) → Bool) (i : Fin n) :
    EvalFold b ([(tableAddress i (fun _ => false : Fin (0+1) → Bool)).val,
      (tableAddress i (fun _ => true : Fin (0+1) → Bool)).val].map (wire gs raw)) =
    if b then tableOf raw i (fun _ => false) && tableOf raw i (fun _ => true)
      else tableOf raw i (fun _ => false) || tableOf raw i (fun _ => true) := by
  simp only [List.map_cons, List.map_nil, raw_wire, tableOf_eq_raw]
  cases b <;> simp [EvalFold]

theorem zeroWidth (emit : WeightEmitter) (n : Nat) (hn : 0 < n) :
    Result n 0 hn (Nat.clog 2 (n+1)) := by
  let I := n * 2^(0+1)
  let k := Nat.clog 2 (n+1)
  have hk : n < 2^k := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (le_refl k)
  let row (i : Fin n) : List Nat :=
    [(tableAddress i (fun _ => false : Fin (0+1) → Bool)).val,
     (tableAddress i (fun _ => true : Fin (0+1) → Bool)).val]
  have hrow (gs : List Gate) (i : Fin n) (a : Nat) (ha : a ∈ row i) : a < I+gs.length := by
    simp only [row, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact (Fin.isLt _).trans_le (Nat.le_add_right I _)
  have hl : Legal I [] := by constructor <;> simp [FanInTwo, ReadsBack]
  obtain ⟨gs, both, _, hg, hgs, hgn, hgb, hgv⟩ := folds true [] hl row 3
    (fun _ => by simp [row]) (hrow [])
  obtain ⟨ts, someTap, hp, ht, hts, htn, htb, htv⟩ := folds false gs hg row 3
    (fun _ => by simp [row]) (hrow gs)
  have bothB (i : Fin n) : both i < I+ts.length := (hgb i).trans_le (Nat.add_le_add_left (prefix_length hp) I)
  obtain ⟨hs, pos, neg, hp', hh, hhs, hhn, hhb, hhbn, hhv, hhvn⟩ := emit I n k true ts ht both bothB hk
  let sel (j : Fin (n+1)) (b : Fin k) := if j.val.testBit b.val then pos b else neg b
  let outRow (j : Fin (n+1)) := List.ofFn someTap ++ List.ofFn (sel j)
  obtain ⟨zs, out, _, hz, hzs, hzn, hzb, hzv⟩ := folds true hs hh outRow (n+k+1)
    (fun _ => by simp [outRow]) (by
      intro j a ha
      simp only [outRow, List.mem_append, List.mem_ofFn] at ha
      rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact (htb i).trans_le (Nat.add_le_add_left (prefix_length hp') I)
      · unfold sel; split
        · exact hhb i
        · exact hhbn rfl i)
  let C : Circuit := ⟨zs, out 0⟩
  refine ⟨C, out, hz.1, hz.2, ⟨rfl, hzb, ?_⟩, ?_, ?_⟩
  · intro raw j
    let f (i : Fin n) (b : Bool) := tableOf raw i (fun _ => b)
    let s := (∑ i : Fin n, (f i false && f i true).toNat)
    have hsBound : s ≤ n := by
      unfold s
      calc _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum (fun i _ => by
             cases f i false <;> cases f i true <;> decide)
           _ = n := by simp
    have hweight : (∑ i : Fin n, (wire ts raw (both i)).toNat) = s := by
      apply Finset.sum_congr rfl
      intro i _
      rw [wire_prefix hp raw (hgb i), hgv]
      exact congrArg Bool.toNat (raw_pair true [] raw i)
    have hsome (i : Fin n) : wire hs raw (someTap i) = (f i false || f i true) := by
      rw [wire_prefix hp' raw (htb i), htv]
      exact raw_pair false gs raw i
    have hsel (i : Fin k) : wire hs raw (sel j i) = true ↔ j.val.testBit i.val = s.testBit i.val := by
      unfold sel
      cases j.val.testBit i.val
      · simp only [Bool.false_eq_true, ↓reduceIte, hhvn rfl, hweight]
        cases s.testBit i.val <;> decide
      · simp only [↓reduceIte, hhv, hweight]
        exact eq_comm
    have hselectors : (∀ i, wire hs raw (sel j i) = true) ↔ j.val = s := by
      simp_rw [hsel]
      exact finite_weight_digits (by have := j.isLt; omega) (by omega)
    change wire zs raw (out j) = _
    rw [hzv, zero_width_digits, ← sum_card (fun i => f i false && f i true)]
    change EvalFold true ((outRow j).map (wire hs raw)) =
      (decide (∀ i, (f i false || f i true) = true) && decide (j.val = s))
    rw [Bool.eq_iff_iff]
    simp only [outRow, EvalFold, ↓reduceIte, List.map_append, List.all_append, Bool.and_eq_true,
      List.all_map, List.all_eq_true, List.mem_ofFn, decide_eq_true_eq]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨fun i => hsome i ▸ h₁ _ ⟨i, rfl⟩, hselectors.mp (fun i => h₂ _ ⟨i, rfl⟩)⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨fun _ ⟨i, hi⟩ => hi ▸ (hsome i).trans (h₁ i),
        fun _ ⟨i, hi⟩ => hi ▸ hselectors.mpr h₂ i⟩
  · change notCount (circ zs) ≤ k
    rw [hzn]
    rw [htn, hgn] at hhn
    simpa [notCount] using hhn
  · change zs.length ≤ _
    have hcost := zero_cost (E := n * 2^min n (0+1)) (clog_le_self n) (clog_two_pow_le n hn)
    change 3*n + 3*n + (2 + 2*n^2 + 2*2^k + k) + (n+1)*(n+k+1) ≤ _ at hcost
    simp only [List.length_nil, Nat.zero_add] at hgs
    exact (show zs.length ≤ _ from by omega).trans hcost

theorem upperCases (emit : WeightEmitter) (n w : Nat) (hn : 0 < n)
    (hc : w = 0 ∨ n ≤ Nat.clog 2 (n * 2^min n (w+1) + 1)) :
    Result n w hn (if w = 0 then Nat.clog 2 (n+1)
      else min n (Nat.clog 2 (n * 2^min n (w+1) + 1))) := by
  by_cases hw : w = 0
  · subst w
    exact zeroWidth emit n hn
  · rw [ite_eq_right hw, min_eq_left (hc.resolve_left hw)]
    exact highCap emit n w hn (hc.resolve_left hw)

end FacetA3

open PEqualNP PEqualNP.CircuitLowerBounds PEqualNP.NotBracket
open FacetA3
open scoped BigOperators

namespace FacetA3Integrated

lemma weight_ofFn {I m : Nat} (gs : List Gate) (raw : Fin I → Bool) (ins : Fin m → Nat) :
    FacetA1.weight (List.ofFn raw) gs (List.ofFn ins) = ∑ j : Fin m, (wire gs raw (ins j)).toNat := by
  induction m with
  | zero => simp [FacetA1.weight]
  | succ m ih =>
    rw [List.ofFn_succ, FacetA1.weight, Fin.sum_univ_succ, ih]
    exact Nat.add_comm ..

theorem weightEmitter : WeightEmitter := by
  intro I m b signed gs hg ins hi hb
  have hgood : FacetA1.GoodGates I gs := hg
  have hmem : ∀ a ∈ List.ofFn ins, a < I + gs.length := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact hi i
  have hdim : (List.ofFn ins).length < 2^b := by simpa using hb
  let d := FacetA1.hammingDigits I gs (List.ofFn ins) signed b
  obtain ⟨hprefix, hsize, hnot, hlegal, hpos, hev⟩ :=
    FacetA1.hammingDigits_spec (List.ofFn ins) signed b hgood hmem hdim
  refine ⟨d.1, fun j => (d.2 j.val).1, fun j => (d.2 j.val).2, hprefix, hlegal,
    ?_, ?_, (fun j => (hpos j.val j.isLt).1), (fun _ j => (hpos j.val j.isLt).2), ?_, ?_⟩
  · change d.1.length ≤ _ at hsize ⊢
    have hm : m*(m+1) ≤ 2*m^2 := by
      cases m with
      | zero => simp
      | succ m =>
        calc (m+1)*(m+1+1) ≤ (m+1)*(2*(m+1)) := Nat.mul_le_mul_left _ (by omega)
          _ = _ := by ring
    have hnot' : FacetA1.digitNegs signed b ≤ b := by cases signed <;> simp [FacetA1.digitNegs]
    simp only [List.length_ofFn] at hsize
    omega
  · change FacetA1.negs d.1 ≤ FacetA1.negs gs + _
    rw [hnot]
    rfl
  · intro raw j
    have he := (hev (List.ofFn raw) (by simp) j.val j.isLt).1
    rw [weight_ofFn] at he
    exact he
  · intro hs raw j
    have he := (hev (List.ofFn raw) (by simp) j.val j.isLt).2 hs
    rw [weight_ofFn] at he
    exact he

theorem upperCases (n w : Nat) (hn : 0 < n)
    (hc : w = 0 ∨ n ≤ Nat.clog 2 (n * 2^min n (w+1) + 1)) :
    Result n w hn (if w = 0 then Nat.clog 2 (n+1)
      else min n (Nat.clog 2 (n * 2^min n (w+1) + 1))) :=
  FacetA3.upperCases weightEmitter n w hn hc

end FacetA3Integrated

namespace LocalClb118Rails

def weight (b : Fin m → Bool) : Nat := ∑ j, (b j).toNat
def omitted (b : Fin m → Bool) (i : Fin m) : Nat :=
  ∑ j ∈ (Finset.univ.erase i), (b j).toNat

private theorem weight_split {m : Nat} (b : Fin m → Bool) (i : Fin m) :
    weight b = omitted b i + (b i).toNat := by
  exact (Finset.sum_erase_add Finset.univ (fun j => (b j).toNat) (Finset.mem_univ i)).symm

private theorem weight_le {m : Nat} (b : Fin m → Bool) : weight b ≤ m := by
  unfold weight
  calc
    (∑ j : Fin m, (b j).toNat) ≤ ∑ _j : Fin m, (1 : Nat) := by
      apply Finset.sum_le_sum
      intro j _
      cases b j <;> decide
    _ = m := by simp

theorem negative_rail_spec {m : Nat} (b : Fin m → Bool) (i : Fin m)
    (select leave : Fin (m+1) → Bool)
    (hselect : ∀ r, select r = decide (r.val = weight b))
    (hleave : ∀ r, leave r = decide (r.val ≤ omitted b i)) :
    (List.finRange (m+1)).any (fun r => select r && leave r) = !b i := by
  trans decide (∃ r : Fin (m+1), r.val = omitted b i + (b i).toNat ∧ r.val ≤ omitted b i)
  · apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_finRange, Bool.and_eq_true, true_and,
      hselect, hleave, decide_eq_true_eq]
    rw [weight_split b i]
  · exact FacetACore.complement_from_rows (b i) (by rw [← weight_split]; exact weight_le b)

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover

private def val (C : Circuit) (raw : List Bool) (w : Nat) : Bool := (C.wires raw).getD w false

theorem map_input_rails {n w : Nat} (hn : 0 < n) (C : Circuit)
    (tt ff : Nat) (pos neg : (Fin n × Fin (2 ^ min n (w+1))) → Nat)
    (ht : ∀ raw : Fin (n * 2^(w+1)) → Bool, val C (List.ofFn raw) tt = true)
    (hf : ∀ raw : Fin (n * 2^(w+1)) → Bool, val C (List.ofFn raw) ff = false)
    (hp : ∀ (raw : Fin (n * 2^(w+1)) → Bool) s, val C (List.ofFn raw) (pos s) = raw (FacetACore.effectiveAddress hn s))
    (hm : ∀ (raw : Fin (n * 2^(w+1)) → Bool) s, val C (List.ofFn raw) (neg s) = !(raw (FacetACore.effectiveAddress hn s))) :
    let rails : Fin (n * 2^(w+1) + 2*n) → Nat × Nat := fun j =>
      (FacetACore.inputMap hn j).elim (fun s => if s then (tt, ff) else (ff, tt)) (fun s => (pos s, neg s))
    ∀ (raw : Fin (n * 2^(w+1)) → Bool) (j : Fin (n * 2^(w+1) + 2*n)),
      val C (List.ofFn raw) (rails j).1 = (FacetACore.simulatedInput hn raw).getD j.val false ∧
      val C (List.ofFn raw) (rails j).2 = !((FacetACore.simulatedInput hn raw).getD j.val false) := by
  intro rails raw j
  rw [FacetACore.simulatedInput_map]
  have h : j.val < (List.ofFn (fun a => (FacetACore.inputMap hn a).elim id
      (fun s => raw (FacetACore.effectiveAddress hn s)))).length := by simp
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, List.getElem_ofFn,
    Option.getD_some, Fin.eta]
  dsimp only [rails]
  cases a : FacetACore.inputMap hn j with
  | inl b => cases b <;> simp [ht, hf]
  | inr s => simp [hp, hm]

end LocalClb118Rails

namespace LocalClb118Tail

open PEqualNP.CircuitLowerBounds PEqualNP.NotBracket

private def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def evalW (x : List Bool) (gs : List Gate) : List Bool :=
  gs.foldl stepWire x

private def wireVal (x : List Bool) (gs : List Gate) (idx : Nat) : Bool :=
  (evalW x gs).getD idx false

private def GoodGates (inputs : Nat) (gs : List Gate) : Prop :=
  (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
  (∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < inputs + j)

private def Extends (gs gs' : List Gate) : Prop :=
  ∃ ext, gs' = gs ++ ext

private theorem Extends_refl (gs : List Gate) : Extends gs gs :=
  ⟨[], by simp⟩

private theorem Extends_trans {a b c : List Gate} (h1 : Extends a b) (h2 : Extends b c) :
    Extends a c := by
  rcases h1 with ⟨e1, rfl⟩
  rcases h2 with ⟨e2, rfl⟩
  exact ⟨e1 ++ e2, by simp [List.append_assoc]⟩

private theorem Extends_len {a b : List Gate} (h : Extends a b) : a.length ≤ b.length := by
  rcases h with ⟨e, rfl⟩
  simp

private theorem evalW_len (x : List Bool) (gs : List Gate) :
    (evalW x gs).length = x.length + gs.length := by
  unfold evalW
  induction gs generalizing x with
  | nil => simp
  | cons g tl ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (stepWire x g)]
    simp [stepWire]
    omega

private theorem evalW_append (x : List Bool) (gs1 gs2 : List Gate) :
    evalW x (gs1 ++ gs2) = evalW (evalW x gs1) gs2 := by
  unfold evalW
  rw [List.foldl_append]

private theorem stepWire_getD_lt (w : List Bool) (g : Gate) {i : Nat} (hi : i < w.length) :
    (stepWire w g).getD i false = w.getD i false := by
  simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem stepWire_getD_self (w : List Bool) (g : Gate) :
    (stepWire w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [stepWire, List.getD_eq_getElem?_getD]

private theorem wireVal_extends {x : List Bool} {gs1 gs2 : List Gate} {idx : Nat}
    (hext : Extends gs1 gs2) (hidx : idx < x.length + gs1.length) :
    wireVal x gs2 idx = wireVal x gs1 idx := by
  rcases hext with ⟨ext, rfl⟩
  unfold wireVal
  rw [evalW_append]
  have hlen : idx < (evalW x gs1).length := by rw [evalW_len]; exact hidx
  generalize evalW x gs1 = w at hlen ⊢
  unfold evalW
  induction ext generalizing w with
  | nil => rfl
  | cons g tl ih =>
    simp only [List.foldl_cons]
    have hlen' : idx < (stepWire w g).length := by simp [stepWire]; omega
    rw [ih (stepWire w g) hlen', stepWire_getD_lt w g hlen]

private theorem wireVal_snoc_self (x : List Bool) (gs : List Gate) (g : Gate) :
    wireVal x (gs ++ [g]) (x.length + gs.length) =
      g.op.eval (g.inputs.map (wireVal x gs)) := by
  unfold wireVal
  rw [evalW_append]
  unfold evalW
  simp only [List.foldl_cons, List.foldl_nil]
  have hlen : x.length + gs.length = (gs.foldl stepWire x).length := (evalW_len x gs).symm
  rw [hlen, stepWire_getD_self]

private theorem GoodGates_nil (inputs : Nat) : GoodGates inputs [] :=
  ⟨fun _ h => (by cases h), fun _ h => (by simp at h)⟩

private theorem GoodGates_snoc {inputs : Nat} {gs : List Gate} {g : Gate}
    (hg : GoodGates inputs gs)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2)
    (hback : ∀ i ∈ g.inputs, i < inputs + gs.length) :
    GoodGates inputs (gs ++ [g]) := by
  refine ⟨?_, ?_⟩
  · intro g' hg'
    rcases List.mem_append.mp hg' with h1 | h2
    · exact hg.1 g' h1
    · rw [List.mem_singleton.mp h2]
      exact ⟨hop, hlen⟩
  · intro j hj i hi
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · have hget : (gs ++ [g]).getD j ⟨GateOp.or, []⟩ = gs.getD j ⟨GateOp.or, []⟩ := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      rw [hget] at hi
      exact hg.2 j hlt i hi
    · have heq : j = gs.length := by omega
      subst heq
      have hget : (gs ++ [g]).getD gs.length ⟨GateOp.or, []⟩ = g := by
        simp [List.getD_eq_getElem?_getD]
      rw [hget] at hi
      exact hback i hi

private def addFalse (inputs : Nat) (gs : List Gate) : List Gate × Nat :=
  (gs ++ [⟨.or, []⟩], inputs + gs.length)

private def addTrue (inputs : Nat) (gs : List Gate) : List Gate × Nat :=
  (gs ++ [⟨.and, []⟩], inputs + gs.length)

private def addAnd (inputs : Nat) (gs : List Gate) (a b : Nat) : List Gate × Nat :=
  (gs ++ [⟨.and, [a, b]⟩], inputs + gs.length)

private def addOr (inputs : Nat) (gs : List Gate) (a b : Nat) : List Gate × Nat :=
  (gs ++ [⟨.or, [a, b]⟩], inputs + gs.length)

private def addNot (inputs : Nat) (gs : List Gate) (a : Nat) : List Gate × Nat :=
  (gs ++ [⟨.not, [a]⟩], inputs + gs.length)

private theorem addFalse_spec {inputs : Nat} {gs : List Gate} (hg : GoodGates inputs gs) :
    let r := addFalse inputs gs
    Extends gs r.1 ∧ r.1.length = gs.length + 1 ∧ GoodGates inputs r.1 ∧ r.2 < inputs + r.1.length ∧
    ∀ x : List Bool, x.length = inputs → wireVal x r.1 r.2 = false := by
  refine ⟨⟨[⟨.or, []⟩], rfl⟩, by simp [addFalse],
    GoodGates_snoc hg (by simp) (by simp) (fun _ h => by simp at h),
    by simp [addFalse], ?_⟩
  intro x hx
  dsimp only [addFalse]
  rw [← hx, wireVal_snoc_self]
  rfl

private theorem addTrue_spec {inputs : Nat} {gs : List Gate} (hg : GoodGates inputs gs) :
    let r := addTrue inputs gs
    Extends gs r.1 ∧ r.1.length = gs.length + 1 ∧ GoodGates inputs r.1 ∧ r.2 < inputs + r.1.length ∧
    ∀ x : List Bool, x.length = inputs → wireVal x r.1 r.2 = true := by
  refine ⟨⟨[⟨.and, []⟩], rfl⟩, by simp [addTrue],
    GoodGates_snoc hg (by simp) (by simp) (fun _ h => by simp at h),
    by simp [addTrue], ?_⟩
  intro x hx
  dsimp only [addTrue]
  rw [← hx, wireVal_snoc_self]
  rfl

private theorem addAnd_spec {inputs : Nat} {gs : List Gate} {a b : Nat}
    (hg : GoodGates inputs gs) (ha : a < inputs + gs.length) (hb : b < inputs + gs.length) :
    let r := addAnd inputs gs a b
    Extends gs r.1 ∧ r.1.length = gs.length + 1 ∧ GoodGates inputs r.1 ∧ r.2 < inputs + r.1.length ∧
    ∀ x : List Bool, x.length = inputs →
      wireVal x r.1 r.2 = (wireVal x gs a && wireVal x gs b) := by
  refine ⟨⟨[⟨.and, [a, b]⟩], rfl⟩, by simp [addAnd],
    GoodGates_snoc hg (by simp) (by simp) (fun i hi => by simp at hi; rcases hi with rfl | rfl <;> omega),
    by simp [addAnd], ?_⟩
  intro x hx
  dsimp only [addAnd]
  rw [← hx, wireVal_snoc_self]
  simp [GateOp.eval]

private theorem addOr_spec {inputs : Nat} {gs : List Gate} {a b : Nat}
    (hg : GoodGates inputs gs) (ha : a < inputs + gs.length) (hb : b < inputs + gs.length) :
    let r := addOr inputs gs a b
    Extends gs r.1 ∧ r.1.length = gs.length + 1 ∧ GoodGates inputs r.1 ∧ r.2 < inputs + r.1.length ∧
    ∀ x : List Bool, x.length = inputs →
      wireVal x r.1 r.2 = (wireVal x gs a || wireVal x gs b) := by
  refine ⟨⟨[⟨.or, [a, b]⟩], rfl⟩, by simp [addOr],
    GoodGates_snoc hg (by simp) (by simp) (fun i hi => by simp at hi; rcases hi with rfl | rfl <;> omega),
    by simp [addOr], ?_⟩
  intro x hx
  dsimp only [addOr]
  rw [← hx, wireVal_snoc_self]
  simp [GateOp.eval]

private theorem addNot_spec {inputs : Nat} {gs : List Gate} {a : Nat}
    (hg : GoodGates inputs gs) (ha : a < inputs + gs.length) :
    let r := addNot inputs gs a
    Extends gs r.1 ∧ r.1.length = gs.length + 1 ∧ GoodGates inputs r.1 ∧ r.2 < inputs + r.1.length ∧
    ∀ x : List Bool, x.length = inputs →
      wireVal x r.1 r.2 = !(wireVal x gs a) := by
  refine ⟨⟨[⟨.not, [a]⟩], rfl⟩, by simp [addNot],
    GoodGates_snoc hg (by simp) (by simp) (fun i hi => by simp at hi; subst hi; exact ha),
    by simp [addNot], ?_⟩
  intro x hx
  dsimp only [addNot]
  rw [← hx, wireVal_snoc_self]
  simp [GateOp.eval]

private def addTerm (inputs : Nat) (gs : List Gate) (acc : Nat) (pair : Nat × Nat) : List Gate × Nat :=
  let r := addAnd inputs gs pair.1 pair.2
  addOr inputs r.1 acc r.2

private theorem addTerm_spec {inputs : Nat} {gs : List Gate} {acc : Nat} {pair : Nat × Nat}
    (hg : GoodGates inputs gs) (ha : acc < inputs + gs.length)
    (hp : pair.1 < inputs + gs.length ∧ pair.2 < inputs + gs.length) :
    let r := addTerm inputs gs acc pair
    Extends gs r.1 ∧ r.1.length = gs.length + 2 ∧
    GoodGates inputs r.1 ∧ r.2 < inputs + r.1.length ∧
    notCount ⟨r.1, 0⟩ = notCount ⟨gs, 0⟩ ∧
    ∀ x : List Bool, x.length = inputs → wireVal x r.1 r.2 =
      (wireVal x gs acc || (wireVal x gs pair.1 && wireVal x gs pair.2)) := by
  let a := addAnd inputs gs pair.1 pair.2
  obtain ⟨hx, hlen, good, hw, heval⟩ := addAnd_spec hg hp.1 hp.2
  have hacc : acc < inputs + a.1.length := by
    change a.1.length = _ at hlen
    omega
  obtain ⟨hya, hlena, gooda, hwa, hval⟩ := addOr_spec good hacc hw
  refine ⟨Extends_trans hx hya, ?_, gooda, hwa, ?_, ?_⟩
  · simpa [addTerm, a, hlen, Nat.add_assoc] using hlena
  · simp [addTerm, addAnd, addOr, notCount, List.filter_append]
  · intro x hxl
    change wireVal x (addOr inputs a.1 acc a.2).1 (addOr inputs a.1 acc a.2).2 = _
    rw [hval x hxl, heval x hxl]
    rw [wireVal_extends hx (by rw [hxl]; exact ha)]

private def emitDNF (inputs : Nat) (gs : List Gate) (acc : Nat) : List (Nat × Nat) → List Gate × Nat
  | [] => (gs, acc)
  | p :: ps =>
    let r := addTerm inputs gs acc p
    emitDNF inputs r.1 r.2 ps

set_option maxHeartbeats 1000000 in
private theorem emitDNF_spec {inputs : Nat} {gs : List Gate} {acc : Nat} (pairs : List (Nat × Nat))
    (hg : GoodGates inputs gs) (ha : acc < inputs + gs.length)
    (hp : ∀ p ∈ pairs, p.1 < inputs + gs.length ∧ p.2 < inputs + gs.length) :
    let r := emitDNF inputs gs acc pairs
    Extends gs r.1 ∧ r.1.length = gs.length + 2 * pairs.length ∧
    GoodGates inputs r.1 ∧ r.2 < inputs + r.1.length ∧
    notCount ⟨r.1, 0⟩ = notCount ⟨gs, 0⟩ ∧
    ∀ x : List Bool, x.length = inputs → wireVal x r.1 r.2 =
      (wireVal x gs acc || pairs.any (fun p => wireVal x gs p.1 && wireVal x gs p.2)) := by
  induction pairs generalizing gs acc with
  | nil => simp [emitDNF, Extends_refl, hg, ha]
  | cons p ps ih =>
    let r := addTerm inputs gs acc p
    obtain ⟨he, hl, hg', ha', hn, hv⟩ := addTerm_spec hg ha (hp p (by simp))
    have tail : ∀ q ∈ ps, q.1 < inputs + r.1.length ∧ q.2 < inputs + r.1.length := by
      intro q hq
      obtain ⟨h1, h2⟩ := hp q (by simp [hq])
      have hh : gs.length ≤ r.1.length := Extends_len he
      omega
    obtain ⟨he2, hl2, hg2, ha2, hn2, hv2⟩ := ih hg' ha' tail
    refine ⟨Extends_trans he he2, ?_, hg2, ha2, hn2.trans hn, ?_⟩
    · change (emitDNF inputs r.1 r.2 ps).1.length = _
      change r.1.length = _ at hl
      rw [hl2, hl, List.length_cons]
      omega
    · intro x hx
      change wireVal x (emitDNF inputs r.1 r.2 ps).1 (emitDNF inputs r.1 r.2 ps).2 = _
      rw [hv2 x hx, hv x hx]
      have hm : ps.any (fun q => wireVal x r.1 q.1 && wireVal x r.1 q.2) =
        ps.any (fun q => wireVal x gs q.1 && wireVal x gs q.2) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true]
        constructor <;> rintro ⟨q, hq, hvq⟩ <;> refine ⟨q, hq, ?_⟩
        · obtain ⟨h1, h2⟩ := hp q (by simp [hq])
          rw [wireVal_extends he (by rwa [hx]), wireVal_extends he (by rwa [hx])] at hvq
          exact hvq
        · obtain ⟨h1, h2⟩ := hp q (by simp [hq])
          rw [wireVal_extends he (by rwa [hx]), wireVal_extends he (by rwa [hx])]
          exact hvq
      rw [hm]
      simp [List.any_cons, Bool.or_assoc]

def emitBatch (inputs : Nat) (gs : List Gate) (seed : Nat) : List (List (Nat × Nat)) → List Gate × List Nat
  | [] => (gs, [])
  | p :: ps =>
    let h := emitDNF inputs gs seed p
    let t := emitBatch inputs h.1 seed ps
    (t.1, h.2 :: t.2)

set_option maxHeartbeats 1000000 in
theorem emitBatch_spec {inputs : Nat} {gs : List Gate} {seed : Nat} (groups : List (List (Nat × Nat)))
    (hg : GoodGates inputs gs) (hs : seed < inputs + gs.length)
    (hp : ∀ qs ∈ groups, ∀ q ∈ qs, q.1 < inputs + gs.length ∧ q.2 < inputs + gs.length) :
    let r := emitBatch inputs gs seed groups
    Extends gs r.1 ∧ r.1.length = gs.length + 2 * (groups.map List.length).sum ∧
    GoodGates inputs r.1 ∧ r.2.length = groups.length ∧
    (∀ i ∈ r.2, i < inputs + r.1.length) ∧ notCount ⟨r.1, 0⟩ = notCount ⟨gs, 0⟩ ∧
    ∀ x : List Bool, x.length = inputs → r.2.map (wireVal x r.1) = groups.map (fun qs =>
      wireVal x gs seed || qs.any (fun q => wireVal x gs q.1 && wireVal x gs q.2)) := by
  induction groups generalizing gs with
  | nil => simp [emitBatch, Extends_refl, hg]
  | cons p ps ih =>
    let h := emitDNF inputs gs seed p
    obtain ⟨he, hl, hg1, hw, hn, hv⟩ := emitDNF_spec p hg hs (hp p (by simp))
    have hL : gs.length ≤ h.1.length := Extends_len he
    have hs' : seed < inputs + h.1.length := by omega
    have hps : ∀ qs ∈ ps, ∀ q ∈ qs, q.1 < inputs + h.1.length ∧ q.2 < inputs + h.1.length := by
      intro qs hqs q hq
      obtain ⟨h1, h2⟩ := hp qs (by simp [hqs]) q hq
      omega
    let t := emitBatch inputs h.1 seed ps
    obtain ⟨he2, hl2, hg2, hlen, hw2, hn2, hv2⟩ := ih hg1 hs' hps
    have hl₂ : h.1.length ≤ t.1.length := Extends_len he2
    refine ⟨Extends_trans he he2, ?_, hg2, by simpa only [emitBatch, List.length_cons] using congrArg Nat.succ hlen, ?_, hn2.trans hn, ?_⟩
    · change t.1.length = _
      change t.1.length = _ at hl2
      change h.1.length = _ at hl
      rw [hl2, hl, List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_assoc]
    · intro i hi
      change i ∈ h.2 :: t.2 at hi
      rcases List.mem_cons.mp hi with hi | hi
      · change h.2 < inputs + h.1.length at hw
        change i < inputs + t.1.length
        omega
      · exact hw2 i hi
    · intro x hx
      change (h.2 :: t.2).map (wireVal x t.1) = _
      simp only [List.map_cons]
      rw [wireVal_extends he2 (by rwa [hx]), hv x hx, hv2 x hx]
      congr 1
      apply List.map_congr_left
      intro qs hqs
      rw [wireVal_extends he (by rwa [hx])]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      constructor <;> rintro ⟨q, hq, hvq⟩ <;> refine ⟨q, hq, ?_⟩
      · obtain ⟨h1, h2⟩ := hp qs (by simp [hqs]) q hq
        rw [wireVal_extends he (by rwa [hx]), wireVal_extends he (by rwa [hx])] at hvq
        exact hvq
      · obtain ⟨h1, h2⟩ := hp qs (by simp [hqs]) q hq
        rw [wireVal_extends he (by rwa [hx]), wireVal_extends he (by rwa [hx])]
        exact hvq

end LocalClb118Tail

open PEqualNP PEqualNP.CircuitLowerBounds PEqualNP.NotBracket
open FacetA3

namespace LocalClb118Select

open LocalClb118Rails in
theorem emit {I m k : Nat} (gs : List Gate) (hg : Legal I gs)
    (b : (Fin I → Bool) → Fin m → Bool)
    (pos neg : Fin k → Nat)
    (hp : ∀ j, pos j < I+gs.length) (hn : ∀ j, neg j < I+gs.length)
    (hvp : ∀ raw j, wire gs raw (pos j) = (weight (b raw)).testBit j.val)
    (hvn : ∀ raw j, wire gs raw (neg j) = !((weight (b raw)).testBit j.val))
    (hm : m < 2^k) :
    ∃ (Q : List Gate) (sel : Fin (m+1) → Nat), Prefix gs Q ∧ Legal I Q ∧
      Q.length ≤ gs.length + (m+1)*(k+1) ∧ notCount (circ Q) = notCount (circ gs) ∧
      (∀ r, sel r < I+Q.length) ∧ ∀ raw r, wire Q raw (sel r) = decide (r.val = weight (b raw)) := by
  let chooseTap (r : Fin (m+1)) (j : Fin k) := if r.val.testBit j.val then pos j else neg j
  let row (r : Fin (m+1)) := List.ofFn (chooseTap r)
  obtain ⟨Q, sel, he, hQ, hsize, hnot, ht, hv⟩ := folds true gs hg row (k+1)
    (by intro r; simp [row]) (by
      intro r a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      unfold chooseTap
      split
      · exact hp j
      · exact hn j)
  refine ⟨Q, sel, he, hQ, hsize, hnot, ht, ?_⟩
  intro raw r
  have hsel (i : Fin k) : wire gs raw (chooseTap r i) = true ↔
      r.val.testBit i.val = (weight (b raw)).testBit i.val := by
    unfold chooseTap
    cases r.val.testBit i.val
    · simp only [Bool.false_eq_true, ↓reduceIte, hvn]
      cases (weight (b raw)).testBit i.val <;> decide
    · simp only [↓reduceIte, hvp]
      exact eq_comm
  have hwt : weight (b raw) ≤ m := by
    unfold weight
    calc _ ≤ ∑ _j : Fin m, (1 : Nat) := Finset.sum_le_sum (fun j _ => by cases b raw j <;> decide)
         _ = m := by simp
  have hl : (∀ i : Fin k, r.val.testBit i.val = (weight (b raw)).testBit i.val) ↔
      r.val = weight (b raw) := FacetACore.finite_weight_digits (by have := r.isLt; omega) (by omega)
  rw [hv, Bool.eq_iff_iff]
  simpa only [EvalFold, ↓reduceIte, row, List.all_map, List.all_eq_true, List.mem_ofFn,
    forall_exists_index, forall_apply_eq_imp_iff, Function.comp_apply, id_eq, decide_eq_true_eq, hsel] using hl

end LocalClb118Select

open PEqualNP PEqualNP.CircuitLowerBounds PEqualNP.NotBracket

namespace LocalClb118Negatives

open FacetA3 LocalClb118Tail LocalClb118Rails

theorem emit {I m : Nat} (P : List Gate) (hg : Legal I P)
    (b : (Fin I → Bool) → Fin m → Bool)
    (f : Nat) (hf : f < I+P.length) (hfv : ∀ raw : Fin I → Bool, wire P raw f = false)
    (sel : Fin (m+1) → Nat) (leave : Fin m → Fin (m+1) → Nat)
    (hs : ∀ r, sel r < I+P.length) (hl : ∀ i r, leave i r < I+P.length)
    (hsv : ∀ raw r, wire P raw (sel r) = decide (r.val = weight (b raw)))
    (hlv : ∀ raw i r, wire P raw (leave i r) = decide (r.val ≤ omitted (b raw) i)) :
    ∃ (Q : List Gate) (out : Fin m → Nat), Prefix P Q ∧ Legal I Q ∧
      Q.length = P.length + 2*m*(m+1) ∧ notCount (circ Q) = notCount (circ P) ∧
      (∀ i, out i < I+Q.length) ∧ ∀ raw i, wire Q raw (out i) = !(b raw i) := by
  let groups : List (List (Nat × Nat)) := List.ofFn fun i : Fin m =>
    List.ofFn fun r : Fin (m+1) => (sel r, leave i r)
  have hgroups : ∀ qs ∈ groups, ∀ q ∈ qs, q.1 < I+P.length ∧ q.2 < I+P.length := by
    intro qs hqs q hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hqs
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
    exact ⟨hs j, hl i j⟩
  let z := emitBatch I P f groups
  obtain ⟨hpre, hsiz, hleg, hout, ht, hnot, hv⟩ := emitBatch_spec groups hg hf hgroups
  change z.2.length = groups.length at hout
  change z.1.length = P.length + 2 * (groups.map List.length).sum at hsiz
  have outlen : z.2.length = m := by simpa [groups] using hout
  let out (i : Fin m) := z.2[i.val]'(by rw [outlen]; exact i.isLt)
  refine ⟨z.1, out, hpre, hleg, ?_, hnot, (fun i => ht _ (List.getElem_mem _)), ?_⟩
  · simpa [groups, List.map_ofFn, List.sum_ofFn, ← Nat.mul_assoc] using hsiz
  · intro raw i
    have h := congrArg (fun l : List Bool => l[i.val]?) (hv (List.ofFn raw) (by simp))
    have hbi : i.val < z.2.length := by rw [outlen]; exact i.isLt
    have hb2 : i.val < groups.length := by simpa [groups] using i.isLt
    have hv' : wire z.1 raw (out i) = (wire P raw f ||
        (List.ofFn fun r : Fin (m+1) => (sel r, leave i r)).any
           (fun q => wire P raw q.1 && wire P raw q.2)) := by
      change ((z.2.map (wire z.1 raw))[i.val]?) =
        ((groups.map fun qs => wire P raw f || qs.any (fun q => wire P raw q.1 && wire P raw q.2))[i.val]?) at h
      simp only [List.getElem?_map, List.getElem?_eq_getElem hbi,
        List.getElem?_eq_getElem hb2, Option.map_some, Option.some.injEq] at h
      simpa only [groups, List.getElem_ofFn, Fin.eta, out] using h
    rw [hv', hfv, Bool.false_or]
    have hm : (List.ofFn fun r : Fin (m+1) => (sel r, leave i r)).any
      (fun q => wire P raw q.1 && wire P raw q.2) =
      (List.finRange (m+1)).any (fun r => wire P raw (sel r) && wire P raw (leave i r)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_ofFn, List.mem_finRange, true_and]
      constructor
      · rintro ⟨_, ⟨r, rfl⟩, h⟩
        exact ⟨r,h⟩
      · rintro ⟨r,h⟩
        exact ⟨_, ⟨r,rfl⟩, h⟩
    rw [hm]
    exact negative_rail_spec (b raw) i (fun r => wire P raw (sel r))
      (fun r => wire P raw (leave i r)) (hsv raw) (hlv raw i)

end LocalClb118Negatives

open PEqualNP PEqualNP.CircuitLowerBounds PEqualNP.NotBracket

namespace LocalClb118Prefix

open FacetA3 LocalClb118Rails

def LeaveEmitter : Prop := ∀ (I m : Nat) (P : List Gate) (ins : Fin m → Nat),
  Legal I P → (∀ i, ins i < I+P.length) →
  ∃ (Q : List Gate) (leave : Fin m → Nat → Nat), Prefix P Q ∧ Legal I Q ∧
    notCount (circ Q) = notCount (circ P) ∧ Q.length ≤ P.length + m*(2+m*(m+1)) ∧
    (∀ i j, leave i j < I+Q.length) ∧
    ∀ (raw : Fin I → Bool) i j,
      wire Q raw (leave i j) = decide (j ≤ omitted (fun r => wire P raw (ins r)) i)

set_option maxHeartbeats 1600000 in
theorem complemented (emitLeave : LeaveEmitter) {I m : Nat} (hm : 0 < m) (ins : Fin m → Fin I) :
    ∃ (Q : List Gate) (tt ff : Nat) (neg : Fin m → Nat), Legal I Q ∧
      notCount (circ Q) ≤ Nat.clog 2 (m+1) ∧ Q.length ≤ 32*(m+1)^3 ∧
      tt < I+Q.length ∧ ff < I+Q.length ∧ (∀ i, neg i < I+Q.length) ∧
      ∀ raw : Fin I → Bool, wire Q raw tt = true ∧ wire Q raw ff = false ∧
        ∀ i, wire Q raw (neg i) = !(raw (ins i)) := by
  let k := Nat.clog 2 (m+1)
  have hk : m < 2^k := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (le_refl k)
  have legal0 : Legal I [] := FacetA1.GoodGates_nil I
  let b (raw : Fin I → Bool) (i : Fin m) := raw (ins i)
  obtain ⟨D, pos, neg, _, hD, hDsize, hDnot, hpos, hneg, hposv, hnegv⟩ :=
    FacetA3Integrated.weightEmitter I m k true [] legal0 (fun i => (ins i).val)
      (fun i => by simpa using (ins i).isLt) hk
  simp only [List.length_nil, Nat.zero_add] at hDsize
  have hDn : notCount (circ D) ≤ k := by simpa [notCount] using hDnot
  have hDpw (raw : Fin I → Bool) (j : Fin k) :
      wire D raw (pos j) = (weight (b raw)).testBit j.val := by
    simpa only [weight, b, raw_wire] using hposv raw j
  have hDnw (raw : Fin I → Bool) (j : Fin k) :
      wire D raw (neg j) = !((weight (b raw)).testBit j.val) := by
    simpa only [weight, b, raw_wire] using hnegv rfl raw j
  obtain ⟨S, sel, _, hS, hSsize, hSnot, hSb, hSv⟩ :=
    LocalClb118Select.emit D hD b pos neg hpos (hneg rfl) hDpw hDnw hk
  obtain ⟨L, leave, hSL, hL, hLnot, hLsize, hLb, hLv⟩ := emitLeave I m S (fun i => (ins i).val) hS
    (fun i => (ins i).isLt.trans_le (Nat.le_add_right I S.length))

  let a := FacetA1.addFalse I L
  let t := FacetA1.addTrue I a.1
  obtain ⟨hLa, haLen, ha, haB, hav⟩ := FacetA1.addFalse_spec hL
  obtain ⟨hat, htLen, ht, htB, htv⟩ := FacetA1.addTrue_spec ha
  have hLt : Prefix L t.1 := FacetA1.Extends_trans hLa hat
  have hSt : Prefix S t.1 := prefix_trans hSL hLt
  have hfa : a.2 < I+t.1.length := haB.trans_le (Nat.add_le_add_left (prefix_length hat) I)
  have hfav (raw : Fin I → Bool) : wire t.1 raw a.2 = false := by
    rw [wire_prefix hat raw haB]
    exact hav (List.ofFn raw) (by simp)
  obtain ⟨Q, out, hTQ, hQ, hQsize, hQnot, ho, hov⟩ :=
    LocalClb118Negatives.emit t.1 ht b a.2 hfa hfav sel (fun i j => leave i j.val)
      (fun r => (hSb r).trans_le (Nat.add_le_add_left (prefix_length hSt) I))
      (fun i r => (hLb i r.val).trans_le (Nat.add_le_add_left (prefix_length hLt) I))
      (fun raw r => (wire_prefix hSt raw (hSb r)).trans (hSv raw r))
      (fun raw i r => by
        rw [wire_prefix hLt raw (hLb i r.val), hLv]
        simp only [b, raw_wire])
  refine ⟨Q, t.2, a.2, out, hQ, ?_, ?_, ?_, ?_, ho, ?_⟩
  · have htNot : notCount (circ t.1) = notCount (circ L) := by
      simp [a, t, FacetA1.addFalse, FacetA1.addTrue, notCount, List.filter_append]
    rw [hQnot, htNot, hLnot, hSnot]
    exact hDn
  · have hp : 2^k ≤ 2*m := FacetACore.clog_two_pow_le m hm
    have hkm : k ≤ m := FacetACore.clog_le_self m
    have hsM : (m+1)*(k+1) ≤ (m+1)*(m+1) := Nat.mul_le_mul_left _ (by omega)
    have ha' : a.1.length = L.length+1 := haLen
    have ht' : t.1.length = a.1.length+1 := htLen
    have sz : Q.length ≤ 2+2*m^2+5*m+(m+1)*(m+1)+m*(2+m*(m+1))+2+2*m*(m+1) := by
      omega
    apply sz.trans
    ring_nf
    omega
  · exact htB.trans_le (Nat.add_le_add_left (prefix_length hTQ) I)
  · exact hfa.trans_le (Nat.add_le_add_left (prefix_length hTQ) I)
  · intro raw
    refine ⟨?_, (wire_prefix hTQ raw hfa).trans (hfav raw), hov raw⟩
    rw [wire_prefix hTQ raw htB]
    exact htv (List.ofFn raw) (by simp)

end LocalClb118Prefix

namespace LocalClb118UpperAssembly

def Low : Prop := ∀ (n w : Nat) (hn : 0 < n), w ≠ 0 →
  Nat.clog 2 (n*2^min n (w+1)+1) < n →
    FacetA3.Result n w hn (Nat.clog 2 (n*2^min n (w+1)+1))

set_option maxHeartbeats 1000000 in
theorem upper_of_low (proof : Low) : LocalClb118Upper := by
  intro n w hn
  dsimp only
  by_cases hc : w = 0 ∨ n ≤ Nat.clog 2 (n*2^min n (w+1)+1)
  · exact FacetA3Integrated.upperCases n w hn hc
  · obtain ⟨hw, hcap⟩ := not_or.mp hc
    have hl := Nat.lt_of_not_ge hcap
    rw [if_neg hw, min_eq_right hl.le]
    exact proof n w hn hw hl

end LocalClb118UpperAssembly

open PEqualNP CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover NotBracket

namespace FacetA4

abbrev Result (n w : Nat) (hn : 0 < n) (budget : Nat) : Prop :=
  let I := n * 2^(w+1)
  let E := n * 2^min n (w+1)
  ∃ (C : Circuit) (out : Fin (n+1) → Nat), FanInTwo C ∧ ReadsBack I C ∧
    (C.output = out 0 ∧ (∀ j, out j < I+C.size) ∧ ∀ raw j,
      (C.wires (List.ofFn raw)).getD (out j) false =
        (FacetACore.total n w hn raw).testBit j.val) ∧
    notCount C ≤ budget ∧ C.size ≤ 4096*(n+E+1)^4

private abbrev value {I : Nat} (P : List Gate) (raw : Fin I → Bool) (a : Nat) : Bool :=
  ((⟨P, 0⟩ : Circuit).wires (List.ofFn raw)).getD a false

def ComplementedPrefix (n w : Nat) (hn : 0 < n) : Prop :=
  let I := n*2^(w+1)
  let J := 2^min n (w+1)
  let E := n*J
  let k := Nat.clog 2 (E+1)
  ∃ (P : List Gate) (tt ff : Nat) (neg : (Fin n × Fin J) → Nat),
    FanInTwo ⟨P,0⟩ ∧ ReadsBack I ⟨P,0⟩ ∧ notCount ⟨P,0⟩ ≤ k ∧
    P.length ≤ 32*(E+1)^3 ∧ tt < I+P.length ∧ ff < I+P.length ∧
    (∀ s, neg s < I+P.length) ∧
    (∀ raw : Fin I → Bool, value P raw tt = true) ∧
    (∀ raw : Fin I → Bool, value P raw ff = false) ∧
    ∀ (raw : Fin I → Bool) s, value P raw (neg s) = !(raw (FacetACore.effectiveAddress hn s))

private theorem raw_getD (P : List Gate) (xs : List Bool) (i : Nat) (hi : i < xs.length) :
    ((⟨P,0⟩ : Circuit).wires xs).getD i false = xs.getD i false := by
  induction P generalizing xs with
  | nil => rfl
  | cons gate P ih =>
    let ys := xs ++ [gate.op.eval (gate.inputs.map (fun j => xs.getD j false))]
    change ((⟨P,0⟩ : Circuit).wires ys).getD i false = _
    rw [ih ys (by simp [ys]; omega)]
    exact List.getD_append _ _ _ _ hi

private theorem getD_ofFn {m : Nat} (x : Fin m → Bool) (i : Fin m) :
    (List.ofFn x).getD i.val false = x i := by
  have hi : i.val < (List.ofFn x).length := by simp
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem_ofFn,
    Option.getD_some, Fin.eta]

private noncomputable abbrev simulateInput {n w : Nat} (hn : 0 < n) (raw : Fin (n*2^(w+1)) → Bool)
    (j : Fin (n*2^(w+1)+2*n)) : Bool :=
  (FacetACore.inputMap hn j).elim id (fun s => raw (FacetACore.effectiveAddress hn s))

private theorem size_bound (n E : Nat) :
    32*(E+1)^3 + 2*(16*(n+1)^2*E^2+2) ≤ 4096*(n+E+1)^4 := by
  let X := n+E+1
  change _ ≤ 4096*X^4
  have hX : 1 ≤ X := by dsimp [X]; omega
  have h1 : 1 ≤ X^4 := one_le_pow₀ hX
  have h3 : (E+1)^3 ≤ X^4 :=
    (Nat.pow_le_pow_left (show E+1 ≤ X by dsimp [X]; omega) 3).trans
      (pow_le_pow_right₀ hX (by decide : 3 ≤ 4))
  have h4 : (n+1)^2*E^2 ≤ X^4 := calc
    _ = ((n+1)*E)^2 := by ring
    _ ≤ (X*X)^2 := Nat.pow_le_pow_left
      (Nat.mul_le_mul (by dsimp [X]; omega) (by dsimp [X]; omega)) 2
    _ = _ := by ring
  calc
    _ = 32*(E+1)^3 + 32*((n+1)^2*E^2) + 4 := by ring
    _ ≤ _ := by omega

theorem atClog (n w : Nat) (hn : 0 < n) (hprefix : ComplementedPrefix n w hn) :
    Result n w hn (Nat.clog 2 (n*2^min n (w+1)+1)) := by
  let I := n*2^(w+1)
  obtain ⟨P, tt, ff, neg, hp, hrp, hnot, hsize, htt, hff, hneg, ht, hf, hm⟩ := hprefix
  let pos (s : Fin n × Fin (2^min n (w+1))) := (FacetACore.effectiveAddress (w := w) hn s).val
  have hpos (s : Fin n × Fin (2^min n (w+1))) : pos s < I+P.length :=
    (FacetACore.effectiveAddress (w := w) hn s).isLt.trans_le (Nat.le_add_right I _)
  have hpv (raw : Fin I → Bool) (s : Fin n × Fin (2^min n (w+1))) :
      value P raw (pos s) = raw (FacetACore.effectiveAddress hn s) := by
    let a := FacetACore.effectiveAddress (w := w) hn s
    change value P raw a.val = raw a
    exact (raw_getD P (List.ofFn raw) a.val (by rw [List.length_ofFn]; exact a.isLt)).trans
      (getD_ofFn raw a)
  let rails (j : Fin (I+2*n)) : Nat × Nat :=
    (FacetACore.inputMap hn j).elim (fun b => if b then (tt,ff) else (ff,tt)) (fun s => (pos s,neg s))
  have hb (j : Fin (I+2*n)) : (rails j).1 < I+P.length ∧ (rails j).2 < I+P.length := by
    unfold rails
    cases FacetACore.inputMap hn j with
    | inl b =>
      cases b
      · exact ⟨hff, htt⟩
      · exact ⟨htt, hff⟩
    | inr s => exact ⟨hpos s, hneg s⟩
  have hv (raw : Fin I → Bool) (j : Fin (I+2*n)) :
      value P raw (rails j).1 = simulateInput hn raw j ∧
      value P raw (rails j).2 = !(simulateInput hn raw j) := by
    have h := LocalClb118Rails.map_input_rails hn ⟨P,0⟩ tt ff pos neg ht hf hpv hm raw j
    rw [FacetACore.simulatedInput_map, getD_ofFn] at h
    exact h
  obtain ⟨S, out, hs, hrs, hss, _, hout, hsval⟩ := FacetACore.import_bridge n w hn
  obtain ⟨Q, both, hbasis, hreads, hsame, htail, hboth, hval⟩ :=
    FacetA2.compile S P (fun raw : Fin I → Bool => raw) (simulateInput hn) rails hs hrs hp hrp hb hv
  let src (j : Fin (n+1)) : Fin (I+2*n+S.size) := ⟨out j, hout j⟩
  let taps (j : Fin (n+1)) : Nat := (both (src j)).1
  refine ⟨⟨P++Q, taps 0⟩, taps, hbasis, hreads, ⟨rfl, fun j => (hboth (src j)).1, ?_⟩,
    hsame.trans_le hnot, ?_⟩
  · intro raw j
    refine (hval raw (src j)).1.trans ?_
    change (S.wires (List.ofFn (simulateInput hn raw))).getD (out j) false = _
    rw [← FacetACore.simulatedInput_map]
    exact hsval raw j
  · change (P++Q).length ≤ _
    rw [List.length_append]
    exact (Nat.add_le_add hsize (htail.trans (Nat.mul_le_mul_left 2 hss))).trans (size_bound _ _)

theorem lowCap (n w : Nat) (hn : 0 < n) (hw : w ≠ 0)
    (hk : Nat.clog 2 (n*2^min n (w+1)+1) ≤ n) (hprefix : ComplementedPrefix n w hn) :
    Result n w hn (if w = 0 then Nat.clog 2 (n+1) else min n (Nat.clog 2 (n*2^min n (w+1)+1))) := by
  rw [ite_eq_right hw, min_eq_right hk]
  exact atClog n w hn hprefix

end FacetA4

namespace LocalClb118Leave
open PEqualNP PEqualNP.CircuitLowerBounds FacetA1
open scoped BigOperators

private def kept {m : Nat} (i : Fin m) : List (Fin m) :=
  (List.finRange m).filter fun r => decide (r ≠ i)

private def omitted {m : Nat} (ins : Fin m → Nat) (i : Fin m) : List Nat :=
  (kept i).map ins

private theorem omitted_le {m : Nat} (ins : Fin m → Nat) (i : Fin m) :
    (omitted ins i).length ≤ m := by
  simpa [omitted, kept] using
    (List.length_filter_le (fun r : Fin m => decide (r ≠ i)) (List.finRange m))

private theorem omitted_bound {m B : Nat} {ins : Fin m → Nat}
    (h : ∀ i, ins i < B) (i : Fin m) : ∀ a ∈ omitted ins i, a < B := by
  intro a ha
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
  exact h r

private theorem weight_eq_sum_map (x : List Bool) (P : List Gate) (as : List Nat) :
    weight x P as = (as.map fun a => (wireVal x P a).toNat).sum := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [weight, ih, Nat.add_comm]

private theorem weight_omitted {m : Nat} (x : List Bool) (P : List Gate)
    (ins : Fin m → Nat) (i : Fin m) :
    weight x P (omitted ins i) =
      ∑ r ∈ Finset.univ.erase i, (wireVal x P (ins r)).toNat := by
  have hn : (kept i).Nodup := (List.nodup_finRange m).filter _
  have hs : (kept i).toFinset = Finset.univ.erase i := by
    ext r
    simp [kept]
  rw [weight_eq_sum_map, omitted, List.map_map, ← List.sum_toFinset _ hn, hs]
  rfl

private def rows {m : Nat} (I : Nat) (P : List Gate) (ins : Fin m → Nat) :
    List (Fin m) → List Gate × (Fin m → Nat → Nat)
  | [] => (P, fun _ _ => 0)
  | i :: is =>
    let p := rows I P ins is
    let r := hamming I p.1 (omitted ins i)
    (r.1, fun k => if k = i then r.2 else p.2 k)

private theorem rows_spec {I m : Nat} {P : List Gate} {ins : Fin m → Nat}
    (hg : GoodGates I P) (hi : ∀ i, ins i < I + P.length) (is : List (Fin m)) :
    let q := rows I P ins is
    Extends P q.1 ∧ GoodGates I q.1 ∧ negs q.1 = negs P ∧
      q.1.length ≤ P.length + is.length * (2 + m * (m + 1)) ∧
      ∀ i ∈ is, RowSpec I q.1 (q.2 i)
        (fun x => ∑ r ∈ Finset.univ.erase i, (wireVal x P (ins r)).toNat) := by
  induction is with
  | nil => exact ⟨Extends_refl P, hg, rfl, by simp [rows], by simp⟩
  | cons i is ih =>
    let p := rows I P ins is
    let r := hamming I p.1 (omitted ins i)
    obtain ⟨ep, gp, np, lp, sp⟩ := ih
    have hp : P.length ≤ p.1.length := Extends_len ep
    have hb := omitted_bound hi i
    have hbp : ∀ a ∈ omitted ins i, a < I + p.1.length := by
      intro a ha
      have := hb a ha
      omega
    obtain ⟨er, lr, nr, gr, sr⟩ := hamming_spec (omitted ins i) gp hbp
    change Extends P r.1 ∧ GoodGates I r.1 ∧ negs r.1 = negs P ∧
      r.1.length ≤ P.length + (i :: is).length * (2 + m * (m + 1)) ∧ _
    refine ⟨Extends_trans ep er, gr, nr.trans np, ?_, ?_⟩
    · have ha := omitted_le ins i
      have hm : (omitted ins i).length * ((omitted ins i).length + 1) ≤ m * (m + 1) :=
        Nat.mul_le_mul ha (Nat.succ_le_succ ha)
      change r.1.length = p.1.length + 2 + (omitted ins i).length * ((omitted ins i).length + 1) at lr
      change p.1.length ≤ P.length + is.length * (2 + m * (m + 1)) at lp
      rw [lr, List.length_cons, Nat.succ_mul]
      omega
    · intro k hk
      change RowSpec I r.1 (if k = i then r.2 else p.2 k)
        (fun x => ∑ t ∈ Finset.univ.erase k, (wireVal x P (ins t)).toNat)
      by_cases hki : k = i
      · subst k
        rw [ite_eq_left rfl]
        refine ⟨sr.1, fun x hx j => ?_⟩
        rw [sr.2 x hx j]
        change decide (j ≤ weight x p.1 (omitted ins i)) = _
        rw [weight_ext x _ ep (by simpa [hx] using hb), weight_omitted]
      · rw [ite_eq_right hki]
        have hrow := sp k ((List.mem_cons.mp hk).resolve_left hki)
        have he := Extends_len er
        refine ⟨fun j => ?_, fun x hx j => ?_⟩
        · have hv : p.2 k j < I + p.1.length := hrow.1 j
          change p.1.length ≤ r.1.length at he
          omega
        · rw [wireVal_extends er (by simpa [hx] using hrow.1 j)]
          exact hrow.2 x hx j

def appendLeaveOneOut (I m : Nat) (P : List Gate) (ins : Fin m → Nat) :
    List Gate × (Fin m → Nat → Nat) :=
  rows I P ins (List.finRange m)

theorem appendLeaveOneOut_spec (I m : Nat) (P : List Gate) (ins : Fin m → Nat)
    (hg : GoodGates I P) (hi : ∀ i, ins i < I + P.length) :
    let q := appendLeaveOneOut I m P ins
    Extends P q.1 ∧ GoodGates I q.1 ∧ negs q.1 = negs P ∧
      q.1.length ≤ P.length + m * (2 + m * (m + 1)) ∧
      (∀ i j, q.2 i j < I + q.1.length) ∧
      (∀ (x : List Bool), x.length = I → ∀ i j,
        wireVal x q.1 (q.2 i j) =
          decide (j ≤ ∑ r ∈ Finset.univ.erase i, (wireVal x P (ins r)).toNat)) := by
  obtain ⟨e, g, n, l, s⟩ := rows_spec hg hi (List.finRange m)
  exact ⟨e, g, n, by simpa [appendLeaveOneOut] using l, fun i j => (s i (List.mem_finRange i)).1 j,
    fun x hx i j => (s i (List.mem_finRange i)).2 x hx j⟩

theorem leaveOneOut (I m : Nat) (P : List Gate) (ins : Fin m → Nat)
    (hg : GoodGates I P) (hi : ∀ i, ins i < I + P.length) :
    ∃ (Q : List Gate) (u : Fin m → Nat → Nat),
      Extends P Q ∧ GoodGates I Q ∧ negs Q = negs P ∧
      Q.length ≤ P.length + m * (2 + m * (m + 1)) ∧
      (∀ i j, u i j < I + Q.length) ∧
      (∀ (x : List Bool), x.length = I → ∀ i j,
        wireVal x Q (u i j) =
          decide (j ≤ ∑ r ∈ Finset.univ.erase i, (wireVal x P (ins r)).toNat)) :=
  ⟨(appendLeaveOneOut I m P ins).1, (appendLeaveOneOut I m P ins).2,
    appendLeaveOneOut_spec I m P ins hg hi⟩

end LocalClb118Leave

open PEqualNP PEqualNP.CircuitLowerBounds

namespace LocalClb118Complete

private theorem leaveEmitter : LocalClb118Prefix.LeaveEmitter := by
  intro I m P ins hlegal hb
  obtain ⟨Q, u, hp, hQ, hn, hs, hu, hsem⟩ := LocalClb118Leave.leaveOneOut I m P ins hlegal hb
  exact ⟨Q, u, hp, hQ, hn, hs, hu, fun raw i j => hsem (List.ofFn raw) (by simp) i j⟩

private theorem complementedPrefix (n w : Nat) (hn : 0 < n) : FacetA4.ComplementedPrefix n w hn := by
  let J := 2^min n (w+1)
  let E := n*J
  let e : (Fin n × Fin J) ≃ Fin E := finProdFinEquiv
  let ins (i : Fin E) := FacetACore.effectiveAddress (w := w) hn (e.symm i)
  have he : 0 < E := Nat.mul_pos hn (Nat.two_pow_pos _)
  obtain ⟨P, tt, ff, neg, ⟨hb, hr⟩, hk, hsize, ht, hf, hneg, hsem⟩ :=
    LocalClb118Prefix.complemented leaveEmitter he ins
  refine ⟨P, tt, ff, (fun s => neg (e s)), hb, hr, hk, hsize, ht, hf, (fun s => hneg (e s)),
    (fun raw => (hsem raw).1), (fun raw => (hsem raw).2.1), ?_⟩
  intro raw s
  simpa only [ins, Equiv.symm_apply_apply] using (hsem raw).2.2 (e s)

theorem completeUpper : LocalClb118Upper :=
  LocalClb118UpperAssembly.upper_of_low (fun n w hn _ _ => FacetA4.atClog n w hn (complementedPrefix n w hn))

end LocalClb118Complete

end PEqualNP.Outside.L_clb_118_aux

theorem PEqualNP.Outside.L_clb_118 : (∀ (n w : Nat) (hn : 0 < n),
  let P := 2^(w+1)
  let J := 2^(min n (w+1))
  let E := n*J
  let I := n*P
  let loc := fun k : Nat => (⟨k % n, Nat.mod_lt _ hn⟩ : Fin n)
  let total := fun (raw : Fin I → Bool) =>
    ((Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ i : Fin n,
      let pat := ∑ j : Fin (w+1), if x (loc (i.val+j.val)) then 2^j.val else 0
      (List.ofFn raw).getD (i.val*P+pat) false = true)).card
  let U := min n (Nat.clog 2 (E+1))
  let price := if w = 0 then Nat.clog 2 (n+1) else U
  let inv := PEqualNP.NotBracket.notCount
  let basis := PEqualNP.MetaComplexity.FanInTwo
  let parity := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    ∀ raw : Fin I → Bool, C.eval (List.ofFn raw) = (total raw).testBit 0
  let digits := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (out : Fin (n+1) → Nat) =>
    C.output = out 0 ∧ (∀ pos, out pos < I+C.size) ∧ ∀ (raw : Fin I → Bool) (digit : Fin (n+1)),
      (C.wires (List.ofFn raw)).getD (out digit) false = (total raw).testBit digit.val
  (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (out : Fin (n+1) → Nat),
      basis C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack I C ∧ digits C out ∧
      inv C ≤ price ∧ C.size ≤ 4096*(n+E+1)^4) ∧
    (∀ C, basis C → parity C →
      (0 < w → U ≤ inv C+8) ∧ (n ≤ w+1 → n ≤ inv C) ∧ (w=0 → 1 ≤ inv C)) ∧
    (w=0 → (∃ C, basis C ∧ parity C ∧ inv C = 1) ∧
      ∀ C out, basis C → digits C out → price ≤ inv C)) :=
  PEqualNP.Outside.L_clb_118_aux.localClb118Assemble PEqualNP.Outside.L_clb_118_aux.LocalClb118Complete.completeUpper

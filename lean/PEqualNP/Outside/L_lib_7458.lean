import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7458

open PEqualNP.UniformTemplate

private def T0 : List Rule :=
  [Rule.prev 50, Rule.prev 51, Rule.prev 52, Rule.prev 56, Rule.eq 1 2, Rule.eq 2 3, Rule.lt 2 1, Rule.E 1 2, Rule.E 3 2, Rule.and 5 1, Rule.ex 1 10, Rule.not 1, Rule.not 11, Rule.and 7 13, Rule.ex 2 14, Rule.not 15, Rule.and 12 16, Rule.and 5 17, Rule.ex 1 18, Rule.and 19 8, Rule.ex 2 20, Rule.and 5 21, Rule.ex 1 22, Rule.and 6 2, Rule.ex 2 24, Rule.and 6 3, Rule.ex 2 26, Rule.and 27 9, Rule.ex 3 28, Rule.and 23 29, Rule.and 21 5, Rule.or 2 31, Rule.or 32 30, Rule.and 25 9, Rule.ex 3 34, Rule.and 23 35, Rule.and 21 23, Rule.and 37 8, Rule.or 3 38, Rule.or 39 36, Rule.not 2, Rule.and 33 41, Rule.not 3, Rule.and 40 43, Rule.or 42 44, Rule.ex 2 45, Rule.ex 1 46, Rule.not 47, Rule.and 17 48, Rule.or 1 49, Rule.and 33 47, Rule.and 40 47, Rule.and 5 40, Rule.ex 2 53, Rule.ex 1 54, Rule.or 4 55, Rule.not 56]

private lemma dig_lt (n t a : Nat) (hn : 1 ≤ n) : dig n t a < n := by
  unfold dig
  exact Nat.mod_lt _ (by omega)

private def mkTuple (n d1 d2 d3 : Nat) : Nat := d1 + d2 * n + d3 * (n * n)

private lemma mkTuple_lt {n d1 d2 d3 : Nat} (h1 : d1 < n) (h2 : d2 < n) (h3 : d3 < n) :
    mkTuple n d1 d2 d3 < n ^ 3 := by
  unfold mkTuple
  have hpow : n ^ 3 = n * (n * n) := by ring
  rw [hpow]
  have h12 : d1 + d2 * n < n * n := by
    have : (d2 + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    nlinarith
  have : (d3 + 1) * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right (n * n) (by omega)
  nlinarith

private lemma dig1_mkTuple {n d1 d2 d3 : Nat} (h1 : d1 < n) :
    dig n (mkTuple n d1 d2 d3) 1 = d1 := by
  unfold dig mkTuple
  simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one]
  have heq : d1 + d2 * n + d3 * (n * n) = d1 + n * (d2 + d3 * n) := by ring
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]

private lemma dig2_mkTuple {n d1 d2 d3 : Nat} (h1 : d1 < n) (h2 : d2 < n) :
    dig n (mkTuple n d1 d2 d3) 2 = d2 := by
  unfold dig mkTuple
  have hn : 0 < n := by omega
  simp only [show 2 - 1 = 1 from rfl, Nat.pow_one]
  have heq : d1 + d2 * n + d3 * (n * n) = d1 + n * (d2 + d3 * n) := by ring
  rw [heq, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h1, Nat.zero_add]
  rw [show d2 + d3 * n = d2 + n * d3 by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]

private lemma dig3_mkTuple {n d1 d2 d3 : Nat} (h1 : d1 < n) (h2 : d2 < n) (h3 : d3 < n) :
    dig n (mkTuple n d1 d2 d3) 3 = d3 := by
  unfold dig mkTuple
  have hn : 0 < n := by omega
  have hnn : 0 < n * n := Nat.mul_pos hn hn
  simp only [show 3 - 1 = 2 from rfl, Nat.pow_two]
  have h12 : d1 + d2 * n < n * n := by
    have : (d2 + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    nlinarith
  have heq : d1 + d2 * n + d3 * (n * n) = (d1 + d2 * n) + (n * n) * d3 := by ring
  rw [heq, Nat.add_mul_div_left _ _ hnn, Nat.div_eq_of_lt h12, Nat.zero_add, Nat.mod_eq_of_lt h3]

private lemma tuple_decomp {n t : Nat} (hn : 1 ≤ n) (ht : t < n ^ 3) :
    t = mkTuple n (dig n t 1) (dig n t 2) (dig n t 3) := by
  unfold mkTuple dig
  simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one, show 2 - 1 = 1 from rfl, Nat.pow_one,
    show 3 - 1 = 2 from rfl, Nat.pow_two]
  have hnn : t / (n * n) < n := by
    rw [Nat.div_lt_iff_lt_mul (by nlinarith)]
    have : n ^ 3 = n * (n * n) := by ring
    omega
  rw [Nat.mod_eq_of_lt hnn]
  have h1 := Nat.div_add_mod t n
  have h2 := Nat.div_add_mod (t / n) n
  have hdiv : (t / n) / n = t / (n * n) := Nat.div_div_eq_div_mul t n n
  rw [hdiv] at h2
  nlinarith

private lemma setDig1_eq {n t v : Nat} (hn : 1 ≤ n) (ht : t < n ^ 3) :
    setDig n t 1 v = mkTuple n v (dig n t 2) (dig n t 3) := by
  unfold setDig
  have hd := tuple_decomp hn ht
  unfold mkTuple at hd ⊢
  simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one]
  omega

private lemma setDig2_eq {n t v : Nat} (hn : 1 ≤ n) (ht : t < n ^ 3) :
    setDig n t 2 v = mkTuple n (dig n t 1) v (dig n t 3) := by
  unfold setDig
  have hd := tuple_decomp hn ht
  unfold mkTuple at hd ⊢
  simp only [show 2 - 1 = 1 from rfl, Nat.pow_one]
  omega

private lemma setDig3_eq {n t v : Nat} (hn : 1 ≤ n) (ht : t < n ^ 3) :
    setDig n t 3 v = mkTuple n (dig n t 1) (dig n t 2) v := by
  unfold setDig
  have hd := tuple_decomp hn ht
  unfold mkTuple at hd ⊢
  simp only [show 3 - 1 = 2 from rfl, Nat.pow_two]
  omega

private lemma testBit_one_shiftLeft (a t : Nat) :
    Nat.testBit (1 <<< a) t = decide (a = t) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

private lemma testBit_foldl_mask (l : List Nat) (p : Nat → Bool) (init t : Nat) :
    Nat.testBit (l.foldl (fun acc x => if p x then acc ||| (1 <<< x) else acc) init) t =
      (Nat.testBit init t || l.any (fun x => p x && decide (x = t))) := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.any_cons]
    by_cases h : p a = true
    · simp only [h, ↓reduceIte, Bool.true_and]
      rw [ih (init ||| (1 <<< a)), Nat.testBit_or, testBit_one_shiftLeft, Bool.or_assoc]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_or]
      exact ih init

private lemma testBit_maskOf (N : Nat) (p : Nat → Bool) {t : Nat} (ht : t < N) :
    Nat.testBit (maskOf N p) t = p t := by
  unfold maskOf
  rw [testBit_foldl_mask, Nat.zero_testBit, Bool.false_or]
  cases hp : p t with
  | true =>
    rw [List.any_eq_true]
    exact ⟨t, List.mem_range.mpr ht, by simp [hp]⟩
  | false =>
    rw [Bool.eq_false_iff]
    intro h
    rw [List.any_eq_true] at h
    rcases h with ⟨x, _, hx⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    rw [hx.2] at hx
    rw [hp] at hx
    exact Bool.false_ne_true hx.1

private lemma maskOf_false (N : Nat) (p : Nat → Bool) (hp : ∀ t < N, p t = false) :
    maskOf N p = 0 := by
  unfold maskOf
  suffices ∀ (l : List Nat), (∀ x ∈ l, p x = false) →
      l.foldl (fun acc x => if p x then acc ||| (1 <<< x) else acc) 0 = 0 by
    exact this (List.range N) (fun x hx => hp x (List.mem_range.mp hx))
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    simp only [List.foldl_cons, h a (by simp), Bool.false_eq_true, ↓reduceIte]
    exact ih (fun x hx => h x (by simp [hx]))

private lemma testBit_two_pow_sub_one (N t : Nat) (ht : t < N) :
    Nat.testBit (2 ^ N - 1) t = true := by
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true ht

private lemma testBit_not_mask (N w t : Nat) (ht : t < N) :
    Nat.testBit ((2 ^ N - 1) ^^^ w) t = !Nat.testBit w t := by
  rw [Nat.testBit_xor, testBit_two_pow_sub_one N t ht, Bool.true_xor]

private lemma any_congr_mem {l : List Nat} {f g : Nat → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

private lemma testBit_ex1 {n w t : Nat} (hn : 1 ≤ n) (ht : t < n ^ 3)
    (P : Nat → Nat → Nat → Bool)
    (hw : ∀ s < n ^ 3, Nat.testBit w s = P (dig n s 1) (dig n s 2) (dig n s 3)) :
    Nat.testBit (maskOf (n ^ 3) fun s => (List.range n).any fun v => Nat.testBit w (setDig n s 1 v)) t =
      (List.range n).any fun v => P v (dig n t 2) (dig n t 3) := by
  rw [testBit_maskOf (n ^ 3) _ ht]
  refine any_congr_mem fun v hv => ?_
  have hvlt : v < n := List.mem_range.mp hv
  rw [setDig1_eq hn ht]
  have hlt := mkTuple_lt hvlt (dig_lt n t 2 hn) (dig_lt n t 3 hn)
  rw [hw _ hlt, dig1_mkTuple hvlt, dig2_mkTuple hvlt (dig_lt n t 2 hn),
    dig3_mkTuple hvlt (dig_lt n t 2 hn) (dig_lt n t 3 hn)]

private lemma testBit_ex2 {n w t : Nat} (hn : 1 ≤ n) (ht : t < n ^ 3)
    (P : Nat → Nat → Nat → Bool)
    (hw : ∀ s < n ^ 3, Nat.testBit w s = P (dig n s 1) (dig n s 2) (dig n s 3)) :
    Nat.testBit (maskOf (n ^ 3) fun s => (List.range n).any fun v => Nat.testBit w (setDig n s 2 v)) t =
      (List.range n).any fun v => P (dig n t 1) v (dig n t 3) := by
  rw [testBit_maskOf (n ^ 3) _ ht]
  refine any_congr_mem fun v hv => ?_
  have hvlt : v < n := List.mem_range.mp hv
  rw [setDig2_eq hn ht]
  have hlt := mkTuple_lt (dig_lt n t 1 hn) hvlt (dig_lt n t 3 hn)
  rw [hw _ hlt, dig1_mkTuple (dig_lt n t 1 hn), dig2_mkTuple (dig_lt n t 1 hn) hvlt,
    dig3_mkTuple (dig_lt n t 1 hn) hvlt (dig_lt n t 3 hn)]

private lemma testBit_ex3 {n w t : Nat} (hn : 1 ≤ n) (ht : t < n ^ 3)
    (P : Nat → Nat → Nat → Bool)
    (hw : ∀ s < n ^ 3, Nat.testBit w s = P (dig n s 1) (dig n s 2) (dig n s 3)) :
    Nat.testBit (maskOf (n ^ 3) fun s => (List.range n).any fun v => Nat.testBit w (setDig n s 3 v)) t =
      (List.range n).any fun v => P (dig n t 1) (dig n t 2) v := by
  rw [testBit_maskOf (n ^ 3) _ ht]
  refine any_congr_mem fun v hv => ?_
  have hvlt : v < n := List.mem_range.mp hv
  rw [setDig3_eq hn ht]
  have hlt := mkTuple_lt (dig_lt n t 1 hn) (dig_lt n t 2 hn) hvlt
  rw [hw _ hlt, dig1_mkTuple (dig_lt n t 1 hn), dig2_mkTuple (dig_lt n t 1 hn) (dig_lt n t 2 hn),
    dig3_mkTuple (dig_lt n t 1 hn) (dig_lt n t 2 hn) hvlt]

private lemma any_eq_self {n y : Nat} (hy : y < n) (f : Nat → Bool) :
    ((List.range n).any fun x => (x == y) && f x) = f y := by
  cases hf : f y with
  | true =>
    rw [List.any_eq_true]
    exact ⟨y, List.mem_range.mpr hy, by simp [hf]⟩
  | false =>
    rw [Bool.eq_false_iff]
    intro h
    rw [List.any_eq_true] at h
    rcases h with ⟨x, _, hx⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    rw [hx.1, hf] at hx
    exact Bool.false_ne_true hx.2

private def Inv (n m : Nat) (c : Nat → Nat) (s : List Nat) : Prop :=
  ∃ (V : Nat → Bool) (S O : Nat → Nat → Bool),
    (∀ t < n ^ 3, Nat.testBit (getRel s 50) t = V (dig n t 1)) ∧
    (∀ t < n ^ 3, Nat.testBit (getRel s 51) t = S (dig n t 1) (dig n t 2)) ∧
    (∀ t < n ^ 3, Nat.testBit (getRel s 52) t = O (dig n t 1) (dig n t 2)) ∧
    (∀ x y, x < n → y < n → S x y = true →
      ∃ v < n, V v = false ∧ (∀ u < v, V u = true) ∧
        adj m x v = true ∧ adj m y v = true ∧ c x = c y) ∧
    (∀ x y, x < n → y < n → O x y = true →
      ∃ v < n, V v = false ∧ (∀ u < v, V u = true) ∧
        adj m x v = true ∧ adj m y v = true ∧ c x ≠ c y) ∧
    getRel s 56 = 0

private lemma min_unique (V : Nat → Bool) {v1 v2 : Nat}
    (h1 : V v1 = false ∧ ∀ u < v1, V u = true)
    (h2 : V v2 = false ∧ ∀ u < v2, V u = true) : v1 = v2 := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := h2.2 v1 hlt
    rw [h1.1] at this
    exact Bool.false_ne_true this
  · have := h1.2 v2 hgt
    rw [h2.1] at this
    exact Bool.false_ne_true this

private lemma foldl_step {n m : Nat} {prv cur : List Nat} {rl : Rule} {rls : List Rule} {x : Nat}
    (hx : evalRule n 3 m prv cur rl = x) :
    (rl :: rls).foldl (fun c r => c ++ [evalRule n 3 m prv c r]) cur =
      rls.foldl (fun c r => c ++ [evalRule n 3 m prv c r]) (cur ++ [x]) := by
  rw [List.foldl_cons, hx]

private lemma round_step (n m : Nat) (hn : 1 ≤ n) (c : Nat → Nat)
    (hc3 : ∀ u, c u < 3)
    (hcol : ∀ u < n, ∀ v < n, adj m u v = true → c u ≠ c v)
    (prv : List Nat) (hinv : Inv n m c prv) :
    Inv n m c (UniformTemplate.round n 3 m T0 prv) ∧
      getRel (UniformTemplate.round n 3 m T0 prv) 57 = 2 ^ (n ^ 3) - 1 := by
  rcases hinv with ⟨V, S, O, hV, hS, hO, hS_ok, hO_ok, hdead⟩
  obtain ⟨v1, hv1⟩ : ∃ x : Nat, x = getRel prv 50 := ⟨_, rfl⟩
  obtain ⟨v2, hv2⟩ : ∃ x : Nat, x = getRel prv 51 := ⟨_, rfl⟩
  obtain ⟨v3, hv3⟩ : ∃ x : Nat, x = getRel prv 52 := ⟨_, rfl⟩
  obtain ⟨v4, hv4⟩ : ∃ x : Nat, x = getRel prv 56 := ⟨_, rfl⟩
  obtain ⟨v5, hv5⟩ : ∃ x : Nat, x = maskOf (n ^ 3) fun t => dig n t 1 == dig n t 2 := ⟨_, rfl⟩
  obtain ⟨v6, hv6⟩ : ∃ x : Nat, x = maskOf (n ^ 3) fun t => dig n t 2 == dig n t 3 := ⟨_, rfl⟩
  obtain ⟨v7, hv7⟩ : ∃ x : Nat, x = maskOf (n ^ 3) fun t => decide (dig n t 2 < dig n t 1) := ⟨_, rfl⟩
  obtain ⟨v8, hv8⟩ : ∃ x : Nat, x = maskOf (n ^ 3) fun t => adj m (dig n t 1) (dig n t 2) := ⟨_, rfl⟩
  obtain ⟨v9, hv9⟩ : ∃ x : Nat, x = maskOf (n ^ 3) fun t => adj m (dig n t 3) (dig n t 2) := ⟨_, rfl⟩
  obtain ⟨v10, hv10⟩ : ∃ x : Nat, x = v5 &&& v1 := ⟨_, rfl⟩
  obtain ⟨v11, hv11⟩ : ∃ x : Nat, x = maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit v10 (setDig n t 1 v) := ⟨_, rfl⟩
  obtain ⟨v12, hv12⟩ : ∃ x : Nat, x = (2 ^ (n ^ 3) - 1) ^^^ v1 := ⟨_, rfl⟩
  obtain ⟨v13, hv13⟩ : ∃ x : Nat, x = (2 ^ (n ^ 3) - 1) ^^^ v11 := ⟨_, rfl⟩
  obtain ⟨v14, hv14⟩ : ∃ x : Nat, x = v7 &&& v13 := ⟨_, rfl⟩
  obtain ⟨v15, hv15⟩ : ∃ x : Nat, x = maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit v14 (setDig n t 2 v) := ⟨_, rfl⟩
  obtain ⟨v16, hv16⟩ : ∃ x : Nat, x = (2 ^ (n ^ 3) - 1) ^^^ v15 := ⟨_, rfl⟩
  obtain ⟨v17, hv17⟩ : ∃ x : Nat, x = v12 &&& v16 := ⟨_, rfl⟩
  obtain ⟨v18, hv18⟩ : ∃ x : Nat, x = v5 &&& v17 := ⟨_, rfl⟩
  obtain ⟨v19, hv19⟩ : ∃ x : Nat, x = maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit v18 (setDig n t 1 v) := ⟨_, rfl⟩
  obtain ⟨v20, hv20⟩ : ∃ x : Nat, x = v19 &&& v8 := ⟨_, rfl⟩
  obtain ⟨v21, hv21⟩ : ∃ x : Nat, x = maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit v20 (setDig n t 2 v) := ⟨_, rfl⟩
  obtain ⟨v22, hv22⟩ : ∃ x : Nat, x = v5 &&& v21 := ⟨_, rfl⟩
  obtain ⟨v23, hv23⟩ : ∃ x : Nat, x = maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit v22 (setDig n t 1 v) := ⟨_, rfl⟩
  obtain ⟨v24, hv24⟩ : ∃ x : Nat, x = v6 &&& v2 := ⟨_, rfl⟩
  obtain ⟨v25, hv25⟩ : ∃ x : Nat, x = maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit v24 (setDig n t 2 v) := ⟨_, rfl⟩
  obtain ⟨v26, hv26⟩ : ∃ x : Nat, x = v6 &&& v3 := ⟨_, rfl⟩
  obtain ⟨v27, hv27⟩ : ∃ x : Nat, x = maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit v26 (setDig n t 2 v) := ⟨_, rfl⟩
  obtain ⟨v28, hv28⟩ : ∃ x : Nat, x = v27 &&& v9 := ⟨_, rfl⟩
  obtain ⟨v29, hv29⟩ : ∃ x : Nat, x = maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit v28 (setDig n t 3 v) := ⟨_, rfl⟩
  obtain ⟨v30, hv30⟩ : ∃ x : Nat, x = v23 &&& v29 := ⟨_, rfl⟩
  obtain ⟨v31, hv31⟩ : ∃ x : Nat, x = v21 &&& v5 := ⟨_, rfl⟩
  obtain ⟨v32, hv32⟩ : ∃ x : Nat, x = v2 ||| v31 := ⟨_, rfl⟩
  obtain ⟨v33, hv33⟩ : ∃ x : Nat, x = v32 ||| v30 := ⟨_, rfl⟩
  obtain ⟨v34, hv34⟩ : ∃ x : Nat, x = v25 &&& v9 := ⟨_, rfl⟩
  obtain ⟨v35, hv35⟩ : ∃ x : Nat, x = maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit v34 (setDig n t 3 v) := ⟨_, rfl⟩
  obtain ⟨v36, hv36⟩ : ∃ x : Nat, x = v23 &&& v35 := ⟨_, rfl⟩
  obtain ⟨v37, hv37⟩ : ∃ x : Nat, x = v21 &&& v23 := ⟨_, rfl⟩
  obtain ⟨v38, hv38⟩ : ∃ x : Nat, x = v37 &&& v8 := ⟨_, rfl⟩
  obtain ⟨v39, hv39⟩ : ∃ x : Nat, x = v3 ||| v38 := ⟨_, rfl⟩
  obtain ⟨v40, hv40⟩ : ∃ x : Nat, x = v39 ||| v36 := ⟨_, rfl⟩
  obtain ⟨v41, hv41⟩ : ∃ x : Nat, x = (2 ^ (n ^ 3) - 1) ^^^ v2 := ⟨_, rfl⟩
  obtain ⟨v42, hv42⟩ : ∃ x : Nat, x = v33 &&& v41 := ⟨_, rfl⟩
  obtain ⟨v43, hv43⟩ : ∃ x : Nat, x = (2 ^ (n ^ 3) - 1) ^^^ v3 := ⟨_, rfl⟩
  obtain ⟨v44, hv44⟩ : ∃ x : Nat, x = v40 &&& v43 := ⟨_, rfl⟩
  obtain ⟨v45, hv45⟩ : ∃ x : Nat, x = v42 ||| v44 := ⟨_, rfl⟩
  obtain ⟨v46, hv46⟩ : ∃ x : Nat, x = maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit v45 (setDig n t 2 v) := ⟨_, rfl⟩
  obtain ⟨v47, hv47⟩ : ∃ x : Nat, x = maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit v46 (setDig n t 1 v) := ⟨_, rfl⟩
  obtain ⟨v48, hv48⟩ : ∃ x : Nat, x = (2 ^ (n ^ 3) - 1) ^^^ v47 := ⟨_, rfl⟩
  obtain ⟨v49, hv49⟩ : ∃ x : Nat, x = v17 &&& v48 := ⟨_, rfl⟩
  obtain ⟨v50, hv50⟩ : ∃ x : Nat, x = v1 ||| v49 := ⟨_, rfl⟩
  obtain ⟨v51, hv51⟩ : ∃ x : Nat, x = v33 &&& v47 := ⟨_, rfl⟩
  obtain ⟨v52, hv52⟩ : ∃ x : Nat, x = v40 &&& v47 := ⟨_, rfl⟩
  obtain ⟨v53, hv53⟩ : ∃ x : Nat, x = v5 &&& v40 := ⟨_, rfl⟩
  obtain ⟨v54, hv54⟩ : ∃ x : Nat, x = maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit v53 (setDig n t 2 v) := ⟨_, rfl⟩
  obtain ⟨v55, hv55⟩ : ∃ x : Nat, x = maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit v54 (setDig n t 1 v) := ⟨_, rfl⟩
  obtain ⟨v56, hv56⟩ : ∃ x : Nat, x = v4 ||| v55 := ⟨_, rfl⟩
  obtain ⟨v57, hv57⟩ : ∃ x : Nat, x = (2 ^ (n ^ 3) - 1) ^^^ v56 := ⟨_, rfl⟩
  have hround : UniformTemplate.round n 3 m T0 prv =
      [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20,
       v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38, v39, v40,
       v41, v42, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53, v54, v55, v56, v57] := by
    unfold UniformTemplate.round T0
    rw [foldl_step (x := v1) (by exact hv1.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v2) (by exact hv2.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v3) (by exact hv3.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v4) (by exact hv4.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v5) (by exact hv5.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v6) (by exact hv6.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v7) (by exact hv7.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v8) (by exact hv8.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v9) (by exact hv9.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v10) (by exact hv10.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v11) (by exact hv11.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v12) (by exact hv12.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v13) (by exact hv13.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v14) (by exact hv14.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v15) (by exact hv15.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v16) (by exact hv16.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v17) (by exact hv17.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v18) (by exact hv18.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v19) (by exact hv19.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v20) (by exact hv20.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v21) (by exact hv21.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v22) (by exact hv22.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v23) (by exact hv23.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v24) (by exact hv24.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v25) (by exact hv25.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v26) (by exact hv26.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v27) (by exact hv27.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v28) (by exact hv28.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v29) (by exact hv29.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v30) (by exact hv30.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v31) (by exact hv31.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v32) (by exact hv32.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v33) (by exact hv33.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v34) (by exact hv34.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v35) (by exact hv35.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v36) (by exact hv36.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v37) (by exact hv37.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v38) (by exact hv38.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v39) (by exact hv39.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v40) (by exact hv40.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v41) (by exact hv41.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v42) (by exact hv42.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v43) (by exact hv43.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v44) (by exact hv44.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v45) (by exact hv45.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v46) (by exact hv46.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v47) (by exact hv47.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v48) (by exact hv48.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v49) (by exact hv49.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v50) (by exact hv50.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v51) (by exact hv51.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v52) (by exact hv52.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v53) (by exact hv53.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v54) (by exact hv54.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v55) (by exact hv55.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v56) (by exact hv56.symm)]; dsimp only [List.nil_append, List.cons_append]
    rw [foldl_step (x := v57) (by exact hv57.symm)]; dsimp only [List.nil_append, List.cons_append]
    rfl
  have hg50 : getRel (UniformTemplate.round n 3 m T0 prv) 50 = v50 := by rw [hround]; rfl
  have hg51 : getRel (UniformTemplate.round n 3 m T0 prv) 51 = v51 := by rw [hround]; rfl
  have hg52 : getRel (UniformTemplate.round n 3 m T0 prv) 52 = v52 := by rw [hround]; rfl
  have hg56 : getRel (UniformTemplate.round n 3 m T0 prv) 56 = v56 := by rw [hround]; rfl
  have hg57 : getRel (UniformTemplate.round n 3 m T0 prv) 57 = v57 := by rw [hround]; rfl
  let P17 : Nat → Bool := fun x => !V x && !((List.range n).any fun y => decide (y < x) && !V y)
  let P21 : Nat → Bool := fun x => (List.range n).any fun y => P17 y && adj m x y
  let S' : Nat → Nat → Bool := fun x y =>
    (S x y || (P21 x && (x == y))) || (P21 y && (List.range n).any fun z => O x z && adj m z y)
  let O' : Nat → Nat → Bool := fun x y =>
    (O x y || ((P21 x && P21 y) && adj m x y)) || (P21 y && (List.range n).any fun z => S x z && adj m z y)
  let chg : Bool := (List.range n).any fun x => (List.range n).any fun y =>
    (S' x y && !S x y) || (O' x y && !O x y)
  have h10 : ∀ t < n ^ 3, Nat.testBit v10 t = ((dig n t 1 == dig n t 2) && V (dig n t 1)) := by
    intro t ht; simp only [hv10, hv5, hv1, Nat.testBit_and, testBit_maskOf (n ^ 3) _ ht, hV t ht]
  have h11 : ∀ t < n ^ 3, Nat.testBit v11 t = V (dig n t 2) := by
    intro t ht
    rw [hv11, testBit_ex1 hn ht (fun x y _ => (x == y) && V x) h10]
    exact any_eq_self (dig_lt n t 2 hn) V
  have h14 : ∀ t < n ^ 3, Nat.testBit v14 t = (decide (dig n t 2 < dig n t 1) && !V (dig n t 2)) := by
    intro t ht
    simp only [hv14, hv7, hv13, Nat.testBit_and, testBit_maskOf (n ^ 3) _ ht,
      testBit_not_mask (n ^ 3) _ _ ht, h11 t ht]
  have h15 : ∀ t < n ^ 3, Nat.testBit v15 t = (List.range n).any (fun y => decide (y < dig n t 1) && !V y) := by
    intro t ht
    rw [hv15]; exact testBit_ex2 hn ht (fun x y _ => decide (y < x) && !V y) h14
  have h17 : ∀ t < n ^ 3, Nat.testBit v17 t = P17 (dig n t 1) := by
    intro t ht
    simp only [hv17, hv12, hv16, hv1, P17, Nat.testBit_and, testBit_not_mask (n ^ 3) _ _ ht,
      hV t ht, h15 t ht]
  have h18 : ∀ t < n ^ 3, Nat.testBit v18 t = ((dig n t 1 == dig n t 2) && P17 (dig n t 1)) := by
    intro t ht; simp only [hv18, hv5, Nat.testBit_and, testBit_maskOf (n ^ 3) _ ht, h17 t ht]
  have h19 : ∀ t < n ^ 3, Nat.testBit v19 t = P17 (dig n t 2) := by
    intro t ht
    rw [hv19, testBit_ex1 hn ht (fun x y _ => (x == y) && P17 x) h18]
    exact any_eq_self (dig_lt n t 2 hn) P17
  have h20 : ∀ t < n ^ 3, Nat.testBit v20 t = (P17 (dig n t 2) && adj m (dig n t 1) (dig n t 2)) := by
    intro t ht; simp only [hv20, hv8, Nat.testBit_and, h19 t ht, testBit_maskOf (n ^ 3) _ ht]
  have h21 : ∀ t < n ^ 3, Nat.testBit v21 t = P21 (dig n t 1) := by
    intro t ht
    rw [hv21]; exact testBit_ex2 hn ht (fun x y _ => P17 y && adj m x y) h20
  have h22 : ∀ t < n ^ 3, Nat.testBit v22 t = ((dig n t 1 == dig n t 2) && P21 (dig n t 1)) := by
    intro t ht; simp only [hv22, hv5, Nat.testBit_and, testBit_maskOf (n ^ 3) _ ht, h21 t ht]
  have h23 : ∀ t < n ^ 3, Nat.testBit v23 t = P21 (dig n t 2) := by
    intro t ht
    rw [hv23, testBit_ex1 hn ht (fun x y _ => (x == y) && P21 x) h22]
    exact any_eq_self (dig_lt n t 2 hn) P21
  have h24 : ∀ t < n ^ 3, Nat.testBit v24 t = ((dig n t 2 == dig n t 3) && S (dig n t 1) (dig n t 2)) := by
    intro t ht; simp only [hv24, hv6, hv2, Nat.testBit_and, testBit_maskOf (n ^ 3) _ ht, hS t ht]
  have h25 : ∀ t < n ^ 3, Nat.testBit v25 t = S (dig n t 1) (dig n t 3) := by
    intro t ht
    rw [hv25, testBit_ex2 hn ht (fun x y z => (y == z) && S x y) h24]
    exact any_eq_self (dig_lt n t 3 hn) (S (dig n t 1))
  have h26 : ∀ t < n ^ 3, Nat.testBit v26 t = ((dig n t 2 == dig n t 3) && O (dig n t 1) (dig n t 2)) := by
    intro t ht; simp only [hv26, hv6, hv3, Nat.testBit_and, testBit_maskOf (n ^ 3) _ ht, hO t ht]
  have h27 : ∀ t < n ^ 3, Nat.testBit v27 t = O (dig n t 1) (dig n t 3) := by
    intro t ht
    rw [hv27, testBit_ex2 hn ht (fun x y z => (y == z) && O x y) h26]
    exact any_eq_self (dig_lt n t 3 hn) (O (dig n t 1))
  have h28 : ∀ t < n ^ 3, Nat.testBit v28 t = (O (dig n t 1) (dig n t 3) && adj m (dig n t 3) (dig n t 2)) := by
    intro t ht; simp only [hv28, hv9, Nat.testBit_and, h27 t ht, testBit_maskOf (n ^ 3) _ ht]
  have h29 : ∀ t < n ^ 3, Nat.testBit v29 t =
      (List.range n).any (fun z => O (dig n t 1) z && adj m z (dig n t 2)) := by
    intro t ht
    rw [hv29]; exact testBit_ex3 hn ht (fun x y z => O x z && adj m z y) h28
  have h33 : ∀ t < n ^ 3, Nat.testBit v33 t = S' (dig n t 1) (dig n t 2) := by
    intro t ht
    simp only [hv33, hv32, hv31, hv30, hv2, hv5, S', Nat.testBit_or, Nat.testBit_and,
      hS t ht, h21 t ht, h23 t ht, h29 t ht, testBit_maskOf (n ^ 3) _ ht]
  have h34 : ∀ t < n ^ 3, Nat.testBit v34 t = (S (dig n t 1) (dig n t 3) && adj m (dig n t 3) (dig n t 2)) := by
    intro t ht; simp only [hv34, hv9, Nat.testBit_and, h25 t ht, testBit_maskOf (n ^ 3) _ ht]
  have h35 : ∀ t < n ^ 3, Nat.testBit v35 t =
      (List.range n).any (fun z => S (dig n t 1) z && adj m z (dig n t 2)) := by
    intro t ht
    rw [hv35]; exact testBit_ex3 hn ht (fun x y z => S x z && adj m z y) h34
  have h40 : ∀ t < n ^ 3, Nat.testBit v40 t = O' (dig n t 1) (dig n t 2) := by
    intro t ht
    simp only [hv40, hv39, hv38, hv37, hv36, hv3, hv8, O', Nat.testBit_or, Nat.testBit_and,
      hO t ht, h21 t ht, h23 t ht, h35 t ht, testBit_maskOf (n ^ 3) _ ht]
  have h45 : ∀ t < n ^ 3, Nat.testBit v45 t =
      ((S' (dig n t 1) (dig n t 2) && !S (dig n t 1) (dig n t 2)) ||
       (O' (dig n t 1) (dig n t 2) && !O (dig n t 1) (dig n t 2))) := by
    intro t ht
    simp only [hv45, hv44, hv43, hv42, hv41, hv2, hv3, Nat.testBit_or, Nat.testBit_and,
      testBit_not_mask (n ^ 3) _ _ ht, h33 t ht, h40 t ht, hS t ht, hO t ht]
  have h46 : ∀ t < n ^ 3, Nat.testBit v46 t =
      (List.range n).any (fun y => (S' (dig n t 1) y && !S (dig n t 1) y) ||
        (O' (dig n t 1) y && !O (dig n t 1) y)) := by
    intro t ht
    rw [hv46]; exact testBit_ex2 hn ht (fun x y _ => (S' x y && !S x y) || (O' x y && !O x y)) h45
  have h47 : ∀ t < n ^ 3, Nat.testBit v47 t = chg := by
    intro t ht
    rw [hv47]; exact testBit_ex1 hn ht (fun x _ _ => (List.range n).any fun y =>
      (S' x y && !S x y) || (O' x y && !O x y)) h46
  have hP17 : ∀ v < n, P17 v = true → V v = false ∧ ∀ u < v, V u = true := by
    intro v hv hp
    simp only [P17, Bool.and_eq_true, Bool.not_eq_true'] at hp
    refine ⟨hp.1, fun u hu => ?_⟩
    by_contra hne
    have hVf : V u = false := Bool.eq_false_iff.mpr hne
    have hmem : u ∈ List.range n := List.mem_range.mpr (by omega)
    have hany : ((List.range n).any fun y => decide (y < v) && !V y) = true := by
      rw [List.any_eq_true]
      exact ⟨u, hmem, by simp [hu, hVf]⟩
    rw [hany] at hp
    exact Bool.noConfusion hp.2
  have hP21 : ∀ x, P21 x = true → ∃ v < n, V v = false ∧ (∀ u < v, V u = true) ∧ adj m x v = true := by
    intro x hx
    simp only [P21, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hx
    rcases hx with ⟨v, hv, hp, hadj⟩
    rcases hP17 v hv hp with ⟨hVv, hmin⟩
    exact ⟨v, hv, hVv, hmin, hadj⟩
  have hS'_ok : ∀ x y, x < n → y < n → S' x y = true →
      ∃ v < n, V v = false ∧ (∀ u < v, V u = true) ∧
        adj m x v = true ∧ adj m y v = true ∧ c x = c y := by
    intro x y hx hy hs
    simp only [S', Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
    rcases hs with (h1 | ⟨hp, hxy⟩) | ⟨hpy, hz⟩
    · exact hS_ok x y hx hy h1
    · rcases hP21 x hp with ⟨v, hv, hVv, hmin, hadj⟩
      subst hxy
      exact ⟨v, hv, hVv, hmin, hadj, hadj, rfl⟩
    · rcases hP21 y hpy with ⟨v, hv, hVv, hmin, hadjy⟩
      rw [List.any_eq_true] at hz
      rcases hz with ⟨z, hzmem, hOz⟩
      have hzlt : z < n := List.mem_range.mp hzmem
      simp only [Bool.and_eq_true] at hOz
      rcases hO_ok x z hx hzlt hOz.1 with ⟨v', hv', hVv', hmin', hadjx, hadjz, hcxz⟩
      have hveq : v' = v := min_unique V ⟨hVv', hmin'⟩ ⟨hVv, hmin⟩
      subst hveq
      have hxv : c x ≠ c v' := hcol x hx v' hv' hadjx
      have hyv : c y ≠ c v' := hcol y hy v' hv' hadjy
      have hzv : c z ≠ c v' := hcol z hzlt v' hv' hadjz
      have hzy : c z ≠ c y := hcol z hzlt y hy hOz.2
      have hcx3 := hc3 x
      have hcy3 := hc3 y
      have hcz3 := hc3 z
      have hcv3 := hc3 v'
      exact ⟨v', hv', hVv', hmin', hadjx, hadjy, by omega⟩
  have hO'_ok : ∀ x y, x < n → y < n → O' x y = true →
      ∃ v < n, V v = false ∧ (∀ u < v, V u = true) ∧
        adj m x v = true ∧ adj m y v = true ∧ c x ≠ c y := by
    intro x y hx hy ho
    simp only [O', Bool.or_eq_true, Bool.and_eq_true] at ho
    rcases ho with (h1 | ⟨⟨hpx, hpy⟩, hadjxy⟩) | ⟨hpy, hz⟩
    · exact hO_ok x y hx hy h1
    · rcases hP21 x hpx with ⟨v, hv, hVv, hmin, hadjx⟩
      rcases hP21 y hpy with ⟨v', hv', hVv', hmin', hadjy⟩
      have hveq : v' = v := min_unique V ⟨hVv', hmin'⟩ ⟨hVv, hmin⟩
      subst hveq
      exact ⟨v', hv', hVv', hmin', hadjx, hadjy, hcol x hx y hy hadjxy⟩
    · rcases hP21 y hpy with ⟨v, hv, hVv, hmin, hadjy⟩
      rw [List.any_eq_true] at hz
      rcases hz with ⟨z, hzmem, hSz⟩
      have hzlt : z < n := List.mem_range.mp hzmem
      simp only [Bool.and_eq_true] at hSz
      rcases hS_ok x z hx hzlt hSz.1 with ⟨v', hv', hVv', hmin', hadjx, _, hcxz⟩
      have hveq : v' = v := min_unique V ⟨hVv', hmin'⟩ ⟨hVv, hmin⟩
      subst hveq
      have hzy : c z ≠ c y := hcol z hzlt y hy hSz.2
      exact ⟨v', hv', hVv', hmin', hadjx, hadjy, by omega⟩
  have h53 : ∀ t < n ^ 3, Nat.testBit v53 t = false := by
    intro t ht
    simp only [hv53, hv5, Nat.testBit_and, testBit_maskOf (n ^ 3) _ ht, h40 t ht]
    cases heq : (dig n t 1 == dig n t 2) with
    | false => rfl
    | true =>
      have hxy : dig n t 1 = dig n t 2 := beq_iff_eq.mp heq
      cases ho : O' (dig n t 1) (dig n t 2) with
      | false => rfl
      | true =>
        rcases hO'_ok _ _ (dig_lt n t 1 hn) (dig_lt n t 2 hn) ho with ⟨_, _, _, _, _, _, hne⟩
        rw [hxy] at hne
        exact absurd rfl hne
  have hv54z : v54 = 0 := by
    rw [hv54]
    apply maskOf_false
    intro t ht
    rw [Bool.eq_false_iff]
    intro h
    rw [List.any_eq_true] at h
    rcases h with ⟨v, hv, hbit⟩
    have hvlt : v < n := List.mem_range.mp hv
    rw [setDig2_eq hn ht] at hbit
    have hlt := mkTuple_lt (dig_lt n t 1 hn) hvlt (dig_lt n t 3 hn)
    rw [h53 _ hlt] at hbit
    exact Bool.false_ne_true hbit
  have hv55z : v55 = 0 := by
    rw [hv55]
    apply maskOf_false
    intro t ht
    rw [Bool.eq_false_iff]
    intro h
    rw [List.any_eq_true] at h
    rcases h with ⟨v, hv, hbit⟩
    rw [hv54z, Nat.zero_testBit] at hbit
    exact Bool.false_ne_true hbit
  have hv56z : v56 = 0 := by
    simp only [hv56, hv4, hdead, hv55z, Nat.or_zero]
  have hv57z : v57 = 2 ^ (n ^ 3) - 1 := by
    simp only [hv57, hv56z, Nat.xor_zero]
  refine ⟨?_, ?_⟩
  · refine ⟨fun x => V x || (P17 x && !chg), fun x y => S' x y && chg, fun x y => O' x y && chg,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      rw [hg50]
      simp only [hv50, hv49, hv48, hv1, Nat.testBit_or, Nat.testBit_and,
        testBit_not_mask (n ^ 3) _ _ ht, hV t ht, h17 t ht, h47 t ht]
    · intro t ht
      rw [hg51]
      simp only [hv51, Nat.testBit_and, h33 t ht, h47 t ht]
    · intro t ht
      rw [hg52]
      simp only [hv52, Nat.testBit_and, h40 t ht, h47 t ht]
    · intro x y hx hy h
      cases hchg : chg with
      | false => simp [hchg] at h
      | true =>
        simp only [hchg, Bool.and_true] at h
        simp only [Bool.not_true, Bool.and_false, Bool.or_false]
        exact hS'_ok x y hx hy h
    · intro x y hx hy h
      cases hchg : chg with
      | false => simp [hchg] at h
      | true =>
        simp only [hchg, Bool.and_true] at h
        simp only [Bool.not_true, Bool.and_false, Bool.or_false]
        exact hO'_ok x y hx hy h
    · rw [hg56]; exact hv56z
  · rw [hg57]; exact hv57z

private lemma inv_init (n m : Nat) (c : Nat → Nat) :
    Inv n m c (T0.map fun _ => 0) := by
  have h50 : getRel (T0.map fun _ => 0) 50 = 0 := by decide
  have h51 : getRel (T0.map fun _ => 0) 51 = 0 := by decide
  have h52 : getRel (T0.map fun _ => 0) 52 = 0 := by decide
  have h56 : getRel (T0.map fun _ => 0) 56 = 0 := by decide
  refine ⟨fun _ => false, fun _ _ => false, fun _ _ => false, ?_, ?_, ?_, ?_, ?_, h56⟩
  · intro t _; rw [h50]; exact Nat.zero_testBit t
  · intro t _; rw [h51]; exact Nat.zero_testBit t
  · intro t _; rw [h52]; exact Nat.zero_testBit t
  · intro _ _ _ _ h; exact absurd h Bool.false_ne_true
  · intro _ _ _ _ h; exact absurd h Bool.false_ne_true

private lemma iter_succ_right (n r m : Nat) (rules : List Rule) (k : Nat) (s : List Nat) :
    iter n r m rules (k + 1) s = UniformTemplate.round n r m rules (iter n r m rules k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih (UniformTemplate.round n r m rules s)

private lemma iter_inv (n m : Nat) (hn : 1 ≤ n) (c : Nat → Nat)
    (hc3 : ∀ u, c u < 3)
    (hcol : ∀ u < n, ∀ v < n, adj m u v = true → c u ≠ c v) :
    ∀ k : Nat, Inv n m c (iter n 3 m T0 k (T0.map fun _ => 0)) := by
  intro k
  induction k with
  | zero => exact inv_init n m c
  | succ k ih =>
    rw [iter_succ_right]
    exact (round_step n m hn c hc3 hcol _ ih).1

private lemma answer_true_of_threeCol (n m : Nat) (hn : 1 ≤ n) (h3 : threeCol n m = true) :
    answer n 3 m T0 = true := by
  unfold threeCol at h3
  rw [List.any_eq_true] at h3
  rcases h3 with ⟨col, _, hvalid⟩
  let c : Nat → Nat := fun u => dig 3 col (u + 1)
  have hc3 : ∀ u, c u < 3 := fun u => dig_lt 3 col (u + 1) (by omega)
  have hcol : ∀ u < n, ∀ v < n, adj m u v = true → c u ≠ c v := by
    intro u hu v hv hadj
    rw [List.all_eq_true] at hvalid
    have h1 := hvalid u (List.mem_range.mpr hu)
    rw [List.all_eq_true] at h1
    have h2 := h1 v (List.mem_range.mpr hv)
    simp only [hadj, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h2
    exact h2
  unfold answer
  dsimp only
  have hlen : T0.length = 57 := rfl
  have hpos : 0 < 57 * n ^ 3 := by
    have : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n (by omega)
    omega
  rw [hlen]
  have hsplit : 57 * n ^ 3 = (57 * n ^ 3 - 1) + 1 := by omega
  rw [hsplit, iter_succ_right]
  have h57 := (round_step n m hn c hc3 hcol _ (iter_inv n m hn c hc3 hcol (57 * n ^ 3 - 1))).2
  rw [h57]
  simp

end PEqualNP.Outside.L_lib_7458

theorem PEqualNP.Outside.L_lib_7458 : (let T : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 50, PEqualNP.UniformTemplate.Rule.prev 51, PEqualNP.UniformTemplate.Rule.prev 52, PEqualNP.UniformTemplate.Rule.prev 56, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.E 3 2, PEqualNP.UniformTemplate.Rule.and 5 1, PEqualNP.UniformTemplate.Rule.ex 1 10, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 7 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.and 12 16, PEqualNP.UniformTemplate.Rule.and 5 17, PEqualNP.UniformTemplate.Rule.ex 1 18, PEqualNP.UniformTemplate.Rule.and 19 8, PEqualNP.UniformTemplate.Rule.ex 2 20, PEqualNP.UniformTemplate.Rule.and 5 21, PEqualNP.UniformTemplate.Rule.ex 1 22, PEqualNP.UniformTemplate.Rule.and 6 2, PEqualNP.UniformTemplate.Rule.ex 2 24, PEqualNP.UniformTemplate.Rule.and 6 3, PEqualNP.UniformTemplate.Rule.ex 2 26, PEqualNP.UniformTemplate.Rule.and 27 9, PEqualNP.UniformTemplate.Rule.ex 3 28, PEqualNP.UniformTemplate.Rule.and 23 29, PEqualNP.UniformTemplate.Rule.and 21 5, PEqualNP.UniformTemplate.Rule.or 2 31, PEqualNP.UniformTemplate.Rule.or 32 30, PEqualNP.UniformTemplate.Rule.and 25 9, PEqualNP.UniformTemplate.Rule.ex 3 34, PEqualNP.UniformTemplate.Rule.and 23 35, PEqualNP.UniformTemplate.Rule.and 21 23, PEqualNP.UniformTemplate.Rule.and 37 8, PEqualNP.UniformTemplate.Rule.or 3 38, PEqualNP.UniformTemplate.Rule.or 39 36, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.and 33 41, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 40 43, PEqualNP.UniformTemplate.Rule.or 42 44, PEqualNP.UniformTemplate.Rule.ex 2 45, PEqualNP.UniformTemplate.Rule.ex 1 46, PEqualNP.UniformTemplate.Rule.not 47, PEqualNP.UniformTemplate.Rule.and 17 48, PEqualNP.UniformTemplate.Rule.or 1 49, PEqualNP.UniformTemplate.Rule.and 33 47, PEqualNP.UniformTemplate.Rule.and 40 47, PEqualNP.UniformTemplate.Rule.and 5 40, PEqualNP.UniformTemplate.Rule.ex 2 53, PEqualNP.UniformTemplate.Rule.ex 1 54, PEqualNP.UniformTemplate.Rule.or 4 55, PEqualNP.UniformTemplate.Rule.not 56]
(PEqualNP.UniformTemplate.WellFormed 3 true T = true ∧
  ∀ n m : ℕ, 1 ≤ n →
    PEqualNP.UniformTemplate.threeCol n m = true →
    PEqualNP.UniformTemplate.answer n 3 m T = true)) := by
  exact ⟨by decide, fun n m hn h3 => PEqualNP.Outside.L_lib_7458.answer_true_of_threeCol n m hn h3⟩

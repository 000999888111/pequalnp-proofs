import Mathlib
import PEqualNP.Defs.UniformTemplate


namespace PEqualNP.Outside.L_lib_7451_aux

open PEqualNP.UniformTemplate

private theorem testBit_foldMask (p : ℕ → Bool) (t : ℕ) (l : List ℕ) (m : ℕ) :
    Nat.testBit (l.foldl (fun acc i => if p i then acc ||| (1 <<< i) else acc) m) t =
      (m.testBit t || l.any (fun i => decide (i = t) && p i)) := by
  induction l generalizing m with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldl_cons, ih, List.any_cons]
    by_cases hi : p i = true
    · simp [hi, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_assoc]
    · simp [hi]

theorem testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    Nat.testBit (maskOf N p) t = (decide (t < N) && p t) := by
  rw [maskOf, testBit_foldMask]
  apply Bool.eq_iff_iff.mpr
  simp

theorem testBit_maskOf_of_lt {N t : ℕ} (p : ℕ → Bool) (ht : t < N) :
    Nat.testBit (maskOf N p) t = p t := by
  simp [testBit_maskOf, ht]

def pack (n : ℕ) (x y z : Fin n) : ℕ :=
  (x : ℕ) + n * (y : ℕ) + n ^ 2 * (z : ℕ)

private theorem pack_nested (n : ℕ) (x y z : Fin n) :
    pack n x y z = (x : ℕ) + n * ((y : ℕ) + n * (z : ℕ)) := by
  unfold pack
  ring

private theorem digit_add_mul_lt {n d q b : ℕ} (hd : d < n) (hq : q < b) :
    d + n * q < n * b := by
  calc
    d + n * q < n * (q + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ n * b := Nat.mul_le_mul_left n hq

theorem pack_lt (n : ℕ) (x y z : Fin n) : pack n x y z < n ^ 3 := by
  rw [pack_nested, show n ^ 3 = n * (n * n) by ring]
  exact digit_add_mul_lt x.isLt (digit_add_mul_lt y.isLt z.isLt)

private theorem pack_div (n : ℕ) (x y z : Fin n) :
    pack n x y z / n = (y : ℕ) + n * (z : ℕ) := by
  rw [pack_nested, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt x.isLt),
    Nat.div_eq_of_lt x.isLt, Nat.zero_add]

@[simp] theorem dig_pack1 (n : ℕ) (x y z : Fin n) :
    dig n (pack n x y z) 1 = (x : ℕ) := by
  simp [dig, pack_nested, Nat.mod_eq_of_lt x.isLt]

@[simp] theorem dig_pack2 (n : ℕ) (x y z : Fin n) :
    dig n (pack n x y z) 2 = (y : ℕ) := by
  simp [dig, pack_div, Nat.mod_eq_of_lt y.isLt]

@[simp] theorem dig_pack3 (n : ℕ) (x y z : Fin n) :
    dig n (pack n x y z) 3 = (z : ℕ) := by
  have h : pack n x y z / n ^ 2 = (z : ℕ) := by
    rw [pow_two, ← Nat.div_div_eq_div_mul, pack_div,
      Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt y.isLt), Nat.div_eq_of_lt y.isLt, Nat.zero_add]
  simp [dig, h, Nat.mod_eq_of_lt z.isLt]

theorem dig_lt {n : ℕ} (hn : 0 < n) (t a : ℕ) : dig n t a < n :=
  Nat.mod_lt _ hn

theorem pack_unpack {n t : ℕ} (hn : 0 < n) (ht : t < n ^ 3) :
    pack n ⟨dig n t 1, dig_lt hn t 1⟩ ⟨dig n t 2, dig_lt hn t 2⟩
      ⟨dig n t 3, dig_lt hn t 3⟩ = t := by
  have hz : t / n ^ 2 < n :=
    (Nat.div_lt_iff_lt_mul (pow_pos hn 2)).2 (by simpa [pow_succ, Nat.mul_comm] using ht)
  simp only [pack, dig, show 1 - 1 = 0 by decide, show 2 - 1 = 1 by decide,
    show 3 - 1 = 2 by decide, pow_zero, pow_one, Nat.div_one]
  rw [Nat.mod_eq_of_lt hz, pow_two, ← Nat.div_div_eq_div_mul]
  calc
    t % n + n * (t / n % n) + n * n * (t / n / n) =
        t % n + n * (t / n % n + n * (t / n / n)) := by ring
    _ = t := by rw [Nat.mod_add_div, Nat.mod_add_div]

@[simp] theorem setDig_pack1 (n : ℕ) (x y z v : Fin n) :
    setDig n (pack n x y z) 1 v = pack n v y z := by
  rw [setDig, dig_pack1]
  simp only [show 1 - 1 = 0 by decide, pow_zero, Nat.mul_one, pack]
  omega

@[simp] theorem setDig_pack2 (n : ℕ) (x y z v : Fin n) :
    setDig n (pack n x y z) 2 v = pack n x v z := by
  rw [setDig, dig_pack2]
  simp only [show 2 - 1 = 1 by decide, pow_one,
    Nat.mul_comm (y : ℕ) n, Nat.mul_comm (v : ℕ) n, pack]
  omega

@[simp] theorem setDig_pack3 (n : ℕ) (x y z v : Fin n) :
    setDig n (pack n x y z) 3 v = pack n x y v := by
  rw [setDig, dig_pack3]
  simp only [show 3 - 1 = 2 by decide,
    Nat.mul_comm (z : ℕ) (n ^ 2), Nat.mul_comm (v : ℕ) (n ^ 2), pack,
    Nat.add_sub_cancel]

theorem setDig_lt {n t a v : ℕ} (hn : 0 < n) (ht : t < n ^ 3)
    (ha₁ : 1 ≤ a) (ha₃ : a ≤ 3) (hv : v < n) : setDig n t a v < n ^ 3 := by
  rw [← pack_unpack hn ht]
  let w : Fin n := ⟨v, hv⟩
  change setDig n _ a (w : ℕ) < n ^ 3
  interval_cases a <;> simp only [setDig_pack1, setDig_pack2, setDig_pack3] <;> exact pack_lt n _ _ _

theorem dig_setDig_same {n t a v : ℕ} (hn : 0 < n) (ht : t < n ^ 3)
    (ha₁ : 1 ≤ a) (ha₃ : a ≤ 3) (hv : v < n) : dig n (setDig n t a v) a = v := by
  rw [← pack_unpack hn ht]
  let w : Fin n := ⟨v, hv⟩
  change dig n (setDig n _ a (w : ℕ)) a = (w : ℕ)
  interval_cases a <;> simp only [setDig_pack1, setDig_pack2, setDig_pack3, dig_pack1, dig_pack2, dig_pack3]

theorem dig_setDig_other {n t a b v : ℕ} (hn : 0 < n) (ht : t < n ^ 3)
    (ha₁ : 1 ≤ a) (ha₃ : a ≤ 3) (hb₁ : 1 ≤ b) (hb₃ : b ≤ 3) (hab : a ≠ b)
    (hv : v < n) : dig n (setDig n t a v) b = dig n t b := by
  rw [← pack_unpack hn ht]
  let w : Fin n := ⟨v, hv⟩
  change dig n (setDig n _ a (w : ℕ)) b = _
  interval_cases a <;> interval_cases b <;>
    simp_all only [setDig_pack1, setDig_pack2, setDig_pack3, dig_pack1, dig_pack2, dig_pack3, ne_eq]

end PEqualNP.Outside.L_lib_7451_aux

namespace PEqualNP.Outside.L_lib_7451_aux
open UniformTemplate

abbrev grow (n r m : ℕ) (prv cur : List Nat) (rules : List Rule) : List Nat :=
  rules.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur

theorem grow_get (n r m : ℕ) (prv cur : List Nat) (rules : List Rule)
    (i : ℕ) (h : i < cur.length) : (grow n r m prv cur rules)[i]? = cur[i]? := by
  induction rules generalizing cur with
  | nil => rfl
  | cons rl rs ih =>
    change (grow n r m prv (cur ++ [evalRule n r m prv cur rl]) rs)[i]? = cur[i]?
    rw [ih _ (by simp; omega), List.getElem?_append_left h]

def Earlier (j : ℕ) : Rule → Prop
  | .and i k | .or i k => (1 ≤ i ∧ i ≤ j) ∧ (1 ≤ k ∧ k ≤ j)
  | .ex _ i | .not i => 1 ≤ i ∧ i ≤ j
  | _ => True

theorem eval_grow (n r m : ℕ) (prv cur : List Nat) (rules : List Rule)
    (rl : Rule) (h : Earlier cur.length rl) :
    evalRule n r m prv (grow n r m prv cur rules) rl = evalRule n r m prv cur rl := by
  have hget (i : ℕ) (hi : 1 ≤ i ∧ i ≤ cur.length) :
      getRel (grow n r m prv cur rules) i = getRel cur i := by
    simp only [getRel, List.getD_eq_getElem?_getD, grow_get n r m prv cur rules (i-1) (by omega)]
  cases rl <;> simp only [Earlier] at h <;> simp only [evalRule]
  · rw [hget _ h.1, hget _ h.2]
  · rw [hget _ h.1, hget _ h.2]
  · rw [hget _ h]
  · rw [hget _ h]

theorem grow_rule (n r m : ℕ) (prv cur : List Nat) (rules : List Rule)
    (j : ℕ) (rl : Rule) (h : rules[j]? = some rl) (he : Earlier (cur.length + j) rl) :
    (grow n r m prv cur rules)[cur.length + j]? =
      some (evalRule n r m prv (grow n r m prv cur rules) rl) := by
  induction rules generalizing cur j with
  | nil => simp at h
  | cons hd rs ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst hd
      let cur' := cur ++ [evalRule n r m prv cur rl]
      change (grow n r m prv cur' rs)[cur.length]? =
        some (evalRule n r m prv (grow n r m prv cur' rs) rl)
      have hp : cur.length < cur'.length := by simp [cur']
      rw [grow_get n r m prv cur' rs _ hp]
      have hcur : cur'[cur.length]? = some (evalRule n r m prv cur rl) := by
        simp [cur']
      rw [hcur]
      exact congrArg some (eval_grow n r m prv cur (rl :: rs) rl he).symm
    | succ j =>
      let cur' := cur ++ [evalRule n r m prv cur hd]
      have hj : cur'.length + j = cur.length + (j + 1) := by simp [cur']; omega
      change (grow n r m prv cur' rs)[cur.length + (j+1)]? = _
      rw [← hj]
      exact ih cur' j h (hj ▸ he)

theorem roundRule (n r m : ℕ) (rules : List Rule) (prv : List Nat) (j : ℕ) (rl : Rule)
    (h : rules[j]? = some rl) (he : Earlier j rl) :
    getRel (round n r m rules prv) (j+1) = evalRule n r m prv (round n r m rules prv) rl := by
  have hw := grow_rule n r m prv [] rules j rl h (by simpa using he)
  simp only [List.length_nil, Nat.zero_add] at hw
  simp only [getRel, Nat.add_sub_cancel, List.getD_eq_getElem?_getD]
  change ((grow n r m prv [] rules)[j]?).getD 0 = _
  rw [hw]
  rfl

def holds {n : ℕ} (l : List Nat) (i : ℕ) (x y z : Fin n) : Prop :=
  (getRel l i).testBit (pack n x y z) = true

theorem round_prev (n m : ℕ) (rules : List Rule) (prv : List Nat) (j i : ℕ)
    (h : rules[j]? = some (.prev i)) (x y z : Fin n) :
    holds (round n 3 m rules prv) (j+1) x y z ↔ holds prv i x y z := by
  simp only [holds, roundRule n 3 m rules prv j (.prev i) h trivial, evalRule]

theorem round_and (n m : ℕ) (rules : List Rule) (prv : List Nat) (j i k : ℕ)
    (h : rules[j]? = some (.and i k)) (hi : 1 ≤ i ∧ i ≤ j) (hk : 1 ≤ k ∧ k ≤ j)
    (x y z : Fin n) : holds (round n 3 m rules prv) (j+1) x y z ↔
    holds (round n 3 m rules prv) i x y z ∧ holds (round n 3 m rules prv) k x y z := by
  simp only [holds, roundRule n 3 m rules prv j (.and i k) h ⟨hi,hk⟩,
    evalRule, Nat.testBit_and, Bool.and_eq_true]

theorem round_or (n m : ℕ) (rules : List Rule) (prv : List Nat) (j i k : ℕ)
    (h : rules[j]? = some (.or i k)) (hi : 1 ≤ i ∧ i ≤ j) (hk : 1 ≤ k ∧ k ≤ j)
    (x y z : Fin n) : holds (round n 3 m rules prv) (j+1) x y z ↔
    holds (round n 3 m rules prv) i x y z ∨ holds (round n 3 m rules prv) k x y z := by
  simp only [holds, roundRule n 3 m rules prv j (.or i k) h ⟨hi,hk⟩,
    evalRule, Nat.testBit_or, Bool.or_eq_true]

theorem round_not (n m : ℕ) (rules : List Rule) (prv : List Nat) (j i : ℕ)
    (h : rules[j]? = some (.not i)) (hi : 1 ≤ i ∧ i ≤ j) (x y z : Fin n) :
    holds (round n 3 m rules prv) (j+1) x y z ↔ ¬ holds (round n 3 m rules prv) i x y z := by
  simp only [holds, roundRule n 3 m rules prv j (.not i) h hi, evalRule,
    Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true (pack_lt n x y z)]
  cases (getRel (round n 3 m rules prv) i).testBit (pack n x y z) <;> decide

end PEqualNP.Outside.L_lib_7451_aux

namespace PEqualNP.Outside.L_lib_7451_aux
open UniformTemplate

structure State (V : Type) where
  rem : V → Prop
  ord : V → V → Prop
  seen : V → V → Prop
  c0 : V → Prop
  c1 : V → Prop
  c2 : V → Prop
  fail : Prop

namespace State
variable {V : Type} [LinearOrder V]

def empty : State V := ⟨fun _ => False, fun _ _ => False, fun _ _ => False,
  fun _ => False, fun _ => False, fun _ => False, False⟩

def unseen (s : State V) (E : V → V → Prop) (x y : V) : Prop :=
  E x y ∧ ¬ s.rem y ∧ ¬ s.seen x y

def sink (s : State V) (E : V → V → Prop) (x : V) : Prop :=
  ¬ s.rem x ∧ ¬ ∃ y, s.unseen E x y

def pick (s : State V) (E : V → V → Prop) (x : V) : Prop :=
  s.sink E x ∧ ¬ ∃ y, y < x ∧ s.sink E y

def painted (s : State V) (x : V) : Prop := s.c0 x ∨ s.c1 x ∨ s.c2 x

def next (s : State V) (x : V) : Prop :=
  (¬ ∃ y, ¬ s.rem y) ∧ ¬ s.painted x ∧ ¬ ∃ y, s.ord y x ∧ ¬ s.painted y

def blocks (E : V → V → Prop) (c : V → Prop) (x : V) : Prop :=
  ∃ y, E x y ∧ c y

def step (s : State V) (E : V → V → Prop) : State V :=
  let b0 := blocks E s.c0
  let b1 := blocks E s.c1
  let b2 := blocks E s.c2
  ⟨fun x => s.rem x ∨ s.pick E x,
   fun x y => s.ord x y ∨ s.pick E x ∧ s.rem y,
   fun x y => (¬ ∃ z, s.sink E z) ∧
      (s.seen x y ∨ (¬ s.rem x ∧ s.unseen E x y) ∧ ¬ ∃ z, z < y ∧ s.unseen E x z),
   fun x => s.c0 x ∨ s.next x ∧ ¬ b0 x,
   fun x => s.c1 x ∨ s.next x ∧ (b0 x ∧ ¬ b1 x),
   fun x => s.c2 x ∨ s.next x ∧ ((b0 x ∧ b1 x) ∧ ¬ b2 x),
   s.fail ∨ ∃ x, s.next x ∧ ((b0 x ∧ b1 x) ∧ b2 x)⟩

structure Ordered (s : State V) : Prop where
  source : ∀ x y, s.ord x y → s.rem x
  target : ∀ x y, s.ord x y → s.rem y
  asymm : ∀ x y, s.ord x y → ¬ s.ord y x
  total : ∀ x y, s.rem x → s.rem y → x ≠ y → s.ord x y ∨ s.ord y x
  trans : ∀ x y z, s.ord x y → s.ord y z → s.ord x z

structure Proper (s : State V) (E : V → V → Prop) : Prop where
  disjoint : ∀ x, (s.c0 x → ¬ s.c1 x ∧ ¬ s.c2 x) ∧ (s.c1 x → ¬ s.c2 x)
  edge0 : ∀ x y, E x y → s.c0 x → ¬ s.c0 y
  edge1 : ∀ x y, E x y → s.c1 x → ¬ s.c1 y
  edge2 : ∀ x y, E x y → s.c2 x → ¬ s.c2 y

theorem pick_unique {s : State V} {E : V → V → Prop} {x y : V}
    (hx : s.pick E x) (hy : s.pick E y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · exact (hy.2 ⟨x, h, hx.1⟩).elim
  · exact h
  · exact (hx.2 ⟨y, h, hy.1⟩).elim

theorem ordered_empty : (empty : State V).Ordered := by
  constructor <;> simp [empty]

omit [LinearOrder V] in
theorem proper_empty (E : V → V → Prop) : (empty : State V).Proper E := by
  constructor <;> simp [empty]

theorem ordered_step (s : State V) (E : V → V → Prop) (h : s.Ordered) :
    (s.step E).Ordered := by
  constructor
  · intro x y hxy
    rcases hxy with hxy | hxy
    · exact Or.inl (h.source _ _ hxy)
    · exact Or.inr hxy.1
  · intro x y hxy
    rcases hxy with hxy | hxy
    · exact Or.inl (h.target _ _ hxy)
    · exact Or.inl hxy.2
  · intro x y hxy hyx
    rcases hxy with hxy | hxy <;> rcases hyx with hyx | hyx
    · exact h.asymm _ _ hxy hyx
    · exact hyx.1.1.1 (h.target _ _ hxy)
    · exact hxy.1.1.1 (h.target _ _ hyx)
    · exact hxy.1.1.1 hyx.2
  · intro x y hx hy hne
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (h.total _ _ hx hy hne).imp Or.inl Or.inl
    · exact Or.inr (Or.inr ⟨hy, hx⟩)
    · exact Or.inl (Or.inr ⟨hx, hy⟩)
    · exact (hne (pick_unique hx hy)).elim
  · intro x y z hxy hyz
    rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz
    · exact Or.inl (h.trans _ _ _ hxy hyz)
    · exact (hyz.1.1.1 (h.target _ _ hxy)).elim
    · exact Or.inr ⟨hxy.1, h.target _ _ hyz⟩
    · exact (hyz.1.1.1 hxy.2).elim

theorem next_unique {s : State V} (h : s.Ordered) {x y : V}
    (hx : s.next x) (hy : s.next y) : x = y := by
  classical
  by_contra hn
  have hrx : s.rem x := by by_contra hh; exact hx.1 ⟨x, hh⟩
  have hry : s.rem y := by by_contra hh; exact hx.1 ⟨y, hh⟩
  rcases h.total _ _ hrx hry hn with hh | hh
  · exact hy.2.2 ⟨x, hh, hx.2.1⟩
  · exact hx.2.2 ⟨y, hh, hy.2.1⟩

theorem proper_step (s : State V) (E : V → V → Prop)
    (hs : ∀ ⦃x y⦄, E x y → E y x) (hi : ∀ x, ¬ E x x) (h : s.Ordered) (hp : s.Proper E) :
    (s.step E).Proper E := by
  constructor
  · intro x
    have hx0 : s.next x → ¬ s.c0 x := fun h' hx => h'.2.1 (Or.inl hx)
    have hx1 : s.next x → ¬ s.c1 x := fun h' hx => h'.2.1 (Or.inr (Or.inl hx))
    have hx2 : s.next x → ¬ s.c2 x := fun h' hx => h'.2.1 (Or.inr (Or.inr hx))
    have hd := hp.disjoint x
    change ((s.c0 x ∨ s.next x ∧ ¬ blocks E s.c0 x) →
      ¬ (s.c1 x ∨ s.next x ∧ (blocks E s.c0 x ∧ ¬ blocks E s.c1 x)) ∧
      ¬ (s.c2 x ∨ s.next x ∧ ((blocks E s.c0 x ∧ blocks E s.c1 x) ∧ ¬ blocks E s.c2 x))) ∧
      ((s.c1 x ∨ s.next x ∧ (blocks E s.c0 x ∧ ¬ blocks E s.c1 x)) →
      ¬ (s.c2 x ∨ s.next x ∧ ((blocks E s.c0 x ∧ blocks E s.c1 x) ∧ ¬ blocks E s.c2 x)))
    tauto
  all_goals
    intro x y he hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · first | exact hp.edge0 _ _ he hx hy | exact hp.edge1 _ _ he hx hy | exact hp.edge2 _ _ he hx hy
    · first | exact hy.2 ⟨x, hs he, hx⟩ | exact hy.2.2 ⟨x, hs he, hx⟩
    · first | exact hx.2 ⟨y, he, hy⟩ | exact hx.2.2 ⟨y, he, hy⟩
    · exact hi x ((next_unique h hx.1 hy.1).symm ▸ he)

end State
end PEqualNP.Outside.L_lib_7451_aux
namespace PEqualNP.Outside.L_lib_7451_aux
namespace State

variable {V : Type} [LinearOrder V]

private theorem exists_least [Fintype V] {p : V → Prop} (hp : ∃ x, p x) :
    ∃ x, p x ∧ ¬ ∃ y, y < x ∧ p y := by
  classical
  let candidates := Finset.univ.filter p
  have hc : candidates.Nonempty := by
    obtain ⟨x, hx⟩ := hp
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  refine ⟨candidates.min' hc, (Finset.mem_filter.mp (candidates.min'_mem hc)).2, ?_⟩
  rintro ⟨y, hy, hpy⟩
  exact (not_lt_of_ge (candidates.min'_le y
    (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hpy⟩))) hy

omit [LinearOrder V] in
private theorem exists_next [Finite V] {s : State V} (ho : s.Ordered)
    (hr : ¬ ∃ x, ¬ s.rem x) (hp : ∃ x, ¬ s.painted x) : ∃ x, s.next x := by
  let _ : IsTrans V s.ord := ⟨ho.trans⟩
  let _ : Std.Irrefl s.ord := ⟨fun x hx => ho.asymm x x hx hx⟩
  obtain ⟨x, hx, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl s.ord).has_min
    {x | ¬ s.painted x} hp
  exact ⟨x, hr, hx, fun ⟨y, hyx, hy⟩ => hmin y hy hyx⟩

theorem fail_step {s : State V} {E : V → V → Prop} (hf : s.fail) : (s.step E).fail :=
  Or.inl hf

theorem painted_step {s : State V} {E : V → V → Prop} {x : V} (hp : s.painted x) :
    (s.step E).painted x := by
  rcases hp with hp | hp | hp
  · exact Or.inl (Or.inl hp)
  · exact Or.inr (Or.inl (Or.inl hp))
  · exact Or.inr (Or.inr (Or.inl hp))

def Settled (s : State V) : Prop := s.fail ∨ ∀ x, s.painted x

theorem settled_step {s : State V} {E : V → V → Prop} (h : s.Settled) :
    (s.step E).Settled :=
  h.imp fail_step (fun hp x => painted_step (hp x))

private theorem paint_or_fail {s : State V} {E : V → V → Prop} {x : V} (hx : s.next x) :
    (s.step E).painted x ∨ (s.step E).fail := by
  classical
  by_cases h0 : blocks E s.c0 x
  · by_cases h1 : blocks E s.c1 x
    · by_cases h2 : blocks E s.c2 x
      · exact Or.inr (Or.inr ⟨x, hx, ⟨h0, h1⟩, h2⟩)
      · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨hx, ⟨h0, h1⟩, h2⟩)))
    · exact Or.inl (Or.inr (Or.inl (Or.inr ⟨hx, h0, h1⟩)))
  · exact Or.inl (Or.inl (Or.inr ⟨hx, h0⟩))

private noncomputable def cardWhere {α : Type} [Fintype α] (p : α → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter p).card

private theorem cardWhere_le {α : Type} [Fintype α] (p : α → Prop) :
    cardWhere p ≤ Fintype.card α := by
  classical
  exact Finset.card_le_card (Finset.filter_subset p Finset.univ)

private theorem cardWhere_mono {α : Type} [Fintype α] {p q : α → Prop}
    (h : ∀ x, p x → q x) : cardWhere p ≤ cardWhere q := by
  classical
  exact Finset.card_le_card (fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, h x (Finset.mem_filter.mp hx).2⟩)

private theorem cardWhere_lt {α : Type} [Fintype α] {p q : α → Prop}
    (h : ∀ x, p x → q x) {x : α} (hp : ¬ p x) (hq : q x) : cardWhere p < cardWhere q := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ y, h y (Finset.mem_filter.mp hy).2⟩,
    fun he => hp ?_⟩
  have hx : x ∈ Finset.univ.filter p := by
    rw [he]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hq⟩
  exact (Finset.mem_filter.mp hx).2

private noncomputable def seenCount {n : ℕ} (s : State (Fin n)) : ℕ :=
  cardWhere (fun xy : Fin n × Fin n => s.seen xy.1 xy.2)

private theorem seenCount_le {n : ℕ} (s : State (Fin n)) : seenCount s ≤ n ^ 2 := by
  simpa [seenCount, Fintype.card_prod, pow_two] using
    (cardWhere_le (fun xy : Fin n × Fin n => s.seen xy.1 xy.2))

-- Only deletion can reset seen pairs; the deletion weight pays for that entire reset.
-- Paint never decreases, so no additional scaling is needed for the two lower counts.
noncomputable def potential {n : ℕ} (s : State (Fin n)) : ℕ :=
  cardWhere s.rem * (n ^ 2 + 1) + seenCount s + cardWhere s.painted

theorem potential_step {n : ℕ} {s : State (Fin n)} {E : Fin n → Fin n → Prop}
    (ho : s.Ordered) (hs : ¬ s.Settled) (hf : ¬ (s.step E).fail) :
    s.potential < (s.step E).potential := by
  classical
  have remMono : ∀ x, s.rem x → (s.step E).rem x := fun _ hx => Or.inl hx
  have paintMono : ∀ x, s.painted x → (s.step E).painted x := fun _ hx => painted_step hx
  have hp := cardWhere_mono paintMono
  by_cases hk : ∃ x, s.sink E x
  · obtain ⟨x, hx⟩ := exists_least hk
    have hr := cardWhere_lt remMono hx.1.1 (Or.inr hx : (s.step E).rem x)
    have hmul := Nat.mul_le_mul_right (n ^ 2 + 1) (show cardWhere s.rem + 1 ≤
      cardWhere (s.step E).rem by omega)
    rw [Nat.add_mul, one_mul] at hmul
    have hb := seenCount_le s
    unfold potential
    omega
  · have seenMono : ∀ xy : Fin n × Fin n, s.seen xy.1 xy.2 → (s.step E).seen xy.1 xy.2 :=
      fun _ hxy => ⟨hk, Or.inl hxy⟩
    have hr := Nat.mul_le_mul_right (n ^ 2 + 1) (cardWhere_mono remMono)
    by_cases hrem : ∃ x, ¬ s.rem x
    · obtain ⟨x, hx⟩ := hrem
      have hu : ∃ y, s.unseen E x y := by
        by_contra h
        exact hk ⟨x, hx, h⟩
      obtain ⟨y, hy⟩ := exists_least hu
      have hv := cardWhere_lt seenMono (x := (x, y)) hy.1.2.2
        (⟨hk, Or.inr ⟨⟨hx, hy.1⟩, hy.2⟩⟩ : (s.step E).seen x y)
      change seenCount s < seenCount (s.step E) at hv
      unfold potential
      omega
    · have hunpainted : ∃ x, ¬ s.painted x := by
        by_contra h
        exact hs (Or.inr (fun x => Classical.byContradiction (fun hx => h ⟨x, hx⟩)))
      obtain ⟨x, hx⟩ := exists_next ho hrem hunpainted
      have hp' := cardWhere_lt paintMono hx.2.1 ((paint_or_fail (E := E) hx).resolve_right hf)
      have hv := cardWhere_mono seenMono
      change seenCount s ≤ seenCount (s.step E) at hv
      unfold potential
      omega

private theorem potential_le {n : ℕ} (hn : 0 < n) (s : State (Fin n)) :
    s.potential ≤ 5 * n ^ 3 := by
  have hr : cardWhere s.rem ≤ n := by simpa using cardWhere_le s.rem
  have hp : cardWhere s.painted ≤ n := by simpa using cardWhere_le s.painted
  have hmul := Nat.mul_le_mul_right (n ^ 2 + 1) hr
  have hc := seenCount_le s
  have hmax : s.potential ≤ n * (n ^ 2 + 1) + n ^ 2 + n := by
    unfold potential
    omega
  have hn₂ : n ≤ n ^ 2 := by simpa [pow_succ] using Nat.le_mul_of_pos_right n hn
  have hn₃ : n ^ 2 ≤ n ^ 3 := by
    rw [show n ^ 3 = n ^ 2 * n from pow_succ n 2]
    exact Nat.le_mul_of_pos_right (n ^ 2) hn
  nlinarith only [hmax, hn₂, hn₃]

def run (E : V → V → Prop) : ℕ → State V
  | 0 => empty
  | k + 1 => (run E k).step E

theorem ordered_run (E : V → V → Prop) (k : ℕ) : (run E k).Ordered := by
  induction k with
  | zero => exact ordered_empty
  | succ k ih => exact ordered_step _ E ih

theorem proper_run (E : V → V → Prop) (he : ∀ ⦃x y⦄, E x y → E y x) (hi : ∀ x, ¬ E x x)
    (k : ℕ) : (run E k).Proper E := by
  induction k with
  | zero => exact proper_empty E
  | succ k ih => exact proper_step _ E he hi (ordered_run E k) ih

theorem fail_run_mono (E : V → V → Prop) {j k : ℕ} (h : j ≤ k) (hf : (run E j).fail) :
    (run E k).fail := by
  induction h with
  | refl => exact hf
  | step _ ih => exact fail_step ih

private theorem le_potential_run {n : ℕ} (E : Fin n → Fin n → Prop) (k : ℕ)
    (hs : ¬ (run E k).Settled) : k ≤ (run E k).potential := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      change ¬ ((run E k).step E).Settled at hs
      have hs' : ¬ (run E k).Settled := fun h => hs (settled_step h)
      have hf : ¬ ((run E k).step E).fail := fun h => hs (Or.inl h)
      have hstep := potential_step (ordered_run E k) hs' hf
      exact Nat.lt_of_le_of_lt (ih hs') hstep

theorem run_settled {n : ℕ} (hn : 1 ≤ n) (E : Fin n → Fin n → Prop) :
    (run E (92 * n ^ 3)).Settled := by
  classical
  by_contra hs
  have hlo := le_potential_run E (92 * n ^ 3) hs
  have hhi := potential_le hn (run E (92 * n ^ 3))
  have hpos : 0 < n ^ 3 := pow_pos hn _
  omega

theorem painted_run_of_not_fail {n : ℕ} (hn : 1 ≤ n) (E : Fin n → Fin n → Prop)
    (hf : ¬ (run E (92 * n ^ 3)).fail) : ∀ x, (run E (92 * n ^ 3)).painted x :=
  (run_settled hn E).resolve_left hf

end State
end PEqualNP.Outside.L_lib_7451_aux

namespace PEqualNP.Outside.L_lib_7451_aux

open PEqualNP.UniformTemplate

theorem exists_color_code {n : ℕ} (color : Fin n → Fin 3) :
    ∃ code : ℕ, code < 3 ^ n ∧ ∀ u : Fin n, dig 3 code (u.val + 1) = (color u).val := by
  induction n with
  | zero => exact ⟨0, by decide, fun u => Fin.elim0 u⟩
  | succ n ih =>
    obtain ⟨code, hcode, hdigit⟩ := ih (fun u => color u.succ)
    -- Prepend the color of vertex 0 as the least significant ternary digit.
    let d : ℕ := (color 0).val
    have hd : d < 3 := (color 0).isLt
    have hdiv : (3 * code + d) / 3 = code := by omega
    have hmod : (3 * code + d) % 3 = d := by
      have h := Nat.div_add_mod (3 * code + d) 3
      rw [hdiv] at h
      omega
    refine ⟨3 * code + d, ?_, ?_⟩
    · rw [Nat.pow_succ, Nat.mul_comm (3 ^ n) 3]
      omega
    · intro u
      refine Fin.cases ?_ (fun v => ?_) u
      · change (3 * code + d) / 1 % 3 = d
        rw [Nat.div_one]
        exact hmod
      · change (3 * code + d) / 3 ^ ((v.val + 1) + 1 - 1) % 3 = (color v.succ).val
        rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm (3 ^ v.val) 3,
          ← Nat.div_div_eq_div_mul, hdiv]
        exact hdigit v

theorem threeCol_of_coloring {n m : ℕ}
    (h : ∃ color : Fin n → Fin 3, ∀ u v : Fin n,
      adj m u.val v.val = true → color u ≠ color v) : threeCol n m = true := by
  obtain ⟨color, hcolor⟩ := h
  obtain ⟨code, hcode, hdigit⟩ := exists_color_code color
  unfold threeCol
  refine List.any_eq_true.mpr ⟨code, List.mem_range.mpr hcode, ?_⟩
  refine List.all_eq_true.mpr (fun u hu => List.all_eq_true.mpr (fun v hv => ?_))
  let i : Fin n := ⟨u, List.mem_range.mp hu⟩
  let j : Fin n := ⟨v, List.mem_range.mp hv⟩
  change (!(adj m i.val j.val && (dig 3 code (i.val + 1) == dig 3 code (j.val + 1)))) = true
  rw [hdigit i, hdigit j]
  cases he : adj m i.val j.val with
  | false => rfl
  | true =>
    have hne : (color i).val ≠ (color j).val := fun hEq => hcolor i j he (Fin.ext hEq)
    simp [hne]

end PEqualNP.Outside.L_lib_7451_aux

namespace PEqualNP.Outside.L_lib_7451_aux
open UniformTemplate

def rules : List Rule := [
  .prev 30, .prev 34, .prev 44, .prev 88, .prev 89,
  .prev 90, .prev 91, .eq 1 2, .eq 2 3, .eq 1 3,
  .lt 2 1, .lt 3 2, .E 1 2, .not 1, .and 8 14,
  .ex 1 15, .not 3, .and 13 16, .and 18 17, .ex 2 19,
  .not 20, .and 14 21, .ex 1 22, .and 8 22, .ex 1 24,
  .and 11 25, .ex 2 26, .not 27, .and 22 28, .or 1 29,
  .and 8 1, .ex 1 31, .and 29 32, .or 2 33, .and 9 19,
  .ex 2 35, .and 12 36, .ex 3 37, .not 38, .and 14 19,
  .and 40 39, .or 3 41, .not 23, .and 43 42, .ex 1 14,
  .not 45, .or 4 5, .or 47 6, .not 48, .and 8 48,
  .ex 1 50, .not 51, .and 9 2, .ex 2 53, .and 8 54,
  .ex 1 55, .and 10 56, .ex 3 57, .and 46 49, .and 58 52,
  .ex 2 60, .not 61, .and 59 62, .and 8 4, .ex 1 64,
  .and 13 65, .ex 2 66, .and 8 5, .ex 1 68, .and 13 69,
  .ex 2 70, .and 8 6, .ex 1 72, .and 13 73, .ex 2 74,
  .not 67, .not 71, .not 75, .and 67 71, .and 63 76,
  .and 67 77, .and 63 81, .and 79 78, .and 63 83, .and 79 75,
  .and 63 85, .ex 1 86, .or 4 80, .or 5 82, .or 6 84,
  .or 7 87, .not 91]

theorem rules_length : rules.length = 92 := rfl

theorem rules_wellFormed : WellFormed 3 true rules = true := by decide

structure Rep (n : ℕ) (l : List Nat) (s : State (Fin n)) : Prop where
  rem : ∀ x y z : Fin n, holds l 30 x y z ↔ s.rem x
  ord : ∀ x y z : Fin n, holds l 34 x y z ↔ s.ord x y
  seen : ∀ x y z : Fin n, holds l 44 x y z ↔ s.seen x y
  c0 : ∀ x y z : Fin n, holds l 88 x y z ↔ s.c0 x
  c1 : ∀ x y z : Fin n, holds l 89 x y z ↔ s.c1 x
  c2 : ∀ x y z : Fin n, holds l 90 x y z ↔ s.c2 x
  fail : ∀ x y z : Fin n, holds l 91 x y z ↔ s.fail

private theorem round_ex_digit (n m : ℕ) (l : List Nat) (j a i : ℕ)
    (h : rules[j]? = some (.ex a i)) (hi : 1 ≤ i ∧ i ≤ j) (x y z : Fin n) :
    holds (round n 3 m rules l) (j + 1) x y z ↔ ∃ v : Fin n,
      Nat.testBit (getRel (round n 3 m rules l) i) (setDig n (pack n x y z) a v) = true := by
  unfold holds
  rw [roundRule n 3 m rules l j (.ex a i) h hi]
  rw [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y z), List.any_eq_true]
  constructor
  · rintro ⟨v, hv, hbit⟩
    exact ⟨⟨v, List.mem_range.mp hv⟩, hbit⟩
  · rintro ⟨v, hbit⟩
    exact ⟨v, List.mem_range.mpr v.isLt, hbit⟩

private theorem round_ex1 (n m : ℕ) (l : List Nat) (j i : ℕ)
    (h : rules[j]? = some (.ex 1 i)) (hi : 1 ≤ i ∧ i ≤ j) (x y z : Fin n) :
    holds (round n 3 m rules l) (j + 1) x y z ↔
      ∃ v : Fin n, holds (round n 3 m rules l) i v y z := by
  simpa only [holds, setDig_pack1] using round_ex_digit n m l j 1 i h hi x y z

private theorem round_ex2 (n m : ℕ) (l : List Nat) (j i : ℕ)
    (h : rules[j]? = some (.ex 2 i)) (hi : 1 ≤ i ∧ i ≤ j) (x y z : Fin n) :
    holds (round n 3 m rules l) (j + 1) x y z ↔
      ∃ v : Fin n, holds (round n 3 m rules l) i x v z := by
  simpa only [holds, setDig_pack2] using round_ex_digit n m l j 2 i h hi x y z

private theorem round_ex3 (n m : ℕ) (l : List Nat) (j i : ℕ)
    (h : rules[j]? = some (.ex 3 i)) (hi : 1 ≤ i ∧ i ≤ j) (x y z : Fin n) :
    holds (round n 3 m rules l) (j + 1) x y z ↔
      ∃ v : Fin n, holds (round n 3 m rules l) i x y v := by
  simpa only [holds, setDig_pack3] using round_ex_digit n m l j 3 i h hi x y z

theorem rep_round {n m : ℕ} {l : List Nat} {s : State (Fin n)} (hprev : Rep n l s) :
    Rep n (round n 3 m rules l) (s.step (fun x y => adj m x y = true)) := by
  let E : Fin n → Fin n → Prop := fun x y => adj m x y = true
  have q1 (x y z : Fin n) :
      holds (round n 3 m rules l) 1 x y z ↔ (s.rem x) := by
    exact (round_prev n m rules l 0 30 rfl x y z).trans (hprev.rem x y z)
  have q2 (x y z : Fin n) :
      holds (round n 3 m rules l) 2 x y z ↔ (s.ord x y) := by
    exact (round_prev n m rules l 1 34 rfl x y z).trans (hprev.ord x y z)
  have q3 (x y z : Fin n) :
      holds (round n 3 m rules l) 3 x y z ↔ (s.seen x y) := by
    exact (round_prev n m rules l 2 44 rfl x y z).trans (hprev.seen x y z)
  have q4 (x y z : Fin n) :
      holds (round n 3 m rules l) 4 x y z ↔ (s.c0 x) := by
    exact (round_prev n m rules l 3 88 rfl x y z).trans (hprev.c0 x y z)
  have q5 (x y z : Fin n) :
      holds (round n 3 m rules l) 5 x y z ↔ (s.c1 x) := by
    exact (round_prev n m rules l 4 89 rfl x y z).trans (hprev.c1 x y z)
  have q6 (x y z : Fin n) :
      holds (round n 3 m rules l) 6 x y z ↔ (s.c2 x) := by
    exact (round_prev n m rules l 5 90 rfl x y z).trans (hprev.c2 x y z)
  have q7 (x y z : Fin n) :
      holds (round n 3 m rules l) 7 x y z ↔ (s.fail) := by
    exact (round_prev n m rules l 6 91 rfl x y z).trans (hprev.fail x y z)
  have q8 (x y z : Fin n) :
      holds (round n 3 m rules l) 8 x y z ↔ (x = y) := by
    unfold holds
    rw [roundRule n 3 m rules l 7 (.eq 1 2) rfl trivial]
    simp only [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y z), dig_pack1, dig_pack2, beq_iff_eq, Fin.ext_iff]
  have q9 (x y z : Fin n) :
      holds (round n 3 m rules l) 9 x y z ↔ (y = z) := by
    unfold holds
    rw [roundRule n 3 m rules l 8 (.eq 2 3) rfl trivial]
    simp only [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y z), dig_pack2, dig_pack3, beq_iff_eq, Fin.ext_iff]
  have q10 (x y z : Fin n) :
      holds (round n 3 m rules l) 10 x y z ↔ (x = z) := by
    unfold holds
    rw [roundRule n 3 m rules l 9 (.eq 1 3) rfl trivial]
    simp only [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y z), dig_pack1, dig_pack3, beq_iff_eq, Fin.ext_iff]
  have q11 (x y z : Fin n) :
      holds (round n 3 m rules l) 11 x y z ↔ (y < x) := by
    unfold holds
    rw [roundRule n 3 m rules l 10 (.lt 2 1) rfl trivial]
    simp only [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y z), dig_pack2, dig_pack1, decide_eq_true_eq, Fin.lt_def]
  have q12 (x y z : Fin n) :
      holds (round n 3 m rules l) 12 x y z ↔ (z < y) := by
    unfold holds
    rw [roundRule n 3 m rules l 11 (.lt 3 2) rfl trivial]
    simp only [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y z), dig_pack3, dig_pack2, decide_eq_true_eq, Fin.lt_def]
  have q13 (x y z : Fin n) :
      holds (round n 3 m rules l) 13 x y z ↔ (E x y) := by
    unfold holds
    rw [roundRule n 3 m rules l 12 (.E 1 2) rfl trivial]
    simp only [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y z), dig_pack1, dig_pack2, E]
  have q14 (x y z : Fin n) :
      holds (round n 3 m rules l) 14 x y z ↔ (¬ s.rem x) := by
    rw [round_not n m rules l 13 1 rfl (by decide) x y z]
    simp only [q1]
  have q15 (x y z : Fin n) :
      holds (round n 3 m rules l) 15 x y z ↔ (x = y ∧ ¬ s.rem x) := by
    rw [round_and n m rules l 14 8 14 rfl (by decide) (by decide) x y z]
    simp only [q8, q14]
  have q16 (x y z : Fin n) :
      holds (round n 3 m rules l) 16 x y z ↔ (¬ s.rem y) := by
    rw [round_ex1 n m l 15 15 rfl (by decide) x y z]
    simp only [q15, exists_eq_left]
  have q17 (x y z : Fin n) :
      holds (round n 3 m rules l) 17 x y z ↔ (¬ s.seen x y) := by
    rw [round_not n m rules l 16 3 rfl (by decide) x y z]
    simp only [q3]
  have q18 (x y z : Fin n) :
      holds (round n 3 m rules l) 18 x y z ↔ (E x y ∧ ¬ s.rem y) := by
    rw [round_and n m rules l 17 13 16 rfl (by decide) (by decide) x y z]
    simp only [q13, q16]
  have q19 (x y z : Fin n) :
      holds (round n 3 m rules l) 19 x y z ↔ (s.unseen E x y) := by
    rw [round_and n m rules l 18 18 17 rfl (by decide) (by decide) x y z]
    simp only [q18, q17, State.unseen, and_assoc]
  have q20 (x y z : Fin n) :
      holds (round n 3 m rules l) 20 x y z ↔ (∃ v, s.unseen E x v) := by
    rw [round_ex2 n m l 19 19 rfl (by decide) x y z]
    simp only [q19]
  have q21 (x y z : Fin n) :
      holds (round n 3 m rules l) 21 x y z ↔ (¬ ∃ v, s.unseen E x v) := by
    rw [round_not n m rules l 20 20 rfl (by decide) x y z]
    simp only [q20]
  have q22 (x y z : Fin n) :
      holds (round n 3 m rules l) 22 x y z ↔ (s.sink E x) := by
    rw [round_and n m rules l 21 14 21 rfl (by decide) (by decide) x y z]
    simp only [q14, q21, State.sink]
  have q23 (x y z : Fin n) :
      holds (round n 3 m rules l) 23 x y z ↔ (∃ v, s.sink E v) := by
    rw [round_ex1 n m l 22 22 rfl (by decide) x y z]
    simp only [q22]
  have q24 (x y z : Fin n) :
      holds (round n 3 m rules l) 24 x y z ↔ (x = y ∧ s.sink E x) := by
    rw [round_and n m rules l 23 8 22 rfl (by decide) (by decide) x y z]
    simp only [q8, q22]
  have q25 (x y z : Fin n) :
      holds (round n 3 m rules l) 25 x y z ↔ (s.sink E y) := by
    rw [round_ex1 n m l 24 24 rfl (by decide) x y z]
    simp only [q24, exists_eq_left]
  have q26 (x y z : Fin n) :
      holds (round n 3 m rules l) 26 x y z ↔ (y < x ∧ s.sink E y) := by
    rw [round_and n m rules l 25 11 25 rfl (by decide) (by decide) x y z]
    simp only [q11, q25]
  have q27 (x y z : Fin n) :
      holds (round n 3 m rules l) 27 x y z ↔ (∃ v, v < x ∧ s.sink E v) := by
    rw [round_ex2 n m l 26 26 rfl (by decide) x y z]
    simp only [q26]
  have q28 (x y z : Fin n) :
      holds (round n 3 m rules l) 28 x y z ↔ (¬ ∃ v, v < x ∧ s.sink E v) := by
    rw [round_not n m rules l 27 27 rfl (by decide) x y z]
    simp only [q27]
  have q29 (x y z : Fin n) :
      holds (round n 3 m rules l) 29 x y z ↔ (s.pick E x) := by
    rw [round_and n m rules l 28 22 28 rfl (by decide) (by decide) x y z]
    simp only [q22, q28, State.pick]
  have q30 (x y z : Fin n) :
      holds (round n 3 m rules l) 30 x y z ↔ (s.rem x ∨ s.pick E x) := by
    rw [round_or n m rules l 29 1 29 rfl (by decide) (by decide) x y z]
    simp only [q1, q29]
  have q31 (x y z : Fin n) :
      holds (round n 3 m rules l) 31 x y z ↔ (x = y ∧ s.rem x) := by
    rw [round_and n m rules l 30 8 1 rfl (by decide) (by decide) x y z]
    simp only [q8, q1]
  have q32 (x y z : Fin n) :
      holds (round n 3 m rules l) 32 x y z ↔ (s.rem y) := by
    rw [round_ex1 n m l 31 31 rfl (by decide) x y z]
    simp only [q31, exists_eq_left]
  have q33 (x y z : Fin n) :
      holds (round n 3 m rules l) 33 x y z ↔ (s.pick E x ∧ s.rem y) := by
    rw [round_and n m rules l 32 29 32 rfl (by decide) (by decide) x y z]
    simp only [q29, q32]
  have q34 (x y z : Fin n) :
      holds (round n 3 m rules l) 34 x y z ↔ (s.ord x y ∨ s.pick E x ∧ s.rem y) := by
    rw [round_or n m rules l 33 2 33 rfl (by decide) (by decide) x y z]
    simp only [q2, q33]
  have q35 (x y z : Fin n) :
      holds (round n 3 m rules l) 35 x y z ↔ (y = z ∧ s.unseen E x y) := by
    rw [round_and n m rules l 34 9 19 rfl (by decide) (by decide) x y z]
    simp only [q9, q19]
  have q36 (x y z : Fin n) :
      holds (round n 3 m rules l) 36 x y z ↔ (s.unseen E x z) := by
    rw [round_ex2 n m l 35 35 rfl (by decide) x y z]
    simp only [q35, exists_eq_left]
  have q37 (x y z : Fin n) :
      holds (round n 3 m rules l) 37 x y z ↔ (z < y ∧ s.unseen E x z) := by
    rw [round_and n m rules l 36 12 36 rfl (by decide) (by decide) x y z]
    simp only [q12, q36]
  have q38 (x y z : Fin n) :
      holds (round n 3 m rules l) 38 x y z ↔ (∃ v, v < y ∧ s.unseen E x v) := by
    rw [round_ex3 n m l 37 37 rfl (by decide) x y z]
    simp only [q37]
  have q39 (x y z : Fin n) :
      holds (round n 3 m rules l) 39 x y z ↔ (¬ ∃ v, v < y ∧ s.unseen E x v) := by
    rw [round_not n m rules l 38 38 rfl (by decide) x y z]
    simp only [q38]
  have q40 (x y z : Fin n) :
      holds (round n 3 m rules l) 40 x y z ↔ (¬ s.rem x ∧ s.unseen E x y) := by
    rw [round_and n m rules l 39 14 19 rfl (by decide) (by decide) x y z]
    simp only [q14, q19]
  have q41 (x y z : Fin n) :
      holds (round n 3 m rules l) 41 x y z ↔ ((¬ s.rem x ∧ s.unseen E x y) ∧ ¬ ∃ v, v < y ∧ s.unseen E x v) := by
    rw [round_and n m rules l 40 40 39 rfl (by decide) (by decide) x y z]
    simp only [q40, q39]
  have q42 (x y z : Fin n) :
      holds (round n 3 m rules l) 42 x y z ↔ (s.seen x y ∨ (¬ s.rem x ∧ s.unseen E x y) ∧ ¬ ∃ v, v < y ∧ s.unseen E x v) := by
    rw [round_or n m rules l 41 3 41 rfl (by decide) (by decide) x y z]
    simp only [q3, q41]
  have q43 (x y z : Fin n) :
      holds (round n 3 m rules l) 43 x y z ↔ (¬ ∃ v, s.sink E v) := by
    rw [round_not n m rules l 42 23 rfl (by decide) x y z]
    simp only [q23]
  have q44 (x y z : Fin n) :
      holds (round n 3 m rules l) 44 x y z ↔ ((¬ ∃ v, s.sink E v) ∧ (s.seen x y ∨ (¬ s.rem x ∧ s.unseen E x y) ∧ ¬ ∃ v, v < y ∧ s.unseen E x v)) := by
    rw [round_and n m rules l 43 43 42 rfl (by decide) (by decide) x y z]
    simp only [q43, q42]
  have q45 (x y z : Fin n) :
      holds (round n 3 m rules l) 45 x y z ↔ (∃ v, ¬ s.rem v) := by
    rw [round_ex1 n m l 44 14 rfl (by decide) x y z]
    simp only [q14]
  have q46 (x y z : Fin n) :
      holds (round n 3 m rules l) 46 x y z ↔ (¬ ∃ v, ¬ s.rem v) := by
    rw [round_not n m rules l 45 45 rfl (by decide) x y z]
    simp only [q45]
  have q47 (x y z : Fin n) :
      holds (round n 3 m rules l) 47 x y z ↔ (s.c0 x ∨ s.c1 x) := by
    rw [round_or n m rules l 46 4 5 rfl (by decide) (by decide) x y z]
    simp only [q4, q5]
  have q48 (x y z : Fin n) :
      holds (round n 3 m rules l) 48 x y z ↔ (s.painted x) := by
    rw [round_or n m rules l 47 47 6 rfl (by decide) (by decide) x y z]
    simp only [q47, q6, State.painted, or_assoc]
  have q49 (x y z : Fin n) :
      holds (round n 3 m rules l) 49 x y z ↔ (¬ s.painted x) := by
    rw [round_not n m rules l 48 48 rfl (by decide) x y z]
    simp only [q48]
  have q50 (x y z : Fin n) :
      holds (round n 3 m rules l) 50 x y z ↔ (x = y ∧ s.painted x) := by
    rw [round_and n m rules l 49 8 48 rfl (by decide) (by decide) x y z]
    simp only [q8, q48]
  have q51 (x y z : Fin n) :
      holds (round n 3 m rules l) 51 x y z ↔ (s.painted y) := by
    rw [round_ex1 n m l 50 50 rfl (by decide) x y z]
    simp only [q50, exists_eq_left]
  have q52 (x y z : Fin n) :
      holds (round n 3 m rules l) 52 x y z ↔ (¬ s.painted y) := by
    rw [round_not n m rules l 51 51 rfl (by decide) x y z]
    simp only [q51]
  have q53 (x y z : Fin n) :
      holds (round n 3 m rules l) 53 x y z ↔ (y = z ∧ s.ord x y) := by
    rw [round_and n m rules l 52 9 2 rfl (by decide) (by decide) x y z]
    simp only [q9, q2]
  have q54 (x y z : Fin n) :
      holds (round n 3 m rules l) 54 x y z ↔ (s.ord x z) := by
    rw [round_ex2 n m l 53 53 rfl (by decide) x y z]
    simp only [q53, exists_eq_left]
  have q55 (x y z : Fin n) :
      holds (round n 3 m rules l) 55 x y z ↔ (x = y ∧ s.ord x z) := by
    rw [round_and n m rules l 54 8 54 rfl (by decide) (by decide) x y z]
    simp only [q8, q54]
  have q56 (x y z : Fin n) :
      holds (round n 3 m rules l) 56 x y z ↔ (s.ord y z) := by
    rw [round_ex1 n m l 55 55 rfl (by decide) x y z]
    simp only [q55, exists_eq_left]
  have q57 (x y z : Fin n) :
      holds (round n 3 m rules l) 57 x y z ↔ (x = z ∧ s.ord y z) := by
    rw [round_and n m rules l 56 10 56 rfl (by decide) (by decide) x y z]
    simp only [q10, q56]
  have q58 (x y z : Fin n) :
      holds (round n 3 m rules l) 58 x y z ↔ (s.ord y x) := by
    rw [round_ex3 n m l 57 57 rfl (by decide) x y z]
    simp only [q57, exists_eq_left']
  have q59 (x y z : Fin n) :
      holds (round n 3 m rules l) 59 x y z ↔ ((¬ ∃ v, ¬ s.rem v) ∧ ¬ s.painted x) := by
    rw [round_and n m rules l 58 46 49 rfl (by decide) (by decide) x y z]
    simp only [q46, q49]
  have q60 (x y z : Fin n) :
      holds (round n 3 m rules l) 60 x y z ↔ (s.ord y x ∧ ¬ s.painted y) := by
    rw [round_and n m rules l 59 58 52 rfl (by decide) (by decide) x y z]
    simp only [q58, q52]
  have q61 (x y z : Fin n) :
      holds (round n 3 m rules l) 61 x y z ↔ (∃ v, s.ord v x ∧ ¬ s.painted v) := by
    rw [round_ex2 n m l 60 60 rfl (by decide) x y z]
    simp only [q60]
  have q62 (x y z : Fin n) :
      holds (round n 3 m rules l) 62 x y z ↔ (¬ ∃ v, s.ord v x ∧ ¬ s.painted v) := by
    rw [round_not n m rules l 61 61 rfl (by decide) x y z]
    simp only [q61]
  have q63 (x y z : Fin n) :
      holds (round n 3 m rules l) 63 x y z ↔ (s.next x) := by
    rw [round_and n m rules l 62 59 62 rfl (by decide) (by decide) x y z]
    simp only [q59, q62, State.next, and_assoc]
  have q64 (x y z : Fin n) :
      holds (round n 3 m rules l) 64 x y z ↔ (x = y ∧ s.c0 x) := by
    rw [round_and n m rules l 63 8 4 rfl (by decide) (by decide) x y z]
    simp only [q8, q4]
  have q65 (x y z : Fin n) :
      holds (round n 3 m rules l) 65 x y z ↔ (s.c0 y) := by
    rw [round_ex1 n m l 64 64 rfl (by decide) x y z]
    simp only [q64, exists_eq_left]
  have q66 (x y z : Fin n) :
      holds (round n 3 m rules l) 66 x y z ↔ (E x y ∧ s.c0 y) := by
    rw [round_and n m rules l 65 13 65 rfl (by decide) (by decide) x y z]
    simp only [q13, q65]
  have q67 (x y z : Fin n) :
      holds (round n 3 m rules l) 67 x y z ↔ (State.blocks E s.c0 x) := by
    rw [round_ex2 n m l 66 66 rfl (by decide) x y z]
    simp only [q66, State.blocks]
  have q68 (x y z : Fin n) :
      holds (round n 3 m rules l) 68 x y z ↔ (x = y ∧ s.c1 x) := by
    rw [round_and n m rules l 67 8 5 rfl (by decide) (by decide) x y z]
    simp only [q8, q5]
  have q69 (x y z : Fin n) :
      holds (round n 3 m rules l) 69 x y z ↔ (s.c1 y) := by
    rw [round_ex1 n m l 68 68 rfl (by decide) x y z]
    simp only [q68, exists_eq_left]
  have q70 (x y z : Fin n) :
      holds (round n 3 m rules l) 70 x y z ↔ (E x y ∧ s.c1 y) := by
    rw [round_and n m rules l 69 13 69 rfl (by decide) (by decide) x y z]
    simp only [q13, q69]
  have q71 (x y z : Fin n) :
      holds (round n 3 m rules l) 71 x y z ↔ (State.blocks E s.c1 x) := by
    rw [round_ex2 n m l 70 70 rfl (by decide) x y z]
    simp only [q70, State.blocks]
  have q72 (x y z : Fin n) :
      holds (round n 3 m rules l) 72 x y z ↔ (x = y ∧ s.c2 x) := by
    rw [round_and n m rules l 71 8 6 rfl (by decide) (by decide) x y z]
    simp only [q8, q6]
  have q73 (x y z : Fin n) :
      holds (round n 3 m rules l) 73 x y z ↔ (s.c2 y) := by
    rw [round_ex1 n m l 72 72 rfl (by decide) x y z]
    simp only [q72, exists_eq_left]
  have q74 (x y z : Fin n) :
      holds (round n 3 m rules l) 74 x y z ↔ (E x y ∧ s.c2 y) := by
    rw [round_and n m rules l 73 13 73 rfl (by decide) (by decide) x y z]
    simp only [q13, q73]
  have q75 (x y z : Fin n) :
      holds (round n 3 m rules l) 75 x y z ↔ (State.blocks E s.c2 x) := by
    rw [round_ex2 n m l 74 74 rfl (by decide) x y z]
    simp only [q74, State.blocks]
  have q76 (x y z : Fin n) :
      holds (round n 3 m rules l) 76 x y z ↔ (¬ State.blocks E s.c0 x) := by
    rw [round_not n m rules l 75 67 rfl (by decide) x y z]
    simp only [q67]
  have q77 (x y z : Fin n) :
      holds (round n 3 m rules l) 77 x y z ↔ (¬ State.blocks E s.c1 x) := by
    rw [round_not n m rules l 76 71 rfl (by decide) x y z]
    simp only [q71]
  have q78 (x y z : Fin n) :
      holds (round n 3 m rules l) 78 x y z ↔ (¬ State.blocks E s.c2 x) := by
    rw [round_not n m rules l 77 75 rfl (by decide) x y z]
    simp only [q75]
  have q79 (x y z : Fin n) :
      holds (round n 3 m rules l) 79 x y z ↔ (State.blocks E s.c0 x ∧ State.blocks E s.c1 x) := by
    rw [round_and n m rules l 78 67 71 rfl (by decide) (by decide) x y z]
    simp only [q67, q71]
  have q80 (x y z : Fin n) :
      holds (round n 3 m rules l) 80 x y z ↔ (s.next x ∧ ¬ State.blocks E s.c0 x) := by
    rw [round_and n m rules l 79 63 76 rfl (by decide) (by decide) x y z]
    simp only [q63, q76]
  have q81 (x y z : Fin n) :
      holds (round n 3 m rules l) 81 x y z ↔ (State.blocks E s.c0 x ∧ ¬ State.blocks E s.c1 x) := by
    rw [round_and n m rules l 80 67 77 rfl (by decide) (by decide) x y z]
    simp only [q67, q77]
  have q82 (x y z : Fin n) :
      holds (round n 3 m rules l) 82 x y z ↔ (s.next x ∧ (State.blocks E s.c0 x ∧ ¬ State.blocks E s.c1 x)) := by
    rw [round_and n m rules l 81 63 81 rfl (by decide) (by decide) x y z]
    simp only [q63, q81]
  have q83 (x y z : Fin n) :
      holds (round n 3 m rules l) 83 x y z ↔ ((State.blocks E s.c0 x ∧ State.blocks E s.c1 x) ∧ ¬ State.blocks E s.c2 x) := by
    rw [round_and n m rules l 82 79 78 rfl (by decide) (by decide) x y z]
    simp only [q79, q78]
  have q84 (x y z : Fin n) :
      holds (round n 3 m rules l) 84 x y z ↔ (s.next x ∧ ((State.blocks E s.c0 x ∧ State.blocks E s.c1 x) ∧ ¬ State.blocks E s.c2 x)) := by
    rw [round_and n m rules l 83 63 83 rfl (by decide) (by decide) x y z]
    simp only [q63, q83]
  have q85 (x y z : Fin n) :
      holds (round n 3 m rules l) 85 x y z ↔ ((State.blocks E s.c0 x ∧ State.blocks E s.c1 x) ∧ State.blocks E s.c2 x) := by
    rw [round_and n m rules l 84 79 75 rfl (by decide) (by decide) x y z]
    simp only [q79, q75]
  have q86 (x y z : Fin n) :
      holds (round n 3 m rules l) 86 x y z ↔ (s.next x ∧ ((State.blocks E s.c0 x ∧ State.blocks E s.c1 x) ∧ State.blocks E s.c2 x)) := by
    rw [round_and n m rules l 85 63 85 rfl (by decide) (by decide) x y z]
    simp only [q63, q85]
  have q87 (x y z : Fin n) :
      holds (round n 3 m rules l) 87 x y z ↔ (∃ v, s.next v ∧ ((State.blocks E s.c0 v ∧ State.blocks E s.c1 v) ∧ State.blocks E s.c2 v)) := by
    rw [round_ex1 n m l 86 86 rfl (by decide) x y z]
    simp only [q86]
  have q88 (x y z : Fin n) :
      holds (round n 3 m rules l) 88 x y z ↔ (s.c0 x ∨ s.next x ∧ ¬ State.blocks E s.c0 x) := by
    rw [round_or n m rules l 87 4 80 rfl (by decide) (by decide) x y z]
    simp only [q4, q80]
  have q89 (x y z : Fin n) :
      holds (round n 3 m rules l) 89 x y z ↔ (s.c1 x ∨ s.next x ∧ (State.blocks E s.c0 x ∧ ¬ State.blocks E s.c1 x)) := by
    rw [round_or n m rules l 88 5 82 rfl (by decide) (by decide) x y z]
    simp only [q5, q82]
  have q90 (x y z : Fin n) :
      holds (round n 3 m rules l) 90 x y z ↔ (s.c2 x ∨ s.next x ∧ ((State.blocks E s.c0 x ∧ State.blocks E s.c1 x) ∧ ¬ State.blocks E s.c2 x)) := by
    rw [round_or n m rules l 89 6 84 rfl (by decide) (by decide) x y z]
    simp only [q6, q84]
  have q91 (x y z : Fin n) :
      holds (round n 3 m rules l) 91 x y z ↔ (s.fail ∨ ∃ v, s.next v ∧ ((State.blocks E s.c0 v ∧ State.blocks E s.c1 v) ∧ State.blocks E s.c2 v)) := by
    rw [round_or n m rules l 90 7 87 rfl (by decide) (by decide) x y z]
    simp only [q7, q87]
  exact ⟨q30, q34, q44, q88, q89, q90, q91⟩

theorem accept_round_iff {n m : ℕ} {l : List Nat} {s : State (Fin n)}
    (h : Rep n (round n 3 m rules l) s) (x y z : Fin n) :
    holds (round n 3 m rules l) 92 x y z ↔ ¬ s.fail :=
  (round_not n m rules l 91 91 rfl (by decide) x y z).trans (not_congr (h.fail x y z))

end PEqualNP.Outside.L_lib_7451_aux

namespace PEqualNP.Outside.L_lib_7451_aux
open UniformTemplate

private theorem iter_succ_right (n r m : ℕ) (T : List Rule) (k : ℕ) (l : List Nat) :
    UniformTemplate.iter n r m T (k + 1) l =
      round n r m T (UniformTemplate.iter n r m T k l) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih => exact ih _

private theorem not_holds_empty (n : ℕ) (T : List Rule) (i : ℕ) (x y z : Fin n) :
    ¬ holds (T.map fun _ => 0) i x y z := by
  unfold holds getRel
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases T[i-1]? <;> simp

private abbrev edge (n m : ℕ) (x y : Fin n) : Prop := adj m x.val y.val = true

private theorem edge_symm (n m : ℕ) : ∀ ⦃x y⦄, edge n m x y → edge n m y x := by
  intro x y hxy
  simpa [edge, adj, pairIdx, min_comm, max_comm, ne_comm, bne_comm] using hxy

private theorem edge_irrefl (n m : ℕ) (x : Fin n) : ¬ edge n m x x := by
  simp [edge, adj]

private theorem rep_iter (n m k : ℕ) :
    Rep n (UniformTemplate.iter n 3 m rules k (rules.map fun _ => 0))
      (State.run (edge n m) k) := by
  induction k with
  | zero =>
    change Rep n (rules.map fun _ => 0) State.empty
    constructor <;> intro x y z <;> simp only [State.empty, iff_false] <;>
      exact not_holds_empty n rules _ x y z
  | succ k hk =>
    rw [iter_succ_right]
    exact rep_round hk

private theorem color_of_proper {n m : ℕ} (s : State (Fin n)) (hp : s.Proper (edge n m))
    (ht : ∀ x, s.painted x) : threeCol n m = true := by
  classical
  let color (x : Fin n) : Fin 3 := if s.c0 x then 0 else if s.c1 x then 1 else 2
  have h0 (x : Fin n) (hx : color x = 0) : s.c0 x := by
    by_contra hn
    by_cases h1 : s.c1 x <;> simp [color, hn, h1] at hx
  have h1 (x : Fin n) (hx : color x = 1) : s.c1 x := by
    by_contra hn
    by_cases hz : s.c0 x <;> simp [color, hn, hz] at hx
  have h2 (x : Fin n) (hx : color x = 2) : s.c2 x := by
    by_cases hz : s.c0 x
    · simp [color, hz] at hx
    by_cases ho : s.c1 x
    · simp [color, hz, ho] at hx
    exact ((ht x).resolve_left hz).resolve_left ho
  apply threeCol_of_coloring
  refine ⟨color, ?_⟩
  intro x y he heq
  generalize hh : color x = j
  fin_cases j
  · exact hp.edge0 x y he (h0 x hh) (h0 y (heq.symm.trans hh))
  · exact hp.edge1 x y he (h1 x hh) (h1 y (heq.symm.trans hh))
  · exact hp.edge2 x y he (h2 x hh) (h2 y (heq.symm.trans hh))

theorem sound (n m : ℕ) (hn : 1 ≤ n) (ha : answer n 3 m rules = true) :
    threeCol n m = true := by
  let x : Fin n := ⟨0, hn⟩
  have hs := rep_iter n m (92 * n ^ 3)
  have hl : rules.length = 92 := by decide
  have hb : holds (UniformTemplate.iter n 3 m rules (92 * n ^ 3) (rules.map fun _ => 0)) 92 x x x := by
    unfold answer at ha
    rw [hl] at ha
    have hv := beq_iff_eq.mp ha
    simp only [holds, hv, Nat.testBit_two_pow_sub_one, decide_eq_true (pack_lt n x x x)]
  obtain ⟨k, hk⟩ : ∃ k, 92 * n ^ 3 = k + 1 := by
    have hpos : 0 < 92 * n ^ 3 := Nat.mul_pos (by decide) (pow_pos hn 3)
    exact ⟨92 * n ^ 3 - 1, by omega⟩
  rw [hk, iter_succ_right] at hs hb
  have hnf : ¬ (State.run (edge n m) (92 * n ^ 3)).fail := by
    rw [hk]
    exact (accept_round_iff hs x x x).mp hb
  exact color_of_proper _ (State.proper_run (edge n m) (edge_symm n m) (edge_irrefl n m) _)
    (State.painted_run_of_not_fail hn (edge n m) hnf)

end PEqualNP.Outside.L_lib_7451_aux

theorem PEqualNP.Outside.L_lib_7451 : let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 30, PEqualNP.UniformTemplate.Rule.prev 34, PEqualNP.UniformTemplate.Rule.prev 44, PEqualNP.UniformTemplate.Rule.prev 88, PEqualNP.UniformTemplate.Rule.prev 89, PEqualNP.UniformTemplate.Rule.prev 90, PEqualNP.UniformTemplate.Rule.prev 91, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.lt 3 2, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.and 8 14, PEqualNP.UniformTemplate.Rule.ex 1 15, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 13 16, PEqualNP.UniformTemplate.Rule.and 18 17, PEqualNP.UniformTemplate.Rule.ex 2 19, PEqualNP.UniformTemplate.Rule.not 20, PEqualNP.UniformTemplate.Rule.and 14 21, PEqualNP.UniformTemplate.Rule.ex 1 22, PEqualNP.UniformTemplate.Rule.and 8 22, PEqualNP.UniformTemplate.Rule.ex 1 24, PEqualNP.UniformTemplate.Rule.and 11 25, PEqualNP.UniformTemplate.Rule.ex 2 26, PEqualNP.UniformTemplate.Rule.not 27, PEqualNP.UniformTemplate.Rule.and 22 28, PEqualNP.UniformTemplate.Rule.or 1 29, PEqualNP.UniformTemplate.Rule.and 8 1, PEqualNP.UniformTemplate.Rule.ex 1 31, PEqualNP.UniformTemplate.Rule.and 29 32, PEqualNP.UniformTemplate.Rule.or 2 33, PEqualNP.UniformTemplate.Rule.and 9 19, PEqualNP.UniformTemplate.Rule.ex 2 35, PEqualNP.UniformTemplate.Rule.and 12 36, PEqualNP.UniformTemplate.Rule.ex 3 37, PEqualNP.UniformTemplate.Rule.not 38, PEqualNP.UniformTemplate.Rule.and 14 19, PEqualNP.UniformTemplate.Rule.and 40 39, PEqualNP.UniformTemplate.Rule.or 3 41, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.and 43 42, PEqualNP.UniformTemplate.Rule.ex 1 14, PEqualNP.UniformTemplate.Rule.not 45, PEqualNP.UniformTemplate.Rule.or 4 5, PEqualNP.UniformTemplate.Rule.or 47 6, PEqualNP.UniformTemplate.Rule.not 48, PEqualNP.UniformTemplate.Rule.and 8 48, PEqualNP.UniformTemplate.Rule.ex 1 50, PEqualNP.UniformTemplate.Rule.not 51, PEqualNP.UniformTemplate.Rule.and 9 2, PEqualNP.UniformTemplate.Rule.ex 2 53, PEqualNP.UniformTemplate.Rule.and 8 54, PEqualNP.UniformTemplate.Rule.ex 1 55, PEqualNP.UniformTemplate.Rule.and 10 56, PEqualNP.UniformTemplate.Rule.ex 3 57, PEqualNP.UniformTemplate.Rule.and 46 49, PEqualNP.UniformTemplate.Rule.and 58 52, PEqualNP.UniformTemplate.Rule.ex 2 60, PEqualNP.UniformTemplate.Rule.not 61, PEqualNP.UniformTemplate.Rule.and 59 62, PEqualNP.UniformTemplate.Rule.and 8 4, PEqualNP.UniformTemplate.Rule.ex 1 64, PEqualNP.UniformTemplate.Rule.and 13 65, PEqualNP.UniformTemplate.Rule.ex 2 66, PEqualNP.UniformTemplate.Rule.and 8 5, PEqualNP.UniformTemplate.Rule.ex 1 68, PEqualNP.UniformTemplate.Rule.and 13 69, PEqualNP.UniformTemplate.Rule.ex 2 70, PEqualNP.UniformTemplate.Rule.and 8 6, PEqualNP.UniformTemplate.Rule.ex 1 72, PEqualNP.UniformTemplate.Rule.and 13 73, PEqualNP.UniformTemplate.Rule.ex 2 74, PEqualNP.UniformTemplate.Rule.not 67, PEqualNP.UniformTemplate.Rule.not 71, PEqualNP.UniformTemplate.Rule.not 75, PEqualNP.UniformTemplate.Rule.and 67 71, PEqualNP.UniformTemplate.Rule.and 63 76, PEqualNP.UniformTemplate.Rule.and 67 77, PEqualNP.UniformTemplate.Rule.and 63 81, PEqualNP.UniformTemplate.Rule.and 79 78, PEqualNP.UniformTemplate.Rule.and 63 83, PEqualNP.UniformTemplate.Rule.and 79 75, PEqualNP.UniformTemplate.Rule.and 63 85, PEqualNP.UniformTemplate.Rule.ex 1 86, PEqualNP.UniformTemplate.Rule.or 4 80, PEqualNP.UniformTemplate.Rule.or 5 82, PEqualNP.UniformTemplate.Rule.or 6 84, PEqualNP.UniformTemplate.Rule.or 7 87, PEqualNP.UniformTemplate.Rule.not 91]; PEqualNP.UniformTemplate.WellFormed 3 true T = true ∧ ∀ n m : ℕ, 1 ≤ n → PEqualNP.UniformTemplate.answer n 3 m T = true → PEqualNP.UniformTemplate.threeCol n m = true
  := by
  constructor
  · decide
  · exact PEqualNP.Outside.L_lib_7451_aux.sound

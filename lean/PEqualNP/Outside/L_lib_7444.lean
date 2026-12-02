import PEqualNP.Defs
import PEqualNP.Defs.UniformTemplate

namespace PEqualNP.Outside.L_lib_7444
open PEqualNP.UniformTemplate

theorem bit_single (u t : Nat) : (1 <<< u).testBit t = decide (t = u) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : t = u
  · subst t; simp
  · by_cases ht : u ≤ t
    · obtain ⟨k, hk⟩ : ∃ k, t - u = k + 1 := ⟨t - u - 1, by omega⟩
      simp [ht, h, hk, Nat.testBit_succ]
    · simp [ht, h]

theorem fold_mask (p : Nat → Bool) (xs : List Nat) (a t : Nat) :
    ((xs.foldl (fun acc u => if p u then acc ||| (1 <<< u) else acc) a).testBit t) =
      (a.testBit t || (decide (t ∈ xs) && p t)) := by
  induction xs generalizing a with
  | nil => simp
  | cons u xs ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases en : p u = true
    · rw [if_pos en, Nat.testBit_or, bit_single]
      by_cases eq : t = u
      · subst t; simp [en]
      · simp [eq]
    · rw [if_neg en]
      by_cases eq : t = u
      · subst t; simp [en]
      · simp [eq]

theorem mask_bit (p : Nat → Bool) (t k : Nat) (h : t < k) :
    (maskOf k p).testBit t = p t := by
  simp [maskOf, fold_mask, h]

theorem fst_digit (n u v : Nat) (hu : u < n) : dig n (u + n * v) 1 = u := by
  rw [dig]
  simp [Nat.add_mod, Nat.mod_eq_of_lt hu]

theorem snd_digit (n u v : Nat) (hu : u < n) (hv : v < n) :
    dig n (u + n * v) 2 = v := by
  rw [dig]
  have hd : (u + n * v) / n = v := by
    rw [Nat.add_mul_div_left _ _ (by omega : 0 < n), Nat.div_eq_of_lt hu, Nat.zero_add]
  simpa [hd] using Nat.mod_eq_of_lt hv

theorem set_fst (n u v w : Nat) (hu : u < n) :
    setDig n (u + n * v) 1 w = w + n * v := by
  simp only [setDig, fst_digit n u v hu]
  simp
  omega

theorem set_snd (n u v w : Nat) (hu : u < n) (hv : v < n) :
    setDig n (u + n * v) 2 w = u + n * w := by
  simp [setDig, snd_digit n u v hu hv, Nat.mul_comm v n, Nat.mul_comm w n]

theorem tuple_lt (n u v : Nat) (hu : u < n) (hv : v < n) : u + n * v < n ^ 2 := by
  have h := Nat.mul_le_mul_left n (show v + 1 ≤ n by omega)
  rw [Nat.mul_add, Nat.mul_one] at h
  rw [pow_two]
  omega

theorem not_mask (w n t : Nat) (ht : t < n) :
    ((2 ^ n - 1) ^^^ w).testBit t = !w.testBit t := by
  simp [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, ht]

theorem adj_symm (m u v : Nat) : adj m u v = adj m v u := by
  have hb : (u == v) = (v == u) := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h; exact beq_iff_eq.mpr (beq_iff_eq.mp h).symm
    · intro h; exact beq_iff_eq.mpr (beq_iff_eq.mp h).symm
  simp only [adj, bne, hb, pairIdx, min_comm u v, max_comm u v]

abbrev Pred2 := Nat → Nat → Bool

def getPred (l : List Pred2) (i : Nat) : Pred2 := l.getD (i - 1) (fun _ _ => false)

def Pointwise (n : Nat) (mask : Nat) (p : Pred2) : Prop :=
  ∀ u v, u < n → v < n → mask.testBit (u + n * v) = p u v

def Match (n : Nat) (a : List Nat) (b : List Pred2) : Prop := List.Forall₂ (Pointwise n) a b

theorem getD_match {n a b} (h : Match n a b) (i : Nat) :
    Pointwise n (a.getD i 0) (b.getD i (fun _ _ => false)) := by
  induction h generalizing i with
  | nil => intro u v hu hv; simp
  | cons hs ht ih => cases i with
    | zero => exact hs
    | succ i => exact ih i

theorem get_match {n a b} (h : Match n a b) (i : Nat) :
    Pointwise n (getRel a i) (getPred b i) := getD_match h (i - 1)

def evalPred (n m : Nat) (prv cur : List Pred2) : Rule → Pred2
  | .E a b => fun u v => adj m (if a = 1 then u else v) (if b = 1 then u else v)
  | .eq a b => fun u v => (if a = 1 then u else v) == (if b = 1 then u else v)
  | .lt a b => fun u v => decide ((if a = 1 then u else v) < (if b = 1 then u else v))
  | .and i j => fun u v => getPred cur i u v && getPred cur j u v
  | .or i j => fun u v => getPred cur i u v || getPred cur j u v
  | .not i => fun u v => !getPred cur i u v
  | .ex a i => fun u v => (List.range n).any fun w =>
      if a = 1 then getPred cur i w v else getPred cur i u w
  | .prev i => getPred prv i

def ValidRule : Rule → Prop
  | .E a b | .eq a b | .lt a b => (a = 1 ∨ a = 2) ∧ (b = 1 ∨ b = 2)
  | .ex a _ => a = 1 ∨ a = 2
  | _ => True

theorem get_digit n u v a (hu : u < n) (hv : v < n) (ha : a = 1 ∨ a = 2) :
    dig n (u + n * v) a = if a = 1 then u else v := by
  rcases ha with rfl | rfl
  · simp [fst_digit n u v hu]
  · simp [snd_digit n u v hu hv]

theorem rule_match {n m prv cur p q} (hp : Match n prv p) (hq : Match n cur q)
    (rule : Rule) (valid : ValidRule rule) :
    Pointwise n (evalRule n 2 m prv cur rule) (evalPred n m p q rule) := by
  intro u v hu hv
  have ht := tuple_lt n u v hu hv
  cases rule with
  | E a b =>
    rw [evalRule, evalPred, mask_bit _ _ _ ht, get_digit _ _ _ _ hu hv valid.1,
      get_digit _ _ _ _ hu hv valid.2]
  | eq a b =>
    rw [evalRule, evalPred, mask_bit _ _ _ ht, get_digit _ _ _ _ hu hv valid.1,
      get_digit _ _ _ _ hu hv valid.2]
  | lt a b =>
    rw [evalRule, evalPred, mask_bit _ _ _ ht, get_digit _ _ _ _ hu hv valid.1,
      get_digit _ _ _ _ hu hv valid.2]
  | and i j =>
    simp only [evalRule, evalPred, Nat.testBit_and, get_match hq i u v hu hv, get_match hq j u v hu hv]
  | or i j =>
    simp only [evalRule, evalPred, Nat.testBit_or, get_match hq i u v hu hv, get_match hq j u v hu hv]
  | not i =>
    simp only [evalRule, evalPred, not_mask _ _ _ ht, get_match hq i u v hu hv]
  | prev i => exact get_match hp i u v hu hv
  | ex a i =>
    simp only [evalRule, evalPred, mask_bit _ _ _ ht]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    apply exists_congr
    intro w
    apply and_congr_right
    intro hw'
    have hw'' := List.mem_range.mp hw'
    rcases valid with rfl | rfl
    · rw [set_fst n u v w hu]
      simp [get_match hq i w v hw'' hv]
    · rw [set_snd n u v w hu hv]
      simp [get_match hq i u w hu hw'']

def predRound (n m : Nat) (rules : List Rule) (prv : List Pred2) : List Pred2 :=
  rules.foldl (fun cur rule => cur ++ [evalPred n m prv cur rule]) []

theorem match_push {n a b m f} (h : Match n a b) (hx : Pointwise n m f) :
    Match n (a ++ [m]) (b ++ [f]) := by
  induction h with
  | nil => exact .cons hx .nil
  | cons h₁ h₂ ih => exact .cons h₁ ih

theorem fold_match {n m prv p} (hp : Match n prv p) (rules : List Rule)
    (h : ∀ r ∈ rules, ValidRule r) {a b} (hab : Match n a b) :
    Match n (rules.foldl (fun cur r => cur ++ [evalRule n 2 m prv cur r]) a)
      (rules.foldl (fun cur r => cur ++ [evalPred n m p cur r]) b) := by
  induction rules generalizing a b with
  | nil => exact hab
  | cons r rs ih =>
    simp only [List.foldl_cons]
    apply ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    exact match_push hab (rule_match hp hab r (h r List.mem_cons_self))

theorem round_match {n m prv p} (hp : Match n prv p) (rules : List Rule)
    (h : ∀ r ∈ rules, ValidRule r) :
    Match n (round n 2 m rules prv) (predRound n m rules p) :=
  fold_match hp rules h .nil


def trialRules : List Rule :=
  [Rule.prev 42, Rule.prev 43, Rule.prev 44, Rule.prev 45, Rule.eq 1 2, Rule.lt 2 1, Rule.E 1 2, Rule.or 1 2, Rule.or 8 3, Rule.and 5 9, Rule.ex 1 10, Rule.not 9, Rule.not 11, Rule.and 6 13, Rule.ex 2 14, Rule.not 15, Rule.and 12 16, Rule.and 5 1, Rule.ex 1 18, Rule.and 7 19, Rule.ex 2 20, Rule.and 5 2, Rule.ex 1 22, Rule.and 7 23, Rule.ex 2 24, Rule.and 5 3, Rule.ex 1 26, Rule.and 7 27, Rule.ex 2 28, Rule.not 21, Rule.and 17 30, Rule.not 25, Rule.and 21 32, Rule.and 17 33, Rule.not 29, Rule.and 21 25, Rule.and 36 35, Rule.and 17 37, Rule.and 36 29, Rule.and 17 39, Rule.ex 1 40, Rule.or 1 31, Rule.or 2 34, Rule.or 3 38, Rule.or 4 41, Rule.not 45]

def fn01 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => getPred p 42 u v

def fn02 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => getPred p 43 u v

def fn03 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => getPred p 44 u v

def fn04 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => getPred p 45 u v

def fn05 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => u == v

def fn06 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => decide (v < u)

def fn07 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => adj m u v

def fn08 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => fn01 n m p u v || fn02 n m p u v

def fn09 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => fn08 n m p u v || fn03 n m p u v

def fn10 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => fn05 n m p u v && fn09 n m p u v

def fn11 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => (List.range n).any fun w => fn10 n m p w v

def fn12 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => !fn09 n m p u v

def fn13 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => !fn11 n m p u v

def fn14 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => fn06 n m p u v && fn13 n m p u v

def fn15 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => (List.range n).any fun w => fn14 n m p u w

def fn16 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => !fn15 n m p u v

def fn17 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => fn12 n m p u v && fn16 n m p u v

def fn18 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => fn05 n m p u v && fn01 n m p u v

def fn19 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => (List.range n).any fun w => fn18 n m p w v

def fn20 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => fn07 n m p u v && fn19 n m p u v

def fn21 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => (List.range n).any fun w => fn20 n m p u w

def fn22 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => fn05 n m p u v && fn02 n m p u v

def fn23 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => (List.range n).any fun w => fn22 n m p w v

def fn24 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => fn07 n m p u v && fn23 n m p u v

def fn25 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => (List.range n).any fun w => fn24 n m p u w

def fn26 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => fn05 n m p u v && fn03 n m p u v

def fn27 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => (List.range n).any fun w => fn26 n m p w v

def fn28 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => fn07 n m p u v && fn27 n m p u v

def fn29 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => (List.range n).any fun w => fn28 n m p u w

def fn30 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => !fn21 n m p u v

def fn31 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => fn17 n m p u v && fn30 n m p u v

def fn32 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => !fn25 n m p u v

def fn33 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => fn21 n m p u v && fn32 n m p u v

def fn34 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => fn17 n m p u v && fn33 n m p u v

def fn35 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => !fn29 n m p u v

def fn36 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => fn21 n m p u v && fn25 n m p u v

def fn37 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => fn36 n m p u v && fn35 n m p u v

def fn38 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => fn17 n m p u v && fn37 n m p u v

def fn39 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => fn36 n m p u v && fn29 n m p u v

def fn40 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => fn17 n m p u v && fn39 n m p u v

def fn41 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => (List.range n).any fun w => fn40 n m p w v

def fn42 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => fn01 n m p u v || fn31 n m p u v

def fn43 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => fn02 n m p u v || fn34 n m p u v

def fn44 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => fn03 n m p u v || fn38 n m p u v

def fn45 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => fn04 n m p u v || fn41 n m p u v

def fn46 (n m : Nat) (p : List Pred2) : Pred2 := fun u v => !fn45 n m p u v

theorem stage01 (n m : Nat) (p : List Pred2) :
    ([] : List Pred2) ++ [evalPred n m p ([] : List Pred2) (Rule.prev 42)] = [fn01 n m p] := rfl

theorem stage02 (n m : Nat) (p : List Pred2) :
    [fn01 n m p] ++ [evalPred n m p [fn01 n m p] (Rule.prev 43)] = [fn01 n m p, fn02 n m p] := rfl

theorem stage03 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p] (Rule.prev 44)] = [fn01 n m p, fn02 n m p, fn03 n m p] := rfl

theorem stage04 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p] (Rule.prev 45)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p] := rfl

theorem stage05 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p] (Rule.eq 1 2)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p] := rfl

theorem stage06 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p] (Rule.lt 2 1)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p] := rfl

theorem stage07 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p] (Rule.E 1 2)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p] := rfl

theorem stage08 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p] (Rule.or 1 2)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p] := rfl

theorem stage09 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p] (Rule.or 8 3)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p] := rfl

theorem stage10 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p] (Rule.and 5 9)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p] := rfl

theorem stage11 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p] (Rule.ex 1 10)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p] := rfl

theorem stage12 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p] (Rule.not 9)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p] := rfl

theorem stage13 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p] (Rule.not 11)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p] := rfl

theorem stage14 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p] (Rule.and 6 13)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p] := rfl

theorem stage15 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p] (Rule.ex 2 14)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p] := rfl

theorem stage16 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p] (Rule.not 15)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p] := rfl

theorem stage17 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p] (Rule.and 12 16)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p] := rfl

theorem stage18 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p] (Rule.and 5 1)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p] := rfl

theorem stage19 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p] (Rule.ex 1 18)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p] := rfl

theorem stage20 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p] (Rule.and 7 19)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p] := rfl

theorem stage21 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p] (Rule.ex 2 20)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p] := rfl

theorem stage22 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p] (Rule.and 5 2)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p] := rfl

theorem stage23 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p] (Rule.ex 1 22)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p] := rfl

theorem stage24 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p] (Rule.and 7 23)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p] := rfl

theorem stage25 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p] (Rule.ex 2 24)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p] := rfl

theorem stage26 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p] (Rule.and 5 3)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p] := rfl

theorem stage27 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p] (Rule.ex 1 26)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p] := rfl

theorem stage28 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p] (Rule.and 7 27)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p] := rfl

theorem stage29 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p] (Rule.ex 2 28)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p] := rfl

theorem stage30 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p] (Rule.not 21)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p] := rfl

theorem stage31 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p] (Rule.and 17 30)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p] := rfl

theorem stage32 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p] (Rule.not 25)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p] := rfl

theorem stage33 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p] (Rule.and 21 32)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p] := rfl

theorem stage34 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p] (Rule.and 17 33)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p] := rfl

theorem stage35 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p] (Rule.not 29)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p] := rfl

theorem stage36 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p] (Rule.and 21 25)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p] := rfl

theorem stage37 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p] (Rule.and 36 35)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p, fn37 n m p] := rfl

theorem stage38 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p, fn37 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p, fn37 n m p] (Rule.and 17 37)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p, fn37 n m p, fn38 n m p] := rfl

theorem stage39 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p, fn37 n m p, fn38 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p, fn37 n m p, fn38 n m p] (Rule.and 36 29)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p, fn37 n m p, fn38 n m p, fn39 n m p] := rfl

theorem stage40 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p, fn37 n m p, fn38 n m p, fn39 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p, fn37 n m p, fn38 n m p, fn39 n m p] (Rule.and 17 39)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p, fn37 n m p, fn38 n m p, fn39 n m p, fn40 n m p] := rfl

theorem stage41 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p, fn37 n m p, fn38 n m p, fn39 n m p, fn40 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p, fn37 n m p, fn38 n m p, fn39 n m p, fn40 n m p] (Rule.ex 1 40)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p, fn37 n m p, fn38 n m p, fn39 n m p, fn40 n m p, fn41 n m p] := rfl

theorem stage42 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p, fn37 n m p, fn38 n m p, fn39 n m p, fn40 n m p, fn41 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p, fn37 n m p, fn38 n m p, fn39 n m p, fn40 n m p, fn41 n m p] (Rule.or 1 31)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p, fn37 n m p, fn38 n m p, fn39 n m p, fn40 n m p, fn41 n m p, fn42 n m p] := rfl

theorem stage43 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p, fn37 n m p, fn38 n m p, fn39 n m p, fn40 n m p, fn41 n m p, fn42 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p, fn37 n m p, fn38 n m p, fn39 n m p, fn40 n m p, fn41 n m p, fn42 n m p] (Rule.or 2 34)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p, fn37 n m p, fn38 n m p, fn39 n m p, fn40 n m p, fn41 n m p, fn42 n m p, fn43 n m p] := rfl

theorem stage44 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p, fn37 n m p, fn38 n m p, fn39 n m p, fn40 n m p, fn41 n m p, fn42 n m p, fn43 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p, fn37 n m p, fn38 n m p, fn39 n m p, fn40 n m p, fn41 n m p, fn42 n m p, fn43 n m p] (Rule.or 3 38)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p, fn37 n m p, fn38 n m p, fn39 n m p, fn40 n m p, fn41 n m p, fn42 n m p, fn43 n m p, fn44 n m p] := rfl

theorem stage45 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p, fn37 n m p, fn38 n m p, fn39 n m p, fn40 n m p, fn41 n m p, fn42 n m p, fn43 n m p, fn44 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p, fn37 n m p, fn38 n m p, fn39 n m p, fn40 n m p, fn41 n m p, fn42 n m p, fn43 n m p, fn44 n m p] (Rule.or 4 41)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p, fn37 n m p, fn38 n m p, fn39 n m p, fn40 n m p, fn41 n m p, fn42 n m p, fn43 n m p, fn44 n m p, fn45 n m p] := rfl

theorem stage46 (n m : Nat) (p : List Pred2) :
    [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p, fn37 n m p, fn38 n m p, fn39 n m p, fn40 n m p, fn41 n m p, fn42 n m p, fn43 n m p, fn44 n m p, fn45 n m p] ++ [evalPred n m p [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p, fn37 n m p, fn38 n m p, fn39 n m p, fn40 n m p, fn41 n m p, fn42 n m p, fn43 n m p, fn44 n m p, fn45 n m p] (Rule.not 45)] = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p, fn37 n m p, fn38 n m p, fn39 n m p, fn40 n m p, fn41 n m p, fn42 n m p, fn43 n m p, fn44 n m p, fn45 n m p, fn46 n m p] := rfl

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
theorem concreteRound (n m : Nat) (p : List Pred2) :
    predRound n m trialRules p = [fn01 n m p, fn02 n m p, fn03 n m p, fn04 n m p, fn05 n m p, fn06 n m p, fn07 n m p, fn08 n m p, fn09 n m p, fn10 n m p, fn11 n m p, fn12 n m p, fn13 n m p, fn14 n m p, fn15 n m p, fn16 n m p, fn17 n m p, fn18 n m p, fn19 n m p, fn20 n m p, fn21 n m p, fn22 n m p, fn23 n m p, fn24 n m p, fn25 n m p, fn26 n m p, fn27 n m p, fn28 n m p, fn29 n m p, fn30 n m p, fn31 n m p, fn32 n m p, fn33 n m p, fn34 n m p, fn35 n m p, fn36 n m p, fn37 n m p, fn38 n m p, fn39 n m p, fn40 n m p, fn41 n m p, fn42 n m p, fn43 n m p, fn44 n m p, fn45 n m p, fn46 n m p] := by
  rw [predRound, trialRules]
  rw [List.foldl_cons, stage01]
  rw [List.foldl_cons, stage02]
  rw [List.foldl_cons, stage03]
  rw [List.foldl_cons, stage04]
  rw [List.foldl_cons, stage05]
  rw [List.foldl_cons, stage06]
  rw [List.foldl_cons, stage07]
  rw [List.foldl_cons, stage08]
  rw [List.foldl_cons, stage09]
  rw [List.foldl_cons, stage10]
  rw [List.foldl_cons, stage11]
  rw [List.foldl_cons, stage12]
  rw [List.foldl_cons, stage13]
  rw [List.foldl_cons, stage14]
  rw [List.foldl_cons, stage15]
  rw [List.foldl_cons, stage16]
  rw [List.foldl_cons, stage17]
  rw [List.foldl_cons, stage18]
  rw [List.foldl_cons, stage19]
  rw [List.foldl_cons, stage20]
  rw [List.foldl_cons, stage21]
  rw [List.foldl_cons, stage22]
  rw [List.foldl_cons, stage23]
  rw [List.foldl_cons, stage24]
  rw [List.foldl_cons, stage25]
  rw [List.foldl_cons, stage26]
  rw [List.foldl_cons, stage27]
  rw [List.foldl_cons, stage28]
  rw [List.foldl_cons, stage29]
  rw [List.foldl_cons, stage30]
  rw [List.foldl_cons, stage31]
  rw [List.foldl_cons, stage32]
  rw [List.foldl_cons, stage33]
  rw [List.foldl_cons, stage34]
  rw [List.foldl_cons, stage35]
  rw [List.foldl_cons, stage36]
  rw [List.foldl_cons, stage37]
  rw [List.foldl_cons, stage38]
  rw [List.foldl_cons, stage39]
  rw [List.foldl_cons, stage40]
  rw [List.foldl_cons, stage41]
  rw [List.foldl_cons, stage42]
  rw [List.foldl_cons, stage43]
  rw [List.foldl_cons, stage44]
  rw [List.foldl_cons, stage45]
  rw [List.foldl_cons, stage46]
  try rfl

def oldSeen (p : List Pred2) (u v : Nat) : Bool :=
  (getPred p 42 u v || getPred p 43 u v) || getPred p 44 u v

def firstOpen (n : Nat) (p : List Pred2) (u v : Nat) : Bool :=
  !oldSeen p u v && !(List.range n).any fun w =>
    decide (w < u) && !(List.range n).any (fun z => (z == w) && oldSeen p z w)

def hitsColor (n m : Nat) (p : List Pred2) (index u : Nat) : Bool :=
  (List.range n).any fun w =>
    adj m u w && (List.range n).any (fun z => (z == w) && getPred p index z w)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem round_c0 (n m : Nat) (p : List Pred2) (u v : Nat) :
    getPred (predRound n m trialRules p) 42 u v =
      (getPred p 42 u v || (firstOpen n p u v && !hitsColor n m p 42 u)) := by rw [concreteRound]; rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem round_c1 (n m : Nat) (p : List Pred2) (u v : Nat) :
    getPred (predRound n m trialRules p) 43 u v =
      (getPred p 43 u v || (firstOpen n p u v && (hitsColor n m p 42 u && !hitsColor n m p 43 u))) := by rw [concreteRound]; rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem round_c2 (n m : Nat) (p : List Pred2) (u v : Nat) :
    getPred (predRound n m trialRules p) 44 u v =
      (getPred p 44 u v || (firstOpen n p u v &&
         ((hitsColor n m p 42 u && hitsColor n m p 43 u) && !hitsColor n m p 44 u))) := by rw [concreteRound]; rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem round_fail (n m : Nat) (p : List Pred2) (u v : Nat) :
    getPred (predRound n m trialRules p) 45 u v = (getPred p 45 u v ||
      (List.range n).any fun z => firstOpen n p z v &&
        ((hitsColor n m p 42 z && hitsColor n m p 43 z) && hitsColor n m p 44 z)) := by rw [concreteRound]; rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem round_yes (n m : Nat) (p : List Pred2) (u v : Nat) :
    getPred (predRound n m trialRules p) 46 u v = !getPred (predRound n m trialRules p) 45 u v := by rw [concreteRound]; rfl

theorem rules_legal (rule : Rule) (h : rule ∈ trialRules) : ValidRule rule := by
  simp only [trialRules, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ValidRule]

theorem any_at (n w : Nat) (f : Nat → Bool) (hw : w < n) :
    ((List.range n).any fun z => (z == w) && f z) = f w := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.mem_range]
  constructor
  · rintro ⟨z, hz, rfl, hf⟩; exact hf
  · intro hf; exact ⟨w, hw, rfl, hf⟩

def mark (k : Nat) (color : Nat → Nat) (i u : Nat) : Bool := decide (u < k ∧ color u = i)

structure Good (n m k : Nat) (color : Nat → Nat) (p : List Pred2) : Prop where
  bound : ∀ u, color u < 3
  valid : ∀ u v, u < n → v < n → u < k → v < k → adj m u v = true → color u ≠ color v
  mark0 : ∀ u v, u < n → v < n → getPred p 42 u v = mark k color 0 u
  mark1 : ∀ u v, u < n → v < n → getPred p 43 u v = mark k color 1 u
  mark2 : ∀ u v, u < n → v < n → getPred p 44 u v = mark k color 2 u
  pass : ∀ u v, u < n → v < n → getPred p 45 u v = false

def Failed (n : Nat) (p : List Pred2) : Prop :=
  ∀ u v, u < n → v < n → getPred p 45 u v = true

theorem norm_seen {n m k color p} (h : Good n m k color p) (u v : Nat) (hu : u < n) (hv : v < n) :
    oldSeen p u v = decide (u < k) := by
  rw [oldSeen, h.mark0 _ _ hu hv, h.mark1 _ _ hu hv, h.mark2 _ _ hu hv]
  have hc := h.bound u
  by_cases hk : u < k
  · obtain hc | hc | hc : color u = 0 ∨ color u = 1 ∨ color u = 2 := by omega
    all_goals simp [mark, hk, hc]
  · simp [mark, hk]

theorem norm_open {n m k color p} (h : Good n m k color p) (u v : Nat) (hu : u < n) (hv : v < n) :
    firstOpen n p u v = decide (u = k) := by
  rw [firstOpen, norm_seen h u v hu hv]
  have hSmaller : ((List.range n).any fun w => decide (w < u) &&
      !(List.range n).any (fun z => (z == w) && oldSeen p z w)) = decide (k < u) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range]
    constructor
    · rintro ⟨w, hw, hwu, he⟩
      rw [any_at n w _ hw, norm_seen h w w hw hw] at he
      have : ¬ w < k := by simpa using he
      omega
    · intro hku
      have hk : k < n := by omega
      exact ⟨k, hk, hku, by rw [any_at n k _ hk, norm_seen h k k hk hk]; simp⟩
  rw [hSmaller]
  apply Bool.eq_iff_iff.mpr
  simp
  omega

def usedNeighbor (n m k : Nat) (color : Nat → Nat) (i u : Nat) : Bool :=
  (List.range n).any fun w => adj m u w && mark k color i w

theorem norm_color {n m k color p} (h : Good n m k color p) (i u : Nat)
    (hmark : ∀ w z, w < n → z < n → getPred p i w z = mark k color (i - 42) w) :
    hitsColor n m p i u = usedNeighbor n m k color (i - 42) u := by
  unfold hitsColor usedNeighbor
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  apply exists_congr
  intro w
  apply and_congr_right
  intro hw
  have hw' := List.mem_range.mp hw
  rw [any_at n w _ hw', hmark _ _ hw' hw']

theorem norm_has0 {n m k color p} (h : Good n m k color p) (u : Nat) :
    hitsColor n m p 42 u = usedNeighbor n m k color 0 u := norm_color h 42 u h.mark0

theorem norm_has1 {n m k color p} (h : Good n m k color p) (u : Nat) :
    hitsColor n m p 43 u = usedNeighbor n m k color 1 u := norm_color h 43 u h.mark1

theorem norm_has2 {n m k color p} (h : Good n m k color p) (u : Nat) :
    hitsColor n m p 44 u = usedNeighbor n m k color 2 u := norm_color h 44 u h.mark2

theorem blocked_by {n m k color i u w} (hn : usedNeighbor n m k color i u = false)
    (hw : w < n) (hk : w < k) (he : adj m u w = true) : color w ≠ i := by
  intro eq
  have hb : usedNeighbor n m k color i u = true := by
    unfold usedNeighbor
    apply List.any_eq_true.mpr
    exact ⟨w, List.mem_range.mpr hw, by simp [he, mark, hk, eq]⟩
  rw [hb] at hn
  contradiction

theorem fail_next {n m k color p} (h : Good n m k color p) (u v : Nat) (hu : u < n) (hv : v < n) :
    getPred (predRound n m trialRules p) 45 u v = (decide (k < n) &&
      ((usedNeighbor n m k color 0 k && usedNeighbor n m k color 1 k) && usedNeighbor n m k color 2 k)) := by
  rw [round_fail, h.pass _ _ hu hv, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range]
  constructor
  · rintro ⟨z, hz, hselect, hused⟩
    have heq : z = k := by simpa [norm_open h z v hz hv] using hselect
    subst z
    exact ⟨hz, by simpa only [norm_has0 h k, norm_has1 h k, norm_has2 h k] using hused⟩
  · rintro ⟨hk, hit⟩
    exact ⟨k, hk, by simp [norm_open h k v hk hv],
      by simpa only [norm_has0 h k, norm_has1 h k, norm_has2 h k] using hit⟩

def choose (h0 h1 : Bool) : Nat := if h0 then (if h1 then 2 else 1) else 0

def advanceColor (color : Nat → Nat) (k : Nat) (h0 h1 : Bool) (u : Nat) : Nat :=
  if u = k then choose h0 h1 else color u

theorem failed_stays {n m p} (h : Failed n p) : Failed n (predRound n m trialRules p) := by
  intro u v hu hv
  rw [round_fail, h u v hu hv]
  rfl

theorem update_good {n m k color p} (h : Good n m k color p) :
    Failed n (predRound n m trialRules p) ∨ ∃ next, Good n m (k + 1) next (predRound n m trialRules p) := by
  let h0 := usedNeighbor n m k color 0 k
  let h1 := usedNeighbor n m k color 1 k
  let h2 := usedNeighbor n m k color 2 k
  let fresh := advanceColor color k h0 h1
  have nohit : ∀ (hk : k < n), ¬ ((h0 && h1) && h2) = true →
      usedNeighbor n m k color (fresh k) k = false := by
    intro hk hb
    simp only [fresh, advanceColor, if_pos rfl]
    cases b0 : h0
    · simp only [choose, b0, Bool.false_eq_true, if_false]
      exact b0
    · cases b1 : h1
      · simp only [choose, b0, b1, Bool.false_eq_true, if_false, if_true]
        exact b1
      · cases b2 : h2
        · simp only [choose, b0, b1, if_true]
          exact b2
        · simp [b0, b1, b2] at hb
  by_cases cease : k < n ∧ ((h0 && h1) && h2) = true
  · left
    intro u v hu hv
    rw [fail_next h u v hu hv]
    change (decide (k < n) && ((h0 && h1) && h2)) = true
    simp [cease.1, cease.2]
  · right
    refine ⟨fresh, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u
      by_cases hu : u = k
      · cases b0 : h0 <;> cases b1 : h1 <;> simp [fresh, advanceColor, hu, choose, b0, b1]
      · simp [fresh, advanceColor, hu, h.bound u]
    · intro u v hu hv huk hvk he
      by_cases ue : u = k
      · subst u
        by_cases ve : v = k
        · subst v; simp [adj] at he
        · have near := nohit hu (fun bad => cease ⟨hu, bad⟩)
          intro eq
          have hn := blocked_by near hv (by omega) he
          exact hn (by simpa [fresh, advanceColor, ve] using eq.symm)
      · by_cases ve : v = k
        · subst v
          have near := nohit hv (fun bad => cease ⟨hv, bad⟩)
          have he' : adj m k u = true := by rwa [adj_symm m k u]
          intro eq
          have hn := blocked_by near hu (by omega) he'
          exact hn (by simpa [fresh, advanceColor, ue] using eq)
        · simpa only [fresh, advanceColor, if_neg ue, if_neg ve] using h.valid u v hu hv (by omega) (by omega) he
    · intro u v hu hv
      rw [round_c0, h.mark0 _ _ hu hv, norm_open h u v hu hv, norm_has0 h u]
      by_cases he : u = k
      · subst u
        change (mark k color 0 k || (decide (k = k) && !h0)) = mark (k + 1) fresh 0 k
        cases hh : h0 <;> cases hj : h1 <;> simp [mark, fresh, advanceColor, choose, hh, hj]
      · have before : u < k + 1 ↔ u < k := by omega
        simp [mark, fresh, advanceColor, he, before]
    · intro u v hu hv
      rw [round_c1, h.mark1 _ _ hu hv, norm_open h u v hu hv, norm_has0 h u, norm_has1 h u]
      by_cases he : u = k
      · subst u
        change (mark k color 1 k || (decide (k = k) && (h0 && !h1))) = mark (k + 1) fresh 1 k
        cases hh : h0 <;> cases hj : h1 <;> simp [mark, fresh, advanceColor, choose, hh, hj]
      · have before : u < k + 1 ↔ u < k := by omega
        simp [mark, fresh, advanceColor, he, before]
    · intro u v hu hv
      rw [round_c2, h.mark2 _ _ hu hv, norm_open h u v hu hv, norm_has0 h u, norm_has1 h u, norm_has2 h u]
      by_cases he : u = k
      · subst u
        have allowed := fun b => cease ⟨hu, b⟩
        change (mark k color 2 k || (decide (k = k) && ((h0 && h1) && !h2))) = mark (k + 1) fresh 2 k
        cases hh : h0 <;> cases hj : h1 <;> cases hz : h2 <;> simp [hh,hj,hz] at allowed
        all_goals simp [mark, fresh, advanceColor, choose, hh, hj, hz]
      · have before : u < k + 1 ↔ u < k := by omega
        simp [mark, fresh, advanceColor, he, before]
    · intro u v hu hv
      rw [fail_next h u v hu hv]
      change (decide (k < n) && ((h0 && h1) && h2)) = false
      simpa using cease

def startPred : List Pred2 := trialRules.map fun _ _ _ => false

def predAfter (n m : Nat) : Nat → List Pred2
  | 0 => startPred
  | k + 1 => predRound n m trialRules (predAfter n m k)

theorem start_match (n : Nat) : Match n (trialRules.map (fun _ => 0)) startPred := by
  unfold startPred
  generalize trialRules = rules
  induction rules with
  | nil => exact .nil
  | cons r rs ih => exact .cons (by intro u v hu hv; simp) ih

theorem start_good (n m : Nat) : Good n m 0 (fun _ => 0) startPred := by
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v hu hv huk hvk; omega
  all_goals intros; simp [startPred, getPred, trialRules, mark]

theorem iter_last (n r m : Nat) (rules : List Rule) (k : Nat) (s : List Nat) :
    iter n r m rules (k + 1) s = round n r m rules (iter n r m rules k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih (round n r m rules s)

theorem pred_iterates (n m k : Nat) :
    Match n (iter n 2 m trialRules k (trialRules.map (fun _ => 0))) (predAfter n m k) := by
  induction k with
  | zero => exact start_match n
  | succ k ih =>
    rw [iter_last, predAfter]
    exact round_match ih trialRules rules_legal

theorem invariant (n m k : Nat) : Failed n (predAfter n m k) ∨ ∃ color, Good n m k color (predAfter n m k) := by
  induction k with
  | zero => exact .inr ⟨_, start_good n m⟩
  | succ k ih =>
    rcases ih with failed | ⟨color, good⟩
    · exact .inl (failed_stays failed)
    · exact update_good good

def encode (color : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => encode color k + color k * 3 ^ k

theorem encode_lt (color : Nat → Nat) (hc : ∀ i, color i < 3) (k : Nat) : encode color k < 3 ^ k := by
  induction k with
  | zero => simp [encode]
  | succ k ih =>
    rw [encode]
    calc
      encode color k + color k * 3 ^ k < 3 ^ k + color k * 3 ^ k := Nat.add_lt_add_right ih _
      _ = (color k + 1) * 3 ^ k := by ring
      _ ≤ 3 * 3 ^ k := Nat.mul_le_mul_right _ (by have := hc k; omega)
      _ = 3 ^ (k + 1) := by ring

theorem encode_at (color : Nat → Nat) (hc : ∀ i, color i < 3) (k i : Nat) (hi : i < k) :
    dig 3 (encode color k) (i + 1) = color i := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [dig, Nat.add_sub_cancel, encode]
    have pos : 0 < 3 ^ i := by positivity
    by_cases e : i = k
    · subst i
      rw [Nat.mul_comm (color k), Nat.add_mul_div_left _ _ pos,
        Nat.div_eq_of_lt (encode_lt color hc k), Nat.zero_add, Nat.mod_eq_of_lt (hc k)]
    · have before : i < k := by omega
      have hk : k = i + (k - i) := by omega
      have pow : 3 ^ k = 3 ^ i * 3 ^ (k - i) := by
        calc 3 ^ k = 3 ^ (i + (k - i)) := congrArg (fun j : Nat => 3 ^ j) hk
             _ = _ := pow_add _ _ _
      have rearrange : color k * 3 ^ k = 3 ^ i * (color k * 3 ^ (k - i)) := by rw [pow]; ring
      have divisible : 3 ∣ color k * 3 ^ (k - i) := by
        have base : 3 ∣ 3 ^ (k - i) := dvd_pow_self 3 (by omega)
        exact dvd_mul_of_dvd_right base _
      rw [rearrange, Nat.add_mul_div_left _ _ pos, Nat.add_mod,
        Nat.mod_eq_zero_of_dvd divisible, Nat.add_zero, Nat.mod_mod]
      simpa [dig] using ih before

theorem good_is_coloring {n m k color p} (h : Good n m k color p) (large : n ≤ k) :
    threeCol n m = true := by
  apply List.any_eq_true.mpr
  refine ⟨encode color n, List.mem_range.mpr (encode_lt color h.bound n), ?_⟩
  apply List.all_eq_true.mpr
  intro u hu
  apply List.all_eq_true.mpr
  intro v hv
  have hu' := List.mem_range.mp hu
  have hv' := List.mem_range.mp hv
  rw [encode_at _ h.bound _ _ hu', encode_at _ h.bound _ _ hv']
  by_cases edge : adj m u v = true
  · have diff := h.valid u v hu' hv' (by omega) (by omega) edge
    simp [edge, diff]
  · simp [edge]

theorem uniform_safe (n m : Nat) (hn : 1 ≤ n) (answer_yes : answer n 2 m trialRules = true) :
    threeCol n m = true := by
  let k := trialRules.length * n ^ 2
  have len : trialRules.length = 46 := by decide
  have enough : n ≤ k := by
    change n ≤ trialRules.length * n ^ 2
    rw [len, pow_two]
    have h := Nat.mul_le_mul_left n hn
    simp only [Nat.mul_one] at h
    omega
  rcases invariant n m k with failed | ⟨color, good⟩
  · have h0 : 0 < n := by omega
    have h00 := tuple_lt n 0 0 h0 h0
    have accepted : getRel (iter n 2 m trialRules k (trialRules.map fun _ => 0)) 46 = 2 ^ (n ^ 2) - 1 := by
      unfold answer at answer_yes
      rw [len] at answer_yes
      simpa [k, len] using (beq_iff_eq.mp answer_yes)
    have hmatch := get_match (pred_iterates n m k) 46 0 0 h0 h0
    rw [accepted, Nat.testBit_two_pow_sub_one] at hmatch
    have accepted_pred : getPred (predAfter n m k) 46 0 0 = true := by
      simpa [h0] using hmatch.symm
    obtain ⟨j, e⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [e, predAfter, round_yes] at accepted_pred
    have hf := failed 0 0 h0 h0
    rw [e, predAfter] at hf
    simp [hf] at accepted_pred
  · exact good_is_coloring good enough

end PEqualNP.Outside.L_lib_7444

theorem PEqualNP.Outside.L_lib_7444 : let T : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 42, PEqualNP.UniformTemplate.Rule.prev 43, PEqualNP.UniformTemplate.Rule.prev 44, PEqualNP.UniformTemplate.Rule.prev 45, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.or 1 2, PEqualNP.UniformTemplate.Rule.or 8 3, PEqualNP.UniformTemplate.Rule.and 5 9, PEqualNP.UniformTemplate.Rule.ex 1 10, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 6 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.and 12 16, PEqualNP.UniformTemplate.Rule.and 5 1, PEqualNP.UniformTemplate.Rule.ex 1 18, PEqualNP.UniformTemplate.Rule.and 7 19, PEqualNP.UniformTemplate.Rule.ex 2 20, PEqualNP.UniformTemplate.Rule.and 5 2, PEqualNP.UniformTemplate.Rule.ex 1 22, PEqualNP.UniformTemplate.Rule.and 7 23, PEqualNP.UniformTemplate.Rule.ex 2 24, PEqualNP.UniformTemplate.Rule.and 5 3, PEqualNP.UniformTemplate.Rule.ex 1 26, PEqualNP.UniformTemplate.Rule.and 7 27, PEqualNP.UniformTemplate.Rule.ex 2 28, PEqualNP.UniformTemplate.Rule.not 21, PEqualNP.UniformTemplate.Rule.and 17 30, PEqualNP.UniformTemplate.Rule.not 25, PEqualNP.UniformTemplate.Rule.and 21 32, PEqualNP.UniformTemplate.Rule.and 17 33, PEqualNP.UniformTemplate.Rule.not 29, PEqualNP.UniformTemplate.Rule.and 21 25, PEqualNP.UniformTemplate.Rule.and 36 35, PEqualNP.UniformTemplate.Rule.and 17 37, PEqualNP.UniformTemplate.Rule.and 36 29, PEqualNP.UniformTemplate.Rule.and 17 39, PEqualNP.UniformTemplate.Rule.ex 1 40, PEqualNP.UniformTemplate.Rule.or 1 31, PEqualNP.UniformTemplate.Rule.or 2 34, PEqualNP.UniformTemplate.Rule.or 3 38, PEqualNP.UniformTemplate.Rule.or 4 41, PEqualNP.UniformTemplate.Rule.not 45]
(PEqualNP.UniformTemplate.WellFormed 2 true T = true ∧
  ∀ n m : ℕ, 1 ≤ n →
    PEqualNP.UniformTemplate.answer n 2 m T = true →
    PEqualNP.UniformTemplate.threeCol n m = true) := by
  change PEqualNP.UniformTemplate.WellFormed 2 true PEqualNP.Outside.L_lib_7444.trialRules = true ∧
    (∀ n m : Nat, 1 ≤ n → PEqualNP.UniformTemplate.answer n 2 m PEqualNP.Outside.L_lib_7444.trialRules = true →
      PEqualNP.UniformTemplate.threeCol n m = true)
  exact ⟨by decide, PEqualNP.Outside.L_lib_7444.uniform_safe⟩

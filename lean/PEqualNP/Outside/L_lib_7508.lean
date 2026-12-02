import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7508

open PEqualNP.UniformTemplate

private def enc (n x y : Nat) : Nat := x + n * y

private lemma enc_lt {n x y : Nat} (hx : x < n) (hy : y < n) :
    enc n x y < n ^ 2 := by
  calc
    enc n x y < n + n * y := Nat.add_lt_add_right hx _
    _ = n * (y + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ n ^ 2 := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hy)

private lemma dig_first {n x : Nat} (y : Nat) (hx : x < n) :
    dig n (enc n x y) 1 = x := by
  change (x + n * y) / 1 % n = x
  rw [Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

private lemma dig_second {n x y : Nat} (hx : x < n) (hy : y < n) :
    dig n (enc n x y) 2 = y := by
  simp only [dig, enc, show 2 - 1 = 1 by decide, pow_one]
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add,
    Nat.mod_eq_of_lt hy]

private lemma replace_first {n x : Nat} (y v : Nat) (hx : x < n) :
    setDig n (enc n x y) 1 v = enc n v y := by
  unfold setDig
  rw [dig_first y hx]
  change x + n * y - x * 1 + v * 1 = v + n * y
  rw [Nat.mul_one, Nat.mul_one]
  omega

private lemma replace_second {n x y : Nat} (v : Nat) (hx : x < n) (hy : y < n) :
    setDig n (enc n x y) 2 v = enc n x v := by
  unfold setDig
  rw [dig_second hx hy]
  simp only [enc, show 2 - 1 = 1 by decide, pow_one]
  rw [Nat.mul_comm y n, Nat.mul_comm v n]
  omega

private lemma fold_mask_bit (p : Nat → Bool) (xs : List Nat) (acc t : Nat) :
    ((xs.foldl (fun acc i => if p i then acc ||| (1 <<< i) else acc) acc).testBit t = true)
      ↔ acc.testBit t = true ∨ (t ∈ xs ∧ p t = true) := by
  induction xs generalizing acc with
  | nil => simp
  | cons i xs ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    have hpow : (1 <<< i).testBit t = true ↔ t = i := by
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]
    by_cases hp : p i = true
    · simp only [hp, if_true, Nat.testBit_or, Bool.or_eq_true, hpow]
      constructor
      · rintro ((h | rfl) | h)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inl rfl, hp⟩
        · exact Or.inr ⟨Or.inr h.1, h.2⟩
      · rintro (h | ⟨h | h, hpt⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨h, hpt⟩
    · simp only [hp, if_false]
      constructor
      · rintro (h | ⟨h, hpt⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inr h, hpt⟩
      · rintro (h | ⟨h | hv, hpt⟩)
        · exact Or.inl h
        · subst t
          exact (hp hpt).elim
        · exact Or.inr ⟨hv, hpt⟩

private def cell (n w x y : Nat) : Bool := w.testBit (enc n x y)

private lemma cell_mask {n x y : Nat} (hx : x < n) (hy : y < n) (p : Nat → Bool) :
    cell n (maskOf (n ^ 2) p) x y = p (enc n x y) := by
  rw [Bool.eq_iff_iff]
  have h := enc_lt hx hy
  simp only [cell, maskOf, fold_mask_bit, Nat.zero_testBit, Bool.false_eq_true, false_or,
    List.mem_range, h, true_and]

private lemma cell_full {n x y : Nat} (hx : x < n) (hy : y < n) :
    cell n (2 ^ (n ^ 2) - 1) x y = true := by
  rw [cell, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact enc_lt hx hy

private lemma cell_not {n x y : Nat} (hx : x < n) (hy : y < n) (w : Nat) :
    cell n ((2 ^ (n ^ 2) - 1) ^^^ w) x y = !(cell n w x y) := by
  simp only [cell, Nat.testBit_xor]
  rw [← cell, cell_full hx hy, Bool.true_xor]

private abbrev quantified (n a w : Nat) : Nat :=
  maskOf (n ^ 2) fun t => (List.range n).any fun v => w.testBit (setDig n t a v)

private lemma cell_ex_first {n x y : Nat} (hx : x < n) (hy : y < n) (w : Nat) :
    cell n (quantified n 1 w) x y = (List.range n).any (fun v => cell n w v y) := by
  rw [cell_mask hx hy]
  simp only [replace_first y _ hx, cell]

private lemma cell_ex_second {n x y : Nat} (hx : x < n) (hy : y < n) (w : Nat) :
    cell n (quantified n 2 w) x y = (List.range n).any (fun v => cell n w x v) := by
  rw [cell_mask hx hy]
  simp only [replace_second _ hx hy, cell]

private def ternary (color : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => color 0 + 3 * ternary (fun i => color (i + 1)) k

private lemma ternary_lt (color : Nat → Nat) (bound : ∀ i, color i < 3) (k : Nat) :
    ternary color k < 3 ^ k := by
  induction k generalizing color with
  | zero => simp only [ternary, Nat.pow_zero, Nat.zero_lt_one]
  | succ k ih =>
    rw [ternary, Nat.pow_succ]
    have htail := ih (fun i => color (i + 1)) (fun i => bound (i + 1))
    have hfirst := bound 0
    omega

private lemma ternary_digit (color : Nat → Nat) (bound : ∀ i, color i < 3)
    (k u : Nat) (hu : u < k) : dig 3 (ternary color k) (u + 1) = color u := by
  induction k generalizing color u with
  | zero => omega
  | succ k ih =>
    cases u with
    | zero =>
      change (color 0 + 3 * ternary (fun i => color (i + 1)) k) / 1 % 3 = color 0
      rw [Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bound 0)]
    | succ u =>
      have hdiv : ternary color (k + 1) / 3 = ternary (fun i => color (i + 1)) k := by
        rw [ternary, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (bound 0),
          Nat.zero_add]
      have heq := ih (fun i => color (i + 1)) (fun i => bound (i + 1)) u (by omega)
      unfold dig at heq ⊢
      simp only [Nat.add_sub_cancel] at heq ⊢
      rw [show 3 ^ (u + 1) = 3 * 3 ^ u by rw [Nat.pow_succ, Nat.mul_comm],
        ← Nat.div_div_eq_div_mul, hdiv]
      exact heq

private lemma color_sound (n m : Nat) (color : Nat → Nat) (bound : ∀ i, color i < 3)
    (proper : ∀ x y, x < n → y < n → adj m x y = true → color x ≠ color y) :
    threeCol n m = true := by
  rw [threeCol, List.any_eq_true]
  refine ⟨ternary color n, List.mem_range.mpr (ternary_lt color bound n), ?_⟩
  apply List.all_eq_true.mpr
  intro x hx
  apply List.all_eq_true.mpr
  intro y hy
  have hx' := List.mem_range.mp hx
  have hy' := List.mem_range.mp hy
  rw [ternary_digit color bound n x hx', ternary_digit color bound n y hy']
  cases h : adj m x y with
  | false => rfl
  | true =>
    simp only [Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne]
    exact proper x y hx' hy' h

private def rules : List Rule :=
  [.prev 120, .prev 79, .prev 83, .prev 86, .prev 93, .prev 96, .prev 99,
    .eq 1 2, .lt 2 1, .E 1 2, .not 1, .not 2, .ex 1 5, .or 5 6,
    .or 14 7, .not 15, .ex 1 16, .not 17, .and 8 5, .ex 1 19, .and 10 20,
    .ex 2 21, .or 5 22, .not 23, .ex 1 24, .and 11 18, .and 11 17, .or 12 13,
    .and 27 28, .and 29 25, .not 25, .and 29 31, .not 4, .and 8 33, .ex 1 34,
    .and 9 35, .ex 2 36, .not 37, .and 33 38, .ex 1 39, .and 27 2, .not 13,
    .and 42 40, .and 41 43, .and 8 39, .ex 1 45, .and 10 46, .ex 2 47, .not 48,
    .and 3 49, .or 50 39, .and 8 24, .ex 1 52, .and 9 53, .ex 2 54, .not 55,
    .and 24 56, .and 8 6, .ex 1 58, .and 10 59, .ex 2 60, .and 16 61, .and 8 7,
    .ex 1 63, .and 10 64, .ex 2 65, .and 16 66, .or 62 67, .ex 1 68, .not 69,
    .and 8 16, .ex 1 71, .and 9 72, .ex 2 73, .not 74, .and 16 75, .and 70 76,
    .or 67 77, .or 2 26, .and 26 12, .and 26 2, .and 80 5, .or 3 82, .and 81 39,
    .or 82 84, .or 4 85, .or 1 32, .or 87 30, .and 88 5, .and 30 57, .and 44 51,
    .or 90 91, .or 89 92, .and 87 6, .and 32 78, .or 94 95, .and 87 7, .and 32 62,
    .or 97 98, .or 93 96, .or 100 99, .not 101, .ex 1 102, .not 103, .and 8 93,
    .ex 1 105, .and 93 106, .and 8 96, .ex 1 108, .and 96 109, .or 107 110, .and 8 99,
    .ex 1 112, .and 99 113, .or 111 114, .and 10 115, .ex 1 116, .ex 2 117, .not 118,
    .and 104 119]

private lemma rules_wf : WellFormed 2 true rules = true := by decide +kernel

private def pushRule {α : Type} (f : List α → Rule → α) (c : List α) (r : Rule) :
    List α := c ++ [f c r]

private lemma fold_extends {α : Type} (f : List α → Rule → α) (rs : List Rule)
    (c : List α) : c <+: rs.foldl (pushRule f) c := by
  induction rs generalizing c with
  | nil => exact ⟨[], List.append_nil c⟩
  | cons r rs ih =>
    exact (show c <+: pushRule f c r from ⟨[f c r], rfl⟩).trans (ih _)

private lemma fold_length {α : Type} (f : List α → Rule → α) (rs : List Rule)
    (c : List α) : (rs.foldl (pushRule f) c).length = c.length + rs.length := by
  induction rs generalizing c with
  | nil => simp only [List.foldl_nil, List.length_nil, Nat.add_zero]
  | cons r rs ih =>
    simp only [List.foldl_cons, ih, pushRule, List.length_append, List.length_singleton,
      List.length_cons, List.length_nil]
    omega

private lemma getD_prefix {α : Type} {c d : List α} (h : c <+: d) (z : α)
    {k : Nat} (hk : k < c.length) : c.getD k z = d.getD k z := by
  obtain ⟨s, rfl⟩ := h
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private lemma getRel_prefix {c d : List Nat} (h : c <+: d) {i : Nat}
    (hi : i - 1 < c.length) : getRel c i = getRel d i :=
  getD_prefix h 0 hi

private def refs : Rule → List Nat
  | .and i j | .or i j => [i, j]
  | .not i | .ex _ i => [i]
  | _ => []

private lemma eval_prefix (n m : Nat) (s : List Nat) {c d : List Nat}
    (h : c <+: d) (r : Rule) (hr : ∀ i ∈ refs r, i - 1 < c.length) :
    evalRule n 2 m s c r = evalRule n 2 m s d r := by
  have eqAt (i : Nat) (hi : i ∈ refs r) : getRel c i = getRel d i :=
    getRel_prefix h (hr i hi)
  cases r with
  | E | eq | lt | prev => rfl
  | and i j =>
    simp only [evalRule, eqAt i (by simp [refs]), eqAt j (by simp [refs])]
  | or i j =>
    simp only [evalRule, eqAt i (by simp [refs]), eqAt j (by simp [refs])]
  | not i => simp only [evalRule, eqAt i (by simp [refs])]
  | ex a i => simp only [evalRule, eqAt i (by simp [refs])]

private lemma split_rule {rs : List Rule} {k : Nat} {r : Rule}
    (h : rs[k]? = some r) : ∃ a b : List Rule, rs = a ++ r :: b ∧ a.length = k := by
  induction rs generalizing k with
  | nil => simp at h
  | cons q rs ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst q
      exact ⟨[], rs, rfl, rfl⟩
    | succ k =>
      obtain ⟨a, b, hab, hlen⟩ := ih (k := k) (by simpa using h)
      exact ⟨q :: a, b, by rw [hab]; rfl, by simp only [List.length_cons, hlen]⟩

private lemma round_rule (n m : Nat) (rs : List Rule) (s : List Nat) (k : Nat)
    (r : Rule) (hr : rs[k]? = some r)
    (earlier : (refs r).all (fun i => decide (i - 1 < k)) = true) :
    getRel (UniformTemplate.round n 2 m rs s) (k + 1) =
      evalRule n 2 m s (UniformTemplate.round n 2 m rs s) r := by
  obtain ⟨a, b, rfl, ha⟩ := split_rule hr
  let f := evalRule n 2 m s
  let c := a.foldl (pushRule f) []
  let mid := pushRule f c r
  let d := b.foldl (pushRule f) mid
  have hround : UniformTemplate.round n 2 m (a ++ r :: b) s = d := by
    unfold UniformTemplate.round
    rw [List.foldl_append, List.foldl_cons]
    rfl
  rw [hround]
  have hc : c.length = k := by
    simp only [c, fold_length, List.length_nil, Nat.zero_add, ha]
  have hmid : mid <+: d := fold_extends f b mid
  have hpre : c <+: d := (show c <+: mid from ⟨[f c r], rfl⟩).trans hmid
  calc
    getRel d (k + 1) = getRel mid (k + 1) := by
      symm
      apply getRel_prefix hmid
      simp only [mid, pushRule, List.length_append, List.length_singleton, hc,
        Nat.add_sub_cancel, Nat.lt_succ_self]
    _ = f c r := by
      simp only [getRel, mid, pushRule, Nat.add_sub_cancel, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), hc, Nat.sub_self]
      rfl
    _ = evalRule n 2 m s d r := by
      apply eval_prefix n m s hpre r
      intro i hi
      rw [hc]
      exact of_decide_eq_true (List.all_eq_true.mp earlier i hi)

private lemma cell_and (n u v x y : Nat) :
    cell n (u &&& v) x y = (cell n u x y && cell n v x y) :=
  Nat.testBit_and _ _ _

private lemma cell_or (n u v x y : Nat) :
    cell n (u ||| v) x y = (cell n u x y || cell n v x y) :=
  Nat.testBit_or _ _ _

private def Stable (n w : Nat) : Prop :=
  ∀ x y z, x < n → y < n → z < n → cell n w x y = cell n w x z

private lemma stable_first_quantifier {n w : Nat} (h : Stable n w) :
    Stable n (quantified n 1 w) := by
  intro x y z hx hy hz
  rw [cell_ex_first hx hy, cell_ex_first hx hz, Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, hbit⟩
    exact ⟨v, hv, (h v y z hv hy hz).symm ▸ hbit⟩
  · rintro ⟨v, hv, hbit⟩
    exact ⟨v, hv, (h v y z hv hy hz) ▸ hbit⟩

private lemma stable_second_quantifier (n w : Nat) : Stable n (quantified n 2 w) := by
  intro x y z hx hy hz
  rw [cell_ex_second hx hy, cell_ex_second hx hz]

private def flag (cs : List Bool) (i : Nat) : Bool := cs.getD (i - 1) false

-- A true flag certifies that changing the second coordinate preserves the bit.
private def stableRule (ps cs : List Bool) : Rule → Bool
  | .prev i => flag ps i
  | .and i j | .or i j => flag cs i && flag cs j
  | .not i | .ex 1 i => flag cs i
  | .ex 2 _ => true
  | _ => false

private def Tracks (n : Nat) (cs : List Bool) (c : List Nat) : Prop :=
  cs.length = c.length ∧ ∀ i, flag cs i = true → Stable n (getRel c i)

private lemma stable_rule (n m : Nat) (ps cs : List Bool) (s c : List Nat)
    (hs : Tracks n ps s) (hc : Tracks n cs c) (r : Rule) (hr : stableRule ps cs r = true) :
    Stable n (evalRule n 2 m s c r) := by
  cases r with
  | E | eq | lt => cases hr
  | prev i => exact hs.2 i hr
  | and i j =>
    have hrs : flag cs i = true ∧ flag cs j = true := by
      simpa only [stableRule, Bool.and_eq_true] using hr
    obtain ⟨hi, hj⟩ := hrs
    intro x y z hx hy hz
    simp only [evalRule, cell_and, hc.2 i hi x y z hx hy hz, hc.2 j hj x y z hx hy hz]
  | or i j =>
    have hrs : flag cs i = true ∧ flag cs j = true := by
      simpa only [stableRule, Bool.and_eq_true] using hr
    obtain ⟨hi, hj⟩ := hrs
    intro x y z hx hy hz
    simp only [evalRule, cell_or, hc.2 i hi x y z hx hy hz, hc.2 j hj x y z hx hy hz]
  | not i =>
    intro x y z hx hy hz
    simp only [evalRule, cell_not hx hy, cell_not hx hz, hc.2 i hr x y z hx hy hz]
  | ex a i =>
    rcases a with _ | _ | _ | a
    · cases hr
    · exact stable_first_quantifier (hc.2 i hr)
    · exact stable_second_quantifier _ _
    · cases hr

private lemma tracks_push (n m : Nat) (ps cs : List Bool) (s c : List Nat) (r : Rule)
    (hs : Tracks n ps s) (hc : Tracks n cs c) :
    Tracks n (pushRule (stableRule ps) cs r) (pushRule (evalRule n 2 m s) c r) := by
  constructor
  · simp only [pushRule, List.length_append, List.length_singleton, hc.1]
  · intro i hi
    simp only [flag, getRel, pushRule, List.getD_eq_getElem?_getD, List.getElem?_append,
      ← hc.1] at hi ⊢
    by_cases hk : i - 1 < cs.length
    · simp only [hk, if_true] at hi ⊢
      simpa only [getRel, List.getD_eq_getElem?_getD] using
        hc.2 i (by simpa only [flag, List.getD_eq_getElem?_getD] using hi)
    · simp only [hk, if_false] at hi ⊢
      cases hd : i - 1 - cs.length with
      | zero =>
        simp only [hd, List.getElem?_cons_zero, Option.getD_some] at hi ⊢
        exact stable_rule n m ps cs s c hs hc r hi
      | succ j => simp [hd] at hi

private lemma tracks_fold (n m : Nat) (ps cs : List Bool) (s c : List Nat) (rs : List Rule)
    (hs : Tracks n ps s) (hc : Tracks n cs c) :
    Tracks n (rs.foldl (pushRule (stableRule ps)) cs)
      (rs.foldl (pushRule (evalRule n 2 m s)) c) := by
  induction rs generalizing cs c with
  | nil => exact hc
  | cons r rs ih => exact ih _ _ (tracks_push n m ps cs s c r hs hc)

private def flagsRound (ps : List Bool) : List Bool :=
  rules.foldl (pushRule (stableRule ps)) []

private def roundFlags : List Bool := flagsRound (List.replicate rules.length true)

private lemma flags_fixed : flagsRound roundFlags = roundFlags := by decide +kernel

private lemma tracks_round (n m : Nat) (s : List Nat) (hs : Tracks n roundFlags s) :
    Tracks n roundFlags (UniformTemplate.round n 2 m rules s) := by
  rw [← flags_fixed]
  exact tracks_fold n m roundFlags [] s [] rules hs ⟨rfl, by simp [flag]⟩

private def initial : List Nat := rules.map fun _ => 0

private lemma tracks_initial (n : Nat) : Tracks n roundFlags initial := by
  constructor
  · simp only [roundFlags, flagsRound, initial, fold_length, List.length_nil,
      Nat.zero_add, List.length_map]
  · intro i _
    have hz : getRel initial i = 0 := by
      change (rules.map (fun _ => 0)).getD (i - 1) ((fun _ : Rule => 0) (.prev 1)) = 0
      rw [List.getD_map rules (.prev 1) (fun _ => 0)]
    rw [hz]
    intro x y z _ _ _
    simp only [cell, Nat.zero_testBit]

private lemma tracks_iter (n m k : Nat) (s : List Nat) (hs : Tracks n roundFlags s) :
    Tracks n roundFlags (iter n 2 m rules k s) := by
  induction k generalizing s with
  | zero => exact hs
  | succ k ih =>
    exact ih (UniformTemplate.round n 2 m rules s) (tracks_round n m s hs)

private abbrev allMask (n : Nat) := 2 ^ (n ^ 2) - 1

private def eqMask (n : Nat) : Nat :=
  maskOf (n ^ 2) fun t => dig n t 1 == dig n t 2

private def edgeMask (n m : Nat) : Nat :=
  maskOf (n ^ 2) fun t => adj m (dig n t 1) (dig n t 2)

private def joint (A B C : Nat) : Nat := (A ||| B) ||| C

private def bothVertices (n w : Nat) : Nat :=
  w &&& quantified n 1 (eqMask n &&& w)

private def coverMask (n A B C : Nat) : Nat :=
  allMask n ^^^ quantified n 1 (allMask n ^^^ joint A B C)

private def edgesMask (n m A B C : Nat) : Nat :=
  allMask n ^^^ quantified n 2 (quantified n 1
    (edgeMask n m &&& joint (bothVertices n A) (bothVertices n B) (bothVertices n C)))

private lemma checker_mask (n m : Nat) (s : List Nat) :
    let d := UniformTemplate.round n 2 m rules s
    getRel d 120 =
      coverMask n (getRel d 93) (getRel d 96) (getRel d 99) &&&
        edgesMask n m (getRel d 93) (getRel d 96) (getRel d 99) := by
  let d := UniformTemplate.round n 2 m rules s
  change getRel d 120 =
    coverMask n (getRel d 93) (getRel d 96) (getRel d 99) &&&
      edgesMask n m (getRel d 93) (getRel d 96) (getRel d 99)
  have e8 : getRel d 8 = eqMask n :=
    round_rule n m rules s 7 (.eq 1 2) rfl (by decide +kernel)
  have e10 : getRel d 10 = edgeMask n m :=
    round_rule n m rules s 9 (.E 1 2) rfl (by decide +kernel)
  have e100 : getRel d 100 = getRel d 93 ||| getRel d 96 :=
    round_rule n m rules s 99 (.or 93 96) rfl (by decide +kernel)
  have e101 : getRel d 101 = getRel d 100 ||| getRel d 99 :=
    round_rule n m rules s 100 (.or 100 99) rfl (by decide +kernel)
  have e102 : getRel d 102 = allMask n ^^^ getRel d 101 :=
    round_rule n m rules s 101 (.not 101) rfl (by decide +kernel)
  have e103 : getRel d 103 = quantified n 1 (getRel d 102) :=
    round_rule n m rules s 102 (.ex 1 102) rfl (by decide +kernel)
  have e104 : getRel d 104 = allMask n ^^^ getRel d 103 :=
    round_rule n m rules s 103 (.not 103) rfl (by decide +kernel)
  have e105 : getRel d 105 = getRel d 8 &&& getRel d 93 :=
    round_rule n m rules s 104 (.and 8 93) rfl (by decide +kernel)
  have e106 : getRel d 106 = quantified n 1 (getRel d 105) :=
    round_rule n m rules s 105 (.ex 1 105) rfl (by decide +kernel)
  have e107 : getRel d 107 = getRel d 93 &&& getRel d 106 :=
    round_rule n m rules s 106 (.and 93 106) rfl (by decide +kernel)
  have e108 : getRel d 108 = getRel d 8 &&& getRel d 96 :=
    round_rule n m rules s 107 (.and 8 96) rfl (by decide +kernel)
  have e109 : getRel d 109 = quantified n 1 (getRel d 108) :=
    round_rule n m rules s 108 (.ex 1 108) rfl (by decide +kernel)
  have e110 : getRel d 110 = getRel d 96 &&& getRel d 109 :=
    round_rule n m rules s 109 (.and 96 109) rfl (by decide +kernel)
  have e111 : getRel d 111 = getRel d 107 ||| getRel d 110 :=
    round_rule n m rules s 110 (.or 107 110) rfl (by decide +kernel)
  have e112 : getRel d 112 = getRel d 8 &&& getRel d 99 :=
    round_rule n m rules s 111 (.and 8 99) rfl (by decide +kernel)
  have e113 : getRel d 113 = quantified n 1 (getRel d 112) :=
    round_rule n m rules s 112 (.ex 1 112) rfl (by decide +kernel)
  have e114 : getRel d 114 = getRel d 99 &&& getRel d 113 :=
    round_rule n m rules s 113 (.and 99 113) rfl (by decide +kernel)
  have e115 : getRel d 115 = getRel d 111 ||| getRel d 114 :=
    round_rule n m rules s 114 (.or 111 114) rfl (by decide +kernel)
  have e116 : getRel d 116 = getRel d 10 &&& getRel d 115 :=
    round_rule n m rules s 115 (.and 10 115) rfl (by decide +kernel)
  have e117 : getRel d 117 = quantified n 1 (getRel d 116) :=
    round_rule n m rules s 116 (.ex 1 116) rfl (by decide +kernel)
  have e118 : getRel d 118 = quantified n 2 (getRel d 117) :=
    round_rule n m rules s 117 (.ex 2 117) rfl (by decide +kernel)
  have e119 : getRel d 119 = allMask n ^^^ getRel d 118 :=
    round_rule n m rules s 118 (.not 118) rfl (by decide +kernel)
  have e120 : getRel d 120 = getRel d 104 &&& getRel d 119 :=
    round_rule n m rules s 119 (.and 104 119) rfl (by decide +kernel)
  simp only [e8, e10, e100, e101, e102, e103, e104, e105, e106, e107, e108, e109,
    e110, e111, e112, e113, e114, e115, e116, e117, e118, e119, e120,
    coverMask, edgesMask, joint, bothVertices]

private lemma cell_joint (n A B C x y : Nat) :
    cell n (joint A B C) x y =
      ((cell n A x y || cell n B x y) || cell n C x y) := by
  simp only [joint, cell_or]

private lemma eq_cell {n x y : Nat} (hx : x < n) (hy : y < n) :
    cell n (eqMask n) x y = (x == y) := by
  simp only [eqMask, cell_mask hx hy, dig_first y hx, dig_second hx hy]

private lemma edge_cell {n x y : Nat} (m : Nat) (hx : x < n) (hy : y < n) :
    cell n (edgeMask n m) x y = adj m x y := by
  simp only [edgeMask, cell_mask hx hy, dig_first y hx, dig_second hx hy]

private lemma cover_from_check {n A B C : Nat} (h0 : 0 < n)
    (h : cell n (coverMask n A B C) 0 0 = true) {x : Nat} (hx : x < n) :
    cell n A x 0 = true ∨ cell n B x 0 = true ∨ cell n C x 0 = true := by
  have hnone : cell n (quantified n 1 (allMask n ^^^ joint A B C)) 0 0 = false := by
    simpa only [coverMask, cell_not h0 h0, Bool.not_eq_true'] using h
  have hcovered : cell n (joint A B C) x 0 = true := by
    by_contra hbad
    have hbit : cell n (allMask n ^^^ joint A B C) x 0 = true := by
      rw [cell_not hx h0, Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr hbad
    have hex : cell n (quantified n 1 (allMask n ^^^ joint A B C)) 0 0 = true := by
      rw [cell_ex_first h0 h0]
      exact List.any_eq_true.mpr ⟨x, List.mem_range.mpr hx, hbit⟩
    rw [hex] at hnone
    cases hnone
  simpa only [cell_joint, Bool.or_eq_true, or_assoc] using hcovered

private lemma edge_check {n m A B C x y : Nat} (h0 : 0 < n)
    (h : cell n (edgesMask n m A B C) 0 0 = true)
    (hx : x < n) (hy : y < n) (he : adj m x y = true) :
    cell n (joint (bothVertices n A) (bothVertices n B) (bothVertices n C)) x y = false := by
  let w := joint (bothVertices n A) (bothVertices n B) (bothVertices n C)
  have hnone : cell n (quantified n 2 (quantified n 1 (edgeMask n m &&& w))) 0 0 = false := by
    simpa only [edgesMask, cell_not h0 h0, Bool.not_eq_true', w] using h
  apply Bool.eq_false_iff.mpr
  intro hbit
  have hedge : cell n (edgeMask n m &&& w) x y = true := by
    rw [cell_and, edge_cell m hx hy, he, show cell n w x y = true from hbit]
    rfl
  have hfirst : cell n (quantified n 1 (edgeMask n m &&& w)) 0 y = true := by
    rw [cell_ex_first h0 hy]
    exact List.any_eq_true.mpr ⟨x, List.mem_range.mpr hx, hedge⟩
  have hsecond : cell n (quantified n 2 (quantified n 1 (edgeMask n m &&& w))) 0 0 = true := by
    rw [cell_ex_second h0 h0]
    exact List.any_eq_true.mpr ⟨y, List.mem_range.mpr hy, hfirst⟩
  rw [hsecond] at hnone
  cases hnone

private lemma both_of_cells {n w x y : Nat} (h0 : 0 < n)
    (hw : Stable n w) (hx : x < n) (hy : y < n)
    (hfirst : cell n w x 0 = true) (hsecond : cell n w y 0 = true) :
    cell n (bothVertices n w) x y = true := by
  rw [bothVertices, cell_and, Bool.and_eq_true]
  refine ⟨(hw x y 0 hx hy h0).trans hfirst, ?_⟩
  rw [cell_ex_first hx hy]
  refine List.any_eq_true.mpr ⟨y, List.mem_range.mpr hy, ?_⟩
  rw [cell_and, eq_cell hy hy, hw y y 0 hy hy h0, hsecond]
  simp

private def pick (n A B x : Nat) : Nat :=
  if cell n A x 0 then 0 else if cell n B x 0 then 1 else 2

private lemma pick_lt (n A B x : Nat) : pick n A B x < 3 := by
  unfold pick
  split
  · decide
  · split <;> decide

private lemma pick_mem {n A B C x : Nat}
    (h : cell n A x 0 = true ∨ cell n B x 0 = true ∨ cell n C x 0 = true) :
    (pick n A B x = 0 ∧ cell n A x 0 = true) ∨
    (pick n A B x = 1 ∧ cell n B x 0 = true) ∨
    (pick n A B x = 2 ∧ cell n C x 0 = true) := by
  by_cases ha : cell n A x 0 = true
  · exact Or.inl ⟨if_pos ha, ha⟩
  · by_cases hb : cell n B x 0 = true
    · exact Or.inr (Or.inl ⟨by simp only [pick, if_neg ha, if_pos hb], hb⟩)
    · exact Or.inr (Or.inr ⟨by simp only [pick, if_neg ha, if_neg hb],
        (h.resolve_left ha).resolve_left hb⟩)

private lemma proper_pick {n m A B C : Nat} (h0 : 0 < n)
    (hA : Stable n A) (hB : Stable n B) (hC : Stable n C)
    (hcover : cell n (coverMask n A B C) 0 0 = true)
    (hedges : cell n (edgesMask n m A B C) 0 0 = true)
    (x y : Nat) (hx : x < n) (hy : y < n) (he : adj m x y = true) :
    pick n A B x ≠ pick n A B y := by
  have hor := edge_check h0 hedges hx hy he
  have hnone : cell n (bothVertices n A) x y = false ∧
      cell n (bothVertices n B) x y = false ∧ cell n (bothVertices n C) x y = false := by
    simpa only [cell_joint, Bool.or_eq_false_iff, and_assoc] using hor
  have different (w : Nat) (hw : Stable n w) (hf : cell n (bothVertices n w) x y = false)
      (h1 : cell n w x 0 = true) (h2 : cell n w y 0 = true) : False := by
    rw [both_of_cells h0 hw hx hy h1 h2] at hf
    cases hf
  intro hsame
  rcases pick_mem (cover_from_check h0 hcover hx) with
    ⟨hcx, hmx⟩ | ⟨hcx, hmx⟩ | ⟨hcx, hmx⟩ <;>
  rcases pick_mem (cover_from_check h0 hcover hy) with
    ⟨hcy, hmy⟩ | ⟨hcy, hmy⟩ | ⟨hcy, hmy⟩ <;> try omega
  · exact different A hA hnone.1 hmx hmy
  · exact different B hB hnone.2.1 hmx hmy
  · exact different C hC hnone.2.2 hmx hmy

private lemma sound_round (n m : Nat) (h0 : 0 < n) (s : List Nat)
    (htracks : Tracks n roundFlags s)
    (hfinal : getRel (UniformTemplate.round n 2 m rules s) 120 = allMask n) :
    threeCol n m = true := by
  let d := UniformTemplate.round n 2 m rules s
  let A := getRel d 93
  let B := getRel d 96
  let C := getRel d 99
  have hd : Tracks n roundFlags d := tracks_round n m s htracks
  have hA : Stable n A := hd.2 93 (by decide +kernel)
  have hB : Stable n B := hd.2 96 (by decide +kernel)
  have hC : Stable n C := hd.2 99 (by decide +kernel)
  have hchecker : getRel d 120 = coverMask n A B C &&& edgesMask n m A B C :=
    checker_mask n m s
  have hbit : cell n (getRel d 120) 0 0 = true :=
    congrArg (fun w => cell n w 0 0) hfinal |>.trans (cell_full h0 h0)
  rw [hchecker, cell_and, Bool.and_eq_true] at hbit
  exact color_sound n m (pick n A B) (pick_lt n A B)
    (proper_pick h0 hA hB hC hbit.1 hbit.2)

private lemma iter_succ_round (n m k : Nat) (s : List Nat) :
    iter n 2 m rules (k + 1) s =
      UniformTemplate.round n 2 m rules (iter n 2 m rules k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih (UniformTemplate.round n 2 m rules s)

private lemma accepted_sound (n m : Nat) (hn : 1 ≤ n)
    (accepted : answer n 2 m rules = true) : threeCol n m = true := by
  let k := rules.length * n ^ 2
  let s := iter n 2 m rules (k - 1) initial
  have hlen : rules.length = 120 := by decide +kernel
  have hk : 0 < k := Nat.mul_pos (by rw [hlen]; decide) (Nat.pow_pos hn)
  have heq : k = (k - 1) + 1 := by omega
  have hiter : iter n 2 m rules k initial = UniformTemplate.round n 2 m rules s :=
    (congrArg (fun a => iter n 2 m rules a initial) heq).trans
      (iter_succ_round n m (k - 1) initial)
  have hlast : getRel (iter n 2 m rules k initial) rules.length = allMask n :=
    beq_iff_eq.mp accepted
  rw [hiter, hlen] at hlast
  exact sound_round n m hn s (tracks_iter n m (k - 1) initial (tracks_initial n)) hlast

end PEqualNP.Outside.L_lib_7508

theorem PEqualNP.Outside.L_lib_7508 : (
let T : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 120, PEqualNP.UniformTemplate.Rule.prev 79, PEqualNP.UniformTemplate.Rule.prev 83, PEqualNP.UniformTemplate.Rule.prev 86, PEqualNP.UniformTemplate.Rule.prev 93, PEqualNP.UniformTemplate.Rule.prev 96, PEqualNP.UniformTemplate.Rule.prev 99, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.ex 1 5, PEqualNP.UniformTemplate.Rule.or 5 6, PEqualNP.UniformTemplate.Rule.or 14 7, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.ex 1 16, PEqualNP.UniformTemplate.Rule.not 17, PEqualNP.UniformTemplate.Rule.and 8 5, PEqualNP.UniformTemplate.Rule.ex 1 19, PEqualNP.UniformTemplate.Rule.and 10 20, PEqualNP.UniformTemplate.Rule.ex 2 21, PEqualNP.UniformTemplate.Rule.or 5 22, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.ex 1 24, PEqualNP.UniformTemplate.Rule.and 11 18, PEqualNP.UniformTemplate.Rule.and 11 17, PEqualNP.UniformTemplate.Rule.or 12 13, PEqualNP.UniformTemplate.Rule.and 27 28, PEqualNP.UniformTemplate.Rule.and 29 25, PEqualNP.UniformTemplate.Rule.not 25, PEqualNP.UniformTemplate.Rule.and 29 31, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.and 8 33, PEqualNP.UniformTemplate.Rule.ex 1 34, PEqualNP.UniformTemplate.Rule.and 9 35, PEqualNP.UniformTemplate.Rule.ex 2 36, PEqualNP.UniformTemplate.Rule.not 37, PEqualNP.UniformTemplate.Rule.and 33 38, PEqualNP.UniformTemplate.Rule.ex 1 39, PEqualNP.UniformTemplate.Rule.and 27 2, PEqualNP.UniformTemplate.Rule.not 13, PEqualNP.UniformTemplate.Rule.and 42 40, PEqualNP.UniformTemplate.Rule.and 41 43, PEqualNP.UniformTemplate.Rule.and 8 39, PEqualNP.UniformTemplate.Rule.ex 1 45, PEqualNP.UniformTemplate.Rule.and 10 46, PEqualNP.UniformTemplate.Rule.ex 2 47, PEqualNP.UniformTemplate.Rule.not 48, PEqualNP.UniformTemplate.Rule.and 3 49, PEqualNP.UniformTemplate.Rule.or 50 39, PEqualNP.UniformTemplate.Rule.and 8 24, PEqualNP.UniformTemplate.Rule.ex 1 52, PEqualNP.UniformTemplate.Rule.and 9 53, PEqualNP.UniformTemplate.Rule.ex 2 54, PEqualNP.UniformTemplate.Rule.not 55, PEqualNP.UniformTemplate.Rule.and 24 56, PEqualNP.UniformTemplate.Rule.and 8 6, PEqualNP.UniformTemplate.Rule.ex 1 58, PEqualNP.UniformTemplate.Rule.and 10 59, PEqualNP.UniformTemplate.Rule.ex 2 60, PEqualNP.UniformTemplate.Rule.and 16 61, PEqualNP.UniformTemplate.Rule.and 8 7, PEqualNP.UniformTemplate.Rule.ex 1 63, PEqualNP.UniformTemplate.Rule.and 10 64, PEqualNP.UniformTemplate.Rule.ex 2 65, PEqualNP.UniformTemplate.Rule.and 16 66, PEqualNP.UniformTemplate.Rule.or 62 67, PEqualNP.UniformTemplate.Rule.ex 1 68, PEqualNP.UniformTemplate.Rule.not 69, PEqualNP.UniformTemplate.Rule.and 8 16, PEqualNP.UniformTemplate.Rule.ex 1 71, PEqualNP.UniformTemplate.Rule.and 9 72, PEqualNP.UniformTemplate.Rule.ex 2 73, PEqualNP.UniformTemplate.Rule.not 74, PEqualNP.UniformTemplate.Rule.and 16 75, PEqualNP.UniformTemplate.Rule.and 70 76, PEqualNP.UniformTemplate.Rule.or 67 77, PEqualNP.UniformTemplate.Rule.or 2 26, PEqualNP.UniformTemplate.Rule.and 26 12, PEqualNP.UniformTemplate.Rule.and 26 2, PEqualNP.UniformTemplate.Rule.and 80 5, PEqualNP.UniformTemplate.Rule.or 3 82, PEqualNP.UniformTemplate.Rule.and 81 39, PEqualNP.UniformTemplate.Rule.or 82 84, PEqualNP.UniformTemplate.Rule.or 4 85, PEqualNP.UniformTemplate.Rule.or 1 32, PEqualNP.UniformTemplate.Rule.or 87 30, PEqualNP.UniformTemplate.Rule.and 88 5, PEqualNP.UniformTemplate.Rule.and 30 57, PEqualNP.UniformTemplate.Rule.and 44 51, PEqualNP.UniformTemplate.Rule.or 90 91, PEqualNP.UniformTemplate.Rule.or 89 92, PEqualNP.UniformTemplate.Rule.and 87 6, PEqualNP.UniformTemplate.Rule.and 32 78, PEqualNP.UniformTemplate.Rule.or 94 95, PEqualNP.UniformTemplate.Rule.and 87 7, PEqualNP.UniformTemplate.Rule.and 32 62, PEqualNP.UniformTemplate.Rule.or 97 98, PEqualNP.UniformTemplate.Rule.or 93 96, PEqualNP.UniformTemplate.Rule.or 100 99, PEqualNP.UniformTemplate.Rule.not 101, PEqualNP.UniformTemplate.Rule.ex 1 102, PEqualNP.UniformTemplate.Rule.not 103, PEqualNP.UniformTemplate.Rule.and 8 93, PEqualNP.UniformTemplate.Rule.ex 1 105, PEqualNP.UniformTemplate.Rule.and 93 106, PEqualNP.UniformTemplate.Rule.and 8 96, PEqualNP.UniformTemplate.Rule.ex 1 108, PEqualNP.UniformTemplate.Rule.and 96 109, PEqualNP.UniformTemplate.Rule.or 107 110, PEqualNP.UniformTemplate.Rule.and 8 99, PEqualNP.UniformTemplate.Rule.ex 1 112, PEqualNP.UniformTemplate.Rule.and 99 113, PEqualNP.UniformTemplate.Rule.or 111 114, PEqualNP.UniformTemplate.Rule.and 10 115, PEqualNP.UniformTemplate.Rule.ex 1 116, PEqualNP.UniformTemplate.Rule.ex 2 117, PEqualNP.UniformTemplate.Rule.not 118, PEqualNP.UniformTemplate.Rule.and 104 119]
(PEqualNP.UniformTemplate.WellFormed 2 true T = true ∧
  ∀ n m : ℕ, 1 ≤ n →
    PEqualNP.UniformTemplate.answer n 2 m T = true →
    PEqualNP.UniformTemplate.threeCol n m = true)
) := by
  exact ⟨PEqualNP.Outside.L_lib_7508.rules_wf, PEqualNP.Outside.L_lib_7508.accepted_sound⟩

import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7514
open PEqualNP.UniformTemplate

private def rules : List Rule := [.prev 120, .prev 79, .prev 83, .prev 86, .prev 93, .prev 96, .prev 99, .eq 1 2, .lt 2 1, .E 1 2, .not 1, .not 2, .ex 1 5, .or 5 6, .or 14 7, .not 15, .ex 1 16, .not 17, .and 8 5, .ex 1 19, .and 10 20, .ex 2 21, .or 5 22, .not 23, .ex 1 24, .and 11 18, .and 11 17, .or 12 13, .and 27 28, .and 29 25, .not 25, .and 29 31, .not 4, .and 8 33, .ex 1 34, .and 9 35, .ex 2 36, .not 37, .and 33 38, .ex 1 39, .and 27 2, .not 13, .and 42 40, .and 41 43, .and 8 39, .ex 1 45, .and 10 46, .ex 2 47, .not 48, .and 3 49, .or 50 39, .and 8 24, .ex 1 52, .and 9 53, .ex 2 54, .not 55, .and 24 56, .and 8 6, .ex 1 58, .and 10 59, .ex 2 60, .and 16 61, .and 8 7, .ex 1 63, .and 10 64, .ex 2 65, .and 16 66, .or 62 67, .ex 1 68, .not 69, .and 8 16, .ex 1 71, .and 9 72, .ex 2 73, .not 74, .and 16 75, .and 70 76, .or 67 77, .or 2 26, .and 26 12, .and 26 2, .and 80 5, .or 3 82, .and 81 39, .or 82 84, .or 4 85, .or 1 32, .or 87 30, .and 88 5, .and 30 57, .and 44 51, .or 90 91, .or 89 92, .and 87 6, .and 32 78, .or 94 95, .and 87 7, .and 32 62, .or 97 98, .or 93 96, .or 100 99, .not 101, .ex 1 102, .not 103, .and 8 93, .ex 1 105, .and 93 106, .and 8 96, .ex 1 108, .and 96 109, .or 107 110, .and 8 99, .ex 1 112, .and 99 113, .or 111 114, .and 10 115, .ex 1 116, .ex 2 117, .not 118, .and 104 119]

private def lowMask (n r a : Nat) : Nat :=
  maskOf (n ^ r) fun t => dig n t a == 0

private def orShiftsDown (stride lowMask w : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | d + 1, acc => orShiftsDown stride lowMask w d (acc ||| ((w >>> (d * stride)) &&& lowMask))

private def orShiftsUp (stride b : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | d + 1, acc => orShiftsUp stride b d (acc ||| (b <<< (d * stride)))

private def fastEx (n stride full lm w : Nat) : Nat :=
  let b := orShiftsDown stride lm w n 0
  (orShiftsUp stride b n 0) &&& full

private theorem testBit_foldMask (p : Nat → Bool) (t : Nat) (l : List Nat) (m : Nat) :
    Nat.testBit (l.foldl (fun acc i => if p i then acc ||| (1 <<< i) else acc) m) t =
      (m.testBit t || l.any (fun i => decide (i = t) && p i)) := by
  induction l generalizing m with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldl_cons, ih, List.any_cons]
    by_cases hi : p i = true
    · simp [hi, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_assoc]
    · simp [hi]

private theorem testBit_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    Nat.testBit (maskOf N p) t = (decide (t < N) && p t) := by
  rw [maskOf, testBit_foldMask]
  apply Bool.eq_iff_iff.mpr
  simp

private theorem testBit_orShiftsDown (stride lm w k acc t : Nat) :
    Nat.testBit (orShiftsDown stride lm w k acc) t =
      (acc.testBit t || (List.range k).any (fun d => w.testBit (t + d * stride) && lm.testBit t)) := by
  induction k generalizing acc with
  | zero => simp [orShiftsDown]
  | succ k ih =>
    simp only [orShiftsDown, ih, List.range_succ, List.any_append, List.any_cons, List.any_nil,
      Bool.or_false, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight]
    ac_rfl

private theorem testBit_orShiftsUp (stride b k acc t : Nat) :
    Nat.testBit (orShiftsUp stride b k acc) t =
      (acc.testBit t || (List.range k).any (fun d => decide (d * stride ≤ t) && b.testBit (t - d * stride))) := by
  induction k generalizing acc with
  | zero => simp [orShiftsUp]
  | succ k ih =>
    simp only [orShiftsUp, ih, List.range_succ, List.any_append, List.any_cons, List.any_nil,
      Bool.or_false, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases h : k * stride ≤ t
    · simp only [decide_eq_true h, Bool.true_and, if_pos h]
      ac_rfl
    · simp only [decide_eq_false h, Bool.false_and, Bool.or_false, if_neg h]

private theorem dig_sub_mul_eq_zero {n t a d : Nat} (hn : 0 < n) (hd : d < n)
    (hle : d * n ^ (a - 1) ≤ t) :
    dig n (t - d * n ^ (a - 1)) a = 0 ↔ d = dig n t a := by
  have hs : 0 < n ^ (a - 1) := Nat.pow_pos hn
  have hdiv : (t - d * n ^ (a - 1)) / n ^ (a - 1) = t / n ^ (a - 1) - d := by
    have h1 : t = (t - d * n ^ (a - 1)) + d * n ^ (a - 1) := (Nat.sub_add_cancel hle).symm
    have h2 : t / n ^ (a - 1) = (t - d * n ^ (a - 1)) / n ^ (a - 1) + d := by
      conv_lhs => rw [h1]
      exact Nat.add_mul_div_right _ _ hs
    exact Nat.eq_sub_of_add_eq h2.symm
  simp only [dig, hdiv]
  have hq_ge : d ≤ t / n ^ (a - 1) := (Nat.le_div_iff_mul_le hs).mpr hle
  constructor
  · intro h0
    have hrem := Nat.div_add_mod (t / n ^ (a - 1) - d) n
    rw [h0, Nat.add_zero] at hrem
    have hts : t / n ^ (a - 1) = n * ((t / n ^ (a - 1) - d) / n) + d := by omega
    rw [hts, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
  · intro heq
    have hrem := Nat.div_add_mod (t / n ^ (a - 1)) n
    rw [← heq] at hrem
    have hsub : t / n ^ (a - 1) - d = n * ((t / n ^ (a - 1)) / n) := by omega
    rw [hsub, Nat.mul_mod_right]

private theorem dig_mul_le (n t a : Nat) (hn : 0 < n) :
    dig n t a * n ^ (a - 1) ≤ t := by
  set s := n ^ (a - 1)
  have h1 : dig n t a ≤ t / s := Nat.mod_le _ _
  have h2 : (t / s) * s ≤ t := by
    have := Nat.div_add_mod t s
    rw [Nat.mul_comm] at this
    omega
  exact Nat.le_trans (Nat.mul_le_mul_right s h1) h2

private theorem fastEx_eq (n r a w : Nat) (hn : 0 < n) :
    fastEx n (n ^ (a - 1)) (2 ^ (n ^ r) - 1) (lowMask n r a) w =
      maskOf (n ^ r) (fun t => (List.range n).any fun v => Nat.testBit w (setDig n t a v)) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [fastEx, Nat.testBit_and, Nat.testBit_two_pow_sub_one, testBit_orShiftsUp,
    testBit_maskOf, Nat.zero_testBit, Bool.false_or]
  by_cases ht : t < n ^ r
  · simp only [decide_eq_true ht, Bool.true_and, Bool.and_true]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      testBit_orShiftsDown, Nat.zero_testBit, Bool.false_or, lowMask, testBit_maskOf, beq_iff_eq]
    constructor
    · rintro ⟨d, hd, hle, ⟨v, hv, hw, hsub_lt, hdig0⟩⟩
      have hd_eq : d = dig n t a := (dig_sub_mul_eq_zero hn hd hle).mp hdig0
      subst hd_eq
      exact ⟨v, hv, hw⟩
    · rintro ⟨v, hv, hw⟩
      refine ⟨dig n t a, Nat.mod_lt _ hn, dig_mul_le n t a hn, ?_⟩
      refine ⟨v, hv, hw, Nat.lt_of_le_of_lt (Nat.sub_le _ _) ht, ?_⟩
      exact (dig_sub_mul_eq_zero hn (Nat.mod_lt _ hn) (dig_mul_le n t a hn)).mpr rfl
  · simp [ht]

private theorem getRel_snoc_lt (cur : List Nat) (v i : Nat) (hi : 1 ≤ i) (hle : i ≤ cur.length) :
    getRel (cur ++ [v]) i = getRel cur i := by
  unfold getRel
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i - 1 < cur.length)]

private theorem getRel_snoc_eq (cur : List Nat) (v : Nat) :
    getRel (cur ++ [v]) (cur.length + 1) = v := by
  unfold getRel
  simp only [Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem getRel_foldl_ge (f : List Nat → Rule → Nat) (rs : List Rule) (cur : List Nat)
    (i : Nat) (hi : 1 ≤ i) (hle : i ≤ cur.length) :
    getRel (rs.foldl (fun c rl => c ++ [f c rl]) cur) i = getRel cur i := by
  induction rs generalizing cur with
  | nil => rfl
  | cons rl rest ih =>
    simp only [List.foldl_cons]
    rw [ih (cur ++ [f cur rl]) (by simp; omega), getRel_snoc_lt cur _ i hi hle]

private theorem getRel_foldl_at (f : List Nat → Rule → Nat) (rs : List Rule) (cur : List Nat)
    (k : Nat) (rl : Rule) (hget : rs[k]? = some rl)
    (hloc : ∀ c₁ c₂, (∀ j, 1 ≤ j → j ≤ cur.length + k → getRel c₁ j = getRel c₂ j) → f c₁ rl = f c₂ rl) :
    getRel (rs.foldl (fun c r => c ++ [f c r]) cur) (cur.length + k + 1) =
      f (rs.foldl (fun c r => c ++ [f c r]) cur) rl := by
  induction rs generalizing cur k with
  | nil => simp at hget
  | cons r0 rest ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [List.foldl_cons, Nat.add_zero]
      rw [getRel_foldl_ge f rest (cur ++ [f cur r0]) (cur.length + 1) (by omega) (by simp),
        getRel_snoc_eq]
      apply hloc
      intro j hj hle
      rw [getRel_foldl_ge f rest (cur ++ [f cur r0]) j hj (by simp; omega),
        getRel_snoc_lt cur _ j hj hle]
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.foldl_cons]
      have hlen : (cur ++ [f cur r0]).length + k' = cur.length + (k' + 1) := by simp; omega
      rw [← hlen]
      exact ih (cur ++ [f cur r0]) k' hget
        (fun c₁ c₂ h => hloc c₁ c₂ (fun j hj hle => h j hj (by omega)))

private theorem getRel_round_at (n r m : Nat) (rs : List Rule) (prv : List Nat)
    (i : Nat) (rl : Rule) (hi : 1 ≤ i) (hget : rs[i - 1]? = some rl)
    (hloc : ∀ c₁ c₂, (∀ j, 1 ≤ j → j ≤ i - 1 → getRel c₁ j = getRel c₂ j) →
      evalRule n r m prv c₁ rl = evalRule n r m prv c₂ rl) :
    getRel (PEqualNP.UniformTemplate.round n r m rs prv) i =
      evalRule n r m prv (PEqualNP.UniformTemplate.round n r m rs prv) rl := by
  have h := getRel_foldl_at (evalRule n r m prv) rs [] (i - 1) rl hget (by simpa using hloc)
  have hi' : ([] : List Nat).length + (i - 1) + 1 = i := by simp; omega
  rw [hi'] at h
  exact h

private theorem getElem?_of_drop {α : Type} {l tail : List α} {k j i : Nat} {x : α}
    (hd : l.drop k = tail) (hj : tail[j]? = some x) (heq : k + j = i) : l[i]? = some x := by
  rw [← heq, ← List.getElem?_drop, hd, hj]

private theorem fst_eq {α β : Type} {p : α × β} {a : α} {b : β} (h : p = (a, b)) : a = p.1 := by
  rw [h]

private theorem snd_eq {α β : Type} {p : α × β} {a : α} {b : β} (h : p = (a, b)) : b = p.2 := by
  rw [h]

private def letN {α : Sort _} (x : Nat) (f : Nat → α) : α := f x

private theorem letN_congr {α : Sort _} {x y : Nat} (h : x = y) (f : Nat → α) :
    letN x f = f y := by
  rw [letN, h]

private theorem rules_drop_0 : rules.drop 0 = rules := rfl
private def rules_tail_32 : List Rule := [.not 4, .and 8 33, .ex 1 34, .and 9 35, .ex 2 36, .not 37, .and 33 38, .ex 1 39, .and 27 2, .not 13, .and 42 40, .and 41 43, .and 8 39, .ex 1 45, .and 10 46, .ex 2 47, .not 48, .and 3 49, .or 50 39, .and 8 24, .ex 1 52, .and 9 53, .ex 2 54, .not 55, .and 24 56, .and 8 6, .ex 1 58, .and 10 59, .ex 2 60, .and 16 61, .and 8 7, .ex 1 63, .and 10 64, .ex 2 65, .and 16 66, .or 62 67, .ex 1 68, .not 69, .and 8 16, .ex 1 71, .and 9 72, .ex 2 73, .not 74, .and 16 75, .and 70 76, .or 67 77, .or 2 26, .and 26 12, .and 26 2, .and 80 5, .or 3 82, .and 81 39, .or 82 84, .or 4 85, .or 1 32, .or 87 30, .and 88 5, .and 30 57, .and 44 51, .or 90 91, .or 89 92, .and 87 6, .and 32 78, .or 94 95, .and 87 7, .and 32 62, .or 97 98, .or 93 96, .or 100 99, .not 101, .ex 1 102, .not 103, .and 8 93, .ex 1 105, .and 93 106, .and 8 96, .ex 1 108, .and 96 109, .or 107 110, .and 8 99, .ex 1 112, .and 99 113, .or 111 114, .and 10 115, .ex 1 116, .ex 2 117, .not 118, .and 104 119]
private theorem rules_drop_32 : rules.drop 32 = rules_tail_32 := by
  rw [show 32 = 0 + 32 by decide, ← List.drop_drop, rules_drop_0]
  rfl
private def rules_tail_64 : List Rule := [.and 10 64, .ex 2 65, .and 16 66, .or 62 67, .ex 1 68, .not 69, .and 8 16, .ex 1 71, .and 9 72, .ex 2 73, .not 74, .and 16 75, .and 70 76, .or 67 77, .or 2 26, .and 26 12, .and 26 2, .and 80 5, .or 3 82, .and 81 39, .or 82 84, .or 4 85, .or 1 32, .or 87 30, .and 88 5, .and 30 57, .and 44 51, .or 90 91, .or 89 92, .and 87 6, .and 32 78, .or 94 95, .and 87 7, .and 32 62, .or 97 98, .or 93 96, .or 100 99, .not 101, .ex 1 102, .not 103, .and 8 93, .ex 1 105, .and 93 106, .and 8 96, .ex 1 108, .and 96 109, .or 107 110, .and 8 99, .ex 1 112, .and 99 113, .or 111 114, .and 10 115, .ex 1 116, .ex 2 117, .not 118, .and 104 119]
private theorem rules_drop_64 : rules.drop 64 = rules_tail_64 := by
  rw [show 64 = 32 + 32 by decide, ← List.drop_drop, rules_drop_32]
  rfl
private def rules_tail_96 : List Rule := [.and 87 7, .and 32 62, .or 97 98, .or 93 96, .or 100 99, .not 101, .ex 1 102, .not 103, .and 8 93, .ex 1 105, .and 93 106, .and 8 96, .ex 1 108, .and 96 109, .or 107 110, .and 8 99, .ex 1 112, .and 99 113, .or 111 114, .and 10 115, .ex 1 116, .ex 2 117, .not 118, .and 104 119]
private theorem rules_drop_96 : rules.drop 96 = rules_tail_96 := by
  rw [show 96 = 64 + 32 by decide, ← List.drop_drop, rules_drop_64]
  rfl

private def stepFast (n full : Nat) (xm_1 : Nat) (xm_2 : Nat) (a_E_1_2 : Nat) (a_eq_1_2 : Nat) (a_lt_2_1 : Nat) :
    Nat × Nat × Nat × Nat × Nat × Nat × Nat → (Nat × Nat × Nat × Nat × Nat × Nat × Nat) × Nat
  | (p_79, p_83, p_86, p_93, p_96, p_99, p_120) =>
  letN p_120 fun r1 =>
  letN p_79 fun r2 =>
  letN p_83 fun r3 =>
  letN p_86 fun r4 =>
  letN p_93 fun r5 =>
  letN p_96 fun r6 =>
  letN p_99 fun r7 =>
  letN a_eq_1_2 fun r8 =>
  letN a_lt_2_1 fun r9 =>
  letN a_E_1_2 fun r10 =>
  letN (full ^^^ r1) fun r11 =>
  letN (full ^^^ r2) fun r12 =>
  letN (fastEx n (n ^ (1 - 1)) full xm_1 r5) fun r13 =>
  letN (r5 ||| r6) fun r14 =>
  letN (r14 ||| r7) fun r15 =>
  letN (full ^^^ r15) fun r16 =>
  letN (fastEx n (n ^ (1 - 1)) full xm_1 r16) fun r17 =>
  letN (full ^^^ r17) fun r18 =>
  letN (r8 &&& r5) fun r19 =>
  letN (fastEx n (n ^ (1 - 1)) full xm_1 r19) fun r20 =>
  letN (r10 &&& r20) fun r21 =>
  letN (fastEx n (n ^ (2 - 1)) full xm_2 r21) fun r22 =>
  letN (r5 ||| r22) fun r23 =>
  letN (full ^^^ r23) fun r24 =>
  letN (fastEx n (n ^ (1 - 1)) full xm_1 r24) fun r25 =>
  letN (r11 &&& r18) fun r26 =>
  letN (r11 &&& r17) fun r27 =>
  letN (r12 ||| r13) fun r28 =>
  letN (r27 &&& r28) fun r29 =>
  letN (r29 &&& r25) fun r30 =>
  letN (full ^^^ r25) fun r31 =>
  letN (r29 &&& r31) fun r32 =>
  letN (full ^^^ r4) fun r33 =>
  letN (r8 &&& r33) fun r34 =>
  letN (fastEx n (n ^ (1 - 1)) full xm_1 r34) fun r35 =>
  letN (r9 &&& r35) fun r36 =>
  letN (fastEx n (n ^ (2 - 1)) full xm_2 r36) fun r37 =>
  letN (full ^^^ r37) fun r38 =>
  letN (r33 &&& r38) fun r39 =>
  letN (fastEx n (n ^ (1 - 1)) full xm_1 r39) fun r40 =>
  letN (r27 &&& r2) fun r41 =>
  letN (full ^^^ r13) fun r42 =>
  letN (r42 &&& r40) fun r43 =>
  letN (r41 &&& r43) fun r44 =>
  letN (r8 &&& r39) fun r45 =>
  letN (fastEx n (n ^ (1 - 1)) full xm_1 r45) fun r46 =>
  letN (r10 &&& r46) fun r47 =>
  letN (fastEx n (n ^ (2 - 1)) full xm_2 r47) fun r48 =>
  letN (full ^^^ r48) fun r49 =>
  letN (r3 &&& r49) fun r50 =>
  letN (r50 ||| r39) fun r51 =>
  letN (r8 &&& r24) fun r52 =>
  letN (fastEx n (n ^ (1 - 1)) full xm_1 r52) fun r53 =>
  letN (r9 &&& r53) fun r54 =>
  letN (fastEx n (n ^ (2 - 1)) full xm_2 r54) fun r55 =>
  letN (full ^^^ r55) fun r56 =>
  letN (r24 &&& r56) fun r57 =>
  letN (r8 &&& r6) fun r58 =>
  letN (fastEx n (n ^ (1 - 1)) full xm_1 r58) fun r59 =>
  letN (r10 &&& r59) fun r60 =>
  letN (fastEx n (n ^ (2 - 1)) full xm_2 r60) fun r61 =>
  letN (r16 &&& r61) fun r62 =>
  letN (r8 &&& r7) fun r63 =>
  letN (fastEx n (n ^ (1 - 1)) full xm_1 r63) fun r64 =>
  letN (r10 &&& r64) fun r65 =>
  letN (fastEx n (n ^ (2 - 1)) full xm_2 r65) fun r66 =>
  letN (r16 &&& r66) fun r67 =>
  letN (r62 ||| r67) fun r68 =>
  letN (fastEx n (n ^ (1 - 1)) full xm_1 r68) fun r69 =>
  letN (full ^^^ r69) fun r70 =>
  letN (r8 &&& r16) fun r71 =>
  letN (fastEx n (n ^ (1 - 1)) full xm_1 r71) fun r72 =>
  letN (r9 &&& r72) fun r73 =>
  letN (fastEx n (n ^ (2 - 1)) full xm_2 r73) fun r74 =>
  letN (full ^^^ r74) fun r75 =>
  letN (r16 &&& r75) fun r76 =>
  letN (r70 &&& r76) fun r77 =>
  letN (r67 ||| r77) fun r78 =>
  letN (r2 ||| r26) fun r79 =>
  letN (r26 &&& r12) fun r80 =>
  letN (r26 &&& r2) fun r81 =>
  letN (r80 &&& r5) fun r82 =>
  letN (r3 ||| r82) fun r83 =>
  letN (r81 &&& r39) fun r84 =>
  letN (r82 ||| r84) fun r85 =>
  letN (r4 ||| r85) fun r86 =>
  letN (r1 ||| r32) fun r87 =>
  letN (r87 ||| r30) fun r88 =>
  letN (r88 &&& r5) fun r89 =>
  letN (r30 &&& r57) fun r90 =>
  letN (r44 &&& r51) fun r91 =>
  letN (r90 ||| r91) fun r92 =>
  letN (r89 ||| r92) fun r93 =>
  letN (r87 &&& r6) fun r94 =>
  letN (r32 &&& r78) fun r95 =>
  letN (r94 ||| r95) fun r96 =>
  letN (r87 &&& r7) fun r97 =>
  letN (r32 &&& r62) fun r98 =>
  letN (r97 ||| r98) fun r99 =>
  letN (r93 ||| r96) fun r100 =>
  letN (r100 ||| r99) fun r101 =>
  letN (full ^^^ r101) fun r102 =>
  letN (fastEx n (n ^ (1 - 1)) full xm_1 r102) fun r103 =>
  letN (full ^^^ r103) fun r104 =>
  letN (r8 &&& r93) fun r105 =>
  letN (fastEx n (n ^ (1 - 1)) full xm_1 r105) fun r106 =>
  letN (r93 &&& r106) fun r107 =>
  letN (r8 &&& r96) fun r108 =>
  letN (fastEx n (n ^ (1 - 1)) full xm_1 r108) fun r109 =>
  letN (r96 &&& r109) fun r110 =>
  letN (r107 ||| r110) fun r111 =>
  letN (r8 &&& r99) fun r112 =>
  letN (fastEx n (n ^ (1 - 1)) full xm_1 r112) fun r113 =>
  letN (r99 &&& r113) fun r114 =>
  letN (r111 ||| r114) fun r115 =>
  letN (r10 &&& r115) fun r116 =>
  letN (fastEx n (n ^ (1 - 1)) full xm_1 r116) fun r117 =>
  letN (fastEx n (n ^ (2 - 1)) full xm_2 r117) fun r118 =>
  letN (full ^^^ r118) fun r119 =>
  letN (r104 &&& r119) fun r120 =>
  ((r79, r83, r86, r93, r96, r99, r120), r120)

private def proj (s : List Nat) : Nat × Nat × Nat × Nat × Nat × Nat × Nat := (getRel s 79, getRel s 83, getRel s 86, getRel s 93, getRel s 96, getRel s 99, getRel s 120)

private theorem stepFast_eq (n r m : Nat) (hn : 0 < n) (prv : List Nat) :
    stepFast n (2 ^ (n ^ r) - 1) (lowMask n r 1) (lowMask n r 2) (maskOf (n ^ r) fun t => adj m (dig n t 1) (dig n t 2)) (maskOf (n ^ r) fun t => dig n t 1 == dig n t 2) (maskOf (n ^ r) fun t => decide (dig n t 2 < dig n t 1)) (proj prv) =
      (proj (PEqualNP.UniformTemplate.round n r m rules prv),
       getRel (PEqualNP.UniformTemplate.round n r m rules prv) 120) := by
  set s := PEqualNP.UniformTemplate.round n r m rules prv
  dsimp only [stepFast, proj]
  have h1 : getRel prv 120 = getRel s 1 := (getRel_round_at n r m rules prv 1 (.prev 120) (by decide) rfl (fun _ _ _ => rfl)).symm
  rw [letN_congr h1]
  have h2 : getRel prv 79 = getRel s 2 := (getRel_round_at n r m rules prv 2 (.prev 79) (by decide) rfl (fun _ _ _ => rfl)).symm
  rw [letN_congr h2]
  have h3 : getRel prv 83 = getRel s 3 := (getRel_round_at n r m rules prv 3 (.prev 83) (by decide) rfl (fun _ _ _ => rfl)).symm
  rw [letN_congr h3]
  have h4 : getRel prv 86 = getRel s 4 := (getRel_round_at n r m rules prv 4 (.prev 86) (by decide) rfl (fun _ _ _ => rfl)).symm
  rw [letN_congr h4]
  have h5 : getRel prv 93 = getRel s 5 := (getRel_round_at n r m rules prv 5 (.prev 93) (by decide) rfl (fun _ _ _ => rfl)).symm
  rw [letN_congr h5]
  have h6 : getRel prv 96 = getRel s 6 := (getRel_round_at n r m rules prv 6 (.prev 96) (by decide) rfl (fun _ _ _ => rfl)).symm
  rw [letN_congr h6]
  have h7 : getRel prv 99 = getRel s 7 := (getRel_round_at n r m rules prv 7 (.prev 99) (by decide) rfl (fun _ _ _ => rfl)).symm
  rw [letN_congr h7]
  have h8 : (maskOf (n ^ r) fun t => dig n t 1 == dig n t 2) = getRel s 8 := (getRel_round_at n r m rules prv 8 (.eq 1 2) (by decide) rfl (fun _ _ _ => rfl)).symm
  rw [letN_congr h8]
  have h9 : (maskOf (n ^ r) fun t => decide (dig n t 2 < dig n t 1)) = getRel s 9 := (getRel_round_at n r m rules prv 9 (.lt 2 1) (by decide) rfl (fun _ _ _ => rfl)).symm
  rw [letN_congr h9]
  have h10 : (maskOf (n ^ r) fun t => adj m (dig n t 1) (dig n t 2)) = getRel s 10 := (getRel_round_at n r m rules prv 10 (.E 1 2) (by decide) rfl (fun _ _ _ => rfl)).symm
  rw [letN_congr h10]
  have h11 : ((2 ^ (n ^ r) - 1) ^^^ getRel s 1) = getRel s 11 := (getRel_round_at n r m rules prv 11 (.not 1) (by decide) rfl (fun c₁ c₂ hc => by simp only [evalRule, hc 1 (by decide) (by decide)])).symm
  rw [letN_congr h11]
  have h12 : ((2 ^ (n ^ r) - 1) ^^^ getRel s 2) = getRel s 12 := (getRel_round_at n r m rules prv 12 (.not 2) (by decide) rfl (fun c₁ c₂ hc => by simp only [evalRule, hc 2 (by decide) (by decide)])).symm
  rw [letN_congr h12]
  have h13 : fastEx n (n ^ (1 - 1)) (2 ^ (n ^ r) - 1) (lowMask n r 1) (getRel s 5) = getRel s 13 := (fastEx_eq n r 1 (getRel s 5) hn).trans (getRel_round_at n r m rules prv 13 (.ex 1 5) (by decide) rfl (fun c₁ c₂ hc => by simp only [evalRule, hc 5 (by decide) (by decide)])).symm
  rw [letN_congr h13]
  have h14 : (getRel s 5 ||| getRel s 6) = getRel s 14 := (getRel_round_at n r m rules prv 14 (.or 5 6) (by decide) rfl (fun c₁ c₂ hc => by simp only [evalRule, hc 5 (by decide) (by decide), hc 6 (by decide) (by decide)])).symm
  rw [letN_congr h14]
  have h15 : (getRel s 14 ||| getRel s 7) = getRel s 15 := (getRel_round_at n r m rules prv 15 (.or 14 7) (by decide) rfl (fun c₁ c₂ hc => by simp only [evalRule, hc 14 (by decide) (by decide), hc 7 (by decide) (by decide)])).symm
  rw [letN_congr h15]
  have h16 : ((2 ^ (n ^ r) - 1) ^^^ getRel s 15) = getRel s 16 := (getRel_round_at n r m rules prv 16 (.not 15) (by decide) rfl (fun c₁ c₂ hc => by simp only [evalRule, hc 15 (by decide) (by decide)])).symm
  rw [letN_congr h16]
  have h17 : fastEx n (n ^ (1 - 1)) (2 ^ (n ^ r) - 1) (lowMask n r 1) (getRel s 16) = getRel s 17 := (fastEx_eq n r 1 (getRel s 16) hn).trans (getRel_round_at n r m rules prv 17 (.ex 1 16) (by decide) rfl (fun c₁ c₂ hc => by simp only [evalRule, hc 16 (by decide) (by decide)])).symm
  rw [letN_congr h17]
  have h18 : ((2 ^ (n ^ r) - 1) ^^^ getRel s 17) = getRel s 18 := (getRel_round_at n r m rules prv 18 (.not 17) (by decide) rfl (fun c₁ c₂ hc => by simp only [evalRule, hc 17 (by decide) (by decide)])).symm
  rw [letN_congr h18]
  have h19 : (getRel s 8 &&& getRel s 5) = getRel s 19 := (getRel_round_at n r m rules prv 19 (.and 8 5) (by decide) rfl (fun c₁ c₂ hc => by simp only [evalRule, hc 8 (by decide) (by decide), hc 5 (by decide) (by decide)])).symm
  rw [letN_congr h19]
  have h20 : fastEx n (n ^ (1 - 1)) (2 ^ (n ^ r) - 1) (lowMask n r 1) (getRel s 19) = getRel s 20 := (fastEx_eq n r 1 (getRel s 19) hn).trans (getRel_round_at n r m rules prv 20 (.ex 1 19) (by decide) rfl (fun c₁ c₂ hc => by simp only [evalRule, hc 19 (by decide) (by decide)])).symm
  rw [letN_congr h20]
  have h21 : (getRel s 10 &&& getRel s 20) = getRel s 21 := (getRel_round_at n r m rules prv 21 (.and 10 20) (by decide) rfl (fun c₁ c₂ hc => by simp only [evalRule, hc 10 (by decide) (by decide), hc 20 (by decide) (by decide)])).symm
  rw [letN_congr h21]
  have h22 : fastEx n (n ^ (2 - 1)) (2 ^ (n ^ r) - 1) (lowMask n r 2) (getRel s 21) = getRel s 22 := (fastEx_eq n r 2 (getRel s 21) hn).trans (getRel_round_at n r m rules prv 22 (.ex 2 21) (by decide) rfl (fun c₁ c₂ hc => by simp only [evalRule, hc 21 (by decide) (by decide)])).symm
  rw [letN_congr h22]
  have h23 : (getRel s 5 ||| getRel s 22) = getRel s 23 := (getRel_round_at n r m rules prv 23 (.or 5 22) (by decide) rfl (fun c₁ c₂ hc => by simp only [evalRule, hc 5 (by decide) (by decide), hc 22 (by decide) (by decide)])).symm
  rw [letN_congr h23]
  have h24 : ((2 ^ (n ^ r) - 1) ^^^ getRel s 23) = getRel s 24 := (getRel_round_at n r m rules prv 24 (.not 23) (by decide) rfl (fun c₁ c₂ hc => by simp only [evalRule, hc 23 (by decide) (by decide)])).symm
  rw [letN_congr h24]
  have h25 : fastEx n (n ^ (1 - 1)) (2 ^ (n ^ r) - 1) (lowMask n r 1) (getRel s 24) = getRel s 25 := (fastEx_eq n r 1 (getRel s 24) hn).trans (getRel_round_at n r m rules prv 25 (.ex 1 24) (by decide) rfl (fun c₁ c₂ hc => by simp only [evalRule, hc 24 (by decide) (by decide)])).symm
  rw [letN_congr h25]
  have h26 : (getRel s 11 &&& getRel s 18) = getRel s 26 := (getRel_round_at n r m rules prv 26 (.and 11 18) (by decide) rfl (fun c₁ c₂ hc => by simp only [evalRule, hc 11 (by decide) (by decide), hc 18 (by decide) (by decide)])).symm
  rw [letN_congr h26]
  have h27 : (getRel s 11 &&& getRel s 17) = getRel s 27 := (getRel_round_at n r m rules prv 27 (.and 11 17) (by decide) rfl (fun c₁ c₂ hc => by simp only [evalRule, hc 11 (by decide) (by decide), hc 17 (by decide) (by decide)])).symm
  rw [letN_congr h27]
  have h28 : (getRel s 12 ||| getRel s 13) = getRel s 28 := (getRel_round_at n r m rules prv 28 (.or 12 13) (by decide) rfl (fun c₁ c₂ hc => by simp only [evalRule, hc 12 (by decide) (by decide), hc 13 (by decide) (by decide)])).symm
  rw [letN_congr h28]
  have h29 : (getRel s 27 &&& getRel s 28) = getRel s 29 := (getRel_round_at n r m rules prv 29 (.and 27 28) (by decide) rfl (fun c₁ c₂ hc => by simp only [evalRule, hc 27 (by decide) (by decide), hc 28 (by decide) (by decide)])).symm
  rw [letN_congr h29]
  have h30 : (getRel s 29 &&& getRel s 25) = getRel s 30 := (getRel_round_at n r m rules prv 30 (.and 29 25) (by decide) rfl (fun c₁ c₂ hc => by simp only [evalRule, hc 29 (by decide) (by decide), hc 25 (by decide) (by decide)])).symm
  rw [letN_congr h30]
  have h31 : ((2 ^ (n ^ r) - 1) ^^^ getRel s 25) = getRel s 31 := (getRel_round_at n r m rules prv 31 (.not 25) (by decide) rfl (fun c₁ c₂ hc => by simp only [evalRule, hc 25 (by decide) (by decide)])).symm
  rw [letN_congr h31]
  have h32 : (getRel s 29 &&& getRel s 31) = getRel s 32 := (getRel_round_at n r m rules prv 32 (.and 29 31) (by decide) rfl (fun c₁ c₂ hc => by simp only [evalRule, hc 29 (by decide) (by decide), hc 31 (by decide) (by decide)])).symm
  rw [letN_congr h32]
  have h33 : ((2 ^ (n ^ r) - 1) ^^^ getRel s 4) = getRel s 33 := (getRel_round_at n r m rules prv 33 (.not 4) (by decide) (getElem?_of_drop rules_drop_32 (j := 0) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 4 (by decide) (by decide)])).symm
  rw [letN_congr h33]
  have h34 : (getRel s 8 &&& getRel s 33) = getRel s 34 := (getRel_round_at n r m rules prv 34 (.and 8 33) (by decide) (getElem?_of_drop rules_drop_32 (j := 1) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 8 (by decide) (by decide), hc 33 (by decide) (by decide)])).symm
  rw [letN_congr h34]
  have h35 : fastEx n (n ^ (1 - 1)) (2 ^ (n ^ r) - 1) (lowMask n r 1) (getRel s 34) = getRel s 35 := (fastEx_eq n r 1 (getRel s 34) hn).trans (getRel_round_at n r m rules prv 35 (.ex 1 34) (by decide) (getElem?_of_drop rules_drop_32 (j := 2) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 34 (by decide) (by decide)])).symm
  rw [letN_congr h35]
  have h36 : (getRel s 9 &&& getRel s 35) = getRel s 36 := (getRel_round_at n r m rules prv 36 (.and 9 35) (by decide) (getElem?_of_drop rules_drop_32 (j := 3) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 9 (by decide) (by decide), hc 35 (by decide) (by decide)])).symm
  rw [letN_congr h36]
  have h37 : fastEx n (n ^ (2 - 1)) (2 ^ (n ^ r) - 1) (lowMask n r 2) (getRel s 36) = getRel s 37 := (fastEx_eq n r 2 (getRel s 36) hn).trans (getRel_round_at n r m rules prv 37 (.ex 2 36) (by decide) (getElem?_of_drop rules_drop_32 (j := 4) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 36 (by decide) (by decide)])).symm
  rw [letN_congr h37]
  have h38 : ((2 ^ (n ^ r) - 1) ^^^ getRel s 37) = getRel s 38 := (getRel_round_at n r m rules prv 38 (.not 37) (by decide) (getElem?_of_drop rules_drop_32 (j := 5) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 37 (by decide) (by decide)])).symm
  rw [letN_congr h38]
  have h39 : (getRel s 33 &&& getRel s 38) = getRel s 39 := (getRel_round_at n r m rules prv 39 (.and 33 38) (by decide) (getElem?_of_drop rules_drop_32 (j := 6) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 33 (by decide) (by decide), hc 38 (by decide) (by decide)])).symm
  rw [letN_congr h39]
  have h40 : fastEx n (n ^ (1 - 1)) (2 ^ (n ^ r) - 1) (lowMask n r 1) (getRel s 39) = getRel s 40 := (fastEx_eq n r 1 (getRel s 39) hn).trans (getRel_round_at n r m rules prv 40 (.ex 1 39) (by decide) (getElem?_of_drop rules_drop_32 (j := 7) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 39 (by decide) (by decide)])).symm
  rw [letN_congr h40]
  have h41 : (getRel s 27 &&& getRel s 2) = getRel s 41 := (getRel_round_at n r m rules prv 41 (.and 27 2) (by decide) (getElem?_of_drop rules_drop_32 (j := 8) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 27 (by decide) (by decide), hc 2 (by decide) (by decide)])).symm
  rw [letN_congr h41]
  have h42 : ((2 ^ (n ^ r) - 1) ^^^ getRel s 13) = getRel s 42 := (getRel_round_at n r m rules prv 42 (.not 13) (by decide) (getElem?_of_drop rules_drop_32 (j := 9) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 13 (by decide) (by decide)])).symm
  rw [letN_congr h42]
  have h43 : (getRel s 42 &&& getRel s 40) = getRel s 43 := (getRel_round_at n r m rules prv 43 (.and 42 40) (by decide) (getElem?_of_drop rules_drop_32 (j := 10) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 42 (by decide) (by decide), hc 40 (by decide) (by decide)])).symm
  rw [letN_congr h43]
  have h44 : (getRel s 41 &&& getRel s 43) = getRel s 44 := (getRel_round_at n r m rules prv 44 (.and 41 43) (by decide) (getElem?_of_drop rules_drop_32 (j := 11) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 41 (by decide) (by decide), hc 43 (by decide) (by decide)])).symm
  rw [letN_congr h44]
  have h45 : (getRel s 8 &&& getRel s 39) = getRel s 45 := (getRel_round_at n r m rules prv 45 (.and 8 39) (by decide) (getElem?_of_drop rules_drop_32 (j := 12) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 8 (by decide) (by decide), hc 39 (by decide) (by decide)])).symm
  rw [letN_congr h45]
  have h46 : fastEx n (n ^ (1 - 1)) (2 ^ (n ^ r) - 1) (lowMask n r 1) (getRel s 45) = getRel s 46 := (fastEx_eq n r 1 (getRel s 45) hn).trans (getRel_round_at n r m rules prv 46 (.ex 1 45) (by decide) (getElem?_of_drop rules_drop_32 (j := 13) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 45 (by decide) (by decide)])).symm
  rw [letN_congr h46]
  have h47 : (getRel s 10 &&& getRel s 46) = getRel s 47 := (getRel_round_at n r m rules prv 47 (.and 10 46) (by decide) (getElem?_of_drop rules_drop_32 (j := 14) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 10 (by decide) (by decide), hc 46 (by decide) (by decide)])).symm
  rw [letN_congr h47]
  have h48 : fastEx n (n ^ (2 - 1)) (2 ^ (n ^ r) - 1) (lowMask n r 2) (getRel s 47) = getRel s 48 := (fastEx_eq n r 2 (getRel s 47) hn).trans (getRel_round_at n r m rules prv 48 (.ex 2 47) (by decide) (getElem?_of_drop rules_drop_32 (j := 15) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 47 (by decide) (by decide)])).symm
  rw [letN_congr h48]
  have h49 : ((2 ^ (n ^ r) - 1) ^^^ getRel s 48) = getRel s 49 := (getRel_round_at n r m rules prv 49 (.not 48) (by decide) (getElem?_of_drop rules_drop_32 (j := 16) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 48 (by decide) (by decide)])).symm
  rw [letN_congr h49]
  have h50 : (getRel s 3 &&& getRel s 49) = getRel s 50 := (getRel_round_at n r m rules prv 50 (.and 3 49) (by decide) (getElem?_of_drop rules_drop_32 (j := 17) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 3 (by decide) (by decide), hc 49 (by decide) (by decide)])).symm
  rw [letN_congr h50]
  have h51 : (getRel s 50 ||| getRel s 39) = getRel s 51 := (getRel_round_at n r m rules prv 51 (.or 50 39) (by decide) (getElem?_of_drop rules_drop_32 (j := 18) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 50 (by decide) (by decide), hc 39 (by decide) (by decide)])).symm
  rw [letN_congr h51]
  have h52 : (getRel s 8 &&& getRel s 24) = getRel s 52 := (getRel_round_at n r m rules prv 52 (.and 8 24) (by decide) (getElem?_of_drop rules_drop_32 (j := 19) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 8 (by decide) (by decide), hc 24 (by decide) (by decide)])).symm
  rw [letN_congr h52]
  have h53 : fastEx n (n ^ (1 - 1)) (2 ^ (n ^ r) - 1) (lowMask n r 1) (getRel s 52) = getRel s 53 := (fastEx_eq n r 1 (getRel s 52) hn).trans (getRel_round_at n r m rules prv 53 (.ex 1 52) (by decide) (getElem?_of_drop rules_drop_32 (j := 20) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 52 (by decide) (by decide)])).symm
  rw [letN_congr h53]
  have h54 : (getRel s 9 &&& getRel s 53) = getRel s 54 := (getRel_round_at n r m rules prv 54 (.and 9 53) (by decide) (getElem?_of_drop rules_drop_32 (j := 21) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 9 (by decide) (by decide), hc 53 (by decide) (by decide)])).symm
  rw [letN_congr h54]
  have h55 : fastEx n (n ^ (2 - 1)) (2 ^ (n ^ r) - 1) (lowMask n r 2) (getRel s 54) = getRel s 55 := (fastEx_eq n r 2 (getRel s 54) hn).trans (getRel_round_at n r m rules prv 55 (.ex 2 54) (by decide) (getElem?_of_drop rules_drop_32 (j := 22) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 54 (by decide) (by decide)])).symm
  rw [letN_congr h55]
  have h56 : ((2 ^ (n ^ r) - 1) ^^^ getRel s 55) = getRel s 56 := (getRel_round_at n r m rules prv 56 (.not 55) (by decide) (getElem?_of_drop rules_drop_32 (j := 23) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 55 (by decide) (by decide)])).symm
  rw [letN_congr h56]
  have h57 : (getRel s 24 &&& getRel s 56) = getRel s 57 := (getRel_round_at n r m rules prv 57 (.and 24 56) (by decide) (getElem?_of_drop rules_drop_32 (j := 24) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 24 (by decide) (by decide), hc 56 (by decide) (by decide)])).symm
  rw [letN_congr h57]
  have h58 : (getRel s 8 &&& getRel s 6) = getRel s 58 := (getRel_round_at n r m rules prv 58 (.and 8 6) (by decide) (getElem?_of_drop rules_drop_32 (j := 25) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 8 (by decide) (by decide), hc 6 (by decide) (by decide)])).symm
  rw [letN_congr h58]
  have h59 : fastEx n (n ^ (1 - 1)) (2 ^ (n ^ r) - 1) (lowMask n r 1) (getRel s 58) = getRel s 59 := (fastEx_eq n r 1 (getRel s 58) hn).trans (getRel_round_at n r m rules prv 59 (.ex 1 58) (by decide) (getElem?_of_drop rules_drop_32 (j := 26) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 58 (by decide) (by decide)])).symm
  rw [letN_congr h59]
  have h60 : (getRel s 10 &&& getRel s 59) = getRel s 60 := (getRel_round_at n r m rules prv 60 (.and 10 59) (by decide) (getElem?_of_drop rules_drop_32 (j := 27) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 10 (by decide) (by decide), hc 59 (by decide) (by decide)])).symm
  rw [letN_congr h60]
  have h61 : fastEx n (n ^ (2 - 1)) (2 ^ (n ^ r) - 1) (lowMask n r 2) (getRel s 60) = getRel s 61 := (fastEx_eq n r 2 (getRel s 60) hn).trans (getRel_round_at n r m rules prv 61 (.ex 2 60) (by decide) (getElem?_of_drop rules_drop_32 (j := 28) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 60 (by decide) (by decide)])).symm
  rw [letN_congr h61]
  have h62 : (getRel s 16 &&& getRel s 61) = getRel s 62 := (getRel_round_at n r m rules prv 62 (.and 16 61) (by decide) (getElem?_of_drop rules_drop_32 (j := 29) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 16 (by decide) (by decide), hc 61 (by decide) (by decide)])).symm
  rw [letN_congr h62]
  have h63 : (getRel s 8 &&& getRel s 7) = getRel s 63 := (getRel_round_at n r m rules prv 63 (.and 8 7) (by decide) (getElem?_of_drop rules_drop_32 (j := 30) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 8 (by decide) (by decide), hc 7 (by decide) (by decide)])).symm
  rw [letN_congr h63]
  have h64 : fastEx n (n ^ (1 - 1)) (2 ^ (n ^ r) - 1) (lowMask n r 1) (getRel s 63) = getRel s 64 := (fastEx_eq n r 1 (getRel s 63) hn).trans (getRel_round_at n r m rules prv 64 (.ex 1 63) (by decide) (getElem?_of_drop rules_drop_32 (j := 31) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 63 (by decide) (by decide)])).symm
  rw [letN_congr h64]
  have h65 : (getRel s 10 &&& getRel s 64) = getRel s 65 := (getRel_round_at n r m rules prv 65 (.and 10 64) (by decide) (getElem?_of_drop rules_drop_64 (j := 0) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 10 (by decide) (by decide), hc 64 (by decide) (by decide)])).symm
  rw [letN_congr h65]
  have h66 : fastEx n (n ^ (2 - 1)) (2 ^ (n ^ r) - 1) (lowMask n r 2) (getRel s 65) = getRel s 66 := (fastEx_eq n r 2 (getRel s 65) hn).trans (getRel_round_at n r m rules prv 66 (.ex 2 65) (by decide) (getElem?_of_drop rules_drop_64 (j := 1) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 65 (by decide) (by decide)])).symm
  rw [letN_congr h66]
  have h67 : (getRel s 16 &&& getRel s 66) = getRel s 67 := (getRel_round_at n r m rules prv 67 (.and 16 66) (by decide) (getElem?_of_drop rules_drop_64 (j := 2) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 16 (by decide) (by decide), hc 66 (by decide) (by decide)])).symm
  rw [letN_congr h67]
  have h68 : (getRel s 62 ||| getRel s 67) = getRel s 68 := (getRel_round_at n r m rules prv 68 (.or 62 67) (by decide) (getElem?_of_drop rules_drop_64 (j := 3) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 62 (by decide) (by decide), hc 67 (by decide) (by decide)])).symm
  rw [letN_congr h68]
  have h69 : fastEx n (n ^ (1 - 1)) (2 ^ (n ^ r) - 1) (lowMask n r 1) (getRel s 68) = getRel s 69 := (fastEx_eq n r 1 (getRel s 68) hn).trans (getRel_round_at n r m rules prv 69 (.ex 1 68) (by decide) (getElem?_of_drop rules_drop_64 (j := 4) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 68 (by decide) (by decide)])).symm
  rw [letN_congr h69]
  have h70 : ((2 ^ (n ^ r) - 1) ^^^ getRel s 69) = getRel s 70 := (getRel_round_at n r m rules prv 70 (.not 69) (by decide) (getElem?_of_drop rules_drop_64 (j := 5) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 69 (by decide) (by decide)])).symm
  rw [letN_congr h70]
  have h71 : (getRel s 8 &&& getRel s 16) = getRel s 71 := (getRel_round_at n r m rules prv 71 (.and 8 16) (by decide) (getElem?_of_drop rules_drop_64 (j := 6) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 8 (by decide) (by decide), hc 16 (by decide) (by decide)])).symm
  rw [letN_congr h71]
  have h72 : fastEx n (n ^ (1 - 1)) (2 ^ (n ^ r) - 1) (lowMask n r 1) (getRel s 71) = getRel s 72 := (fastEx_eq n r 1 (getRel s 71) hn).trans (getRel_round_at n r m rules prv 72 (.ex 1 71) (by decide) (getElem?_of_drop rules_drop_64 (j := 7) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 71 (by decide) (by decide)])).symm
  rw [letN_congr h72]
  have h73 : (getRel s 9 &&& getRel s 72) = getRel s 73 := (getRel_round_at n r m rules prv 73 (.and 9 72) (by decide) (getElem?_of_drop rules_drop_64 (j := 8) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 9 (by decide) (by decide), hc 72 (by decide) (by decide)])).symm
  rw [letN_congr h73]
  have h74 : fastEx n (n ^ (2 - 1)) (2 ^ (n ^ r) - 1) (lowMask n r 2) (getRel s 73) = getRel s 74 := (fastEx_eq n r 2 (getRel s 73) hn).trans (getRel_round_at n r m rules prv 74 (.ex 2 73) (by decide) (getElem?_of_drop rules_drop_64 (j := 9) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 73 (by decide) (by decide)])).symm
  rw [letN_congr h74]
  have h75 : ((2 ^ (n ^ r) - 1) ^^^ getRel s 74) = getRel s 75 := (getRel_round_at n r m rules prv 75 (.not 74) (by decide) (getElem?_of_drop rules_drop_64 (j := 10) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 74 (by decide) (by decide)])).symm
  rw [letN_congr h75]
  have h76 : (getRel s 16 &&& getRel s 75) = getRel s 76 := (getRel_round_at n r m rules prv 76 (.and 16 75) (by decide) (getElem?_of_drop rules_drop_64 (j := 11) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 16 (by decide) (by decide), hc 75 (by decide) (by decide)])).symm
  rw [letN_congr h76]
  have h77 : (getRel s 70 &&& getRel s 76) = getRel s 77 := (getRel_round_at n r m rules prv 77 (.and 70 76) (by decide) (getElem?_of_drop rules_drop_64 (j := 12) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 70 (by decide) (by decide), hc 76 (by decide) (by decide)])).symm
  rw [letN_congr h77]
  have h78 : (getRel s 67 ||| getRel s 77) = getRel s 78 := (getRel_round_at n r m rules prv 78 (.or 67 77) (by decide) (getElem?_of_drop rules_drop_64 (j := 13) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 67 (by decide) (by decide), hc 77 (by decide) (by decide)])).symm
  rw [letN_congr h78]
  have h79 : (getRel s 2 ||| getRel s 26) = getRel s 79 := (getRel_round_at n r m rules prv 79 (.or 2 26) (by decide) (getElem?_of_drop rules_drop_64 (j := 14) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 2 (by decide) (by decide), hc 26 (by decide) (by decide)])).symm
  rw [letN_congr h79]
  have h80 : (getRel s 26 &&& getRel s 12) = getRel s 80 := (getRel_round_at n r m rules prv 80 (.and 26 12) (by decide) (getElem?_of_drop rules_drop_64 (j := 15) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 26 (by decide) (by decide), hc 12 (by decide) (by decide)])).symm
  rw [letN_congr h80]
  have h81 : (getRel s 26 &&& getRel s 2) = getRel s 81 := (getRel_round_at n r m rules prv 81 (.and 26 2) (by decide) (getElem?_of_drop rules_drop_64 (j := 16) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 26 (by decide) (by decide), hc 2 (by decide) (by decide)])).symm
  rw [letN_congr h81]
  have h82 : (getRel s 80 &&& getRel s 5) = getRel s 82 := (getRel_round_at n r m rules prv 82 (.and 80 5) (by decide) (getElem?_of_drop rules_drop_64 (j := 17) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 80 (by decide) (by decide), hc 5 (by decide) (by decide)])).symm
  rw [letN_congr h82]
  have h83 : (getRel s 3 ||| getRel s 82) = getRel s 83 := (getRel_round_at n r m rules prv 83 (.or 3 82) (by decide) (getElem?_of_drop rules_drop_64 (j := 18) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 3 (by decide) (by decide), hc 82 (by decide) (by decide)])).symm
  rw [letN_congr h83]
  have h84 : (getRel s 81 &&& getRel s 39) = getRel s 84 := (getRel_round_at n r m rules prv 84 (.and 81 39) (by decide) (getElem?_of_drop rules_drop_64 (j := 19) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 81 (by decide) (by decide), hc 39 (by decide) (by decide)])).symm
  rw [letN_congr h84]
  have h85 : (getRel s 82 ||| getRel s 84) = getRel s 85 := (getRel_round_at n r m rules prv 85 (.or 82 84) (by decide) (getElem?_of_drop rules_drop_64 (j := 20) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 82 (by decide) (by decide), hc 84 (by decide) (by decide)])).symm
  rw [letN_congr h85]
  have h86 : (getRel s 4 ||| getRel s 85) = getRel s 86 := (getRel_round_at n r m rules prv 86 (.or 4 85) (by decide) (getElem?_of_drop rules_drop_64 (j := 21) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 4 (by decide) (by decide), hc 85 (by decide) (by decide)])).symm
  rw [letN_congr h86]
  have h87 : (getRel s 1 ||| getRel s 32) = getRel s 87 := (getRel_round_at n r m rules prv 87 (.or 1 32) (by decide) (getElem?_of_drop rules_drop_64 (j := 22) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 1 (by decide) (by decide), hc 32 (by decide) (by decide)])).symm
  rw [letN_congr h87]
  have h88 : (getRel s 87 ||| getRel s 30) = getRel s 88 := (getRel_round_at n r m rules prv 88 (.or 87 30) (by decide) (getElem?_of_drop rules_drop_64 (j := 23) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 87 (by decide) (by decide), hc 30 (by decide) (by decide)])).symm
  rw [letN_congr h88]
  have h89 : (getRel s 88 &&& getRel s 5) = getRel s 89 := (getRel_round_at n r m rules prv 89 (.and 88 5) (by decide) (getElem?_of_drop rules_drop_64 (j := 24) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 88 (by decide) (by decide), hc 5 (by decide) (by decide)])).symm
  rw [letN_congr h89]
  have h90 : (getRel s 30 &&& getRel s 57) = getRel s 90 := (getRel_round_at n r m rules prv 90 (.and 30 57) (by decide) (getElem?_of_drop rules_drop_64 (j := 25) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 30 (by decide) (by decide), hc 57 (by decide) (by decide)])).symm
  rw [letN_congr h90]
  have h91 : (getRel s 44 &&& getRel s 51) = getRel s 91 := (getRel_round_at n r m rules prv 91 (.and 44 51) (by decide) (getElem?_of_drop rules_drop_64 (j := 26) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 44 (by decide) (by decide), hc 51 (by decide) (by decide)])).symm
  rw [letN_congr h91]
  have h92 : (getRel s 90 ||| getRel s 91) = getRel s 92 := (getRel_round_at n r m rules prv 92 (.or 90 91) (by decide) (getElem?_of_drop rules_drop_64 (j := 27) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 90 (by decide) (by decide), hc 91 (by decide) (by decide)])).symm
  rw [letN_congr h92]
  have h93 : (getRel s 89 ||| getRel s 92) = getRel s 93 := (getRel_round_at n r m rules prv 93 (.or 89 92) (by decide) (getElem?_of_drop rules_drop_64 (j := 28) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 89 (by decide) (by decide), hc 92 (by decide) (by decide)])).symm
  rw [letN_congr h93]
  have h94 : (getRel s 87 &&& getRel s 6) = getRel s 94 := (getRel_round_at n r m rules prv 94 (.and 87 6) (by decide) (getElem?_of_drop rules_drop_64 (j := 29) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 87 (by decide) (by decide), hc 6 (by decide) (by decide)])).symm
  rw [letN_congr h94]
  have h95 : (getRel s 32 &&& getRel s 78) = getRel s 95 := (getRel_round_at n r m rules prv 95 (.and 32 78) (by decide) (getElem?_of_drop rules_drop_64 (j := 30) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 32 (by decide) (by decide), hc 78 (by decide) (by decide)])).symm
  rw [letN_congr h95]
  have h96 : (getRel s 94 ||| getRel s 95) = getRel s 96 := (getRel_round_at n r m rules prv 96 (.or 94 95) (by decide) (getElem?_of_drop rules_drop_64 (j := 31) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 94 (by decide) (by decide), hc 95 (by decide) (by decide)])).symm
  rw [letN_congr h96]
  have h97 : (getRel s 87 &&& getRel s 7) = getRel s 97 := (getRel_round_at n r m rules prv 97 (.and 87 7) (by decide) (getElem?_of_drop rules_drop_96 (j := 0) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 87 (by decide) (by decide), hc 7 (by decide) (by decide)])).symm
  rw [letN_congr h97]
  have h98 : (getRel s 32 &&& getRel s 62) = getRel s 98 := (getRel_round_at n r m rules prv 98 (.and 32 62) (by decide) (getElem?_of_drop rules_drop_96 (j := 1) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 32 (by decide) (by decide), hc 62 (by decide) (by decide)])).symm
  rw [letN_congr h98]
  have h99 : (getRel s 97 ||| getRel s 98) = getRel s 99 := (getRel_round_at n r m rules prv 99 (.or 97 98) (by decide) (getElem?_of_drop rules_drop_96 (j := 2) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 97 (by decide) (by decide), hc 98 (by decide) (by decide)])).symm
  rw [letN_congr h99]
  have h100 : (getRel s 93 ||| getRel s 96) = getRel s 100 := (getRel_round_at n r m rules prv 100 (.or 93 96) (by decide) (getElem?_of_drop rules_drop_96 (j := 3) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 93 (by decide) (by decide), hc 96 (by decide) (by decide)])).symm
  rw [letN_congr h100]
  have h101 : (getRel s 100 ||| getRel s 99) = getRel s 101 := (getRel_round_at n r m rules prv 101 (.or 100 99) (by decide) (getElem?_of_drop rules_drop_96 (j := 4) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 100 (by decide) (by decide), hc 99 (by decide) (by decide)])).symm
  rw [letN_congr h101]
  have h102 : ((2 ^ (n ^ r) - 1) ^^^ getRel s 101) = getRel s 102 := (getRel_round_at n r m rules prv 102 (.not 101) (by decide) (getElem?_of_drop rules_drop_96 (j := 5) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 101 (by decide) (by decide)])).symm
  rw [letN_congr h102]
  have h103 : fastEx n (n ^ (1 - 1)) (2 ^ (n ^ r) - 1) (lowMask n r 1) (getRel s 102) = getRel s 103 := (fastEx_eq n r 1 (getRel s 102) hn).trans (getRel_round_at n r m rules prv 103 (.ex 1 102) (by decide) (getElem?_of_drop rules_drop_96 (j := 6) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 102 (by decide) (by decide)])).symm
  rw [letN_congr h103]
  have h104 : ((2 ^ (n ^ r) - 1) ^^^ getRel s 103) = getRel s 104 := (getRel_round_at n r m rules prv 104 (.not 103) (by decide) (getElem?_of_drop rules_drop_96 (j := 7) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 103 (by decide) (by decide)])).symm
  rw [letN_congr h104]
  have h105 : (getRel s 8 &&& getRel s 93) = getRel s 105 := (getRel_round_at n r m rules prv 105 (.and 8 93) (by decide) (getElem?_of_drop rules_drop_96 (j := 8) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 8 (by decide) (by decide), hc 93 (by decide) (by decide)])).symm
  rw [letN_congr h105]
  have h106 : fastEx n (n ^ (1 - 1)) (2 ^ (n ^ r) - 1) (lowMask n r 1) (getRel s 105) = getRel s 106 := (fastEx_eq n r 1 (getRel s 105) hn).trans (getRel_round_at n r m rules prv 106 (.ex 1 105) (by decide) (getElem?_of_drop rules_drop_96 (j := 9) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 105 (by decide) (by decide)])).symm
  rw [letN_congr h106]
  have h107 : (getRel s 93 &&& getRel s 106) = getRel s 107 := (getRel_round_at n r m rules prv 107 (.and 93 106) (by decide) (getElem?_of_drop rules_drop_96 (j := 10) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 93 (by decide) (by decide), hc 106 (by decide) (by decide)])).symm
  rw [letN_congr h107]
  have h108 : (getRel s 8 &&& getRel s 96) = getRel s 108 := (getRel_round_at n r m rules prv 108 (.and 8 96) (by decide) (getElem?_of_drop rules_drop_96 (j := 11) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 8 (by decide) (by decide), hc 96 (by decide) (by decide)])).symm
  rw [letN_congr h108]
  have h109 : fastEx n (n ^ (1 - 1)) (2 ^ (n ^ r) - 1) (lowMask n r 1) (getRel s 108) = getRel s 109 := (fastEx_eq n r 1 (getRel s 108) hn).trans (getRel_round_at n r m rules prv 109 (.ex 1 108) (by decide) (getElem?_of_drop rules_drop_96 (j := 12) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 108 (by decide) (by decide)])).symm
  rw [letN_congr h109]
  have h110 : (getRel s 96 &&& getRel s 109) = getRel s 110 := (getRel_round_at n r m rules prv 110 (.and 96 109) (by decide) (getElem?_of_drop rules_drop_96 (j := 13) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 96 (by decide) (by decide), hc 109 (by decide) (by decide)])).symm
  rw [letN_congr h110]
  have h111 : (getRel s 107 ||| getRel s 110) = getRel s 111 := (getRel_round_at n r m rules prv 111 (.or 107 110) (by decide) (getElem?_of_drop rules_drop_96 (j := 14) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 107 (by decide) (by decide), hc 110 (by decide) (by decide)])).symm
  rw [letN_congr h111]
  have h112 : (getRel s 8 &&& getRel s 99) = getRel s 112 := (getRel_round_at n r m rules prv 112 (.and 8 99) (by decide) (getElem?_of_drop rules_drop_96 (j := 15) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 8 (by decide) (by decide), hc 99 (by decide) (by decide)])).symm
  rw [letN_congr h112]
  have h113 : fastEx n (n ^ (1 - 1)) (2 ^ (n ^ r) - 1) (lowMask n r 1) (getRel s 112) = getRel s 113 := (fastEx_eq n r 1 (getRel s 112) hn).trans (getRel_round_at n r m rules prv 113 (.ex 1 112) (by decide) (getElem?_of_drop rules_drop_96 (j := 16) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 112 (by decide) (by decide)])).symm
  rw [letN_congr h113]
  have h114 : (getRel s 99 &&& getRel s 113) = getRel s 114 := (getRel_round_at n r m rules prv 114 (.and 99 113) (by decide) (getElem?_of_drop rules_drop_96 (j := 17) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 99 (by decide) (by decide), hc 113 (by decide) (by decide)])).symm
  rw [letN_congr h114]
  have h115 : (getRel s 111 ||| getRel s 114) = getRel s 115 := (getRel_round_at n r m rules prv 115 (.or 111 114) (by decide) (getElem?_of_drop rules_drop_96 (j := 18) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 111 (by decide) (by decide), hc 114 (by decide) (by decide)])).symm
  rw [letN_congr h115]
  have h116 : (getRel s 10 &&& getRel s 115) = getRel s 116 := (getRel_round_at n r m rules prv 116 (.and 10 115) (by decide) (getElem?_of_drop rules_drop_96 (j := 19) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 10 (by decide) (by decide), hc 115 (by decide) (by decide)])).symm
  rw [letN_congr h116]
  have h117 : fastEx n (n ^ (1 - 1)) (2 ^ (n ^ r) - 1) (lowMask n r 1) (getRel s 116) = getRel s 117 := (fastEx_eq n r 1 (getRel s 116) hn).trans (getRel_round_at n r m rules prv 117 (.ex 1 116) (by decide) (getElem?_of_drop rules_drop_96 (j := 20) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 116 (by decide) (by decide)])).symm
  rw [letN_congr h117]
  have h118 : fastEx n (n ^ (2 - 1)) (2 ^ (n ^ r) - 1) (lowMask n r 2) (getRel s 117) = getRel s 118 := (fastEx_eq n r 2 (getRel s 117) hn).trans (getRel_round_at n r m rules prv 118 (.ex 2 117) (by decide) (getElem?_of_drop rules_drop_96 (j := 21) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 117 (by decide) (by decide)])).symm
  rw [letN_congr h118]
  have h119 : ((2 ^ (n ^ r) - 1) ^^^ getRel s 118) = getRel s 119 := (getRel_round_at n r m rules prv 119 (.not 118) (by decide) (getElem?_of_drop rules_drop_96 (j := 22) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 118 (by decide) (by decide)])).symm
  rw [letN_congr h119]
  have h120 : (getRel s 104 &&& getRel s 119) = getRel s 120 := (getRel_round_at n r m rules prv 120 (.and 104 119) (by decide) (getElem?_of_drop rules_drop_96 (j := 23) rfl (by decide)) (fun c₁ c₂ hc => by simp only [evalRule, hc 104 (by decide) (by decide), hc 119 (by decide) (by decide)])).symm
  rw [letN_congr h120]

private def iterStep (n full : Nat) (xm_1 : Nat) (xm_2 : Nat) (a_E_1_2 : Nat) (a_eq_1_2 : Nat) (a_lt_2_1 : Nat) :
    Nat → (Nat × Nat × Nat × Nat × Nat × Nat × Nat) → (Nat × Nat × Nat × Nat × Nat × Nat × Nat)
  | 0, st => st
  | k + 1, st => iterStep n full xm_1 xm_2 a_E_1_2 a_eq_1_2 a_lt_2_1 k (stepFast n full xm_1 xm_2 a_E_1_2 a_eq_1_2 a_lt_2_1 st).1

private theorem proj_iter (n r m : Nat) (hn : 0 < n) (k : Nat) (s : List Nat) :
    proj (iter n r m rules k s) =
      iterStep n (2 ^ (n ^ r) - 1) (lowMask n r 1) (lowMask n r 2) (maskOf (n ^ r) fun t => adj m (dig n t 1) (dig n t 2)) (maskOf (n ^ r) fun t => dig n t 1 == dig n t 2) (maskOf (n ^ r) fun t => decide (dig n t 2 < dig n t 1)) k (proj s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [iter, iterStep, ih, fst_eq (stepFast_eq n r m hn s)]

private theorem last_iter_succ (n r m : Nat) (hn : 0 < n) (k : Nat) (s : List Nat) :
    getRel (iter n r m rules (k + 1) s) 120 =
      (stepFast n (2 ^ (n ^ r) - 1) (lowMask n r 1) (lowMask n r 2) (maskOf (n ^ r) fun t => adj m (dig n t 1) (dig n t 2)) (maskOf (n ^ r) fun t => dig n t 1 == dig n t 2) (maskOf (n ^ r) fun t => decide (dig n t 2 < dig n t 1))
        (iterStep n (2 ^ (n ^ r) - 1) (lowMask n r 1) (lowMask n r 2) (maskOf (n ^ r) fun t => adj m (dig n t 1) (dig n t 2)) (maskOf (n ^ r) fun t => dig n t 1 == dig n t 2) (maskOf (n ^ r) fun t => decide (dig n t 2 < dig n t 1)) k (proj s))).2 := by
  have h : iter n r m rules (k + 1) s =
      PEqualNP.UniformTemplate.round n r m rules (iter n r m rules k s) := by
    induction k generalizing s with
    | zero => rfl
    | succ k ih => exact ih (PEqualNP.UniformTemplate.round n r m rules s)
  rw [h, snd_eq (stepFast_eq n r m hn _), proj_iter n r m hn k s]

private theorem iterStep_add (n full : Nat) (xm_1 : Nat) (xm_2 : Nat) (a_E_1_2 : Nat) (a_eq_1_2 : Nat) (a_lt_2_1 : Nat)
    (a b : Nat) (st : Nat × Nat × Nat × Nat × Nat × Nat × Nat) :
    iterStep n full xm_1 xm_2 a_E_1_2 a_eq_1_2 a_lt_2_1 (a + b) st =
      iterStep n full xm_1 xm_2 a_E_1_2 a_eq_1_2 a_lt_2_1 b (iterStep n full xm_1 xm_2 a_E_1_2 a_eq_1_2 a_lt_2_1 a st) := by
  induction a generalizing st with
  | zero => simp [iterStep]
  | succ a ih =>
    rw [Nat.succ_add, iterStep]
    exact ih _

private theorem iterStep_periodic (n full : Nat) (xm_1 : Nat) (xm_2 : Nat) (a_E_1_2 : Nat) (a_eq_1_2 : Nat) (a_lt_2_1 : Nat)
    (p : Nat) (st : Nat × Nat × Nat × Nat × Nat × Nat × Nat)
    (hloop : iterStep n full xm_1 xm_2 a_E_1_2 a_eq_1_2 a_lt_2_1 p st = st) (q : Nat) :
    iterStep n full xm_1 xm_2 a_E_1_2 a_eq_1_2 a_lt_2_1 (q * p) st = st := by
  induction q with
  | zero => simp [iterStep]
  | succ q ih =>
    rw [Nat.succ_mul, iterStep_add, ih, hloop]

private def findP (st : Nat × Nat × Nat × Nat × Nat × Nat × Nat) : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) → Option Nat
  | [] => none
  | (i, t) :: rest => if t == st then some i else findP st rest

private def lookupP (k : Nat) : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat)
  | [] => none
  | (i, t) :: rest => if i == k then some t else lookupP k rest

private def traceFast (n full : Nat) (xm_1 : Nat) (xm_2 : Nat) (a_E_1_2 : Nat) (a_eq_1_2 : Nat) (a_lt_2_1 : Nat)
    (target : Nat) : Nat → Nat → (Nat × Nat × Nat × Nat × Nat × Nat × Nat) → List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat)
  | 0, _, _, _ => none
  | fuel + 1, cur, st, hist =>
    if cur == target then some st
    else
      match findP st hist with
      | some pre =>
        if pre < cur then lookupP (pre + (target - pre) % (cur - pre)) hist
        else none
      | none =>
        traceFast n full xm_1 xm_2 a_E_1_2 a_eq_1_2 a_lt_2_1 target fuel (cur + 1)
          (stepFast n full xm_1 xm_2 a_E_1_2 a_eq_1_2 a_lt_2_1 st).1 ((cur, st) :: hist)

private theorem findP_spec (f : Nat → Nat × Nat × Nat × Nat × Nat × Nat × Nat) (st : Nat × Nat × Nat × Nat × Nat × Nat × Nat)
    (hist : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat)) (i : Nat)
    (hinv : ∀ p ∈ hist, p.2 = f p.1) (hf : findP st hist = some i) :
    st = f i := by
  induction hist with
  | nil => simp [findP] at hf
  | cons hd tl ih =>
    rcases hd with ⟨j, t⟩
    simp only [findP] at hf
    split at hf
    · rename_i heq
      have hmem := hinv (j, t) (List.mem_cons_self ..)
      cases hf
      exact (beq_iff_eq.mp heq).symm.trans hmem
    · exact ih (fun p hp => hinv p (List.mem_cons_of_mem _ hp)) hf

private theorem lookupP_spec (f : Nat → Nat × Nat × Nat × Nat × Nat × Nat × Nat) (hist : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat))
    (k : Nat) (res : Nat × Nat × Nat × Nat × Nat × Nat × Nat)
    (hinv : ∀ p ∈ hist, p.2 = f p.1) (hl : lookupP k hist = some res) :
    res = f k := by
  induction hist with
  | nil => simp [lookupP] at hl
  | cons hd tl ih =>
    rcases hd with ⟨j, t⟩
    simp only [lookupP] at hl
    split at hl
    · rename_i heq
      have hmem := hinv (j, t) (List.mem_cons_self ..)
      cases hl
      have hj := beq_iff_eq.mp heq; subst hj
      exact hmem
    · exact ih (fun p hp => hinv p (List.mem_cons_of_mem _ hp)) hl

private theorem traceFast_sound (n full : Nat) (xm_1 : Nat) (xm_2 : Nat) (a_E_1_2 : Nat) (a_eq_1_2 : Nat) (a_lt_2_1 : Nat)
    (target fuel cur : Nat) (st0 st res : Nat × Nat × Nat × Nat × Nat × Nat × Nat) (hist : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat))
    (hcur : st = iterStep n full xm_1 xm_2 a_E_1_2 a_eq_1_2 a_lt_2_1 cur st0)
    (hle : cur ≤ target)
    (hinv : ∀ p ∈ hist, p.2 = iterStep n full xm_1 xm_2 a_E_1_2 a_eq_1_2 a_lt_2_1 p.1 st0)
    (hrun : traceFast n full xm_1 xm_2 a_E_1_2 a_eq_1_2 a_lt_2_1 target fuel cur st hist = some res) :
    res = iterStep n full xm_1 xm_2 a_E_1_2 a_eq_1_2 a_lt_2_1 target st0 := by
  induction fuel generalizing cur st hist with
  | zero => simp [traceFast] at hrun
  | succ fuel ih =>
    simp only [traceFast] at hrun
    split at hrun
    · rename_i heq; cases hrun; have hc := beq_iff_eq.mp heq; subst hc; exact hcur
    · rename_i hne
      have hlt : cur < target := by
        have : cur ≠ target := fun h => hne (beq_iff_eq.mpr h)
        omega
      cases hf : findP st hist with
      | none =>
        simp only [hf] at hrun
        have hcur' : (stepFast n full xm_1 xm_2 a_E_1_2 a_eq_1_2 a_lt_2_1 st).1 =
            iterStep n full xm_1 xm_2 a_E_1_2 a_eq_1_2 a_lt_2_1 (cur + 1) st0 := by
          rw [hcur, iterStep_add]; rfl
        have hinv' : ∀ p ∈ (cur, st) :: hist, p.2 = iterStep n full xm_1 xm_2 a_E_1_2 a_eq_1_2 a_lt_2_1 p.1 st0 := by
          intro p hp; cases hp with
          | head => exact hcur
          | tail _ hp => exact hinv p hp
        exact ih (cur + 1) _ ((cur, st) :: hist) hcur' (by omega) hinv' hrun
      | some pre =>
        simp only [hf] at hrun
        split at hrun
        · rename_i hpre_lt
          have hst_pre := findP_spec (fun i => iterStep n full xm_1 xm_2 a_E_1_2 a_eq_1_2 a_lt_2_1 i st0) st hist pre hinv hf
          have hloop : iterStep n full xm_1 xm_2 a_E_1_2 a_eq_1_2 a_lt_2_1 (cur - pre)
              (iterStep n full xm_1 xm_2 a_E_1_2 a_eq_1_2 a_lt_2_1 pre st0) =
              iterStep n full xm_1 xm_2 a_E_1_2 a_eq_1_2 a_lt_2_1 pre st0 := by
            rw [← iterStep_add, show pre + (cur - pre) = cur by omega, ← hcur, hst_pre]
          have hres := lookupP_spec (fun i => iterStep n full xm_1 xm_2 a_E_1_2 a_eq_1_2 a_lt_2_1 i st0)
            hist (pre + (target - pre) % (cur - pre)) res hinv hrun
          rw [hres]
          have hdiv : target = pre + (target - pre) / (cur - pre) * (cur - pre) + (target - pre) % (cur - pre) := by
            have h1 := Nat.div_add_mod (target - pre) (cur - pre)
            rw [Nat.mul_comm] at h1; omega
          conv_rhs => rw [hdiv]
          rw [iterStep_add, iterStep_add, iterStep_add, iterStep_periodic n full xm_1 xm_2 a_E_1_2 a_eq_1_2 a_lt_2_1 (cur - pre) _ hloop _]
        · cases hrun

private def fastAnswerN (fuel n r m : Nat) : Option Bool :=
  let full := 2 ^ (n ^ r) - 1
  let xm_1 := (lowMask n r 1)
  let xm_2 := (lowMask n r 2)
  let a_E_1_2 := (maskOf (n ^ r) fun t => adj m (dig n t 1) (dig n t 2))
  let a_eq_1_2 := (maskOf (n ^ r) fun t => dig n t 1 == dig n t 2)
  let a_lt_2_1 := (maskOf (n ^ r) fun t => decide (dig n t 2 < dig n t 1))
  let target := 120 * n ^ r - 1
  match traceFast n full xm_1 xm_2 a_E_1_2 a_eq_1_2 a_lt_2_1 target fuel 0 (0, 0, 0, 0, 0, 0, 0) [] with
  | some st =>
    some ((stepFast n full xm_1 xm_2 a_E_1_2 a_eq_1_2 a_lt_2_1 st).2 == full)
  | none => none

private theorem fastAnswerN_eq (fuel n r m : Nat) (hn : 0 < n) (b : Bool)
    (h : fastAnswerN fuel n r m = some b) :
    answer n r m rules = b := by
  unfold fastAnswerN at h
  dsimp only at h
  cases ht : traceFast n (2 ^ (n ^ r) - 1) (lowMask n r 1) (lowMask n r 2) (maskOf (n ^ r) fun t => adj m (dig n t 1) (dig n t 2)) (maskOf (n ^ r) fun t => dig n t 1 == dig n t 2) (maskOf (n ^ r) fun t => decide (dig n t 2 < dig n t 1))
      (120 * n ^ r - 1) fuel 0 (0, 0, 0, 0, 0, 0, 0) [] with
  | none => rw [ht] at h; cases h
  | some st =>
    rw [ht] at h; cases h
    have hst := traceFast_sound n (2 ^ (n ^ r) - 1) (lowMask n r 1) (lowMask n r 2) (maskOf (n ^ r) fun t => adj m (dig n t 1) (dig n t 2)) (maskOf (n ^ r) fun t => dig n t 1 == dig n t 2) (maskOf (n ^ r) fun t => decide (dig n t 2 < dig n t 1))
      (120 * n ^ r - 1) fuel 0 (0, 0, 0, 0, 0, 0, 0) (0, 0, 0, 0, 0, 0, 0) st [] rfl (Nat.zero_le _) (by simp) ht
    have hclock : 120 * n ^ r = (120 * n ^ r - 1) + 1 := by
      have : 0 < 120 * n ^ r := Nat.mul_pos (by decide) (Nat.pow_pos hn)
      omega
    have hlen : rules.length = 120 := rfl
    have hproj0 : proj (rules.map fun _ => 0) = (0, 0, 0, 0, 0, 0, 0) := rfl
    unfold answer
    dsimp only
    rw [hlen, hclock, last_iter_succ n r m hn, hproj0, ← hst]

private theorem clause_0 : WellFormed 2 true rules = true := by decide +kernel

private theorem clause_1 : answer 10 2 29701506797642 rules = false :=
  fastAnswerN_eq 56 10 2 29701506797642 (by decide) false (by decide +kernel)

private theorem clause_2 : threeCol 10 29701506797642 = true := by
  unfold threeCol
  apply List.any_eq_true.mpr
  exact ⟨(0x5544), List.mem_range.mpr (by decide +kernel), by decide +kernel⟩

end PEqualNP.Outside.L_lib_7514

theorem PEqualNP.Outside.L_lib_7514 : (
let T : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 120, PEqualNP.UniformTemplate.Rule.prev 79, PEqualNP.UniformTemplate.Rule.prev 83, PEqualNP.UniformTemplate.Rule.prev 86, PEqualNP.UniformTemplate.Rule.prev 93, PEqualNP.UniformTemplate.Rule.prev 96, PEqualNP.UniformTemplate.Rule.prev 99, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.ex 1 5, PEqualNP.UniformTemplate.Rule.or 5 6, PEqualNP.UniformTemplate.Rule.or 14 7, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.ex 1 16, PEqualNP.UniformTemplate.Rule.not 17, PEqualNP.UniformTemplate.Rule.and 8 5, PEqualNP.UniformTemplate.Rule.ex 1 19, PEqualNP.UniformTemplate.Rule.and 10 20, PEqualNP.UniformTemplate.Rule.ex 2 21, PEqualNP.UniformTemplate.Rule.or 5 22, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.ex 1 24, PEqualNP.UniformTemplate.Rule.and 11 18, PEqualNP.UniformTemplate.Rule.and 11 17, PEqualNP.UniformTemplate.Rule.or 12 13, PEqualNP.UniformTemplate.Rule.and 27 28, PEqualNP.UniformTemplate.Rule.and 29 25, PEqualNP.UniformTemplate.Rule.not 25, PEqualNP.UniformTemplate.Rule.and 29 31, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.and 8 33, PEqualNP.UniformTemplate.Rule.ex 1 34, PEqualNP.UniformTemplate.Rule.and 9 35, PEqualNP.UniformTemplate.Rule.ex 2 36, PEqualNP.UniformTemplate.Rule.not 37, PEqualNP.UniformTemplate.Rule.and 33 38, PEqualNP.UniformTemplate.Rule.ex 1 39, PEqualNP.UniformTemplate.Rule.and 27 2, PEqualNP.UniformTemplate.Rule.not 13, PEqualNP.UniformTemplate.Rule.and 42 40, PEqualNP.UniformTemplate.Rule.and 41 43, PEqualNP.UniformTemplate.Rule.and 8 39, PEqualNP.UniformTemplate.Rule.ex 1 45, PEqualNP.UniformTemplate.Rule.and 10 46, PEqualNP.UniformTemplate.Rule.ex 2 47, PEqualNP.UniformTemplate.Rule.not 48, PEqualNP.UniformTemplate.Rule.and 3 49, PEqualNP.UniformTemplate.Rule.or 50 39, PEqualNP.UniformTemplate.Rule.and 8 24, PEqualNP.UniformTemplate.Rule.ex 1 52, PEqualNP.UniformTemplate.Rule.and 9 53, PEqualNP.UniformTemplate.Rule.ex 2 54, PEqualNP.UniformTemplate.Rule.not 55, PEqualNP.UniformTemplate.Rule.and 24 56, PEqualNP.UniformTemplate.Rule.and 8 6, PEqualNP.UniformTemplate.Rule.ex 1 58, PEqualNP.UniformTemplate.Rule.and 10 59, PEqualNP.UniformTemplate.Rule.ex 2 60, PEqualNP.UniformTemplate.Rule.and 16 61, PEqualNP.UniformTemplate.Rule.and 8 7, PEqualNP.UniformTemplate.Rule.ex 1 63, PEqualNP.UniformTemplate.Rule.and 10 64, PEqualNP.UniformTemplate.Rule.ex 2 65, PEqualNP.UniformTemplate.Rule.and 16 66, PEqualNP.UniformTemplate.Rule.or 62 67, PEqualNP.UniformTemplate.Rule.ex 1 68, PEqualNP.UniformTemplate.Rule.not 69, PEqualNP.UniformTemplate.Rule.and 8 16, PEqualNP.UniformTemplate.Rule.ex 1 71, PEqualNP.UniformTemplate.Rule.and 9 72, PEqualNP.UniformTemplate.Rule.ex 2 73, PEqualNP.UniformTemplate.Rule.not 74, PEqualNP.UniformTemplate.Rule.and 16 75, PEqualNP.UniformTemplate.Rule.and 70 76, PEqualNP.UniformTemplate.Rule.or 67 77, PEqualNP.UniformTemplate.Rule.or 2 26, PEqualNP.UniformTemplate.Rule.and 26 12, PEqualNP.UniformTemplate.Rule.and 26 2, PEqualNP.UniformTemplate.Rule.and 80 5, PEqualNP.UniformTemplate.Rule.or 3 82, PEqualNP.UniformTemplate.Rule.and 81 39, PEqualNP.UniformTemplate.Rule.or 82 84, PEqualNP.UniformTemplate.Rule.or 4 85, PEqualNP.UniformTemplate.Rule.or 1 32, PEqualNP.UniformTemplate.Rule.or 87 30, PEqualNP.UniformTemplate.Rule.and 88 5, PEqualNP.UniformTemplate.Rule.and 30 57, PEqualNP.UniformTemplate.Rule.and 44 51, PEqualNP.UniformTemplate.Rule.or 90 91, PEqualNP.UniformTemplate.Rule.or 89 92, PEqualNP.UniformTemplate.Rule.and 87 6, PEqualNP.UniformTemplate.Rule.and 32 78, PEqualNP.UniformTemplate.Rule.or 94 95, PEqualNP.UniformTemplate.Rule.and 87 7, PEqualNP.UniformTemplate.Rule.and 32 62, PEqualNP.UniformTemplate.Rule.or 97 98, PEqualNP.UniformTemplate.Rule.or 93 96, PEqualNP.UniformTemplate.Rule.or 100 99, PEqualNP.UniformTemplate.Rule.not 101, PEqualNP.UniformTemplate.Rule.ex 1 102, PEqualNP.UniformTemplate.Rule.not 103, PEqualNP.UniformTemplate.Rule.and 8 93, PEqualNP.UniformTemplate.Rule.ex 1 105, PEqualNP.UniformTemplate.Rule.and 93 106, PEqualNP.UniformTemplate.Rule.and 8 96, PEqualNP.UniformTemplate.Rule.ex 1 108, PEqualNP.UniformTemplate.Rule.and 96 109, PEqualNP.UniformTemplate.Rule.or 107 110, PEqualNP.UniformTemplate.Rule.and 8 99, PEqualNP.UniformTemplate.Rule.ex 1 112, PEqualNP.UniformTemplate.Rule.and 99 113, PEqualNP.UniformTemplate.Rule.or 111 114, PEqualNP.UniformTemplate.Rule.and 10 115, PEqualNP.UniformTemplate.Rule.ex 1 116, PEqualNP.UniformTemplate.Rule.ex 2 117, PEqualNP.UniformTemplate.Rule.not 118, PEqualNP.UniformTemplate.Rule.and 104 119]
(PEqualNP.UniformTemplate.WellFormed 2 true T = true ∧
  PEqualNP.UniformTemplate.answer 10 2 29701506797642 T = false ∧
  PEqualNP.UniformTemplate.threeCol 10 29701506797642 = true)
) := by
  exact ⟨PEqualNP.Outside.L_lib_7514.clause_0, PEqualNP.Outside.L_lib_7514.clause_1, PEqualNP.Outside.L_lib_7514.clause_2⟩

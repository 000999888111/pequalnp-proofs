import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69740

abbrev U := Fin 5 × Fin 5

def Tm : Nat := 32089251
def ALL : Nat := 33554431
def NTm : Nat := 1465180
def Y1 : Nat := 32482479
def Y2 : Nat := 32108259
def NY1 : Nat := 1071952

def bop (b : Bool) (x y : Nat) : Nat := if b then x &&& y else x ||| y

def rMask (m : Nat) : Nat :=
  (if m &&& 1 != 0 then 31 else 0) |||
  (if m &&& 2 != 0 then 992 else 0) |||
  (if m &&& 4 != 0 then 31744 else 0) |||
  (if m &&& 8 != 0 then 1015808 else 0) |||
  (if m &&& 16 != 0 then 32505856 else 0)

def cMask (m : Nat) : Nat :=
  (if m &&& 1 != 0 then 1082401 else 0) |||
  (if m &&& 2 != 0 then 2164802 else 0) |||
  (if m &&& 4 != 0 then 4329604 else 0) |||
  (if m &&& 8 != 0 then 8659208 else 0) |||
  (if m &&& 16 != 0 then 17318416 else 0)

def rev5 (m : Nat) : Nat :=
  (if m &&& 1 != 0 then 16 else 0) |||
  (if m &&& 2 != 0 then 8 else 0) |||
  (if m &&& 4 != 0 then 4 else 0) |||
  (if m &&& 8 != 0 then 2 else 0) |||
  (if m &&& 16 != 0 then 1 else 0)

def isRowMask (x : Nat) : Bool :=
  let r0 := x &&& 31
  let r1 := (x >>> 5) &&& 31
  let r2 := (x >>> 10) &&& 31
  let r3 := (x >>> 15) &&& 31
  let r4 := (x >>> 20) &&& 31
  x < 33554432 &&
  (r0 == 0 || r0 == 31) && (r1 == 0 || r1 == 31) && (r2 == 0 || r2 == 31) &&
  (r3 == 0 || r3 == 31) && (r4 == 0 || r4 == 31)

def isColMask (x : Nat) : Bool :=
  let r0 := x &&& 31
  x < 33554432 &&
  x == (r0 ||| (r0 <<< 5) ||| (r0 <<< 10) ||| (r0 <<< 15) ||| (r0 <<< 20))

def isBaseB (x : Nat) : Bool := isRowMask x || isColMask x

def baseN : Set Nat :=
  {x | (∃ m < 32, x = rMask m) ∨ (∃ m < 32, x = cMask m)}

def stepN (A : Set Nat) (g : Nat × Nat × Bool) : Set Nat :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = bop g.2.2 g.1 g.2.1}

theorem and_lt32 {a b : Nat} (hb : b < 32) : a &&& b < 32 :=
  Nat.and_lt_two_pow a (show b < 2 ^ 5 by omega)

theorem or_lt32 {a b : Nat} (ha : a < 32) (hb : b < 32) : a ||| b < 32 :=
  Nat.or_lt_two_pow (show a < 2 ^ 5 by omega) (show b < 2 ^ 5 by omega)

theorem rMask_lt (m : Nat) : rMask m < 2 ^ 25 := by
  dsimp only [rMask]
  have h : ∀ a b c d e : Bool,
      ((if a then 31 else 0) ||| (if b then 992 else 0) ||| (if c then 31744 else 0) |||
       (if d then 1015808 else 0) ||| (if e then 32505856 else 0)) < 2 ^ 25 := by decide
  exact h _ _ _ _ _

theorem cMask_lt (m : Nat) : cMask m < 2 ^ 25 := by
  dsimp only [cMask]
  have h : ∀ a b c d e : Bool,
      ((if a then 1082401 else 0) ||| (if b then 2164802 else 0) ||| (if c then 4329604 else 0) |||
       (if d then 8659208 else 0) ||| (if e then 17318416 else 0)) < 2 ^ 25 := by decide
  exact h _ _ _ _ _

theorem baseN_lt {x : Nat} (hx : x ∈ baseN) : x < 2 ^ 25 := by
  rcases hx with ⟨m, _, rfl⟩ | ⟨m, _, rfl⟩
  · exact rMask_lt m
  · exact cMask_lt m

def packBits : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | k + 1, f => packBits k f ||| (if f k then 2 ^ k else 0)

theorem packBits_testBit : ∀ n f i, (packBits n f).testBit i = (decide (i < n) && f i)
  | 0, _, _ => by simp [packBits]
  | k + 1, f, i => by
    simp only [packBits, Nat.testBit_or]
    rw [packBits_testBit k f i]
    by_cases hfk : f k = true
    · simp only [hfk, ↓reduceIte, Nat.testBit_two_pow]
      by_cases hik : i < k
      · have h1 : k ≠ i := by omega
        have h2 : i < k + 1 := by omega
        simp [hik, h1, h2]
      · by_cases heq : i = k
        · subst heq; simp [hfk]
        · have h1 : ¬ (i < k + 1) := by omega
          have h2 : k ≠ i := by omega
          simp [hik, h1, h2]
    · simp only [hfk, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.or_false]
      by_cases hik : i < k
      · have h2 : i < k + 1 := by omega
        simp [hik, h2]
      · by_cases heq : i = k
        · subst heq; simp [hfk]
        · have h1 : ¬ (i < k + 1) := by omega
          simp [hik, h1]

theorem packBits_lt : ∀ n f, packBits n f < 2 ^ n
  | 0, _ => by simp [packBits]
  | k + 1, f => by
    simp only [packBits]
    have h1 := packBits_lt k f
    have h2 : (if f k then 2 ^ k else 0) < 2 ^ (k + 1) := by
      split_ifs <;> [exact Nat.pow_lt_pow_right (by omega) (by omega); exact Nat.pos_of_ne_zero (by positivity)]
    exact Nat.or_lt_two_pow (lt_trans h1 (Nat.pow_lt_pow_right (by omega) (by omega))) h2

open Classical in
noncomputable def enc (s : Set U) : Nat :=
  packBits 25 (fun p => if h : p < 25 then decide ((⟨p / 5, by omega⟩, ⟨p % 5, by omega⟩) ∈ s) else false)

open Classical in
noncomputable def enc5 (a : Set (Fin 5)) : Nat :=
  packBits 5 (fun i => if h : i < 5 then decide (⟨i, h⟩ ∈ a) else false)

theorem enc_lt (s : Set U) : enc s < 2 ^ 25 := packBits_lt 25 _
theorem enc5_lt (a : Set (Fin 5)) : enc5 a < 32 := packBits_lt 5 _

open Classical in
theorem enc_inter (x y : Set U) : enc (x ∩ y) = enc x &&& enc y := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [enc, packBits_testBit, Nat.testBit_and]
  by_cases hi : i < 25
  · simp only [hi, decide_true, Bool.true_and, ↓reduceDIte, Set.mem_inter_iff]
    by_cases hx : (⟨i / 5, by omega⟩, ⟨i % 5, by omega⟩) ∈ x <;>
    by_cases hy : (⟨i / 5, by omega⟩, ⟨i % 5, by omega⟩) ∈ y <;> simp [hx, hy]
  · simp [hi]

open Classical in
theorem enc_union (x y : Set U) : enc (x ∪ y) = enc x ||| enc y := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [enc, packBits_testBit, Nat.testBit_or]
  by_cases hi : i < 25
  · simp only [hi, decide_true, Bool.true_and, ↓reduceDIte, Set.mem_union]
    by_cases hx : (⟨i / 5, by omega⟩, ⟨i % 5, by omega⟩) ∈ x <;>
    by_cases hy : (⟨i / 5, by omega⟩, ⟨i % 5, by omega⟩) ∈ y <;> simp [hx, hy]
  · simp [hi]

theorem enc_T : enc {p : U | Nat.testBit Tm (5 * p.1.val + p.2.val) = true} = Tm := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [enc, packBits_testBit]
  by_cases hi : i < 25
  · have hdiv : 5 * (i / 5) + i % 5 = i := by omega
    simp [hi, hdiv]
  · simp only [hi, decide_false, Bool.false_and]
    symm
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : Tm < 2 ^ 25) (Nat.pow_le_pow_right (by omega) (by omega)))

theorem rMask_testBit (m i : Nat) (hm : m < 32) : (rMask m).testBit i = (decide (i < 25) && m.testBit (i / 5)) := by
  by_cases hi : i < 25
  · have h : ∀ m < 32, ∀ i < 25, (rMask m).testBit i = m.testBit (i / 5) := by decide
    simp [hi, h m hm i hi]
  · simp only [hi, decide_false, Bool.false_and]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (rMask_lt m) (Nat.pow_le_pow_right (by omega) (by omega)))

theorem cMask_testBit (m i : Nat) (hm : m < 32) : (cMask m).testBit i = (decide (i < 25) && m.testBit (i % 5)) := by
  by_cases hi : i < 25
  · have h : ∀ m < 32, ∀ i < 25, (cMask m).testBit i = m.testBit (i % 5) := by decide
    simp [hi, h m hm i hi]
  · simp only [hi, decide_false, Bool.false_and]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (cMask_lt m) (Nat.pow_le_pow_right (by omega) (by omega)))

theorem enc_row (a : Set (Fin 5)) : enc {p : U | p.1 ∈ a} = rMask (enc5 a) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [rMask_testBit _ i (enc5_lt a)]
  simp only [enc, enc5, packBits_testBit]
  by_cases hi : i < 25
  · have hdiv : i / 5 < 5 := by omega
    simp [hi, hdiv]
  · simp [hi]

theorem enc_col (a : Set (Fin 5)) : enc {p : U | p.2 ∈ a} = cMask (enc5 a) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [cMask_testBit _ i (enc5_lt a)]
  simp only [enc, enc5, packBits_testBit]
  by_cases hi : i < 25
  · have hmod : i % 5 < 5 := by omega
    simp [hi, hmod]
  · simp [hi]

theorem base_enc (t : Set U) (ht : (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})) :
    enc t ∈ baseN := by
  rcases ht with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact Or.inl ⟨enc5 a, enc5_lt a, enc_row a⟩
  · exact Or.inr ⟨enc5 a, enc5_lt a, enc_col a⟩

theorem foldl_enc : ∀ (gs : List (Set U × Set U × Bool)) (A : Set (Set U)) (AN : Set Nat),
    (∀ s ∈ A, enc s ∈ AN) →
    ∀ s ∈ gs.foldl (fun (A : Set (Set U)) (g : Set U × Set U × Bool) =>
      A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}) A,
    enc s ∈ (gs.map (fun g => (enc g.1, enc g.2.1, g.2.2))).foldl stepN AN
  | [], A, AN, hA, s, hs => hA s hs
  | g :: gs, A, AN, hA, s, hs => by
    simp only [List.foldl_cons, List.map_cons] at hs ⊢
    refine foldl_enc gs _ _ (fun x hx => ?_) s hs
    rcases hx with hx | ⟨h1, h2, rfl⟩
    · exact Or.inl (hA x hx)
    · right
      refine ⟨hA g.1 h1, hA g.2.1 h2, ?_⟩
      cases g.2.2 <;> simp [bop, enc_inter, enc_union]

def pack5 (b0 b1 b2 b3 b4 : Bool) : Nat :=
  (if b0 then 1 else 0) ||| (if b1 then 2 else 0) ||| (if b2 then 4 else 0) |||
  (if b3 then 8 else 0) ||| (if b4 then 16 else 0)

theorem pack5_lt (b0 b1 b2 b3 b4 : Bool) : pack5 b0 b1 b2 b3 b4 < 32 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

theorem pack5_testBit (b0 b1 b2 b3 b4 : Bool) (j : Nat) (hj : j < 5) :
    (pack5 b0 b1 b2 b3 b4).testBit j =
      match j with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> interval_cases j <;> rfl

theorem isBaseB_iff (x : Nat) : isBaseB x = true ↔ x ∈ baseN := by
  constructor
  · intro h
    simp only [isBaseB, Bool.or_eq_true] at h
    rcases h with hr | hc
    · left
      let m := pack5 (x &&& 31 == 31) ((x >>> 5) &&& 31 == 31) ((x >>> 10) &&& 31 == 31)
                     ((x >>> 15) &&& 31 == 31) ((x >>> 20) &&& 31 == 31)
      have hm : m < 32 := pack5_lt _ _ _ _ _
      refine ⟨m, hm, ?_⟩
      simp only [isRowMask, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
      obtain ⟨⟨⟨⟨⟨hlt, hr0⟩, hr1⟩, hr2⟩, hr3⟩, hr4⟩ := hr
      have hrow_bit : ∀ k c, k < 5 → c < 5 →
          ((x >>> (5 * k)) &&& 31 = 0 ∨ (x >>> (5 * k)) &&& 31 = 31) →
          x.testBit (5 * k + c) = ((x >>> (5 * k)) &&& 31 == 31) := by
        intro k c _ hc hk
        have h0 : ((x >>> (5 * k)) &&& 31).testBit c = x.testBit (5 * k + c) := by
          rw [Nat.testBit_and, Nat.testBit_shiftRight]
          have : (31 : Nat).testBit c = true := by interval_cases c <;> decide
          simp [this]
        rw [← h0]
        rcases hk with h0' | h31'
        · rw [h0']; simp
        · rw [h31']; simp [(by interval_cases c <;> decide : (31 : Nat).testBit c = true)]
      apply Nat.eq_of_testBit_eq; intro i
      rw [rMask_testBit m i hm]
      by_cases hi : i < 25
      · simp only [hi, decide_true, Bool.true_and]
        dsimp only [m]
        have hc5 : i % 5 < 5 := by omega
        have hr_cases : i / 5 = 0 ∨ i / 5 = 1 ∨ i / 5 = 2 ∨ i / 5 = 3 ∨ i / 5 = 4 := by omega
        rcases hr_cases with hr | hr | hr | hr | hr
        · rw [hr, pack5_testBit _ _ _ _ _ 0 (by omega)]
          have hi' : i = 5 * 0 + i % 5 := by omega
          rw [hi']; exact (by simpa using hrow_bit 0 (i % 5) (by omega) hc5 (by simpa using hr0))
        · rw [hr, pack5_testBit _ _ _ _ _ 1 (by omega)]
          have hi' : i = 5 * 1 + i % 5 := by omega
          rw [hi']; exact hrow_bit 1 (i % 5) (by omega) hc5 hr1
        · rw [hr, pack5_testBit _ _ _ _ _ 2 (by omega)]
          have hi' : i = 5 * 2 + i % 5 := by omega
          rw [hi']; exact hrow_bit 2 (i % 5) (by omega) hc5 hr2
        · rw [hr, pack5_testBit _ _ _ _ _ 3 (by omega)]
          have hi' : i = 5 * 3 + i % 5 := by omega
          rw [hi']; exact hrow_bit 3 (i % 5) (by omega) hc5 hr3
        · rw [hr, pack5_testBit _ _ _ _ _ 4 (by omega)]
          have hi' : i = 5 * 4 + i % 5 := by omega
          rw [hi']; exact hrow_bit 4 (i % 5) (by omega) hc5 hr4
      · simp only [hi, decide_false, Bool.false_and]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show x < 2 ^ 25 by omega) (Nat.pow_le_pow_right (by omega) (by omega)))
    · right
      simp only [isColMask, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨_, heq⟩ := hc
      have hlt32 : x &&& 31 < 32 := and_lt32 (by omega)
      refine ⟨x &&& 31, hlt32, ?_⟩
      have hcm : ∀ m < 32, cMask m = (m ||| (m <<< 5) ||| (m <<< 10) ||| (m <<< 15) ||| (m <<< 20)) := by decide
      rw [hcm (x &&& 31) hlt32]
      exact heq
  · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
    · exact (by decide : ∀ m < 32, isBaseB (rMask m) = true) m hm
    · exact (by decide : ∀ m < 32, isBaseB (cMask m) = true) m hm

def dualM (x : Nat) : Nat :=
  packBits 25 (fun p => x.testBit (5 * (4 - p % 5) + (4 - p / 5)))

theorem dualM_lt (x : Nat) : dualM x < 2 ^ 25 := packBits_lt 25 _

theorem dualM_testBit (x i : Nat) :
    (dualM x).testBit i = (decide (i < 25) && x.testBit (5 * (4 - i % 5) + (4 - i / 5))) :=
  packBits_testBit 25 _ i

theorem dualM_and (x y : Nat) : dualM (x &&& y) = dualM x &&& dualM y := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [dualM_testBit, Nat.testBit_and]
  by_cases hi : i < 25 <;> simp [hi]

theorem dualM_or (x y : Nat) : dualM (x ||| y) = dualM x ||| dualM y := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [dualM_testBit, Nat.testBit_or]
  by_cases hi : i < 25 <;> simp [hi]

theorem dualM_bop (b : Bool) (x y : Nat) : dualM (bop b x y) = bop b (dualM x) (dualM y) := by
  cases b <;> simp [bop, dualM_and, dualM_or]

theorem dualM_dualM (x : Nat) (hx : x < 2 ^ 25) : dualM (dualM x) = x := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [dualM_testBit]
  by_cases hi : i < 25
  · simp only [hi, decide_true, Bool.true_and]
    rw [dualM_testBit]
    have hidx : 5 * (4 - i % 5) + (4 - i / 5) < 25 := by omega
    have hinv : 5 * (4 - (5 * (4 - i % 5) + (4 - i / 5)) % 5) + (4 - (5 * (4 - i % 5) + (4 - i / 5)) / 5) = i := by omega
    simp only [hidx, decide_true, Bool.true_and, hinv]
  · simp only [hi, decide_false, Bool.false_and]
    symm
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))

theorem dualM_rMask (m : Nat) (hm : m < 32) : dualM (rMask m) = cMask (rev5 m) :=
  (by decide +kernel : ∀ m < 32, dualM (rMask m) = cMask (rev5 m)) m hm

theorem dualM_cMask (m : Nat) (hm : m < 32) : dualM (cMask m) = rMask (rev5 m) :=
  (by decide +kernel : ∀ m < 32, dualM (cMask m) = rMask (rev5 m)) m hm

theorem rev5_lt (m : Nat) : rev5 m < 32 := by
  dsimp only [rev5]
  have : ∀ a b c d e : Bool,
      ((if a then 16 else 0) ||| (if b then 8 else 0) ||| (if c then 4 else 0) |||
       (if d then 2 else 0) ||| (if e then 1 else 0)) < 32 := by decide
  exact this _ _ _ _ _

theorem rev5_rev5 (m : Nat) (hm : m < 32) : rev5 (rev5 m) = m :=
  (by decide : ∀ m < 32, rev5 (rev5 m) = m) m hm

theorem dualM_baseN {x : Nat} (hx : x ∈ baseN) : dualM x ∈ baseN := by
  rcases hx with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
  · exact Or.inr ⟨rev5 m, rev5_lt m, dualM_rMask m hm⟩
  · exact Or.inl ⟨rev5 m, rev5_lt m, dualM_cMask m hm⟩

theorem dualM_Tm : dualM Tm = Tm := by decide +kernel
theorem dualM_Y1 : dualM Y1 = Y2 := by decide +kernel
theorem dualM_Y2 : dualM Y2 = Y1 := by decide +kernel

def SepN (S : Set Nat) (M : Nat) : Prop :=
  ∀ p < 25, ∀ q < 25, M.testBit p = true → M.testBit q = false →
    ∃ w ∈ S, w.testBit p = true ∧ w.testBit q = false

theorem bop_sep (b : Bool) (x y : Nat) (p q : Nat)
    (hp : (bop b x y).testBit p = true) (hq : (bop b x y).testBit q = false) :
    (x.testBit p = true ∧ x.testBit q = false) ∨ (y.testBit p = true ∧ y.testBit q = false) := by
  cases b <;> simp only [bop, ↓reduceIte, Bool.false_eq_true, Nat.testBit_and, Nat.testBit_or,
    Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hq
  · rcases hp with hx | hy
    · exact Or.inl ⟨hx, hq.1⟩
    · exact Or.inr ⟨hy, hq.2⟩
  · rcases hq with hx | hy
    · exact Or.inl ⟨hp.1, hx⟩
    · exact Or.inr ⟨hp.2, hy⟩

def cov5 (m : Nat) : Nat :=
  packBits 25 (fun p => m.testBit (p / 5) && !m.testBit (p % 5))

def rowGraph (M : Nat) : Nat :=
  let r0 := M &&& 31
  let r1 := (M >>> 5) &&& 31
  let r2 := (M >>> 10) &&& 31
  let r3 := (M >>> 15) &&& 31
  let r4 := (M >>> 20) &&& 31
  let rb (ri : Nat) : Nat :=
    pack5 (ri &&& (31 ^^^ r0) != 0) (ri &&& (31 ^^^ r1) != 0) (ri &&& (31 ^^^ r2) != 0)
          (ri &&& (31 ^^^ r3) != 0) (ri &&& (31 ^^^ r4) != 0)
  rb r0 ||| (rb r1 <<< 5) ||| (rb r2 <<< 10) ||| (rb r3 <<< 15) ||| (rb r4 <<< 20)

def colGraph (M : Nat) : Nat :=
  let c0 := M &&& 1082401
  let c1 := (M >>> 1) &&& 1082401
  let c2 := (M >>> 2) &&& 1082401
  let c3 := (M >>> 3) &&& 1082401
  let c4 := (M >>> 4) &&& 1082401
  let cb (ci : Nat) : Nat :=
    pack5 (ci &&& (1082401 ^^^ c0) != 0) (ci &&& (1082401 ^^^ c1) != 0) (ci &&& (1082401 ^^^ c2) != 0)
          (ci &&& (1082401 ^^^ c3) != 0) (ci &&& (1082401 ^^^ c4) != 0)
  cb c0 ||| (cb c1 <<< 5) ||| (cb c2 <<< 10) ||| (cb c3 <<< 15) ||| (cb c4 <<< 20)

theorem testBit_5block (a0 a1 a2 a3 a4 : Nat)
    (h0 : a0 < 32) (h1 : a1 < 32) (h2 : a2 < 32) (h3 : a3 < 32) (h4 : a4 < 32)
    (i j : Nat) (hi : i < 5) (hj : j < 5) :
    (a0 ||| (a1 <<< 5) ||| (a2 <<< 10) ||| (a3 <<< 15) ||| (a4 <<< 20)).testBit (5 * i + j) =
      (match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => a4).testBit j := by
  have hb : ∀ x k p, x < 32 → (x <<< (5 * k)).testBit p = (decide (5 * k ≤ p ∧ p < 5 * k + 5) && x.testBit (p - 5 * k)) := by
    intro x k p hx
    rw [Nat.testBit_shiftLeft]
    by_cases hge : 5 * k ≤ p
    · by_cases hlt : p < 5 * k + 5
      · simp [hge, hlt]
      · simp only [hge, hlt, and_false, decide_false, Bool.false_and, decide_true, Bool.true_and]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show x < 2 ^ 5 by omega) (Nat.pow_le_pow_right (by omega) (by omega)))
    · simp [hge]
  simp only [Nat.testBit_or]
  have h0' : a0.testBit (5 * i + j) = (decide (i = 0) && a0.testBit j) := by
    by_cases h : i = 0
    · subst h; simp
    · simp only [h, decide_false, Bool.false_and]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show a0 < 2 ^ 5 by omega) (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [h0', hb a1 1 _ h1, hb a2 2 _ h2, hb a3 3 _ h3, hb a4 4 _ h4]
  interval_cases i <;> interval_cases j <;> simp

theorem rowGraph_testBit_imp (M i j : Nat) (hi : i < 5) (hj : j < 5)
    (h : (rowGraph M).testBit (5 * i + j) = true) :
    ∃ c < 5, M.testBit (5 * i + c) = true ∧ M.testBit (5 * j + c) = false := by
  unfold rowGraph at h
  dsimp only at h
  rw [testBit_5block _ _ _ _ _ (pack5_lt _ _ _ _ _) (pack5_lt _ _ _ _ _) (pack5_lt _ _ _ _ _)
      (pack5_lt _ _ _ _ _) (pack5_lt _ _ _ _ _) i j hi hj] at h
  have hex : ∀ rA rB : Nat, ((M >>> (5 * rA)) &&& 31) &&& (31 ^^^ ((M >>> (5 * rB)) &&& 31)) ≠ 0 →
      ∃ c < 5, M.testBit (5 * rA + c) = true ∧ M.testBit (5 * rB + c) = false := by
    intro rA rB hne
    by_contra hno
    push Not at hno
    apply hne
    apply Nat.eq_of_testBit_eq; intro c
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.zero_testBit]
    by_cases hc : c < 5
    · have h31 : (31 : Nat).testBit c = true := by interval_cases c <;> decide
      simp only [h31, Bool.and_true, Bool.true_bne]
      cases hA : M.testBit (5 * rA + c) with
      | false => simp
      | true => simp [Bool.eq_true_of_not_eq_false (hno c hc hA)]
    · have h31 : (31 : Nat).testBit c = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 31 < 2 ^ 5) (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [h31]
  interval_cases i <;> simp only at h <;> rw [pack5_testBit _ _ _ _ _ j hj] at h <;> interval_cases j <;>
    simp only [bne_iff_ne, ne_eq] at h <;> exact hex _ _ (by simpa using h)

theorem colGraph_testBit_imp (M i j : Nat) (hi : i < 5) (hj : j < 5)
    (h : (colGraph M).testBit (5 * i + j) = true) :
    ∃ r < 5, M.testBit (5 * r + i) = true ∧ M.testBit (5 * r + j) = false := by
  unfold colGraph at h
  dsimp only at h
  rw [testBit_5block _ _ _ _ _ (pack5_lt _ _ _ _ _) (pack5_lt _ _ _ _ _) (pack5_lt _ _ _ _ _)
      (pack5_lt _ _ _ _ _) (pack5_lt _ _ _ _ _) i j hi hj] at h
  have hex : ∀ cA cB : Nat, ((M >>> cA) &&& 1082401) &&& (1082401 ^^^ ((M >>> cB) &&& 1082401)) ≠ 0 →
      ∃ r < 5, M.testBit (5 * r + cA) = true ∧ M.testBit (5 * r + cB) = false := by
    intro cA cB hne
    by_contra hno
    push Not at hno
    apply hne
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.zero_testBit]
    by_cases hk : (1082401 : Nat).testBit k = true
    · have hk5 : k = 0 ∨ k = 5 ∨ k = 10 ∨ k = 15 ∨ k = 20 := by
        by_cases hlt : k < 25
        · exact (by decide : ∀ k < 25, (1082401 : Nat).testBit k = true → k = 0 ∨ k = 5 ∨ k = 10 ∨ k = 15 ∨ k = 20) k hlt hk
        · have hf : (1082401 : Nat).testBit k = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1082401 < 2 ^ 25) (Nat.pow_le_pow_right (by omega) (by omega)))
          rw [hf] at hk; exact absurd hk (by decide)
      simp only [hk, Bool.and_true, Bool.true_bne]
      rcases hk5 with rfl | rfl | rfl | rfl | rfl
      · cases hA : M.testBit (cA + 0) with
        | false => simp
        | true =>
          have hB : M.testBit cB = true := by
            simpa using Bool.eq_true_of_not_eq_false (hno 0 (by omega) (by simpa using hA))
          simp [hB]
      · cases hA : M.testBit (cA + 5) with
        | false => simp
        | true =>
          have hB : M.testBit (cB + 5) = true := by
            have := Bool.eq_true_of_not_eq_false (hno 1 (by omega) (by simpa [Nat.add_comm] using hA))
            simpa [Nat.add_comm] using this
          simp [hB]
      · cases hA : M.testBit (cA + 10) with
        | false => simp
        | true =>
          have hB : M.testBit (cB + 10) = true := by
            have := Bool.eq_true_of_not_eq_false (hno 2 (by omega) (by simpa [Nat.add_comm] using hA))
            simpa [Nat.add_comm] using this
          simp [hB]
      · cases hA : M.testBit (cA + 15) with
        | false => simp
        | true =>
          have hB : M.testBit (cB + 15) = true := by
            have := Bool.eq_true_of_not_eq_false (hno 3 (by omega) (by simpa [Nat.add_comm] using hA))
            simpa [Nat.add_comm] using this
          simp [hB]
      · cases hA : M.testBit (cA + 20) with
        | false => simp
        | true =>
          have hB : M.testBit (cB + 20) = true := by
            have := Bool.eq_true_of_not_eq_false (hno 4 (by omega) (by simpa [Nat.add_comm] using hA))
            simpa [Nat.add_comm] using this
          simp [hB]
    · simp [hk]
  interval_cases i <;> simp only at h <;> rw [pack5_testBit _ _ _ _ _ j hj] at h <;> interval_cases j <;>
    simp only [bne_iff_ne, ne_eq] at h <;> exact hex _ _ (by simpa using h)

def cov5Pairs : List (Nat × Nat) := [(1, 30), (2, 928), (3, 924), (4, 27648), (5, 26650), (6, 26400), (7, 25368), (8, 753664), (9, 720918), (10, 688800), (11, 656020), (12, 642048), (13, 608274), (14, 575008), (15, 541200), (16, 15728640), (17, 14680078), (18, 13631904), (19, 12583308), (20, 11545600), (21, 10496010), (22, 9446688), (23, 8397064), (24, 7569408), (25, 6488070), (26, 5406880), (27, 4325508), (28, 3247104), (29, 2164738), (30, 1082400)]
def cov5List : List Nat := 0 :: cov5Pairs.map Prod.snd

theorem cov5Pairs_ok : cov5Pairs = (List.range 30).map (fun i => (i + 1, cov5 (i + 1))) := by decide +kernel
theorem cov5List_ok : cov5List = (List.range 31).map cov5 := by decide +kernel

def no2Sets (g : Nat) : Bool :=
  let rec loopA : List Nat → Bool
    | [] => true
    | a :: rest =>
      if (a &&& g) == g then false
      else if rest.any (fun b => ((a ||| b) &&& g) == g) then false
      else loopA rest
  loopA cov5List

def no3Sets (g : Nat) : Bool :=
  let rec loopA : List Nat → Bool
    | [] => true
    | a :: restA =>
      let rec loopB : List Nat → Bool
        | [] => true
        | b :: restB =>
          let ab := a ||| b
          if (ab &&& g) == g then false
          else if restB.any (fun c => ((ab ||| c) &&& g) == g) then false
          else loopB restB
      if (a &&& g) == g then false
      else if !loopB restA then false
      else loopA restA
  loopA cov5List

def minG4 : List Nat := [782238, 782262, 1830590, 1830718, 6016694, 8112822, 8113814, 10088250, 12185394, 13331358, 13660094, 13821884, 14282174, 14329788, 14346164, 14386110, 14405054, 14413728, 15855038, 15904702, 15968190, 15969702, 15986592, 16379824, 16445360, 16475070, 16476086, 16477982, 16478006, 16483254, 16485822, 16501662, 16509598, 16509974]
def minG3 : List Nat := [28574, 748062, 749494, 754590, 754614, 781334, 782236, 782240, 1109818, 1633850, 1691186, 1698874, 1763260, 1803958, 1820214, 1821750, 3271738, 3788306, 3902518, 4934294, 5408700, 5932724, 5948084, 7029398, 7031318, 7571590, 7595838, 7597984, 8110614, 8110740, 8112658, 8113840, 9005850, 9480124, 9496376, 10020656, 11644194, 12086814, 12087064, 12087088, 12119600, 12185104, 12234430, 12283414, 12610462, 12723100, 13199774, 13304734, 13322654, 13632446, 13659582, 13660064, 13666236, 13673900, 13692346, 13796780, 13804964, 14181304, 14182320, 14206896, 14273982, 14336944, 14369718, 14385598, 14386080, 14386614, 14413216, 14772638, 14887310, 15403422, 15426334, 15427614, 15740334, 15756318, 15773088, 15789114, 15830446, 15933870, 15934886, 15936782, 15936806, 15958438, 15958944, 15969286, 15985664, 16371612, 16444090, 16450486, 16475958, 16477206, 16482326]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minG3_ok : minG3.all no2Sets = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minG4_ok : minG4.all no3Sets = true := by decide +kernel

theorem cov5_testBit (m i j : Nat) (hi : i < 5) (hj : j < 5) :
    (cov5 m).testBit (5 * i + j) = (m.testBit i && !m.testBit j) := by
  simp only [cov5, packBits_testBit]
  have hlt : 5 * i + j < 25 := by omega
  have hdiv : (5 * i + j) / 5 = i := by omega
  have hmod : (5 * i + j) % 5 = j := by omega
  simp [hlt, hdiv, hmod]

theorem cov5_31 : cov5 31 = cov5 0 := by decide

theorem mem_cov5List {a : Nat} (ha : a < 32) : cov5 a ∈ cov5List := by
  rw [cov5List_ok]
  by_cases h31 : a = 31
  · subst h31; rw [cov5_31]; exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩
  · exact List.mem_map.mpr ⟨a, List.mem_range.mpr (by omega), rfl⟩

theorem no2Sets_sound (g : Nat) (hg : no2Sets g = true) (a b : Nat) (ha : a < 32) (hb : b < 32) :
    ((cov5 a ||| cov5 b) &&& g) ≠ g := by
  have hsub : ∀ (L : List Nat), no2Sets.loopA g L = true →
      ∀ x ∈ L, (x &&& g) ≠ g ∧ ∀ y ∈ L, ((x ||| y) &&& g) ≠ g := by
    intro L
    induction L with
    | nil => intro _ _ hx; simp at hx
    | cons u rest ih =>
      intro hL
      simp only [no2Sets.loopA] at hL
      split_ifs at hL with h1 h2
      have hrest := ih hL
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · refine ⟨by simpa using h1, fun y hy => ?_⟩
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · rw [Nat.or_self]; simpa using h1
        · simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and] at h2
          exact h2 y hy
      · refine ⟨(hrest x hx).1, fun y hy => ?_⟩
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · rw [Nat.or_comm]
          simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and] at h2
          exact h2 x hx
        · exact (hrest x hx).2 y hy
  have hall := hsub cov5List hg
  exact (hall (cov5 a) (mem_cov5List ha)).2 (cov5 b) (mem_cov5List hb)

theorem no3Sets_sound (g : Nat) (hg : no3Sets g = true) (a b c : Nat) (ha : a < 32) (hb : b < 32) (hc : c < 32) :
    ((cov5 a ||| cov5 b ||| cov5 c) &&& g) ≠ g := by
  have hB : ∀ (u : Nat) (L : List Nat), no3Sets.loopA.loopB g u L = true →
      ∀ y ∈ L, ((u ||| y) &&& g) ≠ g ∧ ∀ z ∈ L, ((u ||| y ||| z) &&& g) ≠ g := by
    intro u L
    induction L with
    | nil => intro _ _ hy; simp at hy
    | cons v rest ih =>
      intro hL
      simp only [no3Sets.loopA.loopB] at hL
      split_ifs at hL with h1 h2
      have hrest := ih hL
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · refine ⟨by simpa using h1, fun z hz => ?_⟩
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · rw [Nat.or_assoc, Nat.or_self]; simpa using h1
        · simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and] at h2
          exact h2 z hz
      · refine ⟨(hrest y hy).1, fun z hz => ?_⟩
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · have hcomm : ∀ a b c : Nat, a ||| b ||| c = a ||| c ||| b := fun a b c => by rw [Nat.or_assoc, Nat.or_comm b c, ← Nat.or_assoc]
          rw [hcomm]
          simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and] at h2
          exact h2 y hy
        · exact (hrest y hy).2 z hz
  have hA : ∀ (L : List Nat), no3Sets.loopA g L = true →
      ∀ x ∈ L, (x &&& g) ≠ g ∧ ∀ y ∈ L, ((x ||| y) &&& g) ≠ g ∧ ∀ z ∈ L, ((x ||| y ||| z) &&& g) ≠ g := by
    intro L
    induction L with
    | nil => intro _ _ hx; simp at hx
    | cons u rest ih =>
      intro hL
      simp only [no3Sets.loopA] at hL
      split_ifs at hL with h1 h2
      have h2' : no3Sets.loopA.loopB g u rest = true := by simpa using h2
      have hbu := hB u rest h2'
      have hrest := ih hL
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · refine ⟨by simpa using h1, fun y hy => ?_⟩
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · refine ⟨by rw [Nat.or_self]; simpa using h1, fun z hz => ?_⟩
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hz
          · rw [Nat.or_self, Nat.or_self]; simpa using h1
          · rw [Nat.or_self]; exact (hbu z hz).1
        · refine ⟨(hbu y hy).1, fun z hz => ?_⟩
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hz
          · have h1' : ∀ a b : Nat, a ||| b ||| a = a ||| b := fun a b => by rw [Nat.or_comm (a ||| b) a, ← Nat.or_assoc, Nat.or_self]
            rw [h1']; exact (hbu y hy).1
          · exact (hbu y hy).2 z hz
      · refine ⟨(hrest x hx).1, fun y hy => ?_⟩
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · refine ⟨by rw [Nat.or_comm]; exact (hbu x hx).1, fun z hz => ?_⟩
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hz
          · have h1' : ∀ a b : Nat, a ||| b ||| b = b ||| a := fun a b => by rw [Nat.or_assoc, Nat.or_self, Nat.or_comm]
            rw [h1']; exact (hbu x hx).1
          · rw [Nat.or_comm x _]; exact (hbu x hx).2 z hz
        · refine ⟨((hrest x hx).2 y hy).1, fun z hz => ?_⟩
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hz
          · have h1' : ∀ a b c : Nat, a ||| b ||| c = c ||| a ||| b := fun a b c => by rw [Nat.or_comm (a ||| b) c, ← Nat.or_assoc]
            rw [h1']; exact (hbu x hx).2 y hy
          · exact ((hrest x hx).2 y hy).2 z hz
  have hall := hA cov5List hg
  exact ((hall (cov5 a) (mem_cov5List ha)).2 (cov5 b) (mem_cov5List hb)).2 (cov5 c) (mem_cov5List hc)

def isNonTrivRow (x : Nat) : Bool := isRowMask x && x != 0 && x != ALL
def isNonTrivCol (x : Nat) : Bool := isColMask x && x != 0 && x != ALL

theorem nonTriv_disjoint (x : Nat) : !(isNonTrivRow x && isNonTrivCol x) = true := by
  by_cases hr : isRowMask x = true
  · by_cases hc : isColMask x = true
    · have hrb : x ∈ baseN := (isBaseB_iff x).mp (by simp [isBaseB, hr])
      have hcb : ∀ a < 32, ∀ b < 32, rMask a = cMask b → rMask a = 0 ∨ rMask a = ALL := by decide
      have hr_ex : ∃ a < 32, x = rMask a := by
        have h : ∀ m < 32, isRowMask (cMask m) = true → m = 0 ∨ m = 31 := by decide
        rcases hrb with ha | ⟨b, hb, rfl⟩
        · exact ha
        · rcases h b hb hr with rfl | rfl
          · exact ⟨0, by omega, by decide⟩
          · exact ⟨31, by omega, by decide⟩
      have hc_ex : ∃ b < 32, x = cMask b := by
        have h : ∀ m < 32, isColMask (rMask m) = true → m = 0 ∨ m = 31 := by decide
        rcases hrb with ⟨a, ha, rfl⟩ | hb
        · rcases h a ha hc with rfl | rfl
          · exact ⟨0, by omega, by decide⟩
          · exact ⟨31, by omega, by decide⟩
        · exact hb
      obtain ⟨a, ha, rfl⟩ := hr_ex
      obtain ⟨b, hb, heq⟩ := hc_ex
      rcases hcb a ha b hb heq with h0 | h0 <;> simp [isNonTrivRow, isNonTrivCol, h0]
    · simp [isNonTrivCol, hc]
  · simp [isNonTrivRow, hr]

theorem filter_disjoint_len (p q : Nat → Bool) (hdisj : ∀ x, !(p x && q x) = true) :
    ∀ l : List Nat, (l.filter p).length + (l.filter q).length ≤ l.length
  | [] => by simp
  | x :: xs => by
    have ih := filter_disjoint_len p q hdisj xs
    have hd := hdisj x
    cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

theorem rowMask_of_nonTriv {x : Nat} (h : isNonTrivRow x = true) : ∃ m, 1 ≤ m ∧ m ≤ 30 ∧ x = rMask m := by
  simp only [isNonTrivRow, Bool.and_eq_true, bne_iff_ne] at h
  have hb : x ∈ baseN := (isBaseB_iff x).mp (by simp [isBaseB, h.1.1])
  have hc : ∀ m < 32, isRowMask (cMask m) = true → cMask m = 0 ∨ cMask m = ALL := by decide
  rcases hb with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
  · have h0 : m ≠ 0 := fun e => by subst e; exact h.1.2 (by decide)
    have h31 : m ≠ 31 := fun e => by subst e; exact h.2 (by decide)
    exact ⟨m, by omega, by omega, rfl⟩
  · rcases hc m hm h.1.1 with e | e
    · exact absurd e h.1.2
    · exact absurd e h.2

theorem colMask_of_nonTriv {x : Nat} (h : isNonTrivCol x = true) : ∃ m, 1 ≤ m ∧ m ≤ 30 ∧ x = cMask m := by
  simp only [isNonTrivCol, Bool.and_eq_true, bne_iff_ne] at h
  have hb : x ∈ baseN := (isBaseB_iff x).mp (by simp [isBaseB, h.1.1])
  have hr : ∀ m < 32, isColMask (rMask m) = true → rMask m = 0 ∨ rMask m = ALL := by decide
  rcases hb with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
  · rcases hr m hm h.1.1 with e | e
    · exact absurd e h.1.2
    · exact absurd e h.2
  · have h0 : m ≠ 0 := fun e => by subst e; exact h.1.2 (by decide)
    have h31 : m ≠ 31 := fun e => by subst e; exact h.2 (by decide)
    exact ⟨m, by omega, by omega, rfl⟩

theorem list_row_cover {s : List Nat} {M : Nat} (hbase : ∀ x ∈ s, x ∈ baseN) (hsep : SepN {x | x ∈ s} M) :
    ∀ i < 5, ∀ j < 5, (rowGraph M).testBit (5 * i + j) = true →
      ∃ x ∈ s.filter isNonTrivRow, ∃ m < 32, x = rMask m ∧ (cov5 m).testBit (5 * i + j) = true := by
  intro i hi j hj hbit
  obtain ⟨c, hc, h1, h2⟩ := rowGraph_testBit_imp M i j hi hj hbit
  obtain ⟨w, hw, hw1, hw2⟩ := hsep (5 * i + c) (by omega) (5 * j + c) (by omega) h1 h2
  rcases hbase w hw with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
  · have htb1 := rMask_testBit m (5 * i + c) hm
    have htb2 := rMask_testBit m (5 * j + c) hm
    have hdi : (5 * i + c) / 5 = i := by omega
    have hdj : (5 * j + c) / 5 = j := by omega
    have hlt1 : 5 * i + c < 25 := by omega
    have hlt2 : 5 * j + c < 25 := by omega
    rw [htb1] at hw1; rw [htb2] at hw2
    simp only [hlt1, hlt2, decide_true, Bool.true_and, hdi, hdj] at hw1 hw2
    have hne0 : rMask m ≠ 0 := fun e => by
      have := congrArg (fun z => z.testBit (5 * i + c)) e
      rw [htb1] at this; simp [hlt1, hdi, hw1] at this
    have hneA : rMask m ≠ ALL := fun e => by
      have hA : ALL.testBit (5 * j + c) = true := (by decide : ∀ p < 25, ALL.testBit p = true) (5 * j + c) hlt2
      have := congrArg (fun z => z.testBit (5 * j + c)) e
      rw [htb2, hA] at this; simp [hlt2, hdj, hw2] at this
    have hisr : isRowMask (rMask m) = true := (by decide : ∀ m < 32, isRowMask (rMask m) = true) m hm
    refine ⟨rMask m, List.mem_filter.mpr ⟨hw, by simp [isNonTrivRow, hisr, hne0, hneA]⟩, m, hm, rfl, ?_⟩
    rw [cov5_testBit m i j hi hj, hw1, hw2]; rfl
  · rw [cMask_testBit m (5 * i + c) hm] at hw1
    rw [cMask_testBit m (5 * j + c) hm] at hw2
    have hmi : (5 * i + c) % 5 = c := by omega
    have hmj : (5 * j + c) % 5 = c := by omega
    have hlt1 : 5 * i + c < 25 := by omega
    have hlt2 : 5 * j + c < 25 := by omega
    simp only [hlt1, hlt2, decide_true, Bool.true_and, hmi, hmj] at hw1 hw2
    rw [hw1] at hw2; exact absurd hw2 (by decide)

theorem list_col_cover {s : List Nat} {M : Nat} (hbase : ∀ x ∈ s, x ∈ baseN) (hsep : SepN {x | x ∈ s} M) :
    ∀ i < 5, ∀ j < 5, (colGraph M).testBit (5 * i + j) = true →
      ∃ x ∈ s.filter isNonTrivCol, ∃ m < 32, x = cMask m ∧ (cov5 m).testBit (5 * i + j) = true := by
  intro i hi j hj hbit
  obtain ⟨r, hr, h1, h2⟩ := colGraph_testBit_imp M i j hi hj hbit
  obtain ⟨w, hw, hw1, hw2⟩ := hsep (5 * r + i) (by omega) (5 * r + j) (by omega) h1 h2
  rcases hbase w hw with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
  · rw [rMask_testBit m (5 * r + i) hm] at hw1
    rw [rMask_testBit m (5 * r + j) hm] at hw2
    have hdi : (5 * r + i) / 5 = r := by omega
    have hdj : (5 * r + j) / 5 = r := by omega
    have hlt1 : 5 * r + i < 25 := by omega
    have hlt2 : 5 * r + j < 25 := by omega
    simp only [hlt1, hlt2, decide_true, Bool.true_and, hdi, hdj] at hw1 hw2
    rw [hw1] at hw2; exact absurd hw2 (by decide)
  · have htb1 := cMask_testBit m (5 * r + i) hm
    have htb2 := cMask_testBit m (5 * r + j) hm
    have hmi : (5 * r + i) % 5 = i := by omega
    have hmj : (5 * r + j) % 5 = j := by omega
    have hlt1 : 5 * r + i < 25 := by omega
    have hlt2 : 5 * r + j < 25 := by omega
    rw [htb1] at hw1; rw [htb2] at hw2
    simp only [hlt1, hlt2, decide_true, Bool.true_and, hmi, hmj] at hw1 hw2
    have hne0 : cMask m ≠ 0 := fun e => by
      have := congrArg (fun z => z.testBit (5 * r + i)) e
      rw [htb1] at this; simp [hlt1, hmi, hw1] at this
    have hneA : cMask m ≠ ALL := fun e => by
      have hA : ALL.testBit (5 * r + j) = true := (by decide : ∀ p < 25, ALL.testBit p = true) (5 * r + j) hlt2
      have := congrArg (fun z => z.testBit (5 * r + j)) e
      rw [htb2, hA] at this; simp [hlt2, hmj, hw2] at this
    have hisc : isColMask (cMask m) = true := (by decide : ∀ m < 32, isColMask (cMask m) = true) m hm
    refine ⟨cMask m, List.mem_filter.mpr ⟨hw, by simp [isNonTrivCol, hisc, hne0, hneA]⟩, m, hm, rfl, ?_⟩
    rw [cov5_testBit m i j hi hj, hw1, hw2]; rfl

theorem rMask_inj {a b : Nat} (ha : a < 32) (hb : b < 32) (h : rMask a = rMask b) : a = b :=
  (by decide : ∀ a < 32, ∀ b < 32, rMask a = rMask b → a = b) a ha b hb h

theorem cMask_inj {a b : Nat} (ha : a < 32) (hb : b < 32) (h : cMask a = cMask b) : a = b :=
  (by decide : ∀ a < 32, ∀ b < 32, cMask a = cMask b → a = b) a ha b hb h

theorem graph_lb_ge3 {L : List Nat} {g G : Nat} (hg_lt : g < 2 ^ 25) (hsub : g &&& G = g)
    (hno2 : no2Sets g = true) (hmem : ∀ x ∈ L, ∃ m < 32, x = rMask m)
    (hcov : ∀ i < 5, ∀ j < 5, G.testBit (5 * i + j) = true →
      ∃ x ∈ L, ∃ m < 32, x = rMask m ∧ (cov5 m).testBit (5 * i + j) = true) :
    3 ≤ L.length := by
  by_contra hlt
  have hle : L.length ≤ 2 := by omega
  have hex : ∃ a < 32, ∃ b < 32, ∀ x ∈ L, x = rMask a ∨ x = rMask b := by
    match L, hle, hmem with
    | [], _, _ => exact ⟨0, by omega, 0, by omega, by simp⟩
    | [x1], _, hm =>
      obtain ⟨a, ha, rfl⟩ := hm x1 (by simp)
      exact ⟨a, ha, a, ha, by simp⟩
    | [x1, x2], _, hm =>
      obtain ⟨a, ha, rfl⟩ := hm x1 (by simp)
      obtain ⟨b, hb, rfl⟩ := hm x2 (by simp)
      exact ⟨a, ha, b, hb, by simp⟩
    | _ :: _ :: _ :: _, h, _ => simp at h
  obtain ⟨a, ha, b, hb, hall⟩ := hex
  apply no2Sets_sound g hno2 a b ha hb
  apply Nat.eq_of_testBit_eq; intro p
  rw [Nat.testBit_and, Nat.testBit_or]
  cases hgp : g.testBit p with
  | false => simp
  | true =>
    have hp25 : p < 25 := by
      by_contra hge
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hg_lt (Nat.pow_le_pow_right (by omega) (by omega : 25 ≤ p)))
      rw [this] at hgp; exact absurd hgp (by decide)
    have hGp : G.testBit p = true := by
      have := congrArg (fun z => z.testBit p) hsub
      rw [Nat.testBit_and, hgp, Bool.true_and] at this; exact this
    have hp_eq : p = 5 * (p / 5) + p % 5 := by omega
    rw [hp_eq] at hGp ⊢
    obtain ⟨x, hxL, m, hm, rfl, hcm⟩ := hcov (p / 5) (by omega) (p % 5) (by omega) hGp
    rcases hall (rMask m) hxL with heq | heq
    · have := rMask_inj hm ha heq; subst this; simp [hcm]
    · have := rMask_inj hm hb heq; subst this; simp [hcm]

theorem graph_lb_ge3_col {L : List Nat} {g G : Nat} (hg_lt : g < 2 ^ 25) (hsub : g &&& G = g)
    (hno2 : no2Sets g = true) (hmem : ∀ x ∈ L, ∃ m < 32, x = cMask m)
    (hcov : ∀ i < 5, ∀ j < 5, G.testBit (5 * i + j) = true →
      ∃ x ∈ L, ∃ m < 32, x = cMask m ∧ (cov5 m).testBit (5 * i + j) = true) :
    3 ≤ L.length := by
  by_contra hlt
  have hle : L.length ≤ 2 := by omega
  have hex : ∃ a < 32, ∃ b < 32, ∀ x ∈ L, x = cMask a ∨ x = cMask b := by
    match L, hle, hmem with
    | [], _, _ => exact ⟨0, by omega, 0, by omega, by simp⟩
    | [x1], _, hm =>
      obtain ⟨a, ha, rfl⟩ := hm x1 (by simp)
      exact ⟨a, ha, a, ha, by simp⟩
    | [x1, x2], _, hm =>
      obtain ⟨a, ha, rfl⟩ := hm x1 (by simp)
      obtain ⟨b, hb, rfl⟩ := hm x2 (by simp)
      exact ⟨a, ha, b, hb, by simp⟩
    | _ :: _ :: _ :: _, h, _ => simp at h
  obtain ⟨a, ha, b, hb, hall⟩ := hex
  apply no2Sets_sound g hno2 a b ha hb
  apply Nat.eq_of_testBit_eq; intro p
  rw [Nat.testBit_and, Nat.testBit_or]
  cases hgp : g.testBit p with
  | false => simp
  | true =>
    have hp25 : p < 25 := by
      by_contra hge
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hg_lt (Nat.pow_le_pow_right (by omega) (by omega : 25 ≤ p)))
      rw [this] at hgp; exact absurd hgp (by decide)
    have hGp : G.testBit p = true := by
      have := congrArg (fun z => z.testBit p) hsub
      rw [Nat.testBit_and, hgp, Bool.true_and] at this; exact this
    have hp_eq : p = 5 * (p / 5) + p % 5 := by omega
    rw [hp_eq] at hGp ⊢
    obtain ⟨x, hxL, m, hm, rfl, hcm⟩ := hcov (p / 5) (by omega) (p % 5) (by omega) hGp
    rcases hall (cMask m) hxL with heq | heq
    · have := cMask_inj hm ha heq; subst this; simp [hcm]
    · have := cMask_inj hm hb heq; subst this; simp [hcm]

theorem graph_lb_ge4 {L : List Nat} {g G : Nat} (hg_lt : g < 2 ^ 25) (hsub : g &&& G = g)
    (hno3 : no3Sets g = true) (hmem : ∀ x ∈ L, ∃ m < 32, x = rMask m)
    (hcov : ∀ i < 5, ∀ j < 5, G.testBit (5 * i + j) = true →
      ∃ x ∈ L, ∃ m < 32, x = rMask m ∧ (cov5 m).testBit (5 * i + j) = true) :
    4 ≤ L.length := by
  by_contra hlt
  have hle : L.length ≤ 3 := by omega
  have hex : ∃ a < 32, ∃ b < 32, ∃ c < 32, ∀ x ∈ L, x = rMask a ∨ x = rMask b ∨ x = rMask c := by
    match L, hle, hmem with
    | [], _, _ => exact ⟨0, by omega, 0, by omega, 0, by omega, by simp⟩
    | [x1], _, hm =>
      obtain ⟨a, ha, rfl⟩ := hm x1 (by simp)
      exact ⟨a, ha, a, ha, a, ha, by simp⟩
    | [x1, x2], _, hm =>
      obtain ⟨a, ha, rfl⟩ := hm x1 (by simp)
      obtain ⟨b, hb, rfl⟩ := hm x2 (by simp)
      exact ⟨a, ha, b, hb, b, hb, by simp⟩
    | [x1, x2, x3], _, hm =>
      obtain ⟨a, ha, rfl⟩ := hm x1 (by simp)
      obtain ⟨b, hb, rfl⟩ := hm x2 (by simp)
      obtain ⟨c, hc, rfl⟩ := hm x3 (by simp)
      exact ⟨a, ha, b, hb, c, hc, by simp⟩
    | _ :: _ :: _ :: _ :: _, h, _ => simp at h; omega
  obtain ⟨a, ha, b, hb, c, hc, hall⟩ := hex
  apply no3Sets_sound g hno3 a b c ha hb hc
  apply Nat.eq_of_testBit_eq; intro p
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or]
  cases hgp : g.testBit p with
  | false => simp
  | true =>
    have hp25 : p < 25 := by
      by_contra hge
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hg_lt (Nat.pow_le_pow_right (by omega) (by omega : 25 ≤ p)))
      rw [this] at hgp; exact absurd hgp (by decide)
    have hGp : G.testBit p = true := by
      have := congrArg (fun z => z.testBit p) hsub
      rw [Nat.testBit_and, hgp, Bool.true_and] at this; exact this
    have hp_eq : p = 5 * (p / 5) + p % 5 := by omega
    rw [hp_eq] at hGp ⊢
    obtain ⟨x, hxL, m, hm, rfl, hcm⟩ := hcov (p / 5) (by omega) (p % 5) (by omega) hGp
    rcases hall (rMask m) hxL with heq | heq | heq
    · have := rMask_inj hm ha heq; subst this; simp [hcm]
    · have := rMask_inj hm hb heq; subst this; simp [hcm]
    · have := rMask_inj hm hc heq; subst this; simp [hcm]

theorem graph_lb_ge4_col {L : List Nat} {g G : Nat} (hg_lt : g < 2 ^ 25) (hsub : g &&& G = g)
    (hno3 : no3Sets g = true) (hmem : ∀ x ∈ L, ∃ m < 32, x = cMask m)
    (hcov : ∀ i < 5, ∀ j < 5, G.testBit (5 * i + j) = true →
      ∃ x ∈ L, ∃ m < 32, x = cMask m ∧ (cov5 m).testBit (5 * i + j) = true) :
    4 ≤ L.length := by
  by_contra hlt
  have hle : L.length ≤ 3 := by omega
  have hex : ∃ a < 32, ∃ b < 32, ∃ c < 32, ∀ x ∈ L, x = cMask a ∨ x = cMask b ∨ x = cMask c := by
    match L, hle, hmem with
    | [], _, _ => exact ⟨0, by omega, 0, by omega, 0, by omega, by simp⟩
    | [x1], _, hm =>
      obtain ⟨a, ha, rfl⟩ := hm x1 (by simp)
      exact ⟨a, ha, a, ha, a, ha, by simp⟩
    | [x1, x2], _, hm =>
      obtain ⟨a, ha, rfl⟩ := hm x1 (by simp)
      obtain ⟨b, hb, rfl⟩ := hm x2 (by simp)
      exact ⟨a, ha, b, hb, b, hb, by simp⟩
    | [x1, x2, x3], _, hm =>
      obtain ⟨a, ha, rfl⟩ := hm x1 (by simp)
      obtain ⟨b, hb, rfl⟩ := hm x2 (by simp)
      obtain ⟨c, hc, rfl⟩ := hm x3 (by simp)
      exact ⟨a, ha, b, hb, c, hc, by simp⟩
    | _ :: _ :: _ :: _ :: _, h, _ => simp at h; omega
  obtain ⟨a, ha, b, hb, c, hc, hall⟩ := hex
  apply no3Sets_sound g hno3 a b c ha hb hc
  apply Nat.eq_of_testBit_eq; intro p
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or]
  cases hgp : g.testBit p with
  | false => simp
  | true =>
    have hp25 : p < 25 := by
      by_contra hge
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hg_lt (Nat.pow_le_pow_right (by omega) (by omega : 25 ≤ p)))
      rw [this] at hgp; exact absurd hgp (by decide)
    have hGp : G.testBit p = true := by
      have := congrArg (fun z => z.testBit p) hsub
      rw [Nat.testBit_and, hgp, Bool.true_and] at this; exact this
    have hp_eq : p = 5 * (p / 5) + p % 5 := by omega
    rw [hp_eq] at hGp ⊢
    obtain ⟨x, hxL, m, hm, rfl, hcm⟩ := hcov (p / 5) (by omega) (p % 5) (by omega) hGp
    rcases hall (cMask m) hxL with heq | heq | heq
    · have := cMask_inj hm ha heq; subst this; simp [hcm]
    · have := cMask_inj hm hb heq; subst this; simp [hcm]
    · have := cMask_inj hm hc heq; subst this; simp [hcm]

theorem minG3_lt : minG3.all (fun g => decide (g < 2 ^ 25)) = true := by decide
theorem minG4_lt : minG4.all (fun g => decide (g < 2 ^ 25)) = true := by decide

def hasG3 (M : Nat) : Bool :=
  let rg := rowGraph M
  let cg := colGraph M
  minG3.any (fun g => (g &&& rg) == g) && minG3.any (fun g => (g &&& cg) == g)

def hasG4 (M : Nat) : Bool :=
  let rg := rowGraph M
  let cg := colGraph M
  minG4.any (fun g => (g &&& rg) == g) && minG4.any (fun g => (g &&& cg) == g)

theorem sep_ge6_of_hasG3 {s : List Nat} {M : Nat} (hbase : ∀ x ∈ s, x ∈ baseN)
    (hsep : SepN {x | x ∈ s} M) (h : hasG3 M = true) : 6 ≤ s.length := by
  simp only [hasG3, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨⟨gr, hgr, hgrs⟩, ⟨gc, hgc, hgcs⟩⟩ := h
  have hr : 3 ≤ (s.filter isNonTrivRow).length :=
    graph_lb_ge3 (of_decide_eq_true (List.all_eq_true.mp minG3_lt gr hgr)) hgrs
      (List.all_eq_true.mp minG3_ok gr hgr)
      (fun x hx => by obtain ⟨m, _, hm, rfl⟩ := rowMask_of_nonTriv (List.mem_filter.mp hx).2; exact ⟨m, by omega, rfl⟩)
      (list_row_cover hbase hsep)
  have hc : 3 ≤ (s.filter isNonTrivCol).length :=
    graph_lb_ge3_col (of_decide_eq_true (List.all_eq_true.mp minG3_lt gc hgc)) hgcs
      (List.all_eq_true.mp minG3_ok gc hgc)
      (fun x hx => by obtain ⟨m, _, hm, rfl⟩ := colMask_of_nonTriv (List.mem_filter.mp hx).2; exact ⟨m, by omega, rfl⟩)
      (list_col_cover hbase hsep)
  have hd := filter_disjoint_len isNonTrivRow isNonTrivCol nonTriv_disjoint s
  omega

theorem sep_ge8_of_hasG4 {s : List Nat} {M : Nat} (hbase : ∀ x ∈ s, x ∈ baseN)
    (hsep : SepN {x | x ∈ s} M) (h : hasG4 M = true) : 8 ≤ s.length := by
  simp only [hasG4, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨⟨gr, hgr, hgrs⟩, ⟨gc, hgc, hgcs⟩⟩ := h
  have hr : 4 ≤ (s.filter isNonTrivRow).length :=
    graph_lb_ge4 (of_decide_eq_true (List.all_eq_true.mp minG4_lt gr hgr)) hgrs
      (List.all_eq_true.mp minG4_ok gr hgr)
      (fun x hx => by obtain ⟨m, _, hm, rfl⟩ := rowMask_of_nonTriv (List.mem_filter.mp hx).2; exact ⟨m, by omega, rfl⟩)
      (list_row_cover hbase hsep)
  have hc : 4 ≤ (s.filter isNonTrivCol).length :=
    graph_lb_ge4_col (of_decide_eq_true (List.all_eq_true.mp minG4_lt gc hgc)) hgcs
      (List.all_eq_true.mp minG4_ok gc hgc)
      (fun x hx => by obtain ⟨m, _, hm, rfl⟩ := colMask_of_nonTriv (List.mem_filter.mp hx).2; exact ⟨m, by omega, rfl⟩)
      (list_col_cover hbase hsep)
  have hd := filter_disjoint_len isNonTrivRow isNonTrivCol nonTriv_disjoint s
  omega

inductive Expr
  | row (m : Nat)
  | col (m : Nat)
  | node (op : Bool) (l r : Expr)

def Expr.eval : Expr → Nat
  | .row m => rMask (m % 32)
  | .col m => cMask (m % 32)
  | .node op l r => bop op l.eval r.eval

def Expr.gates : Expr → Nat
  | .row _ => 0
  | .col _ => 0
  | .node _ l r => l.gates + r.gates + 1

def Expr.leaves : Expr → List Nat
  | .row m => [rMask (m % 32)]
  | .col m => [cMask (m % 32)]
  | .node _ l r => l.leaves ++ r.leaves

def Expr.dual : Expr → Expr
  | .row m => .col (rev5 (m % 32))
  | .col m => .row (rev5 (m % 32))
  | .node op l r => .node op l.dual r.dual

def Expr.toProg : Expr → List (Nat × Nat × Bool)
  | .row _ => []
  | .col _ => []
  | .node op l r => l.toProg ++ r.toProg ++ [(l.eval, r.eval, op)]

theorem Expr.toProg_len : ∀ e : Expr, e.toProg.length = e.gates
  | .row _ => rfl
  | .col _ => rfl
  | .node _ l r => by simp [Expr.toProg, Expr.gates, toProg_len l, toProg_len r]; omega

theorem stepN_mono {A B : Set Nat} (h : A ⊆ B) (g : Nat × Nat × Bool) : stepN A g ⊆ stepN B g := by
  rintro x (hx | ⟨h1, h2, rfl⟩)
  · exact Or.inl (h hx)
  · exact Or.inr ⟨h h1, h h2, rfl⟩

theorem foldl_stepN_mono : ∀ (gs : List (Nat × Nat × Bool)) {A B : Set Nat}, A ⊆ B →
    gs.foldl stepN A ⊆ gs.foldl stepN B
  | [], _, _, h => h
  | g :: gs, _, _, h => foldl_stepN_mono gs (stepN_mono h g)

theorem subset_foldl_stepN : ∀ (gs : List (Nat × Nat × Bool)) (A : Set Nat), A ⊆ gs.foldl stepN A
  | [], _ => Set.Subset.rfl
  | g :: gs, A => Set.Subset.trans Set.subset_union_left (subset_foldl_stepN gs (stepN A g))

theorem Expr.toProg_eval : ∀ (e : Expr) (A : Set Nat), baseN ⊆ A → e.eval ∈ e.toProg.foldl stepN A
  | .row m, A, hA => hA (Or.inl ⟨m % 32, Nat.mod_lt m (by omega), rfl⟩)
  | .col m, A, hA => hA (Or.inr ⟨m % 32, Nat.mod_lt m (by omega), rfl⟩)
  | .node op l r, A, hA => by
    simp only [Expr.toProg, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hl : l.eval ∈ l.toProg.foldl stepN A := toProg_eval l A hA
    have hA1 : A ⊆ l.toProg.foldl stepN A := subset_foldl_stepN l.toProg A
    have hr : r.eval ∈ r.toProg.foldl stepN (l.toProg.foldl stepN A) := toProg_eval r _ (Set.Subset.trans hA hA1)
    have hl2 : l.eval ∈ r.toProg.foldl stepN (l.toProg.foldl stepN A) := subset_foldl_stepN r.toProg _ hl
    exact Or.inr ⟨hl2, hr, rfl⟩

theorem Expr.eval_lt : ∀ e : Expr, e.eval < 2 ^ 25
  | .row m => rMask_lt (m % 32)
  | .col m => cMask_lt (m % 32)
  | .node op l r => by
    cases op
    · exact Nat.or_lt_two_pow (eval_lt l) (eval_lt r)
    · exact Nat.and_lt_two_pow l.eval (eval_lt r)

theorem Expr.dual_gates : ∀ e : Expr, e.dual.gates = e.gates
  | .row _ => rfl
  | .col _ => rfl
  | .node _ l r => by simp [Expr.dual, Expr.gates, dual_gates l, dual_gates r]

theorem Expr.dual_eval : ∀ e : Expr, e.dual.eval = dualM e.eval
  | .row m => by
    simp only [Expr.dual, Expr.eval]
    rw [Nat.mod_eq_of_lt (rev5_lt _), dualM_rMask _ (Nat.mod_lt m (by omega))]
  | .col m => by
    simp only [Expr.dual, Expr.eval]
    rw [Nat.mod_eq_of_lt (rev5_lt _), dualM_cMask _ (Nat.mod_lt m (by omega))]
  | .node op l r => by
    simp only [Expr.dual, Expr.eval, dualM_bop, dual_eval l, dual_eval r]

theorem Expr.leaves_len : ∀ e : Expr, e.leaves.length = e.gates + 1
  | .row _ => rfl
  | .col _ => rfl
  | .node _ l r => by simp [Expr.leaves, Expr.gates, leaves_len l, leaves_len r]; omega

theorem Expr.leaves_base : ∀ e : Expr, ∀ x ∈ e.leaves, x ∈ baseN
  | .row m, x, hx => by rw [Expr.leaves, List.mem_singleton] at hx; subst hx; exact Or.inl ⟨m % 32, Nat.mod_lt m (by omega), rfl⟩
  | .col m, x, hx => by rw [Expr.leaves, List.mem_singleton] at hx; subst hx; exact Or.inr ⟨m % 32, Nat.mod_lt m (by omega), rfl⟩
  | .node _ l r, x, hx => by
    rcases List.mem_append.mp hx with h | h
    · exact leaves_base l x h
    · exact leaves_base r x h

theorem Expr.leaves_sep : ∀ e : Expr, SepN {x | x ∈ e.leaves} e.eval
  | .row m => fun p _ q _ hp hq => ⟨rMask (m % 32), by simp [Expr.leaves], hp, hq⟩
  | .col m => fun p _ q _ hp hq => ⟨cMask (m % 32), by simp [Expr.leaves], hp, hq⟩
  | .node op l r => fun p hp25 q hq25 hp hq => by
    rcases bop_sep op l.eval r.eval p q hp hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨w, hw, hw1, hw2⟩ := leaves_sep l p hp25 q hq25 h1 h2
      exact ⟨w, List.mem_append_left _ hw, hw1, hw2⟩
    · obtain ⟨w, hw, hw1, hw2⟩ := leaves_sep r p hp25 q hq25 h1 h2
      exact ⟨w, List.mem_append_right _ hw, hw1, hw2⟩

theorem no_expr4_of_hasG3 {M : Nat} (h : hasG3 M = true) (e : Expr) (hg : e.gates ≤ 4) (he : e.eval = M) : False := by
  have hlen := sep_ge6_of_hasG3 e.leaves_base (he ▸ e.leaves_sep) h
  rw [e.leaves_len] at hlen; omega

theorem no_expr6_of_hasG4 {M : Nat} (h : hasG4 M = true) (e : Expr) (hg : e.gates ≤ 6) (he : e.eval = M) : False := by
  have hlen := sep_ge8_of_hasG4 e.leaves_base (he ▸ e.leaves_sep) h
  rw [e.leaves_len] at hlen; omega

def subM (x y : Nat) : Prop := x &&& (ALL ^^^ y) = 0

theorem subM_zero_Tm : subM 0 Tm := by unfold subM; decide
theorem subM_Tm_ALL : subM Tm ALL := by unfold subM; decide

theorem subM_testBit {x y : Nat} (hx : x < 2 ^ 25) :
    subM x y ↔ ∀ p < 25, x.testBit p = true → y.testBit p = true := by
  unfold subM
  constructor
  · intro h p hp hxp
    have h0 := congrArg (fun z => z.testBit p) h
    have hA : ALL.testBit p = true := (by decide : ∀ p < 25, ALL.testBit p = true) p hp
    simp only [Nat.testBit_and, Nat.testBit_xor, hxp, hA, Nat.zero_testBit, Bool.true_and, Bool.true_bne] at h0
    cases hy : y.testBit p <;> simp [hy] at h0 ⊢
  · intro h
    apply Nat.eq_of_testBit_eq; intro p
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    by_cases hp : p < 25
    · cases hxp : x.testBit p with
      | false => simp
      | true =>
        have hA : ALL.testBit p = true := (by decide : ∀ p < 25, ALL.testBit p = true) p hp
        simp [hA, h p hp hxp]
    · have : x.testBit p = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [this]

theorem subM_or_iff {x y z : Nat} (hx : x < 2 ^ 25) (hy : y < 2 ^ 25) :
    subM (x ||| y) z ↔ subM x z ∧ subM y z := by
  rw [subM_testBit (Nat.or_lt_two_pow hx hy), subM_testBit hx, subM_testBit hy]
  constructor
  · intro h; exact ⟨fun p hp hxp => h p hp (by simp [hxp]), fun p hp hyp => h p hp (by simp [hyp])⟩
  · rintro ⟨h1, h2⟩ p hp hxy
    simp only [Nat.testBit_or, Bool.or_eq_true] at hxy
    rcases hxy with h | h
    · exact h1 p hp h
    · exact h2 p hp h

theorem subM_and_iff {z x y : Nat} (hz : z < 2 ^ 25) :
    subM z (x &&& y) ↔ subM z x ∧ subM z y := by
  rw [subM_testBit hz, subM_testBit hz, subM_testBit hz]
  constructor
  · intro h; exact ⟨fun p hp hzp => (Nat.testBit_and x y p ▸ h p hp hzp |> Bool.and_eq_true_iff.mp).1,
                    fun p hp hzp => (Nat.testBit_and x y p ▸ h p hp hzp |> Bool.and_eq_true_iff.mp).2⟩
  · rintro ⟨h1, h2⟩ p hp hzp
    rw [Nat.testBit_and, h1 p hp hzp, h2 p hp hzp]; rfl

theorem rMask_and (a b : Nat) (ha : a < 32) (hb : b < 32) : rMask a &&& rMask b = rMask (a &&& b) :=
  (by decide : ∀ a < 32, ∀ b < 32, rMask a &&& rMask b = rMask (a &&& b)) a ha b hb

theorem rMask_or (a b : Nat) (ha : a < 32) (hb : b < 32) : rMask a ||| rMask b = rMask (a ||| b) :=
  (by decide : ∀ a < 32, ∀ b < 32, rMask a ||| rMask b = rMask (a ||| b)) a ha b hb

theorem cMask_and (a b : Nat) (ha : a < 32) (hb : b < 32) : cMask a &&& cMask b = cMask (a &&& b) :=
  (by decide : ∀ a < 32, ∀ b < 32, cMask a &&& cMask b = cMask (a &&& b)) a ha b hb

theorem cMask_or (a b : Nat) (ha : a < 32) (hb : b < 32) : cMask a ||| cMask b = cMask (a ||| b) :=
  (by decide : ∀ a < 32, ∀ b < 32, cMask a ||| cMask b = cMask (a ||| b)) a ha b hb

theorem rMask_sub_Tm {a : Nat} (ha : a < 32) (h : subM (rMask a) Tm) : rMask a = 0 :=
  (by decide : ∀ a < 32, rMask a &&& (ALL ^^^ Tm) = 0 → rMask a = 0) a ha h

theorem cMask_sub_Tm {a : Nat} (ha : a < 32) (h : subM (cMask a) Tm) : cMask a = 0 :=
  (by decide : ∀ a < 32, cMask a &&& (ALL ^^^ Tm) = 0 → cMask a = 0) a ha h

theorem Tm_sub_rMask {a : Nat} (ha : a < 32) (h : subM Tm (rMask a)) : rMask a = ALL :=
  (by decide : ∀ a < 32, Tm &&& (ALL ^^^ rMask a) = 0 → rMask a = ALL) a ha h

theorem Tm_sub_cMask {a : Nat} (ha : a < 32) (h : subM Tm (cMask a)) : cMask a = ALL :=
  (by decide : ∀ a < 32, Tm &&& (ALL ^^^ cMask a) = 0 → cMask a = ALL) a ha h

theorem and_or_distrib_left (x y z : Nat) : x &&& (y ||| z) = (x &&& y) ||| (x &&& z) := by
  apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Nat.testBit_or, Bool.and_or_distrib_left]

theorem or_and_distrib_left (x y z : Nat) : x ||| (y &&& z) = (x ||| y) &&& (x ||| z) := by
  apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Nat.testBit_or, Bool.or_and_distrib_left]

def IsRect (x : Nat) : Prop := ∃ a < 32, ∃ b < 32, x = rMask a &&& cMask b
def IsCorect (x : Nat) : Prop := ∃ a < 32, ∃ b < 32, x = rMask a ||| cMask b

theorem isRect_zero : IsRect 0 := ⟨0, by omega, 0, by omega, by decide⟩
theorem isCorect_ALL : IsCorect ALL := ⟨31, by omega, 31, by omega, by decide⟩

theorem isRect_and_base {x y : Nat} (hx : IsRect x) (hy : y ∈ baseN) : IsRect (x &&& y) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  rcases hy with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
  · refine ⟨a &&& c, and_lt32 hc, b, hb, ?_⟩
    rw [← rMask_and a c ha hc]
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and]; grind
  · refine ⟨a, ha, b &&& c, and_lt32 hc, ?_⟩
    rw [← cMask_and b c hb hc, Nat.and_assoc]

theorem isCorect_or_base {x y : Nat} (hx : IsCorect x) (hy : y ∈ baseN) : IsCorect (x ||| y) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  rcases hy with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
  · refine ⟨a ||| c, or_lt32 ha hc, b, hb, ?_⟩
    rw [← rMask_or a c ha hc]
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_or]; grind
  · refine ⟨a, ha, b ||| c, or_lt32 hb hc, ?_⟩
    rw [← cMask_or b c hb hc, Nat.or_assoc]

theorem base_isRect_of_sub {x : Nat} (hx : x ∈ baseN) (hsub : subM x Tm) : x = 0 := by
  rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · exact rMask_sub_Tm ha hsub
  · exact cMask_sub_Tm ha hsub

theorem base_isCorect_of_sup {x : Nat} (hx : x ∈ baseN) (hsup : subM Tm x) : x = ALL := by
  rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · exact Tm_sub_rMask ha hsup
  · exact Tm_sub_cMask ha hsup

theorem base_and_base_isRect {x y : Nat} (hx : x ∈ baseN) (hy : y ∈ baseN) (hsub : subM (x &&& y) Tm) :
    IsRect (x &&& y) := by
  rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases hy with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
  · rw [rMask_and a b ha hb] at hsub ⊢
    rw [rMask_sub_Tm (and_lt32 hb) hsub]; exact isRect_zero
  · exact ⟨a, ha, b, hb, rfl⟩
  · rw [Nat.and_comm]; exact ⟨b, hb, a, ha, rfl⟩
  · rw [cMask_and a b ha hb] at hsub ⊢
    rw [cMask_sub_Tm (and_lt32 hb) hsub]; exact isRect_zero

theorem base_or_base_isCorect {x y : Nat} (hx : x ∈ baseN) (hy : y ∈ baseN) (hsup : subM Tm (x ||| y)) :
    IsCorect (x ||| y) := by
  rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases hy with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
  · rw [rMask_or a b ha hb] at hsup ⊢
    rw [Tm_sub_rMask (or_lt32 ha hb) hsup]; exact isCorect_ALL
  · exact ⟨a, ha, b, hb, rfl⟩
  · rw [Nat.or_comm]; exact ⟨b, hb, a, ha, rfl⟩
  · rw [cMask_or a b ha hb] at hsup ⊢
    rw [Tm_sub_cMask (or_lt32 ha hb) hsup]; exact isCorect_ALL

theorem base_of_gates0 {e : Expr} (h : e.gates = 0) : e.eval ∈ baseN := by
  cases e with
  | row m => exact Or.inl ⟨m % 32, Nat.mod_lt m (by omega), rfl⟩
  | col m => exact Or.inr ⟨m % 32, Nat.mod_lt m (by omega), rfl⟩
  | node _ _ _ => simp [Expr.gates] at h

theorem and3_isRect {x y z : Nat} (hx : x ∈ baseN) (hy : y ∈ baseN) (hz : z ∈ baseN) (hsub : subM ((x &&& y) &&& z) Tm) :
    IsRect ((x &&& y) &&& z) := by
  rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases hy with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
  · rw [rMask_and a b ha hb] at hsub ⊢
    exact base_and_base_isRect (Or.inl ⟨a &&& b, and_lt32 hb, rfl⟩) hz hsub
  · exact isRect_and_base ⟨a, ha, b, hb, rfl⟩ hz
  · rw [Nat.and_comm (cMask a)]; exact isRect_and_base ⟨b, hb, a, ha, rfl⟩ hz
  · rw [cMask_and a b ha hb] at hsub ⊢
    exact base_and_base_isRect (Or.inr ⟨a &&& b, and_lt32 hb, rfl⟩) hz hsub

theorem or3_isCorect {x y z : Nat} (hx : x ∈ baseN) (hy : y ∈ baseN) (hz : z ∈ baseN) (hsup : subM Tm ((x ||| y) ||| z)) :
    IsCorect ((x ||| y) ||| z) := by
  rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases hy with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
  · rw [rMask_or a b ha hb] at hsup ⊢
    exact base_or_base_isCorect (Or.inl ⟨a ||| b, or_lt32 ha hb, rfl⟩) hz hsup
  · exact isCorect_or_base ⟨a, ha, b, hb, rfl⟩ hz
  · rw [Nat.or_comm (cMask a)]; exact isCorect_or_base ⟨b, hb, a, ha, rfl⟩ hz
  · rw [cMask_or a b ha hb] at hsup ⊢
    exact base_or_base_isCorect (Or.inr ⟨a ||| b, or_lt32 ha hb, rfl⟩) hz hsup

theorem and4_isRect {x y z w : Nat} (hx : x ∈ baseN) (hy : y ∈ baseN) (hz : z ∈ baseN) (hw : w ∈ baseN)
    (hsub : subM (((x &&& y) &&& z) &&& w) Tm) : IsRect (((x &&& y) &&& z) &&& w) := by
  rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases hy with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
  · rw [rMask_and a b ha hb] at hsub ⊢
    exact and3_isRect (Or.inl ⟨a &&& b, and_lt32 hb, rfl⟩) hz hw hsub
  · exact isRect_and_base (isRect_and_base ⟨a, ha, b, hb, rfl⟩ hz) hw
  · rw [Nat.and_comm (cMask a)]; exact isRect_and_base (isRect_and_base ⟨b, hb, a, ha, rfl⟩ hz) hw
  · rw [cMask_and a b ha hb] at hsub ⊢
    exact and3_isRect (Or.inr ⟨a &&& b, and_lt32 hb, rfl⟩) hz hw hsub

theorem or4_isCorect {x y z w : Nat} (hx : x ∈ baseN) (hy : y ∈ baseN) (hz : z ∈ baseN) (hw : w ∈ baseN)
    (hsup : subM Tm (((x ||| y) ||| z) ||| w)) : IsCorect (((x ||| y) ||| z) ||| w) := by
  rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases hy with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
  · rw [rMask_or a b ha hb] at hsup ⊢
    exact or3_isCorect (Or.inl ⟨a ||| b, or_lt32 ha hb, rfl⟩) hz hw hsup
  · exact isCorect_or_base (isCorect_or_base ⟨a, ha, b, hb, rfl⟩ hz) hw
  · rw [Nat.or_comm (cMask a)]; exact isCorect_or_base (isCorect_or_base ⟨b, hb, a, ha, rfl⟩ hz) hw
  · rw [cMask_or a b ha hb] at hsup ⊢
    exact or3_isCorect (Or.inr ⟨a ||| b, or_lt32 ha hb, rfl⟩) hz hw hsup

theorem ALL_and_eq {y : Nat} (hy : y < 2 ^ 25) : ALL &&& y = y := by
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
  by_cases hi : i < 25
  · simp [(by decide : ∀ p < 25, ALL.testBit p = true) i hi]
  · have hy0 : y.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega : 25 ≤ i)))
    simp [hy0]

theorem and_ALL_eq {y : Nat} (hy : y < 2 ^ 25) : y &&& ALL = y := by
  rw [Nat.and_comm]; exact ALL_and_eq hy

theorem expr_le1_sub {e : Expr} (hg : e.gates ≤ 1) (hsub : subM e.eval Tm) : IsRect e.eval := by
  cases e with
  | row m => rw [base_isRect_of_sub (base_of_gates0 rfl) hsub]; exact isRect_zero
  | col m => rw [base_isRect_of_sub (base_of_gates0 rfl) hsub]; exact isRect_zero
  | node op l r =>
    simp only [Expr.gates] at hg
    have hl : l.eval ∈ baseN := base_of_gates0 (by omega)
    have hr : r.eval ∈ baseN := base_of_gates0 (by omega)
    cases op
    · simp only [Expr.eval, bop, Bool.false_eq_true, ↓reduceIte] at hsub ⊢
      obtain ⟨h1, h2⟩ := (subM_or_iff l.eval_lt r.eval_lt).mp hsub
      rw [base_isRect_of_sub hl h1, base_isRect_of_sub hr h2]; exact isRect_zero
    · simp only [Expr.eval, bop, ↓reduceIte] at hsub ⊢
      exact base_and_base_isRect hl hr hsub

theorem expr_le1_sup {e : Expr} (hg : e.gates ≤ 1) (hsup : subM Tm e.eval) : IsCorect e.eval := by
  cases e with
  | row m => rw [base_isCorect_of_sup (base_of_gates0 rfl) hsup]; exact isCorect_ALL
  | col m => rw [base_isCorect_of_sup (base_of_gates0 rfl) hsup]; exact isCorect_ALL
  | node op l r =>
    simp only [Expr.gates] at hg
    have hl : l.eval ∈ baseN := base_of_gates0 (by omega)
    have hr : r.eval ∈ baseN := base_of_gates0 (by omega)
    cases op
    · simp only [Expr.eval, bop, Bool.false_eq_true, ↓reduceIte] at hsup ⊢
      exact base_or_base_isCorect hl hr hsup
    · simp only [Expr.eval, bop, ↓reduceIte] at hsup ⊢
      obtain ⟨h1, h2⟩ := (subM_and_iff (by decide : Tm < 2 ^ 25)).mp hsup
      rw [base_isCorect_of_sup hl h1, base_isCorect_of_sup hr h2, Nat.and_self]; exact isCorect_ALL

theorem base_and_g1_sub {x : Nat} {e : Expr} (hx : x ∈ baseN) (he : e.gates = 1) (hsub : subM (x &&& e.eval) Tm) :
    IsRect (x &&& e.eval) := by
  cases e with
  | row _ => simp [Expr.gates] at he
  | col _ => simp [Expr.gates] at he
  | node op u v =>
    simp only [Expr.gates] at he
    have hu : u.eval ∈ baseN := base_of_gates0 (by omega)
    have hv : v.eval ∈ baseN := base_of_gates0 (by omega)
    cases op
    · simp only [Expr.eval, bop, Bool.false_eq_true, ↓reduceIte] at hsub ⊢
      rw [and_or_distrib_left] at hsub ⊢
      obtain ⟨h1, h2⟩ := (subM_or_iff (Nat.and_lt_two_pow _ u.eval_lt) (Nat.and_lt_two_pow _ v.eval_lt)).mp hsub
      rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · rcases hu with ⟨b, hb, hue⟩ | ⟨b, hb, hue⟩
        · rw [hue, rMask_and a b ha hb] at h1 ⊢
          rw [rMask_sub_Tm (and_lt32 hb) h1, Nat.zero_or]
          exact base_and_base_isRect (Or.inl ⟨a, ha, rfl⟩) hv h2
        · rcases hv with ⟨c, hc, hve⟩ | ⟨c, hc, hve⟩
          · rw [hve, rMask_and a c ha hc] at h2 ⊢
            rw [rMask_sub_Tm (and_lt32 hc) h2, Nat.or_zero, hue]
            exact ⟨a, ha, b, hb, rfl⟩
          · rw [hue, hve, ← and_or_distrib_left, cMask_or b c hb hc]
            exact ⟨a, ha, b ||| c, or_lt32 hb hc, rfl⟩
      · rcases hu with ⟨b, hb, hue⟩ | ⟨b, hb, hue⟩
        · rcases hv with ⟨c, hc, hve⟩ | ⟨c, hc, hve⟩
          · rw [hue, hve, ← and_or_distrib_left, rMask_or b c hb hc, Nat.and_comm]
            exact ⟨b ||| c, or_lt32 hb hc, a, ha, rfl⟩
          · rw [hve, cMask_and a c ha hc] at h2 ⊢
            rw [cMask_sub_Tm (and_lt32 hc) h2, Nat.or_zero, hue, Nat.and_comm]
            exact ⟨b, hb, a, ha, rfl⟩
        · rw [hue, cMask_and a b ha hb] at h1 ⊢
          rw [cMask_sub_Tm (and_lt32 hb) h1, Nat.zero_or]
          exact base_and_base_isRect (Or.inr ⟨a, ha, rfl⟩) hv h2
    · simp only [Expr.eval, bop, ↓reduceIte] at hsub ⊢
      rw [← Nat.and_assoc] at hsub ⊢
      exact and3_isRect hx hu hv hsub

theorem base_or_g1_sup {x : Nat} {e : Expr} (hx : x ∈ baseN) (he : e.gates = 1) (hsup : subM Tm (x ||| e.eval)) :
    IsCorect (x ||| e.eval) := by
  cases e with
  | row _ => simp [Expr.gates] at he
  | col _ => simp [Expr.gates] at he
  | node op u v =>
    simp only [Expr.gates] at he
    have hu : u.eval ∈ baseN := base_of_gates0 (by omega)
    have hv : v.eval ∈ baseN := base_of_gates0 (by omega)
    cases op
    · simp only [Expr.eval, bop, Bool.false_eq_true, ↓reduceIte] at hsup ⊢
      rw [← Nat.or_assoc] at hsup ⊢
      exact or3_isCorect hx hu hv hsup
    · simp only [Expr.eval, bop, ↓reduceIte] at hsup ⊢
      rw [or_and_distrib_left] at hsup ⊢
      obtain ⟨h1, h2⟩ := (subM_and_iff (by decide : Tm < 2 ^ 25)).mp hsup
      rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · rcases hu with ⟨b, hb, hue⟩ | ⟨b, hb, hue⟩
        · rw [hue, rMask_or a b ha hb] at h1 ⊢
          rw [Tm_sub_rMask (or_lt32 ha hb) h1, ALL_and_eq (Nat.or_lt_two_pow (rMask_lt a) v.eval_lt)]
          exact base_or_base_isCorect (Or.inl ⟨a, ha, rfl⟩) hv h2
        · rcases hv with ⟨c, hc, hve⟩ | ⟨c, hc, hve⟩
          · rw [hve, rMask_or a c ha hc] at h2 ⊢
            rw [Tm_sub_rMask (or_lt32 ha hc) h2, hue, and_ALL_eq (Nat.or_lt_two_pow (rMask_lt a) (cMask_lt b))]
            exact ⟨a, ha, b, hb, rfl⟩
          · rw [hue, hve, ← or_and_distrib_left, cMask_and b c hb hc]
            exact ⟨a, ha, b &&& c, and_lt32 hc, rfl⟩
      · rcases hu with ⟨b, hb, hue⟩ | ⟨b, hb, hue⟩
        · rcases hv with ⟨c, hc, hve⟩ | ⟨c, hc, hve⟩
          · rw [hue, hve, ← or_and_distrib_left, rMask_and b c hb hc, Nat.or_comm]
            exact ⟨b &&& c, and_lt32 hc, a, ha, rfl⟩
          · rw [hve, cMask_or a c ha hc] at h2 ⊢
            rw [Tm_sub_cMask (or_lt32 ha hc) h2, hue, and_ALL_eq (Nat.or_lt_two_pow (cMask_lt a) (rMask_lt b)), Nat.or_comm]
            exact ⟨b, hb, a, ha, rfl⟩
        · rw [hue, cMask_or a b ha hb] at h1 ⊢
          rw [Tm_sub_cMask (or_lt32 ha hb) h1, ALL_and_eq (Nat.or_lt_two_pow (cMask_lt a) v.eval_lt)]
          exact base_or_base_isCorect (Or.inr ⟨a, ha, rfl⟩) hv h2

theorem expr_le2_sub {e : Expr} (hg : e.gates ≤ 2) (hsub : subM e.eval Tm) : IsRect e.eval := by
  by_cases h1 : e.gates ≤ 1
  · exact expr_le1_sub h1 hsub
  · cases e with
    | row _ => simp [Expr.gates] at h1
    | col _ => simp [Expr.gates] at h1
    | node op l r =>
      simp only [Expr.gates] at hg h1
      have hlr : (l.gates = 0 ∧ r.gates = 1) ∨ (l.gates = 1 ∧ r.gates = 0) := by omega
      cases op
      · simp only [Expr.eval, bop, Bool.false_eq_true, ↓reduceIte] at hsub ⊢
        obtain ⟨hsub1, hsub2⟩ := (subM_or_iff l.eval_lt r.eval_lt).mp hsub
        rcases hlr with ⟨hl0, hr1⟩ | ⟨hl1, hr0⟩
        · rw [base_isRect_of_sub (base_of_gates0 hl0) hsub1, Nat.zero_or]
          exact expr_le1_sub (by omega) hsub2
        · rw [base_isRect_of_sub (base_of_gates0 hr0) hsub2, Nat.or_zero]
          exact expr_le1_sub (by omega) hsub1
      · simp only [Expr.eval, bop, ↓reduceIte] at hsub ⊢
        rcases hlr with ⟨hl0, hr1⟩ | ⟨hl1, hr0⟩
        · exact base_and_g1_sub (base_of_gates0 hl0) hr1 hsub
        · rw [Nat.and_comm] at hsub ⊢
          exact base_and_g1_sub (base_of_gates0 hr0) hl1 hsub

theorem expr_le2_sup {e : Expr} (hg : e.gates ≤ 2) (hsup : subM Tm e.eval) : IsCorect e.eval := by
  by_cases h1 : e.gates ≤ 1
  · exact expr_le1_sup h1 hsup
  · cases e with
    | row _ => simp [Expr.gates] at h1
    | col _ => simp [Expr.gates] at h1
    | node op l r =>
      simp only [Expr.gates] at hg h1
      have hlr : (l.gates = 0 ∧ r.gates = 1) ∨ (l.gates = 1 ∧ r.gates = 0) := by omega
      cases op
      · simp only [Expr.eval, bop, Bool.false_eq_true, ↓reduceIte] at hsup ⊢
        rcases hlr with ⟨hl0, hr1⟩ | ⟨hl1, hr0⟩
        · exact base_or_g1_sup (base_of_gates0 hl0) hr1 hsup
        · rw [Nat.or_comm] at hsup ⊢
          exact base_or_g1_sup (base_of_gates0 hr0) hl1 hsup
      · simp only [Expr.eval, bop, ↓reduceIte] at hsup ⊢
        obtain ⟨hsup1, hsup2⟩ := (subM_and_iff (by decide : Tm < 2 ^ 25)).mp hsup
        rcases hlr with ⟨hl0, hr1⟩ | ⟨hl1, hr0⟩
        · rw [base_isCorect_of_sup (base_of_gates0 hl0) hsup1, ALL_and_eq r.eval_lt]
          exact expr_le1_sup (by omega) hsup2
        · rw [base_isCorect_of_sup (base_of_gates0 hr0) hsup2, and_ALL_eq l.eval_lt]
          exact expr_le1_sup (by omega) hsup1

def IsTwoRect (x : Nat) : Prop := ∃ r1 r2, IsRect r1 ∧ IsRect r2 ∧ subM r1 Tm ∧ subM r2 Tm ∧ x = r1 ||| r2
def IsTwoCorect (x : Nat) : Prop := ∃ c1 c2, IsCorect c1 ∧ IsCorect c2 ∧ subM Tm c1 ∧ subM Tm c2 ∧ x = c1 &&& c2

theorem expr_le3_sub {e : Expr} (hg : e.gates ≤ 3) (hsub : subM e.eval Tm) : IsTwoRect e.eval := by
  by_cases h2 : e.gates ≤ 2
  · exact ⟨e.eval, 0, expr_le2_sub h2 hsub, isRect_zero, hsub, subM_zero_Tm, (Nat.or_zero _).symm⟩
  · cases e with
    | row _ => simp [Expr.gates] at h2
    | col _ => simp [Expr.gates] at h2
    | node op l r =>
      simp only [Expr.gates] at hg h2
      have hlr : (l.gates = 0 ∧ r.gates = 2) ∨ (l.gates = 2 ∧ r.gates = 0) ∨ (l.gates = 1 ∧ r.gates = 1) := by omega
      cases op
      · simp only [Expr.eval, bop, Bool.false_eq_true, ↓reduceIte] at hsub ⊢
        obtain ⟨h1, h2'⟩ := (subM_or_iff l.eval_lt r.eval_lt).mp hsub
        exact ⟨l.eval, r.eval, expr_le2_sub (by omega) h1, expr_le2_sub (by omega) h2', h1, h2', rfl⟩
      · simp only [Expr.eval, bop, ↓reduceIte] at hsub ⊢
        have hand02 : ∀ (x : Nat) (q : Expr), x ∈ baseN → q.gates = 2 → subM (x &&& q.eval) Tm → IsTwoRect (x &&& q.eval) := by
          intro x q hx hq hsq
          cases q with
          | row _ => simp [Expr.gates] at hq
          | col _ => simp [Expr.gates] at hq
          | node opq u v =>
            simp only [Expr.gates] at hq
            have huv : (u.gates = 0 ∧ v.gates = 1) ∨ (u.gates = 1 ∧ v.gates = 0) := by omega
            cases opq
            · simp only [Expr.eval, bop, Bool.false_eq_true, ↓reduceIte] at hsq ⊢
              rw [and_or_distrib_left] at hsq ⊢
              obtain ⟨h1, h2'⟩ := (subM_or_iff (Nat.and_lt_two_pow _ u.eval_lt) (Nat.and_lt_two_pow _ v.eval_lt)).mp hsq
              have hrect : ∀ (e1 : Expr), e1.gates ≤ 1 → subM (x &&& e1.eval) Tm → IsRect (x &&& e1.eval) := by
                intro e1 he1 hs1
                by_cases he0 : e1.gates = 0
                · exact base_and_base_isRect hx (base_of_gates0 he0) hs1
                · exact base_and_g1_sub hx (by omega) hs1
              exact ⟨x &&& u.eval, x &&& v.eval, hrect u (by omega) h1, hrect v (by omega) h2', h1, h2', rfl⟩
            · simp only [Expr.eval, bop, ↓reduceIte] at hsq ⊢
              have hstep : ∀ (y : Nat) (w : Expr), y ∈ baseN → w.gates = 1 → subM (x &&& (y &&& w.eval)) Tm → IsTwoRect (x &&& (y &&& w.eval)) := by
                intro y w hy hw hsw
                rw [← Nat.and_assoc] at hsw ⊢
                cases w with
                | row _ => simp [Expr.gates] at hw
                | col _ => simp [Expr.gates] at hw
                | node opw p1 p2 =>
                  simp only [Expr.gates] at hw
                  have hp1 : p1.eval ∈ baseN := base_of_gates0 (by omega)
                  have hp2 : p2.eval ∈ baseN := base_of_gates0 (by omega)
                  cases opw
                  · simp only [Expr.eval, bop, Bool.false_eq_true, ↓reduceIte] at hsw ⊢
                    rw [and_or_distrib_left] at hsw ⊢
                    obtain ⟨h1, h2'⟩ := (subM_or_iff (Nat.and_lt_two_pow _ p1.eval_lt) (Nat.and_lt_two_pow _ p2.eval_lt)).mp hsw
                    exact ⟨(x &&& y) &&& p1.eval, (x &&& y) &&& p2.eval, and3_isRect hx hy hp1 h1, and3_isRect hx hy hp2 h2', h1, h2', rfl⟩
                  · simp only [Expr.eval, bop, ↓reduceIte] at hsw ⊢
                    rw [← Nat.and_assoc] at hsw ⊢
                    exact ⟨_, 0, and4_isRect hx hy hp1 hp2 hsw, isRect_zero, hsw, subM_zero_Tm, (Nat.or_zero _).symm⟩
              rcases huv with ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩
              · exact hstep u.eval v (base_of_gates0 hu0) hv1 hsq
              · rw [Nat.and_comm u.eval v.eval] at hsq ⊢
                exact hstep v.eval u (base_of_gates0 hv0) hu1 hsq
        rcases hlr with ⟨hl0, hr2⟩ | ⟨hl2, hr0⟩ | ⟨hl1, hr1⟩
        · exact hand02 l.eval r (base_of_gates0 hl0) hr2 hsub
        · rw [Nat.and_comm] at hsub ⊢; exact hand02 r.eval l (base_of_gates0 hr0) hl2 hsub
        · cases l with
          | row _ => simp [Expr.gates] at hl1
          | col _ => simp [Expr.gates] at hl1
          | node opl p1 q1 =>
            cases r with
            | row _ => simp [Expr.gates] at hr1
            | col _ => simp [Expr.gates] at hr1
            | node opr p2 q2 =>
              simp only [Expr.gates] at hl1 hr1
              have hp1 : p1.eval ∈ baseN := base_of_gates0 (by omega)
              have hq1 : q1.eval ∈ baseN := base_of_gates0 (by omega)
              have hp2 : p2.eval ∈ baseN := base_of_gates0 (by omega)
              have hq2 : q2.eval ∈ baseN := base_of_gates0 (by omega)
              have hand_g1_g1 : ∀ (x y z w : Nat), x ∈ baseN → y ∈ baseN → z ∈ baseN → w ∈ baseN →
                  subM ((x &&& y) &&& (z ||| w)) Tm → IsTwoRect ((x &&& y) &&& (z ||| w)) := by
                intro x y z w hx hy hz hw hsz
                rw [and_or_distrib_left] at hsz ⊢
                obtain ⟨h1, h2'⟩ := (subM_or_iff (Nat.and_lt_two_pow _ (baseN_lt hz)) (Nat.and_lt_two_pow _ (baseN_lt hw))).mp hsz
                exact ⟨(x &&& y) &&& z, (x &&& y) &&& w, and3_isRect hx hy hz h1, and3_isRect hx hy hw h2', h1, h2', rfl⟩
              cases opl <;> cases opr
              · simp only [Expr.eval, bop, Bool.false_eq_true, ↓reduceIte] at hsub ⊢
                have hdist : (p1.eval ||| q1.eval) &&& (p2.eval ||| q2.eval) =
                    ((p1.eval &&& p2.eval) ||| (p1.eval &&& q2.eval)) ||| ((q1.eval &&& p2.eval) ||| (q1.eval &&& q2.eval)) := by
                  apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Nat.testBit_or]; grind
                rcases hp1 with ⟨a1, ha1, hp1e⟩ | ⟨a1, ha1, hp1e⟩ <;> rcases hq1 with ⟨b1, hb1, hq1e⟩ | ⟨b1, hb1, hq1e⟩
                · rw [hp1e, hq1e, rMask_or a1 b1 ha1 hb1] at hsub ⊢
                  have h' := base_and_g1_sub (Or.inl ⟨a1 ||| b1, or_lt32 ha1 hb1, rfl⟩) (e := .node false p2 q2) (by simp [Expr.gates]; omega) (by simpa [Expr.eval, bop] using hsub)
                  exact ⟨_, 0, by simpa [Expr.eval, bop] using h', isRect_zero, hsub, subM_zero_Tm, (Nat.or_zero _).symm⟩
                · rcases hp2 with ⟨a2, ha2, hp2e⟩ | ⟨a2, ha2, hp2e⟩ <;> rcases hq2 with ⟨b2, hb2, hq2e⟩ | ⟨b2, hb2, hq2e⟩
                  · rw [hp2e, hq2e, rMask_or a2 b2 ha2 hb2, Nat.and_comm] at hsub ⊢
                    have h' := base_and_g1_sub (Or.inl ⟨a2 ||| b2, or_lt32 ha2 hb2, rfl⟩) (e := .node false p1 q1) (by simp [Expr.gates]; omega) (by simpa [Expr.eval, bop, hp1e, hq1e] using hsub)
                    exact ⟨_, 0, by simpa [Expr.eval, bop, hp1e, hq1e] using h', isRect_zero, hsub, subM_zero_Tm, (Nat.or_zero _).symm⟩
                  · rw [hdist, hp1e, hq1e, hp2e, hq2e] at hsub ⊢
                    obtain ⟨t1, t2⟩ := (subM_or_iff (Nat.or_lt_two_pow (Nat.and_lt_two_pow _ (rMask_lt a2)) (Nat.and_lt_two_pow _ (cMask_lt b2)))
                                                   (Nat.or_lt_two_pow (Nat.and_lt_two_pow _ (rMask_lt a2)) (Nat.and_lt_two_pow _ (cMask_lt b2)))).mp hsub
                    obtain ⟨h11, h12⟩ := (subM_or_iff (Nat.and_lt_two_pow _ (rMask_lt a2)) (Nat.and_lt_two_pow _ (cMask_lt b2))).mp t1
                    obtain ⟨h21, h22⟩ := (subM_or_iff (Nat.and_lt_two_pow _ (rMask_lt a2)) (Nat.and_lt_two_pow _ (cMask_lt b2))).mp t2
                    rw [rMask_and a1 a2 ha1 ha2] at h11 ⊢; rw [cMask_and b1 b2 hb1 hb2] at h22 ⊢
                    rw [rMask_sub_Tm (and_lt32 ha2) h11, cMask_sub_Tm (and_lt32 hb2) h22, Nat.zero_or, Nat.or_zero]
                    exact ⟨_, _, ⟨a1, ha1, b2, hb2, rfl⟩, ⟨a2, ha2, b1, hb1, Nat.and_comm _ _⟩, h12, h21, rfl⟩
                  · rw [hdist, hp1e, hq1e, hp2e, hq2e] at hsub ⊢
                    obtain ⟨t1, t2⟩ := (subM_or_iff (Nat.or_lt_two_pow (Nat.and_lt_two_pow _ (cMask_lt a2)) (Nat.and_lt_two_pow _ (rMask_lt b2)))
                                                   (Nat.or_lt_two_pow (Nat.and_lt_two_pow _ (cMask_lt a2)) (Nat.and_lt_two_pow _ (rMask_lt b2)))).mp hsub
                    obtain ⟨h11, h12⟩ := (subM_or_iff (Nat.and_lt_two_pow _ (cMask_lt a2)) (Nat.and_lt_two_pow _ (rMask_lt b2))).mp t1
                    obtain ⟨h21, h22⟩ := (subM_or_iff (Nat.and_lt_two_pow _ (cMask_lt a2)) (Nat.and_lt_two_pow _ (rMask_lt b2))).mp t2
                    rw [rMask_and a1 b2 ha1 hb2] at h12 ⊢; rw [cMask_and b1 a2 hb1 ha2] at h21 ⊢
                    rw [rMask_sub_Tm (and_lt32 hb2) h12, cMask_sub_Tm (and_lt32 ha2) h21, Nat.or_zero, Nat.zero_or]
                    exact ⟨_, _, ⟨a1, ha1, a2, ha2, rfl⟩, ⟨b2, hb2, b1, hb1, Nat.and_comm _ _⟩, h11, h22, rfl⟩
                  · rw [hp2e, hq2e, cMask_or a2 b2 ha2 hb2, Nat.and_comm] at hsub ⊢
                    have h' := base_and_g1_sub (Or.inr ⟨a2 ||| b2, or_lt32 ha2 hb2, rfl⟩) (e := .node false p1 q1) (by simp [Expr.gates]; omega) (by simpa [Expr.eval, bop, hp1e, hq1e] using hsub)
                    exact ⟨_, 0, by simpa [Expr.eval, bop, hp1e, hq1e] using h', isRect_zero, hsub, subM_zero_Tm, (Nat.or_zero _).symm⟩
                · rcases hp2 with ⟨a2, ha2, hp2e⟩ | ⟨a2, ha2, hp2e⟩ <;> rcases hq2 with ⟨b2, hb2, hq2e⟩ | ⟨b2, hb2, hq2e⟩
                  · rw [hp2e, hq2e, rMask_or a2 b2 ha2 hb2, Nat.and_comm] at hsub ⊢
                    have h' := base_and_g1_sub (Or.inl ⟨a2 ||| b2, or_lt32 ha2 hb2, rfl⟩) (e := .node false p1 q1) (by simp [Expr.gates]; omega) (by simpa [Expr.eval, bop, hp1e, hq1e] using hsub)
                    exact ⟨_, 0, by simpa [Expr.eval, bop, hp1e, hq1e] using h', isRect_zero, hsub, subM_zero_Tm, (Nat.or_zero _).symm⟩
                  · rw [hdist, hp1e, hq1e, hp2e, hq2e] at hsub ⊢
                    obtain ⟨t1, t2⟩ := (subM_or_iff (Nat.or_lt_two_pow (Nat.and_lt_two_pow _ (rMask_lt a2)) (Nat.and_lt_two_pow _ (cMask_lt b2)))
                                                   (Nat.or_lt_two_pow (Nat.and_lt_two_pow _ (rMask_lt a2)) (Nat.and_lt_two_pow _ (cMask_lt b2)))).mp hsub
                    obtain ⟨h11, h12⟩ := (subM_or_iff (Nat.and_lt_two_pow _ (rMask_lt a2)) (Nat.and_lt_two_pow _ (cMask_lt b2))).mp t1
                    obtain ⟨h21, h22⟩ := (subM_or_iff (Nat.and_lt_two_pow _ (rMask_lt a2)) (Nat.and_lt_two_pow _ (cMask_lt b2))).mp t2
                    rw [cMask_and a1 b2 ha1 hb2] at h12 ⊢; rw [rMask_and b1 a2 hb1 ha2] at h21 ⊢
                    rw [cMask_sub_Tm (and_lt32 hb2) h12, rMask_sub_Tm (and_lt32 ha2) h21, Nat.or_zero, Nat.zero_or]
                    exact ⟨_, _, ⟨a2, ha2, a1, ha1, Nat.and_comm _ _⟩, ⟨b1, hb1, b2, hb2, rfl⟩, h11, h22, rfl⟩
                  · rw [hdist, hp1e, hq1e, hp2e, hq2e] at hsub ⊢
                    obtain ⟨t1, t2⟩ := (subM_or_iff (Nat.or_lt_two_pow (Nat.and_lt_two_pow _ (cMask_lt a2)) (Nat.and_lt_two_pow _ (rMask_lt b2)))
                                                   (Nat.or_lt_two_pow (Nat.and_lt_two_pow _ (cMask_lt a2)) (Nat.and_lt_two_pow _ (rMask_lt b2)))).mp hsub
                    obtain ⟨h11, h12⟩ := (subM_or_iff (Nat.and_lt_two_pow _ (cMask_lt a2)) (Nat.and_lt_two_pow _ (rMask_lt b2))).mp t1
                    obtain ⟨h21, h22⟩ := (subM_or_iff (Nat.and_lt_two_pow _ (cMask_lt a2)) (Nat.and_lt_two_pow _ (rMask_lt b2))).mp t2
                    rw [cMask_and a1 a2 ha1 ha2] at h11 ⊢; rw [rMask_and b1 b2 hb1 hb2] at h22 ⊢
                    rw [cMask_sub_Tm (and_lt32 ha2) h11, rMask_sub_Tm (and_lt32 hb2) h22, Nat.zero_or, Nat.or_zero]
                    exact ⟨_, _, ⟨b2, hb2, a1, ha1, Nat.and_comm _ _⟩, ⟨b1, hb1, a2, ha2, rfl⟩, h12, h21, rfl⟩
                  · rw [hp2e, hq2e, cMask_or a2 b2 ha2 hb2, Nat.and_comm] at hsub ⊢
                    have h' := base_and_g1_sub (Or.inr ⟨a2 ||| b2, or_lt32 ha2 hb2, rfl⟩) (e := .node false p1 q1) (by simp [Expr.gates]; omega) (by simpa [Expr.eval, bop, hp1e, hq1e] using hsub)
                    exact ⟨_, 0, by simpa [Expr.eval, bop, hp1e, hq1e] using h', isRect_zero, hsub, subM_zero_Tm, (Nat.or_zero _).symm⟩
                · rw [hp1e, hq1e, cMask_or a1 b1 ha1 hb1] at hsub ⊢
                  have h' := base_and_g1_sub (Or.inr ⟨a1 ||| b1, or_lt32 ha1 hb1, rfl⟩) (e := .node false p2 q2) (by simp [Expr.gates]; omega) (by simpa [Expr.eval, bop] using hsub)
                  exact ⟨_, 0, by simpa [Expr.eval, bop] using h', isRect_zero, hsub, subM_zero_Tm, (Nat.or_zero _).symm⟩
              · simp only [Expr.eval, bop, Bool.false_eq_true, ↓reduceIte] at hsub ⊢
                rw [Nat.and_comm] at hsub ⊢; exact hand_g1_g1 p2.eval q2.eval p1.eval q1.eval hp2 hq2 hp1 hq1 hsub
              · simp only [Expr.eval, bop, Bool.false_eq_true, ↓reduceIte] at hsub ⊢
                exact hand_g1_g1 p1.eval q1.eval p2.eval q2.eval hp1 hq1 hp2 hq2 hsub
              · simp only [Expr.eval, bop, ↓reduceIte] at hsub ⊢
                rw [← Nat.and_assoc] at hsub ⊢
                exact ⟨_, 0, and4_isRect hp1 hq1 hp2 hq2 hsub, isRect_zero, hsub, subM_zero_Tm, (Nat.or_zero _).symm⟩

theorem expr_le3_sup {e : Expr} (hg : e.gates ≤ 3) (hsup : subM Tm e.eval) : IsTwoCorect e.eval := by
  by_cases h2 : e.gates ≤ 2
  · exact ⟨e.eval, ALL, expr_le2_sup h2 hsup, isCorect_ALL, hsup, subM_Tm_ALL, (and_ALL_eq e.eval_lt).symm⟩
  · cases e with
    | row _ => simp [Expr.gates] at h2
    | col _ => simp [Expr.gates] at h2
    | node op l r =>
      simp only [Expr.gates] at hg h2
      have hlr : (l.gates = 0 ∧ r.gates = 2) ∨ (l.gates = 2 ∧ r.gates = 0) ∨ (l.gates = 1 ∧ r.gates = 1) := by omega
      cases op
      · simp only [Expr.eval, bop, Bool.false_eq_true, ↓reduceIte] at hsup ⊢
        have hor02 : ∀ (x : Nat) (q : Expr), x ∈ baseN → q.gates = 2 → subM Tm (x ||| q.eval) → IsTwoCorect (x ||| q.eval) := by
          intro x q hx hq hsq
          cases q with
          | row _ => simp [Expr.gates] at hq
          | col _ => simp [Expr.gates] at hq
          | node opq u v =>
            simp only [Expr.gates] at hq
            have huv : (u.gates = 0 ∧ v.gates = 1) ∨ (u.gates = 1 ∧ v.gates = 0) := by omega
            cases opq
            · simp only [Expr.eval, bop, Bool.false_eq_true, ↓reduceIte] at hsq ⊢
              have hstep : ∀ (y : Nat) (w : Expr), y ∈ baseN → w.gates = 1 → subM Tm (x ||| (y ||| w.eval)) → IsTwoCorect (x ||| (y ||| w.eval)) := by
                intro y w hy hw hsw
                rw [← Nat.or_assoc] at hsw ⊢
                cases w with
                | row _ => simp [Expr.gates] at hw
                | col _ => simp [Expr.gates] at hw
                | node opw p1 p2 =>
                  simp only [Expr.gates] at hw
                  have hp1 : p1.eval ∈ baseN := base_of_gates0 (by omega)
                  have hp2 : p2.eval ∈ baseN := base_of_gates0 (by omega)
                  cases opw
                  · simp only [Expr.eval, bop, Bool.false_eq_true, ↓reduceIte] at hsw ⊢
                    rw [← Nat.or_assoc] at hsw ⊢
                    exact ⟨_, ALL, or4_isCorect hx hy hp1 hp2 hsw, isCorect_ALL, hsw, subM_Tm_ALL,
                      (and_ALL_eq (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (baseN_lt hx) (baseN_lt hy)) p1.eval_lt) p2.eval_lt)).symm⟩
                  · simp only [Expr.eval, bop, ↓reduceIte] at hsw ⊢
                    rw [or_and_distrib_left] at hsw ⊢
                    obtain ⟨h1, h2'⟩ := (subM_and_iff (by decide : Tm < 2 ^ 25)).mp hsw
                    exact ⟨(x ||| y) ||| p1.eval, (x ||| y) ||| p2.eval, or3_isCorect hx hy hp1 h1, or3_isCorect hx hy hp2 h2', h1, h2', rfl⟩
              rcases huv with ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩
              · exact hstep u.eval v (base_of_gates0 hu0) hv1 hsq
              · rw [Nat.or_comm u.eval v.eval] at hsq ⊢
                exact hstep v.eval u (base_of_gates0 hv0) hu1 hsq
            · simp only [Expr.eval, bop, ↓reduceIte] at hsq ⊢
              rw [or_and_distrib_left] at hsq ⊢
              obtain ⟨h1, h2'⟩ := (subM_and_iff (by decide : Tm < 2 ^ 25)).mp hsq
              have hcor : ∀ (e1 : Expr), e1.gates ≤ 1 → subM Tm (x ||| e1.eval) → IsCorect (x ||| e1.eval) := by
                intro e1 he1 hs1
                by_cases he0 : e1.gates = 0
                · exact base_or_base_isCorect hx (base_of_gates0 he0) hs1
                · exact base_or_g1_sup hx (by omega) hs1
              exact ⟨x ||| u.eval, x ||| v.eval, hcor u (by omega) h1, hcor v (by omega) h2', h1, h2', rfl⟩
        rcases hlr with ⟨hl0, hr2⟩ | ⟨hl2, hr0⟩ | ⟨hl1, hr1⟩
        · exact hor02 l.eval r (base_of_gates0 hl0) hr2 hsup
        · rw [Nat.or_comm] at hsup ⊢; exact hor02 r.eval l (base_of_gates0 hr0) hl2 hsup
        · cases l with
          | row _ => simp [Expr.gates] at hl1
          | col _ => simp [Expr.gates] at hl1
          | node opl p1 q1 =>
            cases r with
            | row _ => simp [Expr.gates] at hr1
            | col _ => simp [Expr.gates] at hr1
            | node opr p2 q2 =>
              simp only [Expr.gates] at hl1 hr1
              have hp1 : p1.eval ∈ baseN := base_of_gates0 (by omega)
              have hq1 : q1.eval ∈ baseN := base_of_gates0 (by omega)
              have hp2 : p2.eval ∈ baseN := base_of_gates0 (by omega)
              have hq2 : q2.eval ∈ baseN := base_of_gates0 (by omega)
              have hor_g1_g1 : ∀ (x y z w : Nat), x ∈ baseN → y ∈ baseN → z ∈ baseN → w ∈ baseN →
                  subM Tm ((x ||| y) ||| (z &&& w)) → IsTwoCorect ((x ||| y) ||| (z &&& w)) := by
                intro x y z w hx hy hz hw hsz
                rw [or_and_distrib_left] at hsz ⊢
                obtain ⟨h1, h2'⟩ := (subM_and_iff (by decide : Tm < 2 ^ 25)).mp hsz
                exact ⟨(x ||| y) ||| z, (x ||| y) ||| w, or3_isCorect hx hy hz h1, or3_isCorect hx hy hw h2', h1, h2', rfl⟩
              cases opl <;> cases opr
              · simp only [Expr.eval, bop, Bool.false_eq_true, ↓reduceIte] at hsup ⊢
                rw [← Nat.or_assoc] at hsup ⊢
                exact ⟨_, ALL, or4_isCorect hp1 hq1 hp2 hq2 hsup, isCorect_ALL, hsup, subM_Tm_ALL,
                  (and_ALL_eq (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow p1.eval_lt q1.eval_lt) p2.eval_lt) q2.eval_lt)).symm⟩
              · simp only [Expr.eval, bop, Bool.false_eq_true, ↓reduceIte] at hsup ⊢
                exact hor_g1_g1 p1.eval q1.eval p2.eval q2.eval hp1 hq1 hp2 hq2 hsup
              · simp only [Expr.eval, bop, Bool.false_eq_true, ↓reduceIte] at hsup ⊢
                rw [Nat.or_comm] at hsup ⊢; exact hor_g1_g1 p2.eval q2.eval p1.eval q1.eval hp2 hq2 hp1 hq1 hsup
              · simp only [Expr.eval, bop, ↓reduceIte] at hsup ⊢
                have hdist : (p1.eval &&& q1.eval) ||| (p2.eval &&& q2.eval) =
                    ((p1.eval ||| p2.eval) &&& (p1.eval ||| q2.eval)) &&& ((q1.eval ||| p2.eval) &&& (q1.eval ||| q2.eval)) := by
                  apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Nat.testBit_or]; grind
                rcases hp1 with ⟨a1, ha1, hp1e⟩ | ⟨a1, ha1, hp1e⟩ <;> rcases hq1 with ⟨b1, hb1, hq1e⟩ | ⟨b1, hb1, hq1e⟩
                · rw [hp1e, hq1e, rMask_and a1 b1 ha1 hb1] at hsup ⊢
                  have h' := base_or_g1_sup (Or.inl ⟨a1 &&& b1, and_lt32 hb1, rfl⟩) (e := .node true p2 q2) (by simp [Expr.gates]; omega) (by simpa [Expr.eval, bop] using hsup)
                  exact ⟨_, ALL, by simpa [Expr.eval, bop] using h', isCorect_ALL, hsup, subM_Tm_ALL,
                    (and_ALL_eq (Nat.or_lt_two_pow (rMask_lt _) (Nat.and_lt_two_pow _ q2.eval_lt))).symm⟩
                · rcases hp2 with ⟨a2, ha2, hp2e⟩ | ⟨a2, ha2, hp2e⟩ <;> rcases hq2 with ⟨b2, hb2, hq2e⟩ | ⟨b2, hb2, hq2e⟩
                  · rw [hp2e, hq2e, rMask_and a2 b2 ha2 hb2, Nat.or_comm] at hsup ⊢
                    have h' := base_or_g1_sup (Or.inl ⟨a2 &&& b2, and_lt32 hb2, rfl⟩) (e := .node true p1 q1) (by simp [Expr.gates]; omega) (by simpa [Expr.eval, bop, hp1e, hq1e] using hsup)
                    exact ⟨_, ALL, by simpa [Expr.eval, bop, hp1e, hq1e] using h', isCorect_ALL, hsup, subM_Tm_ALL,
                      (and_ALL_eq (Nat.or_lt_two_pow (rMask_lt _) (Nat.and_lt_two_pow _ (by rw [hq1e]; exact cMask_lt b1)))).symm⟩
                  · rw [hdist, hp1e, hq1e, hp2e, hq2e] at hsup ⊢
                    obtain ⟨t1, t2⟩ := (subM_and_iff (by decide : Tm < 2 ^ 25)).mp hsup
                    obtain ⟨h11, h12⟩ := (subM_and_iff (by decide : Tm < 2 ^ 25)).mp t1
                    obtain ⟨h21, h22⟩ := (subM_and_iff (by decide : Tm < 2 ^ 25)).mp t2
                    rw [rMask_or a1 a2 ha1 ha2] at h11 ⊢; rw [cMask_or b1 b2 hb1 hb2] at h22 ⊢
                    rw [Tm_sub_rMask (or_lt32 ha1 ha2) h11, Tm_sub_cMask (or_lt32 hb1 hb2) h22,
                      ALL_and_eq (Nat.or_lt_two_pow (rMask_lt a1) (cMask_lt b2)), and_ALL_eq (Nat.or_lt_two_pow (cMask_lt b1) (rMask_lt a2))]
                    exact ⟨_, _, ⟨a1, ha1, b2, hb2, rfl⟩, ⟨a2, ha2, b1, hb1, Nat.or_comm _ _⟩, h12, h21, rfl⟩
                  · rw [hdist, hp1e, hq1e, hp2e, hq2e] at hsup ⊢
                    obtain ⟨t1, t2⟩ := (subM_and_iff (by decide : Tm < 2 ^ 25)).mp hsup
                    obtain ⟨h11, h12⟩ := (subM_and_iff (by decide : Tm < 2 ^ 25)).mp t1
                    obtain ⟨h21, h22⟩ := (subM_and_iff (by decide : Tm < 2 ^ 25)).mp t2
                    rw [rMask_or a1 b2 ha1 hb2] at h12 ⊢; rw [cMask_or b1 a2 hb1 ha2] at h21 ⊢
                    rw [Tm_sub_rMask (or_lt32 ha1 hb2) h12, Tm_sub_cMask (or_lt32 hb1 ha2) h21,
                      and_ALL_eq (Nat.or_lt_two_pow (rMask_lt a1) (cMask_lt a2)), ALL_and_eq (Nat.or_lt_two_pow (cMask_lt b1) (rMask_lt b2))]
                    exact ⟨_, _, ⟨a1, ha1, a2, ha2, rfl⟩, ⟨b2, hb2, b1, hb1, Nat.or_comm _ _⟩, h11, h22, rfl⟩
                  · rw [hp2e, hq2e, cMask_and a2 b2 ha2 hb2, Nat.or_comm] at hsup ⊢
                    have h' := base_or_g1_sup (Or.inr ⟨a2 &&& b2, and_lt32 hb2, rfl⟩) (e := .node true p1 q1) (by simp [Expr.gates]; omega) (by simpa [Expr.eval, bop, hp1e, hq1e] using hsup)
                    exact ⟨_, ALL, by simpa [Expr.eval, bop, hp1e, hq1e] using h', isCorect_ALL, hsup, subM_Tm_ALL,
                      (and_ALL_eq (Nat.or_lt_two_pow (cMask_lt _) (Nat.and_lt_two_pow _ (by rw [hq1e]; exact cMask_lt b1)))).symm⟩
                · rcases hp2 with ⟨a2, ha2, hp2e⟩ | ⟨a2, ha2, hp2e⟩ <;> rcases hq2 with ⟨b2, hb2, hq2e⟩ | ⟨b2, hb2, hq2e⟩
                  · rw [hp2e, hq2e, rMask_and a2 b2 ha2 hb2, Nat.or_comm] at hsup ⊢
                    have h' := base_or_g1_sup (Or.inl ⟨a2 &&& b2, and_lt32 hb2, rfl⟩) (e := .node true p1 q1) (by simp [Expr.gates]; omega) (by simpa [Expr.eval, bop, hp1e, hq1e] using hsup)
                    exact ⟨_, ALL, by simpa [Expr.eval, bop, hp1e, hq1e] using h', isCorect_ALL, hsup, subM_Tm_ALL,
                      (and_ALL_eq (Nat.or_lt_two_pow (rMask_lt _) (Nat.and_lt_two_pow _ (by rw [hq1e]; exact rMask_lt b1)))).symm⟩
                  · rw [hdist, hp1e, hq1e, hp2e, hq2e] at hsup ⊢
                    obtain ⟨t1, t2⟩ := (subM_and_iff (by decide : Tm < 2 ^ 25)).mp hsup
                    obtain ⟨h11, h12⟩ := (subM_and_iff (by decide : Tm < 2 ^ 25)).mp t1
                    obtain ⟨h21, h22⟩ := (subM_and_iff (by decide : Tm < 2 ^ 25)).mp t2
                    rw [cMask_or a1 b2 ha1 hb2] at h12 ⊢; rw [rMask_or b1 a2 hb1 ha2] at h21 ⊢
                    rw [Tm_sub_cMask (or_lt32 ha1 hb2) h12, Tm_sub_rMask (or_lt32 hb1 ha2) h21,
                      and_ALL_eq (Nat.or_lt_two_pow (cMask_lt a1) (rMask_lt a2)), ALL_and_eq (Nat.or_lt_two_pow (rMask_lt b1) (cMask_lt b2))]
                    exact ⟨_, _, ⟨a2, ha2, a1, ha1, Nat.or_comm _ _⟩, ⟨b1, hb1, b2, hb2, rfl⟩, h11, h22, rfl⟩
                  · rw [hdist, hp1e, hq1e, hp2e, hq2e] at hsup ⊢
                    obtain ⟨t1, t2⟩ := (subM_and_iff (by decide : Tm < 2 ^ 25)).mp hsup
                    obtain ⟨h11, h12⟩ := (subM_and_iff (by decide : Tm < 2 ^ 25)).mp t1
                    obtain ⟨h21, h22⟩ := (subM_and_iff (by decide : Tm < 2 ^ 25)).mp t2
                    rw [cMask_or a1 a2 ha1 ha2] at h11 ⊢; rw [rMask_or b1 b2 hb1 hb2] at h22 ⊢
                    rw [Tm_sub_cMask (or_lt32 ha1 ha2) h11, Tm_sub_rMask (or_lt32 hb1 hb2) h22,
                      ALL_and_eq (Nat.or_lt_two_pow (cMask_lt a1) (rMask_lt b2)), and_ALL_eq (Nat.or_lt_two_pow (rMask_lt b1) (cMask_lt a2))]
                    exact ⟨_, _, ⟨b2, hb2, a1, ha1, Nat.or_comm _ _⟩, ⟨b1, hb1, a2, ha2, rfl⟩, h12, h21, rfl⟩
                  · rw [hp2e, hq2e, cMask_and a2 b2 ha2 hb2, Nat.or_comm] at hsup ⊢
                    have h' := base_or_g1_sup (Or.inr ⟨a2 &&& b2, and_lt32 hb2, rfl⟩) (e := .node true p1 q1) (by simp [Expr.gates]; omega) (by simpa [Expr.eval, bop, hp1e, hq1e] using hsup)
                    exact ⟨_, ALL, by simpa [Expr.eval, bop, hp1e, hq1e] using h', isCorect_ALL, hsup, subM_Tm_ALL,
                      (and_ALL_eq (Nat.or_lt_two_pow (cMask_lt _) (Nat.and_lt_two_pow _ (by rw [hq1e]; exact rMask_lt b1)))).symm⟩
                · rw [hp1e, hq1e, cMask_and a1 b1 ha1 hb1] at hsup ⊢
                  have h' := base_or_g1_sup (Or.inr ⟨a1 &&& b1, and_lt32 hb1, rfl⟩) (e := .node true p2 q2) (by simp [Expr.gates]; omega) (by simpa [Expr.eval, bop] using hsup)
                  exact ⟨_, ALL, by simpa [Expr.eval, bop] using h', isCorect_ALL, hsup, subM_Tm_ALL,
                    (and_ALL_eq (Nat.or_lt_two_pow (cMask_lt _) (Nat.and_lt_two_pow _ q2.eval_lt))).symm⟩
      · simp only [Expr.eval, bop, ↓reduceIte] at hsup ⊢
        obtain ⟨h1, h2'⟩ := (subM_and_iff (by decide : Tm < 2 ^ 25)).mp hsup
        exact ⟨l.eval, r.eval, expr_le2_sup (by omega) h1, expr_le2_sup (by omega) h2', h1, h2', rfl⟩

def maxRects : List Nat := [160, 9216, 33825, 98307, 622592, 2162690, 4194432, 8396800, 19464192, 31457280]
def minCorects : List Nat := [32505855, 33161203, 33292023, 33419259, 33531903, 33533931, 33535423, 33537519, 33553599, 33553639, 33554403]

theorem maxRects_sub : maxRects.all (fun M => decide (M < 2 ^ 25) && ((M &&& NTm) == 0)) = true := by decide
theorem minCorects_sup : minCorects.all (fun N => decide (N < 2 ^ 25) && ((Tm &&& (ALL ^^^ N)) == 0)) = true := by decide

theorem rect_covered_by_max :
    (List.range 32).all (fun a => (List.range 32).all (fun b =>
      let x := rMask a &&& cMask b
      if x &&& NTm == 0 then maxRects.any (fun M => (x &&& (ALL ^^^ M)) == 0) else true)) = true := by
  decide +kernel

theorem corect_covered_by_min :
    (List.range 32).all (fun a => (List.range 32).all (fun b =>
      let x := rMask a ||| cMask b
      if Tm &&& (ALL ^^^ x) == 0 then minCorects.any (fun N => (N &&& (ALL ^^^ x)) == 0) else true)) = true := by
  decide +kernel

def submasks : List Nat → Nat → List Nat
  | [], acc => [acc]
  | b :: bs, acc => submasks bs acc ++ submasks bs (acc ||| b)

def bitList (x : Nat) : List Nat :=
  (List.range 25).filterMap (fun i => if x.testBit i then some (2 ^ i) else none)

def checkAllSubY (X : Nat) (p : Nat → Bool) : Bool :=
  let req := Tm ^^^ X
  (submasks (bitList X) req).all p

def checkAllSupY (X : Nat) (p : Nat → Bool) : Bool :=
  let x0 := ALL ^^^ X
  let req0 := NTm ^^^ x0
  (submasks (bitList x0) req0).all (fun z0 => p (ALL ^^^ z0))

def checkPairsMax (p : Nat → Bool) : List Nat → Bool
  | [] => true
  | m :: ms => checkAllSubY m p && ms.all (fun m2 => checkAllSubY (m ||| m2) p) && checkPairsMax p ms

def checkPairsMin (p : Nat → Bool) : List Nat → Bool
  | [] => true
  | n :: ns => checkAllSupY n p && ns.all (fun n2 => checkAllSupY (n &&& n2) p) && checkPairsMin p ns

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l1_sub_ok : maxRects.all (fun M => checkAllSubY M hasG4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l1_sup_ok : minCorects.all (fun N => checkAllSupY N (fun Y => Y == Y1 || Y == Y2 || hasG4 Y)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem l3_sub_ok : checkPairsMax hasG3 maxRects = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem l3_sup_ok : checkPairsMin hasG3 minCorects = true := by decide +kernel

theorem checkPairsMax_sound {p : Nat → Bool} : ∀ {L : List Nat}, checkPairsMax p L = true →
    ∀ m1 ∈ L, ∀ m2 ∈ L, checkAllSubY (m1 ||| m2) p = true
  | [], _, _, h, _, _ => by simp at h
  | m :: ms, h, m1, hm1, m2, hm2 => by
    simp only [checkPairsMax, Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_cons.mp hm1 with rfl | hm1' <;> rcases List.mem_cons.mp hm2 with rfl | hm2'
    · rw [Nat.or_self]; exact h.1.1
    · exact h.1.2 m2 hm2'
    · rw [Nat.or_comm]; exact h.1.2 m1 hm1'
    · exact checkPairsMax_sound h.2 m1 hm1' m2 hm2'

theorem checkPairsMin_sound {p : Nat → Bool} : ∀ {L : List Nat}, checkPairsMin p L = true →
    ∀ n1 ∈ L, ∀ n2 ∈ L, checkAllSupY (n1 &&& n2) p = true
  | [], _, _, h, _, _ => by simp at h
  | n :: ns, h, n1, hn1, n2, hn2 => by
    simp only [checkPairsMin, Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_cons.mp hn1 with rfl | hn1' <;> rcases List.mem_cons.mp hn2 with rfl | hn2'
    · rw [Nat.and_self]; exact h.1.1
    · exact h.1.2 n2 hn2'
    · rw [Nat.and_comm]; exact h.1.2 n1 hn1'
    · exact checkPairsMin_sound h.2 n1 hn1' n2 hn2'

theorem mem_submasks {req X Y : Nat} (hreq : req < 2 ^ 25) (hY : Y < 2 ^ 25)
    (h1 : ∀ p < 25, req.testBit p = true → Y.testBit p = true)
    (h2 : ∀ p < 25, Y.testBit p = true → req.testBit p = true ∨ X.testBit p = true) :
    Y ∈ submasks (bitList X) req := by
  have hgen : ∀ (bs : List Nat) (acc : Nat),
      (∀ b ∈ bs, ∃ i < 25, b = 2 ^ i) →
      (∀ i < 25, acc.testBit i = true → Y.testBit i = true) →
      (∀ i < 25, Y.testBit i = true → acc.testBit i = true ∨ 2 ^ i ∈ bs) →
      acc < 2 ^ 25 →
      Y ∈ submasks bs acc := by
    intro bs
    induction bs with
    | nil =>
      intro acc _ ha hy hacc
      simp only [submasks, List.mem_singleton]
      apply Nat.eq_of_testBit_eq; intro i
      by_cases hi : i < 25
      · cases hyi : Y.testBit i with
        | false =>
          cases hai : acc.testBit i with
          | false => rfl
          | true => exact absurd (ha i hi hai) (by simp [hyi])
        | true =>
          rcases hy i hi hyi with h | h
          · exact h.symm
          · simp at h
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hY (Nat.pow_le_pow_right (by omega) (by omega))),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by omega) (by omega)))]
    | cons b bs ih =>
      intro acc hbs ha hy hacc
      obtain ⟨k, hk, rfl⟩ := hbs b (by simp)
      simp only [submasks, List.mem_append]
      by_cases hyk : Y.testBit k = true
      · right
        refine ih (acc ||| 2 ^ k) (fun z hz => hbs z (List.mem_cons_of_mem _ hz)) ?_ ?_
          (Nat.or_lt_two_pow hacc (Nat.pow_lt_pow_right (by omega) hk))
        · intro i hi hbit
          rw [Nat.testBit_or, Nat.testBit_two_pow] at hbit
          rcases Bool.or_eq_true_iff.mp hbit with h | h
          · exact ha i hi h
          · have : k = i := of_decide_eq_true h
            subst this; exact hyk
        · intro i hi hbit
          rcases hy i hi hbit with h | h
          · left; rw [Nat.testBit_or, h]; rfl
          · rcases List.mem_cons.mp h with heq | hmem
            · have : i = k := Nat.pow_right_injective (by omega : 2 ≤ 2) heq
              subst this; left; rw [Nat.testBit_or, Nat.testBit_two_pow]; simp
            · right; exact hmem
      · left
        refine ih acc (fun z hz => hbs z (List.mem_cons_of_mem _ hz)) ha ?_ hacc
        intro i hi hbit
        rcases hy i hi hbit with h | h
        · exact Or.inl h
        · rcases List.mem_cons.mp h with heq | hmem
          · have : i = k := Nat.pow_right_injective (by omega : 2 ≤ 2) heq
            subst this; exact absurd hbit (by simp [hyk])
          · exact Or.inr hmem
  exact hgen (bitList X) req
    (fun b hb => by
      simp only [bitList, List.mem_filterMap, List.mem_range] at hb
      obtain ⟨i, hi, hif⟩ := hb
      split_ifs at hif; cases hif; exact ⟨i, hi, rfl⟩)
    h1
    (fun i hi hyi => by
      rcases h2 i hi hyi with h | h
      · exact Or.inl h
      · right; simp only [bitList, List.mem_filterMap, List.mem_range]
        exact ⟨i, hi, by simp [h]⟩)
    hreq

theorem checkAllSubY_sound {X Y : Nat} {p : Nat → Bool}
    (hX_lt : X < 2 ^ 25) (hX_sub : subM X Tm) (hY_lt : Y < 2 ^ 25)
    (hY_sub : subM Y Tm) (hor : X ||| Y = Tm) (hchk : checkAllSubY X p = true) : p Y = true := by
  have hmem : Y ∈ submasks (bitList X) (Tm ^^^ X) := by
    refine mem_submasks (Nat.xor_lt_two_pow (by decide : Tm < 2 ^ 25) hX_lt) hY_lt ?_ ?_
    · intro i hi hbit
      rw [Nat.testBit_xor] at hbit
      have hX_imp := (subM_testBit hX_lt).mp hX_sub i hi
      have hor_i := congrArg (fun z => z.testBit i) hor
      rw [Nat.testBit_or] at hor_i
      cases hTi : Tm.testBit i <;> cases hXi : X.testBit i <;> simp_all
    · intro i hi hyi
      have hTi := (subM_testBit hY_lt).mp hY_sub i hi hyi
      rw [Nat.testBit_xor, hTi]
      cases hXi : X.testBit i <;> simp
  exact List.all_eq_true.mp hchk Y hmem

theorem checkAllSupY_sound {X Y : Nat} {p : Nat → Bool}
    (hX_lt : X < 2 ^ 25) (hX_sup : subM Tm X) (hY_lt : Y < 2 ^ 25)
    (hY_sup : subM Tm Y) (hand : X &&& Y = Tm) (hchk : checkAllSupY X p = true) : p Y = true := by
  let x0 := ALL ^^^ X
  let y0 := ALL ^^^ Y
  have hy0_lt : y0 < 2 ^ 25 := Nat.xor_lt_two_pow (by decide : ALL < 2 ^ 25) hY_lt
  have hx0_lt : x0 < 2 ^ 25 := Nat.xor_lt_two_pow (by decide : ALL < 2 ^ 25) hX_lt
  have hreq_lt : NTm ^^^ x0 < 2 ^ 25 := Nat.xor_lt_two_pow (by decide : NTm < 2 ^ 25) hx0_lt
  have hmem : y0 ∈ submasks (bitList x0) (NTm ^^^ x0) := by
    refine mem_submasks hreq_lt hy0_lt ?_ ?_
    · intro i hi hbit
      have hA : ALL.testBit i = true := (by decide : ∀ p < 25, ALL.testBit p = true) i hi
      have hNT : NTm.testBit i = !Tm.testBit i := by
        have h : NTm = ALL ^^^ Tm := by decide
        rw [h, Nat.testBit_xor, hA]; simp
      have hand_i := congrArg (fun z => z.testBit i) hand
      rw [Nat.testBit_and] at hand_i
      have hXs := (subM_testBit (by decide : Tm < 2 ^ 25)).mp hX_sup i hi
      simp only [y0, x0, Nat.testBit_xor, hA, hNT] at hbit ⊢
      cases hTi : Tm.testBit i <;> cases hXi : X.testBit i <;> cases hYi : Y.testBit i <;> simp_all
    · intro i hi hy0i
      have hA : ALL.testBit i = true := (by decide : ∀ p < 25, ALL.testBit p = true) i hi
      have hNT : NTm.testBit i = !Tm.testBit i := by
        have h : NTm = ALL ^^^ Tm := by decide
        rw [h, Nat.testBit_xor, hA]; simp
      have hYs := (subM_testBit (by decide : Tm < 2 ^ 25)).mp hY_sup i hi
      simp only [y0, x0, Nat.testBit_xor, hA, hNT] at hy0i ⊢
      cases hTi : Tm.testBit i <;> cases hXi : X.testBit i <;> cases hYi : Y.testBit i <;> simp_all
  have hp := List.all_eq_true.mp hchk y0 hmem
  have hy_eq : ALL ^^^ y0 = Y := by
    dsimp only [y0]
    rw [Nat.xor_comm ALL Y, ← Nat.xor_assoc, Nat.xor_comm ALL Y, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rwa [hy_eq] at hp

theorem rect_in_maxRects {x : Nat} (hx : IsRect x) (hsub : subM x Tm) :
    ∃ M ∈ maxRects, M < 2 ^ 25 ∧ subM M Tm ∧ subM x M := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  have h1 := List.all_eq_true.mp rect_covered_by_max a (List.mem_range.mpr ha)
  have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr hb)
  have hnt : (rMask a &&& cMask b) &&& NTm = 0 := by
    have : NTm = ALL ^^^ Tm := by decide
    rw [this]; exact hsub
  simp only [hnt, beq_self_eq_true, ↓reduceIte, List.any_eq_true, beq_iff_eq] at h2
  obtain ⟨M, hM, hsubM⟩ := h2
  have hMp := List.all_eq_true.mp maxRects_sub M hM
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hMp
  have hMT : subM M Tm := by
    have : ALL ^^^ Tm = NTm := by decide
    unfold subM; rw [this]; exact hMp.2
  exact ⟨M, hM, hMp.1, hMT, hsubM⟩

theorem corect_in_minCorects {x : Nat} (hx : IsCorect x) (hsup : subM Tm x) :
    ∃ N ∈ minCorects, N < 2 ^ 25 ∧ subM Tm N ∧ subM N x := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  have h1 := List.all_eq_true.mp corect_covered_by_min a (List.mem_range.mpr ha)
  have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr hb)
  simp only [show Tm &&& (ALL ^^^ (rMask a ||| cMask b)) = 0 from hsup, beq_self_eq_true, ↓reduceIte,
    List.any_eq_true, beq_iff_eq] at h2
  obtain ⟨N, hN, hsubN⟩ := h2
  have hNp := List.all_eq_true.mp minCorects_sup N hN
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hNp
  exact ⟨N, hN, hNp.1, hNp.2, hsubN⟩

theorem or_eq_of_sub {X M Y : Nat} (hX : X < 2 ^ 25) (hM : M < 2 ^ 25) (hY : Y < 2 ^ 25)
    (hXM : subM X M) (hMT : subM M Tm) (hor : X ||| Y = Tm) : M ||| Y = Tm := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  by_cases hi : i < 25
  · have h1 := (subM_testBit hX).mp hXM i hi
    have h2 := (subM_testBit hM).mp hMT i hi
    have h3 := congrArg (fun z => z.testBit i) hor
    rw [Nat.testBit_or] at h3
    cases hMi : M.testBit i <;> cases hYi : Y.testBit i <;> cases hXi : X.testBit i <;> simp_all
  · have hM0 : M.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hM (Nat.pow_le_pow_right (by omega) (by omega)))
    have hY0 : Y.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hY (Nat.pow_le_pow_right (by omega) (by omega)))
    have hT0 : Tm.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : Tm < 2 ^ 25) (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hM0, hY0, hT0]

theorem and_eq_of_sup {X N Y : Nat} (hN : N < 2 ^ 25) (_hY : Y < 2 ^ 25)
    (hNX : subM N X) (hTN : subM Tm N) (hand : X &&& Y = Tm) : N &&& Y = Tm := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 25
  · have h1 := (subM_testBit hN).mp hNX i hi
    have h2 := (subM_testBit (by decide : Tm < 2 ^ 25)).mp hTN i hi
    have h3 := congrArg (fun z => z.testBit i) hand
    rw [Nat.testBit_and] at h3
    cases hNi : N.testBit i <;> cases hYi : Y.testBit i <;> cases hXi : X.testBit i <;> simp_all
  · have hN0 : N.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hN (Nat.pow_le_pow_right (by omega) (by omega)))
    have hT0 : Tm.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : Tm < 2 ^ 25) (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hN0, hT0]

def onesT : List Nat := [1, 2, 32, 128, 1024, 8192, 32768, 65536, 524288, 2097152, 4194304, 8388608, 16777216]
def onesY1 : List Nat := [1, 2, 4, 8, 32, 128, 1024, 8192, 32768, 65536, 131072, 262144, 524288, 2097152, 4194304, 8388608, 16777216]

def sepBit (bit : Nat) : List Nat → Nat → Bool
  | [], acc => acc == 0
  | u :: us, acc =>
    if u &&& bit == 0 then sepBit bit us acc
    else let acc' := acc &&& u; if acc' == 0 then true else sepBit bit us acc'

def sepList (os : List Nat) (nM : Nat) (U : List Nat) : Bool :=
  os.all (fun bit => sepBit bit U nM)

def anyPairWith (f : Nat → Nat → List Nat → List Nat → List Nat → Bool) : List Nat → List Nat → Bool
  | _, [] => false
  | pfx, a :: rest =>
    let rec go (mid : List Nat) : List Nat → Bool
      | [] => false
      | b :: suf =>
        let noAB := pfx.reverseAux (mid.reverseAux suf)
        let noB := pfx.reverseAux (a :: mid.reverseAux suf)
        let noA := pfx.reverseAux (mid.reverseAux (b :: suf))
        f a b noAB noB noA || go (b :: mid) suf
    go [] rest || anyPairWith f (a :: pfx) rest

def canReachGen (M nM : Nat) (os : List Nat) : Nat → Bool → List Nat → Bool
  | 0, _, [u] => u == M
  | 0, _, _ => false
  | 1, _, [a, b] => (a &&& b == M) || (a ||| b == M)
  | 1, _, _ => false
  | rem + 1, reuse, U =>
    if !sepList os nM U then false
    else
      anyPairWith (fun a b noAB noB noA =>
        let tryV (v : Nat) : Bool :=
          if isBaseB v || U.contains v then false
          else
            (!(reuse && rem == 1) && canReachGen M nM os rem reuse (v :: noAB)) ||
            (reuse && rem + 1 == U.length &&
              ((!isBaseB a && canReachGen M nM os rem false (v :: noB)) ||
               (!isBaseB b && canReachGen M nM os rem false (v :: noA))))
        tryV (a &&& b) || tryV (a ||| b)) [] U

def canReachT := canReachGen Tm NTm onesT
def canReachY1 := canReachGen Y1 NY1 onesY1

def R4 : List (List Nat) := [[3, 12, 21, 26], [3, 12, 22, 25], [3, 13, 20, 26], [3, 13, 22, 24], [3, 14, 20, 25], [3, 14, 21, 24], [5, 10, 19, 28], [5, 10, 22, 25], [5, 11, 18, 28], [5, 11, 22, 24], [5, 14, 18, 25], [5, 14, 19, 24], [6, 9, 18, 28], [6, 9, 19, 28], [6, 9, 20, 26], [6, 9, 21, 26], [6, 11, 17, 28], [6, 11, 21, 24], [6, 13, 17, 26], [6, 13, 19, 24], [7, 9, 18, 28], [7, 9, 20, 26], [7, 10, 17, 28], [7, 10, 20, 25], [7, 12, 17, 26], [7, 12, 18, 25], [9, 14, 18, 20], [9, 14, 18, 21], [9, 14, 19, 20], [10, 13, 17, 22], [10, 13, 19, 20], [10, 13, 22, 25], [11, 12, 17, 22], [11, 12, 18, 21], [11, 12, 22, 25], [11, 13, 22, 24]]
def C4 : List (List Nat) := [[3, 12, 21, 26], [3, 12, 22, 25], [3, 13, 20, 26], [3, 13, 22, 24], [3, 13, 22, 26], [3, 14, 20, 25], [3, 14, 21, 24], [5, 9, 14, 18], [5, 10, 19, 28], [5, 10, 22, 25], [5, 11, 12, 18], [5, 11, 18, 28], [5, 11, 22, 24], [5, 14, 18, 25], [5, 14, 19, 24], [6, 9, 19, 28], [6, 9, 21, 26], [6, 11, 17, 28], [6, 11, 21, 24], [6, 13, 17, 26], [6, 13, 19, 24], [6, 13, 19, 26], [7, 9, 12, 18], [7, 9, 18, 28], [7, 9, 20, 26], [7, 10, 17, 28], [7, 10, 20, 25], [7, 12, 17, 26], [7, 12, 18, 25], [9, 14, 18, 21], [9, 14, 19, 20], [10, 13, 17, 22], [10, 13, 19, 20], [10, 13, 19, 22], [11, 12, 17, 22], [11, 12, 18, 21]]
def Y1_R3 : List (List Nat) := [[3, 13, 24], [5, 11, 24], [11, 13, 24]]
def Y1_C4_0 : List (List Nat) := [[1, 4, 10, 24], [1, 4, 10, 28], [1, 4, 14, 24], [1, 5, 10, 28], [1, 5, 14, 24], [1, 6, 8, 20], [1, 6, 8, 28], [1, 6, 9, 28], [1, 6, 10, 28], [1, 6, 11, 28], [1, 6, 12, 24], [1, 6, 12, 26], [1, 6, 13, 24], [1, 6, 13, 26], [1, 7, 10, 28], [1, 7, 12, 26], [1, 8, 14, 20], [1, 9, 14, 20], [1, 10, 12, 20], [1, 10, 12, 22], [1, 10, 13, 20], [1, 10, 13, 22], [1, 11, 12, 22], [1, 14, 20, 24], [1, 14, 20, 25], [1, 14, 21, 24], [2, 5, 9, 28], [2, 5, 9, 30], [2, 5, 11, 28], [2, 7, 9, 28], [3, 4, 9, 26], [3, 4, 9, 30], [3, 4, 13, 26], [3, 5, 8, 22], [3, 5, 8, 30], [3, 5, 9, 30], [3, 5, 10, 28], [3, 5, 12, 26], [3, 5, 14, 24], [3, 6, 9, 28], [3, 6, 13, 24], [3, 6, 13, 26], [3, 8, 13, 22], [3, 9, 12, 22], [3, 9, 14, 20], [3, 10, 13, 20], [3, 10, 13, 22], [3, 12, 21, 26], [3, 12, 22, 25], [3, 13, 20, 26], [3, 13, 22, 24], [3, 13, 22, 26], [3, 14, 20, 25], [3, 14, 21, 24], [4, 7, 9, 26], [4, 7, 9, 30], [5, 6, 9, 24], [5, 6, 9, 26], [5, 6, 9, 28], [5, 6, 9, 30], [5, 6, 11, 24], [5, 6, 11, 28], [5, 7, 9, 30], [5, 8, 11, 22], [5, 8, 11, 30], [5, 9, 10, 20], [5, 9, 10, 22], [5, 9, 10, 28], [5, 9, 10, 30], [5, 9, 11, 30], [5, 9, 14, 16], [5, 9, 14, 18], [5, 9, 14, 20], [5, 9, 14, 22], [5, 9, 14, 24], [5, 9, 14, 26], [5, 9, 14, 28], [5, 9, 14, 30], [5, 9, 15, 30], [5, 10, 11, 28], [5, 10, 17, 28], [5, 10, 19, 28], [5, 10, 20, 25], [5, 10, 22, 25], [5, 10, 25, 28], [5, 10, 25, 30], [5, 10, 27, 28], [5, 11, 12, 18], [5, 11, 12, 22], [5, 11, 12, 26], [5, 11, 12, 30], [5, 11, 13, 30], [5, 11, 14, 24], [5, 11, 14, 28]]
def Y1_C4_1 : List (List Nat) := [[5, 11, 18, 28], [5, 11, 22, 24], [5, 11, 22, 28], [5, 11, 24, 30], [5, 11, 25, 30], [5, 11, 26, 28], [5, 11, 28, 30], [5, 11, 29, 30], [5, 14, 16, 25], [5, 14, 17, 24], [5, 14, 18, 25], [5, 14, 19, 24], [5, 14, 20, 25], [5, 14, 22, 25], [5, 14, 24, 25], [5, 14, 24, 27], [5, 14, 25, 26], [5, 14, 25, 28], [5, 14, 25, 30], [5, 14, 27, 28], [5, 15, 25, 30], [6, 7, 9, 28], [6, 9, 17, 28], [6, 9, 19, 28], [6, 9, 21, 24], [6, 9, 21, 26], [6, 9, 21, 28], [6, 9, 21, 30], [6, 9, 23, 28], [6, 11, 17, 28], [6, 11, 21, 24], [6, 11, 21, 28], [6, 13, 17, 24], [6, 13, 17, 26], [6, 13, 19, 24], [6, 13, 19, 26], [7, 9, 10, 20], [7, 9, 10, 28], [7, 9, 12, 18], [7, 9, 12, 22], [7, 9, 12, 26], [7, 9, 12, 30], [7, 9, 13, 30], [7, 9, 14, 20], [7, 9, 14, 28], [7, 9, 18, 28], [7, 9, 20, 26], [7, 9, 20, 30], [7, 9, 21, 30], [7, 9, 22, 28], [7, 9, 26, 28], [7, 9, 28, 30], [7, 9, 29, 30], [7, 10, 17, 28], [7, 10, 20, 25], [7, 10, 25, 28], [7, 11, 13, 30], [7, 11, 29, 30], [7, 12, 17, 26], [7, 12, 18, 25], [7, 12, 22, 25], [7, 12, 25, 26], [7, 12, 25, 30], [7, 13, 25, 30], [7, 13, 27, 30], [7, 14, 20, 25], [7, 14, 25, 28], [9, 14, 16, 21], [9, 14, 17, 20], [9, 14, 18, 21], [9, 14, 19, 20], [9, 14, 20, 21], [9, 14, 20, 23], [9, 14, 21, 22], [9, 14, 21, 24], [9, 14, 21, 26], [9, 14, 21, 28], [9, 14, 21, 30], [9, 14, 23, 28], [9, 15, 21, 30], [10, 13, 17, 20], [10, 13, 17, 22], [10, 13, 19, 20], [10, 13, 19, 22], [11, 12, 17, 22], [11, 12, 18, 21], [11, 12, 21, 22], [11, 12, 21, 26], [11, 12, 21, 30], [11, 13, 21, 30], [11, 13, 23, 30], [11, 14, 21, 24], [11, 14, 21, 28], [15, 21, 25, 30]]

def symChunk0 : List (List Nat × List Nat) := [([3, 12, 21, 26], [3, 12, 21, 26]), ([3, 12, 21, 26], [3, 12, 22, 25]), ([3, 12, 21, 26], [3, 13, 20, 26]), ([3, 12, 21, 26], [3, 13, 22, 24]), ([3, 12, 21, 26], [3, 13, 22, 26]), ([3, 12, 21, 26], [3, 14, 20, 25]), ([3, 12, 21, 26], [3, 14, 21, 24]), ([3, 12, 21, 26], [5, 9, 14, 18]), ([3, 12, 21, 26], [5, 10, 19, 28]), ([3, 12, 21, 26], [5, 10, 22, 25]), ([3, 12, 21, 26], [5, 11, 12, 18]), ([3, 12, 21, 26], [5, 11, 18, 28]), ([3, 12, 21, 26], [5, 11, 22, 24]), ([3, 12, 21, 26], [5, 14, 18, 25]), ([3, 12, 21, 26], [5, 14, 19, 24]), ([3, 12, 21, 26], [6, 9, 19, 28]), ([3, 12, 21, 26], [6, 9, 21, 26]), ([3, 12, 21, 26], [6, 11, 17, 28]), ([3, 12, 21, 26], [6, 11, 21, 24]), ([3, 12, 21, 26], [6, 13, 17, 26]), ([3, 12, 21, 26], [6, 13, 19, 24]), ([3, 12, 21, 26], [6, 13, 19, 26]), ([3, 12, 21, 26], [7, 9, 12, 18]), ([3, 12, 21, 26], [7, 9, 18, 28]), ([3, 12, 21, 26], [7, 9, 20, 26]), ([3, 12, 21, 26], [7, 10, 17, 28]), ([3, 12, 21, 26], [7, 10, 20, 25]), ([3, 12, 21, 26], [7, 12, 17, 26]), ([3, 12, 21, 26], [7, 12, 18, 25]), ([3, 12, 21, 26], [9, 14, 18, 21]), ([3, 12, 21, 26], [9, 14, 19, 20]), ([3, 12, 21, 26], [10, 13, 17, 22]), ([3, 12, 21, 26], [10, 13, 19, 20]), ([3, 12, 21, 26], [10, 13, 19, 22]), ([3, 12, 21, 26], [11, 12, 17, 22]), ([3, 12, 21, 26], [11, 12, 18, 21]), ([3, 12, 22, 25], [3, 12, 21, 26]), ([3, 12, 22, 25], [3, 12, 22, 25]), ([3, 12, 22, 25], [3, 13, 20, 26]), ([3, 12, 22, 25], [3, 13, 22, 24]), ([3, 12, 22, 25], [3, 13, 22, 26]), ([3, 12, 22, 25], [3, 14, 20, 25]), ([3, 12, 22, 25], [3, 14, 21, 24]), ([3, 12, 22, 25], [5, 9, 14, 18]), ([3, 12, 22, 25], [5, 10, 19, 28]), ([3, 12, 22, 25], [5, 10, 22, 25]), ([3, 12, 22, 25], [5, 11, 12, 18]), ([3, 12, 22, 25], [5, 11, 18, 28]), ([3, 12, 22, 25], [5, 11, 22, 24]), ([3, 12, 22, 25], [5, 14, 18, 25]), ([3, 12, 22, 25], [5, 14, 19, 24]), ([3, 12, 22, 25], [6, 9, 19, 28]), ([3, 12, 22, 25], [6, 9, 21, 26]), ([3, 12, 22, 25], [6, 11, 17, 28]), ([3, 12, 22, 25], [6, 13, 17, 26])]
def symChunk1 : List (List Nat × List Nat) := [([3, 12, 22, 25], [6, 13, 19, 24]), ([3, 12, 22, 25], [6, 13, 19, 26]), ([3, 12, 22, 25], [7, 9, 12, 18]), ([3, 12, 22, 25], [7, 9, 18, 28]), ([3, 12, 22, 25], [7, 9, 20, 26]), ([3, 12, 22, 25], [7, 10, 17, 28]), ([3, 12, 22, 25], [7, 10, 20, 25]), ([3, 12, 22, 25], [7, 12, 17, 26]), ([3, 12, 22, 25], [7, 12, 18, 25]), ([3, 12, 22, 25], [9, 14, 18, 21]), ([3, 12, 22, 25], [9, 14, 19, 20]), ([3, 12, 22, 25], [10, 13, 17, 22]), ([3, 12, 22, 25], [10, 13, 19, 20]), ([3, 12, 22, 25], [10, 13, 19, 22]), ([3, 12, 22, 25], [11, 12, 17, 22]), ([3, 12, 22, 25], [11, 12, 18, 21]), ([3, 13, 20, 26], [3, 12, 21, 26]), ([3, 13, 20, 26], [3, 12, 22, 25]), ([3, 13, 20, 26], [3, 13, 20, 26]), ([3, 13, 20, 26], [3, 13, 22, 24]), ([3, 13, 20, 26], [3, 13, 22, 26]), ([3, 13, 20, 26], [3, 14, 20, 25]), ([3, 13, 20, 26], [3, 14, 21, 24]), ([3, 13, 20, 26], [5, 9, 14, 18]), ([3, 13, 20, 26], [5, 10, 19, 28]), ([3, 13, 20, 26], [5, 10, 22, 25]), ([3, 13, 20, 26], [5, 11, 12, 18]), ([3, 13, 20, 26], [5, 11, 18, 28]), ([3, 13, 20, 26], [5, 11, 22, 24]), ([3, 13, 20, 26], [5, 14, 18, 25]), ([3, 13, 20, 26], [5, 14, 19, 24]), ([3, 13, 20, 26], [6, 9, 19, 28]), ([3, 13, 20, 26], [6, 9, 21, 26]), ([3, 13, 20, 26], [6, 11, 17, 28]), ([3, 13, 20, 26], [6, 13, 17, 26]), ([3, 13, 20, 26], [6, 13, 19, 26]), ([3, 13, 20, 26], [7, 9, 12, 18]), ([3, 13, 20, 26], [7, 9, 18, 28]), ([3, 13, 20, 26], [7, 9, 20, 26]), ([3, 13, 20, 26], [7, 10, 17, 28]), ([3, 13, 20, 26], [7, 10, 20, 25]), ([3, 13, 20, 26], [7, 12, 17, 26]), ([3, 13, 20, 26], [7, 12, 18, 25]), ([3, 13, 20, 26], [9, 14, 18, 21]), ([3, 13, 20, 26], [9, 14, 19, 20]), ([3, 13, 20, 26], [10, 13, 17, 22]), ([3, 13, 20, 26], [10, 13, 19, 20]), ([3, 13, 20, 26], [10, 13, 19, 22]), ([3, 13, 20, 26], [11, 12, 17, 22]), ([3, 13, 20, 26], [11, 12, 18, 21]), ([3, 13, 22, 24], [3, 12, 21, 26]), ([3, 13, 22, 24], [3, 12, 22, 25]), ([3, 13, 22, 24], [3, 13, 20, 26]), ([3, 13, 22, 24], [3, 13, 22, 24]), ([3, 13, 22, 24], [3, 13, 22, 26]), ([3, 13, 22, 24], [3, 14, 20, 25])]
def symChunk2 : List (List Nat × List Nat) := [([3, 13, 22, 24], [3, 14, 21, 24]), ([3, 13, 22, 24], [5, 9, 14, 18]), ([3, 13, 22, 24], [5, 10, 19, 28]), ([3, 13, 22, 24], [5, 10, 22, 25]), ([3, 13, 22, 24], [5, 11, 12, 18]), ([3, 13, 22, 24], [5, 11, 18, 28]), ([3, 13, 22, 24], [5, 14, 18, 25]), ([3, 13, 22, 24], [5, 14, 19, 24]), ([3, 13, 22, 24], [6, 9, 19, 28]), ([3, 13, 22, 24], [6, 9, 21, 26]), ([3, 13, 22, 24], [6, 11, 17, 28]), ([3, 13, 22, 24], [6, 13, 17, 26]), ([3, 13, 22, 24], [6, 13, 19, 26]), ([3, 13, 22, 24], [7, 9, 12, 18]), ([3, 13, 22, 24], [7, 9, 18, 28]), ([3, 13, 22, 24], [7, 9, 20, 26]), ([3, 13, 22, 24], [7, 10, 17, 28]), ([3, 13, 22, 24], [7, 10, 20, 25]), ([3, 13, 22, 24], [7, 12, 17, 26]), ([3, 13, 22, 24], [7, 12, 18, 25]), ([3, 13, 22, 24], [9, 14, 18, 21]), ([3, 13, 22, 24], [9, 14, 19, 20]), ([3, 13, 22, 24], [10, 13, 17, 22]), ([3, 13, 22, 24], [10, 13, 19, 20]), ([3, 13, 22, 24], [10, 13, 19, 22]), ([3, 13, 22, 24], [11, 12, 17, 22]), ([3, 13, 22, 24], [11, 12, 18, 21]), ([3, 14, 20, 25], [3, 12, 21, 26]), ([3, 14, 20, 25], [3, 12, 22, 25]), ([3, 14, 20, 25], [3, 13, 20, 26]), ([3, 14, 20, 25], [3, 13, 22, 26]), ([3, 14, 20, 25], [3, 14, 20, 25]), ([3, 14, 20, 25], [3, 14, 21, 24]), ([3, 14, 20, 25], [5, 9, 14, 18]), ([3, 14, 20, 25], [5, 10, 19, 28]), ([3, 14, 20, 25], [5, 10, 22, 25]), ([3, 14, 20, 25], [5, 11, 12, 18]), ([3, 14, 20, 25], [5, 11, 18, 28]), ([3, 14, 20, 25], [5, 14, 18, 25]), ([3, 14, 20, 25], [5, 14, 19, 24]), ([3, 14, 20, 25], [6, 9, 19, 28]), ([3, 14, 20, 25], [6, 9, 21, 26]), ([3, 14, 20, 25], [6, 11, 17, 28]), ([3, 14, 20, 25], [6, 13, 17, 26]), ([3, 14, 20, 25], [6, 13, 19, 26]), ([3, 14, 20, 25], [7, 9, 12, 18]), ([3, 14, 20, 25], [7, 9, 18, 28]), ([3, 14, 20, 25], [7, 9, 20, 26]), ([3, 14, 20, 25], [7, 10, 17, 28]), ([3, 14, 20, 25], [7, 10, 20, 25]), ([3, 14, 20, 25], [7, 12, 17, 26]), ([3, 14, 20, 25], [7, 12, 18, 25]), ([3, 14, 20, 25], [9, 14, 18, 21]), ([3, 14, 20, 25], [9, 14, 19, 20]), ([3, 14, 20, 25], [10, 13, 17, 22])]
def symChunk3 : List (List Nat × List Nat) := [([3, 14, 20, 25], [10, 13, 19, 20]), ([3, 14, 20, 25], [10, 13, 19, 22]), ([3, 14, 20, 25], [11, 12, 17, 22]), ([3, 14, 20, 25], [11, 12, 18, 21]), ([3, 14, 21, 24], [3, 12, 21, 26]), ([3, 14, 21, 24], [3, 12, 22, 25]), ([3, 14, 21, 24], [3, 13, 20, 26]), ([3, 14, 21, 24], [3, 13, 22, 26]), ([3, 14, 21, 24], [3, 14, 20, 25]), ([3, 14, 21, 24], [3, 14, 21, 24]), ([3, 14, 21, 24], [5, 9, 14, 18]), ([3, 14, 21, 24], [5, 10, 19, 28]), ([3, 14, 21, 24], [5, 10, 22, 25]), ([3, 14, 21, 24], [5, 11, 12, 18]), ([3, 14, 21, 24], [5, 11, 18, 28]), ([3, 14, 21, 24], [5, 14, 18, 25]), ([3, 14, 21, 24], [6, 9, 19, 28]), ([3, 14, 21, 24], [6, 9, 21, 26]), ([3, 14, 21, 24], [6, 11, 17, 28]), ([3, 14, 21, 24], [6, 13, 17, 26]), ([3, 14, 21, 24], [6, 13, 19, 26]), ([3, 14, 21, 24], [7, 9, 12, 18]), ([3, 14, 21, 24], [7, 9, 18, 28]), ([3, 14, 21, 24], [7, 9, 20, 26]), ([3, 14, 21, 24], [7, 10, 17, 28]), ([3, 14, 21, 24], [7, 10, 20, 25]), ([3, 14, 21, 24], [7, 12, 17, 26]), ([3, 14, 21, 24], [7, 12, 18, 25]), ([3, 14, 21, 24], [9, 14, 18, 21]), ([3, 14, 21, 24], [9, 14, 19, 20]), ([3, 14, 21, 24], [10, 13, 17, 22]), ([3, 14, 21, 24], [10, 13, 19, 20]), ([3, 14, 21, 24], [10, 13, 19, 22]), ([3, 14, 21, 24], [11, 12, 17, 22]), ([3, 14, 21, 24], [11, 12, 18, 21]), ([5, 10, 19, 28], [3, 12, 21, 26]), ([5, 10, 19, 28], [3, 12, 22, 25]), ([5, 10, 19, 28], [3, 13, 20, 26]), ([5, 10, 19, 28], [3, 13, 22, 26]), ([5, 10, 19, 28], [3, 14, 20, 25]), ([5, 10, 19, 28], [5, 9, 14, 18]), ([5, 10, 19, 28], [5, 10, 19, 28]), ([5, 10, 19, 28], [5, 10, 22, 25]), ([5, 10, 19, 28], [5, 11, 12, 18]), ([5, 10, 19, 28], [5, 11, 18, 28]), ([5, 10, 19, 28], [5, 14, 18, 25]), ([5, 10, 19, 28], [6, 9, 19, 28]), ([5, 10, 19, 28], [6, 9, 21, 26]), ([5, 10, 19, 28], [6, 11, 17, 28]), ([5, 10, 19, 28], [6, 13, 17, 26]), ([5, 10, 19, 28], [6, 13, 19, 26]), ([5, 10, 19, 28], [7, 9, 12, 18]), ([5, 10, 19, 28], [7, 9, 18, 28]), ([5, 10, 19, 28], [7, 9, 20, 26]), ([5, 10, 19, 28], [7, 10, 17, 28]), ([5, 10, 19, 28], [7, 10, 20, 25])]
def symChunk4 : List (List Nat × List Nat) := [([5, 10, 19, 28], [7, 12, 17, 26]), ([5, 10, 19, 28], [7, 12, 18, 25]), ([5, 10, 19, 28], [9, 14, 18, 21]), ([5, 10, 19, 28], [9, 14, 19, 20]), ([5, 10, 19, 28], [10, 13, 17, 22]), ([5, 10, 19, 28], [10, 13, 19, 20]), ([5, 10, 19, 28], [10, 13, 19, 22]), ([5, 10, 19, 28], [11, 12, 17, 22]), ([5, 10, 19, 28], [11, 12, 18, 21]), ([5, 10, 22, 25], [3, 12, 21, 26]), ([5, 10, 22, 25], [3, 12, 22, 25]), ([5, 10, 22, 25], [3, 13, 20, 26]), ([5, 10, 22, 25], [3, 13, 22, 26]), ([5, 10, 22, 25], [3, 14, 20, 25]), ([5, 10, 22, 25], [5, 9, 14, 18]), ([5, 10, 22, 25], [5, 10, 19, 28]), ([5, 10, 22, 25], [5, 10, 22, 25]), ([5, 10, 22, 25], [5, 11, 12, 18]), ([5, 10, 22, 25], [5, 11, 18, 28]), ([5, 10, 22, 25], [5, 14, 18, 25]), ([5, 10, 22, 25], [6, 9, 19, 28]), ([5, 10, 22, 25], [6, 9, 21, 26]), ([5, 10, 22, 25], [6, 11, 17, 28]), ([5, 10, 22, 25], [6, 13, 17, 26]), ([5, 10, 22, 25], [6, 13, 19, 26]), ([5, 10, 22, 25], [7, 9, 12, 18]), ([5, 10, 22, 25], [7, 9, 18, 28]), ([5, 10, 22, 25], [7, 9, 20, 26]), ([5, 10, 22, 25], [7, 10, 17, 28]), ([5, 10, 22, 25], [7, 12, 17, 26]), ([5, 10, 22, 25], [7, 12, 18, 25]), ([5, 10, 22, 25], [9, 14, 18, 21]), ([5, 10, 22, 25], [9, 14, 19, 20]), ([5, 10, 22, 25], [10, 13, 17, 22]), ([5, 10, 22, 25], [10, 13, 19, 20]), ([5, 10, 22, 25], [10, 13, 19, 22]), ([5, 10, 22, 25], [11, 12, 17, 22]), ([5, 10, 22, 25], [11, 12, 18, 21]), ([5, 11, 18, 28], [3, 12, 21, 26]), ([5, 11, 18, 28], [3, 12, 22, 25]), ([5, 11, 18, 28], [3, 13, 20, 26]), ([5, 11, 18, 28], [3, 13, 22, 26]), ([5, 11, 18, 28], [3, 14, 20, 25]), ([5, 11, 18, 28], [5, 9, 14, 18]), ([5, 11, 18, 28], [5, 10, 19, 28]), ([5, 11, 18, 28], [5, 10, 22, 25]), ([5, 11, 18, 28], [5, 11, 12, 18]), ([5, 11, 18, 28], [5, 11, 18, 28]), ([5, 11, 18, 28], [5, 14, 18, 25]), ([5, 11, 18, 28], [6, 9, 19, 28]), ([5, 11, 18, 28], [6, 9, 21, 26]), ([5, 11, 18, 28], [6, 11, 17, 28]), ([5, 11, 18, 28], [6, 13, 17, 26]), ([5, 11, 18, 28], [6, 13, 19, 26]), ([5, 11, 18, 28], [7, 9, 12, 18])]
def symChunk5 : List (List Nat × List Nat) := [([5, 11, 18, 28], [7, 9, 18, 28]), ([5, 11, 18, 28], [7, 9, 20, 26]), ([5, 11, 18, 28], [7, 10, 17, 28]), ([5, 11, 18, 28], [7, 12, 17, 26]), ([5, 11, 18, 28], [7, 12, 18, 25]), ([5, 11, 18, 28], [9, 14, 18, 21]), ([5, 11, 18, 28], [9, 14, 19, 20]), ([5, 11, 18, 28], [10, 13, 17, 22]), ([5, 11, 18, 28], [10, 13, 19, 22]), ([5, 11, 18, 28], [11, 12, 17, 22]), ([5, 11, 18, 28], [11, 12, 18, 21]), ([5, 11, 22, 24], [3, 12, 21, 26]), ([5, 11, 22, 24], [3, 12, 22, 25]), ([5, 11, 22, 24], [3, 13, 20, 26]), ([5, 11, 22, 24], [3, 13, 22, 26]), ([5, 11, 22, 24], [3, 14, 20, 25]), ([5, 11, 22, 24], [5, 9, 14, 18]), ([5, 11, 22, 24], [5, 10, 19, 28]), ([5, 11, 22, 24], [5, 10, 22, 25]), ([5, 11, 22, 24], [5, 11, 12, 18]), ([5, 11, 22, 24], [5, 11, 18, 28]), ([5, 11, 22, 24], [5, 14, 18, 25]), ([5, 11, 22, 24], [6, 9, 19, 28]), ([5, 11, 22, 24], [6, 9, 21, 26]), ([5, 11, 22, 24], [6, 11, 17, 28]), ([5, 11, 22, 24], [6, 13, 17, 26]), ([5, 11, 22, 24], [6, 13, 19, 26]), ([5, 11, 22, 24], [7, 9, 12, 18]), ([5, 11, 22, 24], [7, 9, 18, 28]), ([5, 11, 22, 24], [7, 10, 17, 28]), ([5, 11, 22, 24], [7, 12, 17, 26]), ([5, 11, 22, 24], [7, 12, 18, 25]), ([5, 11, 22, 24], [9, 14, 18, 21]), ([5, 11, 22, 24], [9, 14, 19, 20]), ([5, 11, 22, 24], [10, 13, 17, 22]), ([5, 11, 22, 24], [10, 13, 19, 22]), ([5, 11, 22, 24], [11, 12, 17, 22]), ([5, 11, 22, 24], [11, 12, 18, 21]), ([5, 14, 18, 25], [3, 12, 21, 26]), ([5, 14, 18, 25], [3, 12, 22, 25]), ([5, 14, 18, 25], [3, 13, 22, 26]), ([5, 14, 18, 25], [3, 14, 20, 25]), ([5, 14, 18, 25], [5, 9, 14, 18]), ([5, 14, 18, 25], [5, 10, 19, 28]), ([5, 14, 18, 25], [5, 10, 22, 25]), ([5, 14, 18, 25], [5, 11, 12, 18]), ([5, 14, 18, 25], [5, 11, 18, 28]), ([5, 14, 18, 25], [5, 14, 18, 25]), ([5, 14, 18, 25], [6, 9, 19, 28]), ([5, 14, 18, 25], [6, 9, 21, 26]), ([5, 14, 18, 25], [6, 11, 17, 28]), ([5, 14, 18, 25], [6, 13, 17, 26]), ([5, 14, 18, 25], [6, 13, 19, 26]), ([5, 14, 18, 25], [7, 9, 12, 18]), ([5, 14, 18, 25], [7, 9, 18, 28]), ([5, 14, 18, 25], [7, 10, 17, 28])]
def symChunk6 : List (List Nat × List Nat) := [([5, 14, 18, 25], [7, 12, 17, 26]), ([5, 14, 18, 25], [7, 12, 18, 25]), ([5, 14, 18, 25], [9, 14, 18, 21]), ([5, 14, 18, 25], [9, 14, 19, 20]), ([5, 14, 18, 25], [10, 13, 17, 22]), ([5, 14, 18, 25], [10, 13, 19, 22]), ([5, 14, 18, 25], [11, 12, 17, 22]), ([5, 14, 18, 25], [11, 12, 18, 21]), ([5, 14, 19, 24], [3, 12, 21, 26]), ([5, 14, 19, 24], [3, 12, 22, 25]), ([5, 14, 19, 24], [3, 13, 22, 26]), ([5, 14, 19, 24], [3, 14, 20, 25]), ([5, 14, 19, 24], [5, 9, 14, 18]), ([5, 14, 19, 24], [5, 10, 19, 28]), ([5, 14, 19, 24], [5, 10, 22, 25]), ([5, 14, 19, 24], [5, 11, 12, 18]), ([5, 14, 19, 24], [5, 11, 18, 28]), ([5, 14, 19, 24], [5, 14, 18, 25]), ([5, 14, 19, 24], [6, 9, 19, 28]), ([5, 14, 19, 24], [6, 9, 21, 26]), ([5, 14, 19, 24], [6, 11, 17, 28]), ([5, 14, 19, 24], [6, 13, 17, 26]), ([5, 14, 19, 24], [6, 13, 19, 26]), ([5, 14, 19, 24], [7, 9, 12, 18]), ([5, 14, 19, 24], [7, 9, 18, 28]), ([5, 14, 19, 24], [7, 10, 17, 28]), ([5, 14, 19, 24], [7, 12, 17, 26]), ([5, 14, 19, 24], [7, 12, 18, 25]), ([5, 14, 19, 24], [9, 14, 18, 21]), ([5, 14, 19, 24], [10, 13, 17, 22]), ([5, 14, 19, 24], [10, 13, 19, 22]), ([5, 14, 19, 24], [11, 12, 17, 22]), ([5, 14, 19, 24], [11, 12, 18, 21]), ([6, 9, 18, 28], [3, 12, 21, 26]), ([6, 9, 18, 28], [3, 12, 22, 25]), ([6, 9, 18, 28], [3, 13, 22, 26]), ([6, 9, 18, 28], [5, 9, 14, 18]), ([6, 9, 18, 28], [5, 10, 19, 28]), ([6, 9, 18, 28], [5, 10, 22, 25]), ([6, 9, 18, 28], [5, 11, 12, 18]), ([6, 9, 18, 28], [5, 11, 18, 28]), ([6, 9, 18, 28], [5, 14, 18, 25]), ([6, 9, 18, 28], [6, 9, 19, 28]), ([6, 9, 18, 28], [6, 9, 21, 26]), ([6, 9, 18, 28], [6, 11, 17, 28]), ([6, 9, 18, 28], [6, 13, 17, 26]), ([6, 9, 18, 28], [6, 13, 19, 26]), ([6, 9, 18, 28], [7, 9, 12, 18]), ([6, 9, 18, 28], [7, 9, 18, 28]), ([6, 9, 18, 28], [7, 10, 17, 28]), ([6, 9, 18, 28], [7, 12, 17, 26]), ([6, 9, 18, 28], [7, 12, 18, 25]), ([6, 9, 18, 28], [9, 14, 18, 21]), ([6, 9, 18, 28], [10, 13, 17, 22]), ([6, 9, 18, 28], [10, 13, 19, 22])]
def symChunk7 : List (List Nat × List Nat) := [([6, 9, 18, 28], [11, 12, 17, 22]), ([6, 9, 18, 28], [11, 12, 18, 21]), ([6, 9, 19, 28], [3, 12, 21, 26]), ([6, 9, 19, 28], [3, 12, 22, 25]), ([6, 9, 19, 28], [3, 13, 22, 26]), ([6, 9, 19, 28], [5, 9, 14, 18]), ([6, 9, 19, 28], [5, 10, 19, 28]), ([6, 9, 19, 28], [5, 10, 22, 25]), ([6, 9, 19, 28], [5, 11, 12, 18]), ([6, 9, 19, 28], [5, 11, 18, 28]), ([6, 9, 19, 28], [5, 14, 18, 25]), ([6, 9, 19, 28], [6, 9, 19, 28]), ([6, 9, 19, 28], [6, 9, 21, 26]), ([6, 9, 19, 28], [6, 11, 17, 28]), ([6, 9, 19, 28], [6, 13, 17, 26]), ([6, 9, 19, 28], [6, 13, 19, 26]), ([6, 9, 19, 28], [7, 9, 18, 28]), ([6, 9, 19, 28], [7, 10, 17, 28]), ([6, 9, 19, 28], [7, 12, 17, 26]), ([6, 9, 19, 28], [7, 12, 18, 25]), ([6, 9, 19, 28], [9, 14, 18, 21]), ([6, 9, 19, 28], [10, 13, 17, 22]), ([6, 9, 19, 28], [10, 13, 19, 22]), ([6, 9, 19, 28], [11, 12, 17, 22]), ([6, 9, 19, 28], [11, 12, 18, 21]), ([6, 9, 20, 26], [3, 12, 21, 26]), ([6, 9, 20, 26], [3, 12, 22, 25]), ([6, 9, 20, 26], [3, 13, 22, 26]), ([6, 9, 20, 26], [5, 9, 14, 18]), ([6, 9, 20, 26], [5, 10, 19, 28]), ([6, 9, 20, 26], [5, 10, 22, 25]), ([6, 9, 20, 26], [5, 11, 12, 18]), ([6, 9, 20, 26], [5, 11, 18, 28]), ([6, 9, 20, 26], [5, 14, 18, 25]), ([6, 9, 20, 26], [6, 9, 19, 28]), ([6, 9, 20, 26], [6, 9, 21, 26]), ([6, 9, 20, 26], [6, 11, 17, 28]), ([6, 9, 20, 26], [6, 13, 17, 26]), ([6, 9, 20, 26], [6, 13, 19, 26]), ([6, 9, 20, 26], [7, 9, 18, 28]), ([6, 9, 20, 26], [7, 10, 17, 28]), ([6, 9, 20, 26], [7, 12, 17, 26]), ([6, 9, 20, 26], [9, 14, 18, 21]), ([6, 9, 20, 26], [10, 13, 17, 22]), ([6, 9, 20, 26], [10, 13, 19, 22]), ([6, 9, 20, 26], [11, 12, 17, 22]), ([6, 9, 20, 26], [11, 12, 18, 21]), ([6, 9, 21, 26], [3, 12, 21, 26]), ([6, 9, 21, 26], [3, 12, 22, 25]), ([6, 9, 21, 26], [3, 13, 22, 26]), ([6, 9, 21, 26], [5, 9, 14, 18]), ([6, 9, 21, 26], [5, 10, 19, 28]), ([6, 9, 21, 26], [5, 10, 22, 25]), ([6, 9, 21, 26], [5, 11, 18, 28]), ([6, 9, 21, 26], [5, 14, 18, 25]), ([6, 9, 21, 26], [6, 9, 19, 28])]
def symChunk8 : List (List Nat × List Nat) := [([6, 9, 21, 26], [6, 9, 21, 26]), ([6, 9, 21, 26], [6, 11, 17, 28]), ([6, 9, 21, 26], [6, 13, 17, 26]), ([6, 9, 21, 26], [6, 13, 19, 26]), ([6, 9, 21, 26], [7, 9, 18, 28]), ([6, 9, 21, 26], [7, 10, 17, 28]), ([6, 9, 21, 26], [7, 12, 17, 26]), ([6, 9, 21, 26], [9, 14, 18, 21]), ([6, 9, 21, 26], [10, 13, 17, 22]), ([6, 9, 21, 26], [10, 13, 19, 22]), ([6, 9, 21, 26], [11, 12, 17, 22]), ([6, 9, 21, 26], [11, 12, 18, 21]), ([6, 11, 17, 28], [3, 12, 21, 26]), ([6, 11, 17, 28], [3, 12, 22, 25]), ([6, 11, 17, 28], [3, 13, 22, 26]), ([6, 11, 17, 28], [5, 9, 14, 18]), ([6, 11, 17, 28], [5, 10, 19, 28]), ([6, 11, 17, 28], [5, 10, 22, 25]), ([6, 11, 17, 28], [5, 11, 18, 28]), ([6, 11, 17, 28], [5, 14, 18, 25]), ([6, 11, 17, 28], [6, 9, 19, 28]), ([6, 11, 17, 28], [6, 9, 21, 26]), ([6, 11, 17, 28], [6, 11, 17, 28]), ([6, 11, 17, 28], [6, 13, 17, 26]), ([6, 11, 17, 28], [6, 13, 19, 26]), ([6, 11, 17, 28], [7, 9, 18, 28]), ([6, 11, 17, 28], [7, 10, 17, 28]), ([6, 11, 17, 28], [7, 12, 17, 26]), ([6, 11, 17, 28], [9, 14, 18, 21]), ([6, 11, 17, 28], [10, 13, 17, 22]), ([6, 11, 17, 28], [10, 13, 19, 22]), ([6, 11, 17, 28], [11, 12, 17, 22]), ([6, 11, 21, 24], [3, 12, 21, 26]), ([6, 11, 21, 24], [3, 12, 22, 25]), ([6, 11, 21, 24], [3, 13, 22, 26]), ([6, 11, 21, 24], [5, 9, 14, 18]), ([6, 11, 21, 24], [5, 10, 19, 28]), ([6, 11, 21, 24], [5, 10, 22, 25]), ([6, 11, 21, 24], [5, 11, 18, 28]), ([6, 11, 21, 24], [5, 14, 18, 25]), ([6, 11, 21, 24], [6, 9, 19, 28]), ([6, 11, 21, 24], [6, 9, 21, 26]), ([6, 11, 21, 24], [6, 11, 17, 28]), ([6, 11, 21, 24], [6, 13, 17, 26]), ([6, 11, 21, 24], [6, 13, 19, 26]), ([6, 11, 21, 24], [7, 9, 18, 28]), ([6, 11, 21, 24], [7, 10, 17, 28]), ([6, 11, 21, 24], [9, 14, 18, 21]), ([6, 11, 21, 24], [10, 13, 17, 22]), ([6, 11, 21, 24], [10, 13, 19, 22]), ([6, 11, 21, 24], [11, 12, 17, 22]), ([6, 13, 17, 26], [3, 12, 22, 25]), ([6, 13, 17, 26], [3, 13, 22, 26]), ([6, 13, 17, 26], [5, 9, 14, 18]), ([6, 13, 17, 26], [5, 10, 19, 28])]
def symChunk9 : List (List Nat × List Nat) := [([6, 13, 17, 26], [5, 10, 22, 25]), ([6, 13, 17, 26], [5, 11, 18, 28]), ([6, 13, 17, 26], [5, 14, 18, 25]), ([6, 13, 17, 26], [6, 9, 19, 28]), ([6, 13, 17, 26], [6, 9, 21, 26]), ([6, 13, 17, 26], [6, 11, 17, 28]), ([6, 13, 17, 26], [6, 13, 17, 26]), ([6, 13, 17, 26], [6, 13, 19, 26]), ([6, 13, 17, 26], [7, 9, 18, 28]), ([6, 13, 17, 26], [7, 10, 17, 28]), ([6, 13, 17, 26], [9, 14, 18, 21]), ([6, 13, 17, 26], [10, 13, 17, 22]), ([6, 13, 17, 26], [10, 13, 19, 22]), ([6, 13, 17, 26], [11, 12, 17, 22]), ([6, 13, 19, 24], [3, 12, 22, 25]), ([6, 13, 19, 24], [3, 13, 22, 26]), ([6, 13, 19, 24], [5, 9, 14, 18]), ([6, 13, 19, 24], [5, 10, 19, 28]), ([6, 13, 19, 24], [5, 10, 22, 25]), ([6, 13, 19, 24], [5, 11, 18, 28]), ([6, 13, 19, 24], [5, 14, 18, 25]), ([6, 13, 19, 24], [6, 9, 19, 28]), ([6, 13, 19, 24], [6, 9, 21, 26]), ([6, 13, 19, 24], [6, 11, 17, 28]), ([6, 13, 19, 24], [6, 13, 17, 26]), ([6, 13, 19, 24], [6, 13, 19, 26]), ([6, 13, 19, 24], [7, 9, 18, 28]), ([6, 13, 19, 24], [7, 10, 17, 28]), ([6, 13, 19, 24], [9, 14, 18, 21]), ([6, 13, 19, 24], [10, 13, 17, 22]), ([6, 13, 19, 24], [10, 13, 19, 22]), ([7, 9, 18, 28], [3, 13, 22, 26]), ([7, 9, 18, 28], [5, 9, 14, 18]), ([7, 9, 18, 28], [5, 10, 19, 28]), ([7, 9, 18, 28], [5, 10, 22, 25]), ([7, 9, 18, 28], [5, 11, 18, 28]), ([7, 9, 18, 28], [5, 14, 18, 25]), ([7, 9, 18, 28], [6, 9, 19, 28]), ([7, 9, 18, 28], [6, 9, 21, 26]), ([7, 9, 18, 28], [6, 11, 17, 28]), ([7, 9, 18, 28], [6, 13, 17, 26]), ([7, 9, 18, 28], [6, 13, 19, 26]), ([7, 9, 18, 28], [7, 9, 18, 28]), ([7, 9, 18, 28], [7, 10, 17, 28]), ([7, 9, 18, 28], [9, 14, 18, 21]), ([7, 9, 18, 28], [10, 13, 17, 22]), ([7, 9, 18, 28], [10, 13, 19, 22]), ([7, 9, 20, 26], [3, 13, 22, 26]), ([7, 9, 20, 26], [5, 9, 14, 18]), ([7, 9, 20, 26], [5, 10, 19, 28]), ([7, 9, 20, 26], [5, 10, 22, 25]), ([7, 9, 20, 26], [5, 11, 18, 28]), ([7, 9, 20, 26], [5, 14, 18, 25]), ([7, 9, 20, 26], [6, 9, 19, 28]), ([7, 9, 20, 26], [6, 9, 21, 26]), ([7, 9, 20, 26], [6, 11, 17, 28])]
def symChunk10 : List (List Nat × List Nat) := [([7, 9, 20, 26], [6, 13, 17, 26]), ([7, 9, 20, 26], [6, 13, 19, 26]), ([7, 9, 20, 26], [7, 10, 17, 28]), ([7, 9, 20, 26], [9, 14, 18, 21]), ([7, 9, 20, 26], [10, 13, 17, 22]), ([7, 9, 20, 26], [10, 13, 19, 22]), ([7, 10, 17, 28], [3, 13, 22, 26]), ([7, 10, 17, 28], [5, 9, 14, 18]), ([7, 10, 17, 28], [5, 10, 19, 28]), ([7, 10, 17, 28], [5, 10, 22, 25]), ([7, 10, 17, 28], [5, 14, 18, 25]), ([7, 10, 17, 28], [6, 9, 19, 28]), ([7, 10, 17, 28], [6, 9, 21, 26]), ([7, 10, 17, 28], [6, 11, 17, 28]), ([7, 10, 17, 28], [6, 13, 17, 26]), ([7, 10, 17, 28], [6, 13, 19, 26]), ([7, 10, 17, 28], [7, 10, 17, 28]), ([7, 10, 17, 28], [9, 14, 18, 21]), ([7, 10, 17, 28], [10, 13, 17, 22]), ([7, 10, 17, 28], [10, 13, 19, 22]), ([7, 10, 20, 25], [3, 13, 22, 26]), ([7, 10, 20, 25], [5, 9, 14, 18]), ([7, 10, 20, 25], [5, 10, 19, 28]), ([7, 10, 20, 25], [5, 10, 22, 25]), ([7, 10, 20, 25], [5, 14, 18, 25]), ([7, 10, 20, 25], [6, 9, 19, 28]), ([7, 10, 20, 25], [6, 9, 21, 26]), ([7, 10, 20, 25], [6, 11, 17, 28]), ([7, 10, 20, 25], [6, 13, 17, 26]), ([7, 10, 20, 25], [6, 13, 19, 26]), ([7, 10, 20, 25], [9, 14, 18, 21]), ([7, 10, 20, 25], [10, 13, 17, 22]), ([7, 10, 20, 25], [10, 13, 19, 22]), ([7, 12, 17, 26], [3, 13, 22, 26]), ([7, 12, 17, 26], [5, 9, 14, 18]), ([7, 12, 17, 26], [5, 10, 22, 25]), ([7, 12, 17, 26], [5, 14, 18, 25]), ([7, 12, 17, 26], [6, 9, 19, 28]), ([7, 12, 17, 26], [6, 9, 21, 26]), ([7, 12, 17, 26], [6, 11, 17, 28]), ([7, 12, 17, 26], [6, 13, 17, 26]), ([7, 12, 17, 26], [6, 13, 19, 26]), ([7, 12, 17, 26], [9, 14, 18, 21]), ([7, 12, 17, 26], [10, 13, 17, 22]), ([7, 12, 17, 26], [10, 13, 19, 22]), ([7, 12, 18, 25], [3, 13, 22, 26]), ([7, 12, 18, 25], [5, 9, 14, 18]), ([7, 12, 18, 25], [5, 10, 22, 25]), ([7, 12, 18, 25], [5, 14, 18, 25]), ([7, 12, 18, 25], [6, 9, 19, 28]), ([7, 12, 18, 25], [6, 9, 21, 26]), ([7, 12, 18, 25], [6, 13, 17, 26]), ([7, 12, 18, 25], [6, 13, 19, 26]), ([7, 12, 18, 25], [9, 14, 18, 21]), ([7, 12, 18, 25], [10, 13, 17, 22])]
def symChunk11 : List (List Nat × List Nat) := [([7, 12, 18, 25], [10, 13, 19, 22]), ([9, 14, 18, 20], [3, 13, 22, 26]), ([9, 14, 18, 20], [5, 9, 14, 18]), ([9, 14, 18, 20], [5, 10, 22, 25]), ([9, 14, 18, 20], [5, 14, 18, 25]), ([9, 14, 18, 20], [6, 9, 21, 26]), ([9, 14, 18, 20], [6, 13, 17, 26]), ([9, 14, 18, 20], [6, 13, 19, 26]), ([9, 14, 18, 20], [9, 14, 18, 21]), ([9, 14, 18, 20], [10, 13, 17, 22]), ([9, 14, 18, 20], [10, 13, 19, 22]), ([9, 14, 18, 21], [3, 13, 22, 26]), ([9, 14, 18, 21], [5, 10, 22, 25]), ([9, 14, 18, 21], [5, 14, 18, 25]), ([9, 14, 18, 21], [6, 9, 21, 26]), ([9, 14, 18, 21], [6, 13, 17, 26]), ([9, 14, 18, 21], [6, 13, 19, 26]), ([9, 14, 18, 21], [9, 14, 18, 21]), ([9, 14, 18, 21], [10, 13, 17, 22]), ([9, 14, 18, 21], [10, 13, 19, 22]), ([9, 14, 19, 20], [3, 13, 22, 26]), ([9, 14, 19, 20], [5, 10, 22, 25]), ([9, 14, 19, 20], [5, 14, 18, 25]), ([9, 14, 19, 20], [6, 9, 21, 26]), ([9, 14, 19, 20], [6, 13, 17, 26]), ([9, 14, 19, 20], [6, 13, 19, 26]), ([9, 14, 19, 20], [10, 13, 17, 22]), ([9, 14, 19, 20], [10, 13, 19, 22]), ([10, 13, 17, 22], [3, 13, 22, 26]), ([10, 13, 17, 22], [5, 10, 22, 25]), ([10, 13, 17, 22], [6, 9, 21, 26]), ([10, 13, 17, 22], [6, 13, 17, 26]), ([10, 13, 17, 22], [6, 13, 19, 26]), ([10, 13, 17, 22], [10, 13, 17, 22]), ([10, 13, 17, 22], [10, 13, 19, 22]), ([10, 13, 19, 20], [3, 13, 22, 26]), ([10, 13, 19, 20], [5, 10, 22, 25]), ([10, 13, 19, 20], [6, 9, 21, 26]), ([10, 13, 19, 20], [6, 13, 17, 26]), ([10, 13, 19, 20], [6, 13, 19, 26]), ([10, 13, 19, 20], [10, 13, 19, 22]), ([10, 13, 22, 25], [3, 13, 22, 26]), ([10, 13, 22, 25], [6, 9, 21, 26]), ([10, 13, 22, 25], [6, 13, 17, 26]), ([10, 13, 22, 25], [6, 13, 19, 26]), ([10, 13, 22, 25], [10, 13, 19, 22]), ([11, 12, 17, 22], [3, 13, 22, 26]), ([11, 12, 17, 22], [6, 9, 21, 26]), ([11, 12, 17, 22], [6, 13, 17, 26]), ([11, 12, 17, 22], [6, 13, 19, 26]), ([11, 12, 18, 21], [3, 13, 22, 26]), ([11, 12, 18, 21], [6, 9, 21, 26]), ([11, 12, 18, 21], [6, 13, 19, 26]), ([11, 12, 22, 25], [3, 13, 22, 26]), ([11, 12, 22, 25], [6, 13, 19, 26]), ([11, 13, 22, 24], [3, 13, 22, 26])]

def allSymPairs : List (List Nat × List Nat) :=
  symChunk0 ++ symChunk1 ++ symChunk2 ++ symChunk3 ++ symChunk4 ++ symChunk5 ++
  symChunk6 ++ symChunk7 ++ symChunk8 ++ symChunk9 ++ symChunk10 ++ symChunk11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y1_chk0 : Y1_R3.all (fun rs => Y1_C4_0.all (fun cs => !canReachY1 6 false (rs.map rMask ++ cs.map cMask))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y1_chk1 : Y1_R3.all (fun rs => Y1_C4_1.all (fun cs => !canReachY1 6 false (rs.map rMask ++ cs.map cMask))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caseA_chk0 : symChunk0.all (fun p => !canReachT 8 true (p.1.map rMask ++ p.2.map cMask)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caseA_chk1 : symChunk1.all (fun p => !canReachT 8 true (p.1.map rMask ++ p.2.map cMask)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caseA_chk2 : symChunk2.all (fun p => !canReachT 8 true (p.1.map rMask ++ p.2.map cMask)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caseA_chk3 : symChunk3.all (fun p => !canReachT 8 true (p.1.map rMask ++ p.2.map cMask)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caseA_chk4 : symChunk4.all (fun p => !canReachT 8 true (p.1.map rMask ++ p.2.map cMask)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caseA_chk5 : symChunk5.all (fun p => !canReachT 8 true (p.1.map rMask ++ p.2.map cMask)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caseA_chk6 : symChunk6.all (fun p => !canReachT 8 true (p.1.map rMask ++ p.2.map cMask)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caseA_chk7 : symChunk7.all (fun p => !canReachT 8 true (p.1.map rMask ++ p.2.map cMask)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caseA_chk8 : symChunk8.all (fun p => !canReachT 8 true (p.1.map rMask ++ p.2.map cMask)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caseA_chk9 : symChunk9.all (fun p => !canReachT 8 true (p.1.map rMask ++ p.2.map cMask)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caseA_chk10 : symChunk10.all (fun p => !canReachT 8 true (p.1.map rMask ++ p.2.map cMask)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caseA_chk11 : symChunk11.all (fun p => !canReachT 8 true (p.1.map rMask ++ p.2.map cMask)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case7_chk : allSymPairs.all (fun p => !canReachT 7 false (p.1.map rMask ++ p.2.map cMask)) = true := by
  decide +kernel

theorem caseA_all : allSymPairs.all (fun p => !canReachT 8 true (p.1.map rMask ++ p.2.map cMask)) = true := by
  simp only [allSymPairs, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨caseA_chk0, caseA_chk1⟩, caseA_chk2⟩, caseA_chk3⟩, caseA_chk4⟩, caseA_chk5⟩,
    caseA_chk6⟩, caseA_chk7⟩, caseA_chk8⟩, caseA_chk9⟩, caseA_chk10⟩, caseA_chk11⟩

def allSub3 {α : Type} (L : List α) (f : α → α → α → Bool) : Bool :=
  match L with
  | [] => true
  | a :: r1 =>
    let rec g2 : List α → Bool
      | [] => true
      | b :: r2 => r2.all (fun c => f a b c) && g2 r2
    g2 r1 && allSub3 r1 f

def allSub4 {α : Type} (L : List α) (f : α → α → α → α → Bool) : Bool :=
  match L with
  | [] => true
  | a :: r1 => allSub3 r1 (fun b c d => f a b c d) && allSub4 r1 f

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem R4_complete : allSub4 cov5Pairs (fun a b c d =>
    if (((a.2 ||| b.2 ||| c.2 ||| d.2) &&& rowGraph Tm) == rowGraph Tm)
    then R4.contains [a.1, b.1, c.1, d.1] else true) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem C4_complete : allSub4 cov5Pairs (fun a b c d =>
    if (((a.2 ||| b.2 ||| c.2 ||| d.2) &&& colGraph Tm) == colGraph Tm)
    then C4.contains [a.1, b.1, c.1, d.1] else true) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Y1_R3_complete : allSub3 cov5Pairs (fun a b c =>
    if (((a.2 ||| b.2 ||| c.2) &&& rowGraph Y1) == rowGraph Y1)
    then Y1_R3.contains [a.1, b.1, c.1] else true) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Y1_C4_complete : allSub4 cov5Pairs (fun a b c d =>
    if (((a.2 ||| b.2 ||| c.2 ||| d.2) &&& colGraph Y1) == colGraph Y1)
    then (Y1_C4_0 ++ Y1_C4_1).contains [a.1, b.1, c.1, d.1] else true) = true := by decide +kernel

def insSort (a : Nat) : List Nat → List Nat
  | [] => [a]
  | y :: ys => if a ≤ y then a :: y :: ys else y :: insSort a ys

def sortList : List Nat → List Nat
  | [] => []
  | x :: xs => insSort x (sortList xs)

def leList : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x < y then true else if x == y then leList xs ys else false

def lePair (p q : List Nat × List Nat) : Bool :=
  if p.1 == q.1 then leList p.2 q.2 else leList p.1 q.1

def dualPair (p : List Nat × List Nat) : List Nat × List Nat :=
  (sortList (p.2.map rev5), sortList (p.1.map rev5))

theorem leList_total : ∀ xs ys : List Nat, leList xs ys = true ∨ leList ys xs = true
  | [], _ => Or.inl rfl
  | _ :: _, [] => Or.inr rfl
  | x :: xs, y :: ys => by
    simp only [leList]
    by_cases h1 : x < y
    · exact Or.inl (by simp [h1])
    · by_cases h2 : x = y
      · subst h2; simp only [lt_self_iff_false, ↓reduceIte, beq_self_eq_true]; exact leList_total xs ys
      · have h3 : y < x := by omega
        exact Or.inr (by simp [h3])

theorem lePair_total (p q : List Nat × List Nat) : lePair p q = true ∨ lePair q p = true := by
  simp only [lePair]
  by_cases h : p.1 = q.1
  · simp only [h, beq_self_eq_true, ↓reduceIte]; exact leList_total p.2 q.2
  · have h1 : (p.1 == q.1) = false := beq_false_of_ne h
    have h2 : (q.1 == p.1) = false := beq_false_of_ne (Ne.symm h)
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]; exact leList_total p.1 q.1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem symPairs_eq :
    allSymPairs = R4.flatMap (fun rs => C4.filterMap (fun cs =>
      if lePair (rs, cs) (dualPair (rs, cs)) then some (rs, cs) else none)) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4_dual_C4 : R4.all (fun rs => C4.contains (sortList (rs.map rev5))) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C4_dual_R4 : C4.all (fun cs => R4.contains (sortList (cs.map rev5))) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4_C4_dual_invol :
    R4.all (fun rs => C4.all (fun cs => dualPair (dualPair (rs, cs)) == (rs, cs))) = true := by
  decide +kernel

theorem symPairs_cover {rs cs : List Nat} (hrs : rs ∈ R4) (hcs : cs ∈ C4) :
    (rs, cs) ∈ allSymPairs ∨ dualPair (rs, cs) ∈ allSymPairs := by
  have hmem : ∀ r c, r ∈ R4 → c ∈ C4 → lePair (r, c) (dualPair (r, c)) = true → (r, c) ∈ allSymPairs := by
    intro r c hr hc hle
    rw [symPairs_eq, List.mem_flatMap]
    exact ⟨r, hr, List.mem_filterMap.mpr ⟨c, hc, by simp [hle]⟩⟩
  rcases lePair_total (rs, cs) (dualPair (rs, cs)) with h | h
  · exact Or.inl (hmem rs cs hrs hcs h)
  · right
    have hdr : (dualPair (rs, cs)).1 ∈ R4 := List.mem_of_elem_eq_true (List.all_eq_true.mp C4_dual_R4 cs hcs)
    have hdc : (dualPair (rs, cs)).2 ∈ C4 := List.mem_of_elem_eq_true (List.all_eq_true.mp R4_dual_C4 rs hrs)
    have hinv : dualPair (dualPair (rs, cs)) = (rs, cs) :=
      beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp R4_C4_dual_invol rs hrs) cs hcs)
    have hle' : lePair (dualPair (rs, cs)) (dualPair (dualPair (rs, cs))) = true := by rwa [hinv]
    exact hmem (dualPair (rs, cs)).1 (dualPair (rs, cs)).2 hdr hdc hle'

theorem Y1_minR : no2Sets (rowGraph Y1) = true := by decide +kernel
theorem Y1_minC : no3Sets (colGraph Y1) = true := by decide +kernel
theorem Tm_minR : no3Sets (rowGraph Tm) = true := by decide +kernel
theorem Tm_minC : no3Sets (colGraph Tm) = true := by decide +kernel
theorem rowGraph_lt (M : Nat) : rowGraph M < 2 ^ 25 := by
  unfold rowGraph; dsimp only
  have h : ∀ a0 a1 a2 a3 a4 : Nat, a0 < 32 → a1 < 32 → a2 < 32 → a3 < 32 → a4 < 32 →
      a0 ||| (a1 <<< 5) ||| (a2 <<< 10) ||| (a3 <<< 15) ||| (a4 <<< 20) < 2 ^ 25 := by
    intro a0 a1 a2 a3 a4 h0 h1 h2 h3 h4
    refine Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow ?_ ?_) ?_) ?_) ?_
    · omega
    · rw [Nat.shiftLeft_eq]; omega
    · rw [Nat.shiftLeft_eq]; omega
    · rw [Nat.shiftLeft_eq]; omega
    · rw [Nat.shiftLeft_eq]; omega
  exact h _ _ _ _ _ (pack5_lt _ _ _ _ _) (pack5_lt _ _ _ _ _) (pack5_lt _ _ _ _ _) (pack5_lt _ _ _ _ _) (pack5_lt _ _ _ _ _)

theorem colGraph_lt (M : Nat) : colGraph M < 2 ^ 25 := by
  unfold colGraph; dsimp only
  have h : ∀ a0 a1 a2 a3 a4 : Nat, a0 < 32 → a1 < 32 → a2 < 32 → a3 < 32 → a4 < 32 →
      a0 ||| (a1 <<< 5) ||| (a2 <<< 10) ||| (a3 <<< 15) ||| (a4 <<< 20) < 2 ^ 25 := by
    intro a0 a1 a2 a3 a4 h0 h1 h2 h3 h4
    refine Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow ?_ ?_) ?_) ?_) ?_
    · omega
    · rw [Nat.shiftLeft_eq]; omega
    · rw [Nat.shiftLeft_eq]; omega
    · rw [Nat.shiftLeft_eq]; omega
    · rw [Nat.shiftLeft_eq]; omega
  exact h _ _ _ _ _ (pack5_lt _ _ _ _ _) (pack5_lt _ _ _ _ _) (pack5_lt _ _ _ _ _) (pack5_lt _ _ _ _ _) (pack5_lt _ _ _ _ _)

open Classical in
inductive LiveTrace (M : Nat) : Nat → Nat → Nat → Finset Nat → Prop
  | stop : LiveTrace M 0 0 0 {M}
  | step {a b : Nat} {op : Bool} {U : Finset Nat} {m gR lR : Nat}
      (ha : a < 2 ^ 25) (hb : b < 2 ^ 25) (hab : a ≠ b)
      (hva : bop op a b ≠ a) (hvb : bop op a b ≠ b)
      (hnb : bop op a b ∉ baseN) (hnu : bop op a b ∉ U)
      (hl : LiveTrace M m gR lR (insert (bop op a b) U)) :
      LiveTrace M (m + 1)
        (gR + (if a ∈ U ∧ a ∉ baseN then 1 else 0) + (if b ∈ U ∧ b ∉ baseN then 1 else 0))
        (lR + (if a ∈ U ∧ a ∈ baseN then 1 else 0) + (if b ∈ U ∧ b ∈ baseN then 1 else 0))
        (insert a (insert b U))

theorem LiveTrace.card_eq {M m gR lR : Nat} {S : Finset Nat} (h : LiveTrace M m gR lR S) :
    S.card + gR + lR = m + 1 := by
  induction h with
  | stop => simp
  | @step a b op U m gR lR _ _ hab _ _ _ hnu _ ih =>
    rw [Finset.card_insert_of_notMem hnu] at ih
    by_cases haU : a ∈ U <;> by_cases hbU : b ∈ U
    · have h1 : insert a (insert b U) = U := by rw [Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem haU]
      rw [h1]
      by_cases haB : a ∈ baseN <;> by_cases hbB : b ∈ baseN <;> simp [haU, hbU, haB, hbB] <;> omega
    · have ha' : a ∈ insert b U := Finset.mem_insert_of_mem haU
      rw [Finset.insert_eq_of_mem ha', Finset.card_insert_of_notMem hbU]
      by_cases haB : a ∈ baseN <;> simp [haU, hbU, haB] <;> omega
    · rw [Finset.insert_eq_of_mem hbU, Finset.card_insert_of_notMem haU]
      by_cases hbB : b ∈ baseN <;> simp [haU, hbU, hbB] <;> omega
    · have ha' : a ∉ insert b U := by simp [hab, haU]
      rw [Finset.card_insert_of_notMem ha', Finset.card_insert_of_notMem hbU]
      simp [haU, hbU]; omega

theorem LiveTrace.sep {M m gR lR : Nat} {S : Finset Nat} (h : LiveTrace M m gR lR S) :
    SepN (S : Set Nat) M := by
  induction h with
  | stop => intro p _ q _ hp hq; exact ⟨M, by simp, hp, hq⟩
  | @step a b op U m gR lR _ _ _ _ _ _ _ _ ih =>
    intro p hp25 q hq25 hp hq
    obtain ⟨w, hw, hw1, hw2⟩ := ih p hp25 q hq25 hp hq
    simp only [Finset.coe_insert, Set.mem_insert_iff, SetLike.mem_coe] at hw
    rcases hw with rfl | hwU
    · rcases bop_sep op a b p q hw1 hw2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨a, by simp, h1, h2⟩
      · exact ⟨b, by simp, h1, h2⟩
    · exact ⟨w, by simp [hwU], hw1, hw2⟩

theorem LiveTrace.lt {M m gR lR : Nat} {S : Finset Nat} (hM : M < 2 ^ 25) (h : LiveTrace M m gR lR S) :
    ∀ x ∈ S, x < 2 ^ 25 := by
  induction h with
  | stop => intro x hx; rw [Finset.mem_singleton] at hx; subst hx; exact hM
  | @step a b op U m gR lR ha hb _ _ _ _ _ _ ih =>
    intro x hx
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hxU
    · exact ha
    · exact hb
    · exact ih x (Finset.mem_insert_of_mem hxU)

theorem LiveTrace.no_m1_g1_aux {M m g l : Nat} {S : Finset Nat} (h : LiveTrace M m g l S)
    (hm : m = 1) (hg : g = 1) (hl : l = 0) : False := by
  have hc := h.card_eq
  have h1 : S.card = 1 := by omega
  cases h with
  | stop => omega
  | @step a b op U m' gR' lR' _ _ hab _ _ _ _ _ =>
    have ha : a ∈ insert a (insert b U) := by simp
    have hb : b ∈ insert a (insert b U) := by simp
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    rw [hx, Finset.mem_singleton] at ha hb
    exact hab (ha.trans hb.symm)

theorem LiveTrace.no_m1_g1 {M : Nat} {S : Finset Nat} (h : LiveTrace M 1 1 0 S) : False :=
  h.no_m1_g1_aux rfl rfl rfl

open Classical in
theorem LiveTrace.dual {M m gR lR : Nat} {S : Finset Nat} (hM : M < 2 ^ 25) (h : LiveTrace M m gR lR S) :
    LiveTrace (dualM M) m gR lR (S.image dualM) := by
  induction h with
  | stop => simp only [Finset.image_singleton]; exact .stop
  | @step a b op U m gR lR ha hb hab hva hvb hnb hnu hl ih =>
    have hU_lt : ∀ x ∈ U, x < 2 ^ 25 := fun x hx => hl.lt hM x (Finset.mem_insert_of_mem hx)
    have hdu : ∀ x ∈ U, dualM x = dualM a ↔ x = a := fun x hx =>
      ⟨fun e => by rw [← dualM_dualM x (hU_lt x hx), ← dualM_dualM a ha, e], fun e => congrArg dualM e⟩
    have ha_iff : dualM a ∈ U.image dualM ↔ a ∈ U := by
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨x, hxU, he⟩; rw [← (hdu x hxU).mp he]; exact hxU
      · intro h; exact ⟨a, h, rfl⟩
    have hb_iff : dualM b ∈ U.image dualM ↔ b ∈ U := by
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨x, hxU, he⟩
        have : x = b := by rw [← dualM_dualM x (hU_lt x hxU), ← dualM_dualM b hb, he]
        rwa [← this]
      · intro h; exact ⟨b, h, rfl⟩
    have hba : dualM a ∈ baseN ↔ a ∈ baseN :=
      ⟨fun h => by rw [← dualM_dualM a ha]; exact dualM_baseN h, dualM_baseN⟩
    have hbb : dualM b ∈ baseN ↔ b ∈ baseN :=
      ⟨fun h => by rw [← dualM_dualM b hb]; exact dualM_baseN h, dualM_baseN⟩
    have hab' : dualM a ≠ dualM b := fun e => hab (by rw [← dualM_dualM a ha, ← dualM_dualM b hb, e])
    have hv_lt : bop op a b < 2 ^ 25 := by cases op <;> [exact Nat.or_lt_two_pow ha hb; exact Nat.and_lt_two_pow a hb]
    have hva' : bop op (dualM a) (dualM b) ≠ dualM a := by
      rw [← dualM_bop]; intro e
      have h1 := congrArg dualM e; rw [dualM_dualM _ hv_lt, dualM_dualM a ha] at h1; exact hva h1
    have hvb' : bop op (dualM a) (dualM b) ≠ dualM b := by
      rw [← dualM_bop]; intro e
      have h1 := congrArg dualM e; rw [dualM_dualM _ hv_lt, dualM_dualM b hb] at h1; exact hvb h1
    have hnb' : bop op (dualM a) (dualM b) ∉ baseN := by
      rw [← dualM_bop]; intro h; apply hnb; rw [← dualM_dualM _ hv_lt]; exact dualM_baseN h
    have hnu' : bop op (dualM a) (dualM b) ∉ U.image dualM := by
      rw [← dualM_bop]; simp only [Finset.mem_image, not_exists, not_and]
      intro x hxU he
      have : x = bop op a b := by rw [← dualM_dualM x (hU_lt x hxU), ← dualM_dualM _ hv_lt, he]
      exact hnu (this ▸ hxU)
    have hstep := LiveTrace.step (dualM_lt a) (dualM_lt b) hab' hva' hvb' hnb' hnu' (by rw [← dualM_bop, ← Finset.image_insert]; exact ih)
    have hg1 : (if dualM a ∈ U.image dualM ∧ dualM a ∉ baseN then 1 else 0) = (if a ∈ U ∧ a ∉ baseN then 1 else 0) := by simp [ha_iff, hba]
    have hg2 : (if dualM b ∈ U.image dualM ∧ dualM b ∉ baseN then 1 else 0) = (if b ∈ U ∧ b ∉ baseN then 1 else 0) := by simp [hb_iff, hbb]
    have hl1 : (if dualM a ∈ U.image dualM ∧ dualM a ∈ baseN then 1 else 0) = (if a ∈ U ∧ a ∈ baseN then 1 else 0) := by simp [ha_iff, hba]
    have hl2 : (if dualM b ∈ U.image dualM ∧ dualM b ∈ baseN then 1 else 0) = (if b ∈ U ∧ b ∈ baseN then 1 else 0) := by simp [hb_iff, hbb]
    rw [hg1, hg2, hl1, hl2] at hstep
    rw [Finset.image_insert, Finset.image_insert]
    exact hstep

open Classical in
theorem LiveTrace.of_foldl (M : Nat) (hM : M < 2 ^ 25) :
    ∀ (gs : List (Nat × Nat × Bool)) (A : Set Nat),
      baseN ⊆ A → (∀ x ∈ A, x < 2 ^ 25) → M ∈ gs.foldl stepN A →
      ∃ m ≤ gs.length, ∃ gR lR, ∃ S : Finset Nat, (∀ x ∈ S, x ∈ A) ∧ LiveTrace M m gR lR S
  | [], A, _, _, hmem => ⟨0, le_rfl, 0, 0, {M}, fun x hx => by rw [Finset.mem_singleton] at hx; exact hx ▸ hmem, .stop⟩
  | g :: gs, A, hbase, hAlt, hmem => by
    simp only [List.foldl_cons] at hmem
    have hA'lt : ∀ x ∈ stepN A g, x < 2 ^ 25 := by
      rintro x (hx | ⟨h1, h2, rfl⟩)
      · exact hAlt x hx
      · cases g.2.2 <;> [exact Nat.or_lt_two_pow (hAlt _ h1) (hAlt _ h2); exact Nat.and_lt_two_pow _ (hAlt _ h2)]
    obtain ⟨m, hm, gR, lR, S1, hS1, hl⟩ := of_foldl M hM gs (stepN A g) (Set.Subset.trans hbase Set.subset_union_left) hA'lt hmem
    by_cases hall : ∀ x ∈ S1, x ∈ A
    · exact ⟨m, by simp; omega, gR, lR, S1, hall, hl⟩
    · push Not at hall
      obtain ⟨w, hwS1, hwA⟩ := hall
      obtain ⟨haA, hbA, rfl⟩ := (hS1 w hwS1).resolve_left hwA
      set v := bop g.2.2 g.1 g.2.1
      have hvA : v ∉ A := hwA
      have hnb : v ∉ baseN := fun h => hvA (hbase h)
      have hva : v ≠ g.1 := fun e => hvA (e ▸ haA)
      have hvb : v ≠ g.2.1 := fun e => hvA (e ▸ hbA)
      have hab : g.1 ≠ g.2.1 := by
        intro heq
        have hv_eq : v = g.1 := by
          dsimp only [v]; rw [heq]; cases g.2.2 <;> [exact Nat.or_self _; exact Nat.and_self _]
        exact hvA (hv_eq ▸ haA)
      set U := S1.erase v
      have hnu : v ∉ U := Finset.notMem_erase v S1
      have hU_A : ∀ x ∈ U, x ∈ A := by
        intro x hx
        have hne : x ≠ v := (Finset.mem_erase.mp hx).1
        rcases hS1 x (Finset.mem_erase.mp hx).2 with h | ⟨_, _, heq⟩
        · exact h
        · exact absurd heq hne
      have hS1_eq : insert v U = S1 := Finset.insert_erase hwS1
      refine ⟨m + 1, by simp; omega, _, _, insert g.1 (insert g.2.1 U), ?_,
        LiveTrace.step (hAlt _ haA) (hAlt _ hbA) hab hva hvb hnb hnu (hS1_eq.symm ▸ hl)⟩
      intro x hx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hxU
      · exact haA
      · exact hbA
      · exact hU_A x hxU

open Classical in
theorem LiveTrace.toExpr {M m gR lR : Nat} {S : Finset Nat} (h : LiveTrace M m gR lR S) (hg : gR = 0) :
    ∀ (f : Nat → Expr), (∀ x ∈ S, (f x).eval = x) → (∀ x ∈ S, x ∈ baseN → (f x).gates = 0) →
    ∃ e : Expr, e.eval = M ∧ e.gates ≤ m + ∑ x ∈ S, (f x).gates := by
  induction h with
  | stop =>
    intro f hf _
    exact ⟨f M, hf M (by simp), by simp⟩
  | @step a b op U m gR lR _ _ hab _ _ hnb hnu hl ih =>
    intro f hf h0
    have hg0 : gR = 0 := by omega
    have ha_ng : ¬ (a ∈ U ∧ a ∉ baseN) := by intro h; simp [h] at hg
    have hb_ng : ¬ (b ∈ U ∧ b ∉ baseN) := by intro h; simp [h] at hg
    let f' : Nat → Expr := fun x => if x = bop op a b then Expr.node op (f a) (f b) else f x
    have hf' : ∀ x ∈ insert (bop op a b) U, (f' x).eval = x := by
      intro x hx
      simp only [Finset.mem_insert] at hx
      dsimp only [f']
      rcases hx with rfl | hxU
      · simp [Expr.eval, hf a (by simp), hf b (by simp)]
      · have hne : x ≠ bop op a b := fun e => hnu (e ▸ hxU)
        simp [hne, hf x (by simp [hxU])]
    have h0' : ∀ x ∈ insert (bop op a b) U, x ∈ baseN → (f' x).gates = 0 := by
      intro x hx hxb
      simp only [Finset.mem_insert] at hx
      dsimp only [f']
      rcases hx with rfl | hxU
      · exact absurd hxb hnb
      · have hne : x ≠ bop op a b := fun e => hnu (e ▸ hxU)
        simp [hne, h0 x (by simp [hxU]) hxb]
    obtain ⟨e, hev, hge⟩ := ih hg0 f' hf' h0'
    refine ⟨e, hev, ?_⟩
    have hsumU : ∑ x ∈ U, (f' x).gates = ∑ x ∈ U, (f x).gates := by
      refine Finset.sum_congr rfl fun x hxU => ?_
      have hne : x ≠ bop op a b := fun e => hnu (e ▸ hxU)
      simp [f', hne]
    rw [Finset.sum_insert hnu, hsumU] at hge
    simp only [f', ↓reduceIte, Expr.gates] at hge
    by_cases haU : a ∈ U <;> by_cases hbU : b ∈ U
    · have haB : a ∈ baseN := by by_contra h; exact ha_ng ⟨haU, h⟩
      have hbB : b ∈ baseN := by by_contra h; exact hb_ng ⟨hbU, h⟩
      have hfa0 : (f a).gates = 0 := h0 a (by simp) haB
      have hfb0 : (f b).gates = 0 := h0 b (by simp) hbB
      have hS : insert a (insert b U) = U := by rw [Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem haU]
      rw [hS]; omega
    · have haB : a ∈ baseN := by by_contra h; exact ha_ng ⟨haU, h⟩
      have hfa0 : (f a).gates = 0 := h0 a (by simp) haB
      have ha' : a ∈ insert b U := Finset.mem_insert_of_mem haU
      rw [Finset.insert_eq_of_mem ha', Finset.sum_insert hbU]; omega
    · have hbB : b ∈ baseN := by by_contra h; exact hb_ng ⟨hbU, h⟩
      have hfb0 : (f b).gates = 0 := h0 b (by simp) hbB
      rw [Finset.insert_eq_of_mem hbU, Finset.sum_insert haU]; omega
    · have ha' : a ∉ insert b U := by simp [hab, haU]
      rw [Finset.sum_insert ha', Finset.sum_insert hbU]; omega

open Classical in
theorem LiveTrace.toExpr_base {M m lR : Nat} {S : Finset Nat} (h : LiveTrace M m 0 lR S)
    (hS : ∀ x ∈ S, x ∈ baseN) : ∃ e : Expr, e.eval = M ∧ e.gates ≤ m := by
  let f : Nat → Expr := fun x =>
    if hx : x ∈ baseN then
      if hr : ∃ m < 32, x = rMask m then Expr.row (Classical.choose hr)
      else Expr.col (Classical.choose (hx.resolve_left hr))
    else Expr.row 0
  have hf : ∀ x ∈ S, (f x).eval = x := by
    intro x hx
    have hxb := hS x hx
    dsimp only [f]
    rw [dite_eq_left hxb]
    by_cases hr : ∃ m < 32, x = rMask m
    · rw [dite_eq_left hr]
      have hc := Classical.choose_spec hr
      simp only [Expr.eval, Nat.mod_eq_of_lt hc.1]
      exact hc.2.symm
    · rw [dite_eq_right hr]
      have hc := Classical.choose_spec (hxb.resolve_left hr)
      simp only [Expr.eval, Nat.mod_eq_of_lt hc.1]
      exact hc.2.symm
  have h0 : ∀ x ∈ S, x ∈ baseN → (f x).gates = 0 := by
    intro x _ hxb
    dsimp only [f]; rw [dite_eq_left hxb]; split_ifs <;> rfl
  obtain ⟨e, hev, hge⟩ := h.toExpr rfl f hf h0
  have hsum : ∑ x ∈ S, (f x).gates = 0 := Finset.sum_eq_zero fun x hx => h0 x hx (hS x hx)
  rw [hsum, Nat.add_zero] at hge
  exact ⟨e, hev, hge⟩

theorem sepBit_sound (p : Nat) (L : List Nat) :
    ∀ acc, (∀ q, acc.testBit q = true → ∃ w ∈ L, w.testBit p = true ∧ w.testBit q = false) →
    sepBit (2 ^ p) L acc = true := by
  induction L with
  | nil =>
    intro acc hcov
    simp only [sepBit, beq_iff_eq]
    apply Nat.eq_of_testBit_eq; intro q
    rw [Nat.zero_testBit]
    cases hq : acc.testBit q with
    | false => rfl
    | true => obtain ⟨w, hw, _⟩ := hcov q hq; simp at hw
  | cons u us ih =>
    intro acc hcov
    simp only [sepBit]
    have hbit : (u &&& 2 ^ p == 0) = !u.testBit p := by
      cases hu : u.testBit p with
      | false =>
        have : u &&& 2 ^ p = 0 := by
          apply Nat.eq_of_testBit_eq; intro q
          rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
          by_cases heq : p = q
          · subst heq; simp [hu]
          · simp [heq]
        simp [this]
      | true =>
        have : u &&& 2 ^ p ≠ 0 := fun e => by
          have := congrArg (fun z => z.testBit p) e
          rw [Nat.testBit_and, Nat.testBit_two_pow, hu, Nat.zero_testBit] at this; simp at this
        simp [this]
    rw [hbit]
    cases hu : u.testBit p with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      refine ih acc fun q hq => ?_
      obtain ⟨w, hw, hw1, hw2⟩ := hcov q hq
      rcases List.mem_cons.mp hw with rfl | hwu
      · rw [hu] at hw1; exact absurd hw1 (by decide)
      · exact ⟨w, hwu, hw1, hw2⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hz : (acc &&& u) == 0
      · simp [hz]
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]
        refine ih (acc &&& u) fun q hq => ?_
        rw [Nat.testBit_and, Bool.and_eq_true] at hq
        obtain ⟨w, hw, hw1, hw2⟩ := hcov q hq.1
        rcases List.mem_cons.mp hw with rfl | hwu
        · rw [hq.2] at hw2; exact absurd hw2 (by decide)
        · exact ⟨w, hwu, hw1, hw2⟩

theorem sepList_sound {M nM : Nat} {os L : List Nat}
    (hM : M < 2 ^ 25) (hnM : nM = ALL ^^^ M)
    (hos : ∀ bit ∈ os, ∃ p < 25, bit = 2 ^ p ∧ M.testBit p = true)
    (hsep : SepN {x | x ∈ L} M) : sepList os nM L = true := by
  simp only [sepList, List.all_eq_true]
  intro bit hbit
  obtain ⟨p, hp, rfl, hMp⟩ := hos bit hbit
  refine sepBit_sound p L nM fun q hq => ?_
  rw [hnM, Nat.testBit_xor] at hq
  by_cases hq25 : q < 25
  · have hA : ALL.testBit q = true := (by decide : ∀ p < 25, ALL.testBit p = true) q hq25
    rw [hA] at hq
    have hMq : M.testBit q = false := by cases hMq : M.testBit q <;> simp [hMq] at hq ⊢
    exact hsep p hp q hq25 hMp hMq
  · have hA : ALL.testBit q = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : ALL < 2 ^ 25) (Nat.pow_le_pow_right (by omega) (by omega)))
    have hMq : M.testBit q = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hM (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [hA, hMq] at hq; simp at hq

theorem list_nodup_split_pair {a b : Nat} (hab : a ≠ b) :
    ∀ (L : List Nat), L.Nodup → a ∈ L → b ∈ L →
      (∃ p m s, L = p ++ a :: m ++ b :: s) ∨ (∃ p m s, L = p ++ b :: m ++ a :: s)
  | [], _, ha, _ => by simp at ha
  | x :: xs, hnd, ha, hb => by
    have ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hab
    · obtain ⟨m, s, rfl⟩ := List.append_of_mem hb'
      exact Or.inl ⟨[], m, s, rfl⟩
    · obtain ⟨m, s, rfl⟩ := List.append_of_mem ha'
      exact Or.inr ⟨[], m, s, rfl⟩
    · rcases list_nodup_split_pair hab xs hnd' ha' hb' with ⟨p, m, s, rfl⟩ | ⟨p, m, s, rfl⟩
      · exact Or.inl ⟨x :: p, m, s, rfl⟩
      · exact Or.inr ⟨x :: p, m, s, rfl⟩

theorem anyPairWith_sound (f : Nat → Nat → List Nat → List Nat → List Nat → Bool)
    (a b : Nat) (p m s : List Nat)
    (hf : f a b (p ++ m ++ s) (p ++ a :: m ++ s) (p ++ m ++ b :: s) = true) :
    anyPairWith f [] (p ++ a :: m ++ b :: s) = true := by
  have hgo : ∀ (pfx : List Nat) (m1 mid : List Nat),
      anyPairWith.go f pfx a (m1.reverseAux mid) (b :: s) = true →
      anyPairWith.go f pfx a mid (m1 ++ b :: s) = true := by
    intro pfx m1
    induction m1 with
    | nil => intro mid h; exact h
    | cons x xs ih =>
      intro mid h
      simp only [List.cons_append, anyPairWith.go, Bool.or_eq_true]
      right; exact ih (x :: mid) h
  have houter : ∀ (p1 pfx : List Nat),
      anyPairWith f (p1.reverseAux pfx) (a :: m ++ b :: s) = true →
      anyPairWith f pfx (p1 ++ a :: m ++ b :: s) = true := by
    intro p1
    induction p1 with
    | nil => intro pfx h; exact h
    | cons x xs ih =>
      intro pfx h
      simp only [List.cons_append, anyPairWith, Bool.or_eq_true]
      right; exact ih (x :: pfx) h
  refine houter p [] ?_
  simp only [List.cons_append, anyPairWith, Bool.or_eq_true]
  left
  refine hgo (p.reverseAux []) m [] ?_
  simp only [anyPairWith.go, Bool.or_eq_true]
  left
  simp only [List.reverseAux_eq, List.append_nil, List.reverse_reverse]
  simpa only [List.append_assoc, List.cons_append] using hf

theorem mem_nodup_toFinset {L : List Nat} {S : Finset Nat} (hS : ∀ x, x ∈ L ↔ x ∈ S) (hnd : L.Nodup) :
    L.length = S.card := by
  have h1 : L.toFinset = S := by ext x; simp [hS x]
  rw [← h1, List.toFinset_card_of_nodup hnd]

theorem LiveTrace.zero_eq {M m gR lR : Nat} {S : Finset Nat} (h : LiveTrace M m gR lR S) (hm : m = 0) :
    S = {M} := by
  cases h with
  | stop => rfl
  | step => omega

open Classical in
theorem LiveTrace.canReach {M nM : Nat} {os : List Nat}
    (hM : M < 2 ^ 25) (hnM : nM = ALL ^^^ M)
    (hos : ∀ bit ∈ os, ∃ p < 25, bit = 2 ^ p ∧ M.testBit p = true)
    {m gR lR : Nat} {S : Finset Nat} (hl : LiveTrace M m gR lR S) :
    lR = 0 → gR ≤ 1 →
    ∀ (L : List Nat), L.Nodup → (∀ x, x ∈ L ↔ x ∈ S) →
      canReachGen M nM os m (decide (gR = 1)) L = true := by
  induction hl with
  | stop =>
    intro _ _ L hnd hS
    have hlen := mem_nodup_toFinset hS hnd
    simp only [Finset.card_singleton] at hlen
    match L, hlen, hS with
    | [u], _, hS =>
      have : u = M := Finset.mem_singleton.mp ((hS u).mp (by simp))
      simp [canReachGen, this]
    | [], h, _ => simp at h
    | _ :: _ :: _, h, _ => simp at h
  | @step a b op U m' gR' lR' ha hb hab hva hvb hnb hnu hl' ih =>
    intro hlR_eq hgR_le L hnd hS
    set dg1 := if a ∈ U ∧ a ∉ baseN then 1 else 0
    set dg2 := if b ∈ U ∧ b ∉ baseN then 1 else 0
    set dl1 := if a ∈ U ∧ a ∈ baseN then 1 else 0
    set dl2 := if b ∈ U ∧ b ∈ baseN then 1 else 0
    have hlR0 : lR' = 0 := by omega
    have hdl1 : dl1 = 0 := by omega
    have hdl2 : dl2 = 0 := by omega
    have hal : ¬ (a ∈ U ∧ a ∈ baseN) := by intro h; simp [dl1, h] at hdl1
    have hbl : ¬ (b ∈ U ∧ b ∈ baseN) := by intro h; simp [dl2, h] at hdl2
    have hcard := (LiveTrace.step ha hb hab hva hvb hnb hnu hl').card_eq
    have hlen := mem_nodup_toFinset hS hnd
    set v := bop op a b
    cases m' with
    | zero =>
      have hg0 : gR' + dg1 + dg2 = 0 := by
        by_contra hne
        have heq1 : gR' + dg1 + dg2 = 1 := by omega
        exact (LiveTrace.step ha hb hab hva hvb hnb hnu hl').no_m1_g1_aux rfl heq1 hlR_eq
      have hcard' : (insert a (insert b U)).card = 2 := by omega
      rw [hcard'] at hlen
      have hhl_card := hl'.card_eq
      have hU0 : U = ∅ := by
        rw [Finset.card_insert_of_notMem hnu] at hhl_card
        exact Finset.card_eq_zero.mp (by omega)
      subst hU0
      have hvM : v = M := Finset.singleton_injective (by simpa using hl'.zero_eq rfl)
      match L, hlen, hS with
      | [x, y], _, hS =>
        have hx : x = a ∨ x = b := by simpa using (hS x).mp (by simp)
        have hy : y = a ∨ y = b := by simpa using (hS y).mp (by simp)
        have hxy : x ≠ y := by simp at hnd; exact hnd
        have hpair : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd rfl hxy
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hxy
        simp only [Nat.zero_add, canReachGen, Bool.or_eq_true, beq_iff_eq]
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · cases op <;> [exact Or.inr hvM; exact Or.inl hvM]
        · cases op <;> [exact Or.inr (Nat.or_comm _ _ ▸ hvM); exact Or.inl (Nat.and_comm _ _ ▸ hvM)]
      | [], h, _ => simp at h
      | [_], h, _ => simp at h
      | _ :: _ :: _ :: _, h, _ => simp at h
    | succ rem =>
      simp only [canReachGen]
      have hsepL : sepList os nM L = true := by
        refine sepList_sound hM hnM hos ?_
        have hEq : ({x | x ∈ L} : Set Nat) = ((insert a (insert b U) : Finset Nat) : Set Nat) := by ext x; simp [hS x]
        rw [hEq]; exact (LiveTrace.step ha hb hab hva hvb hnb hnu hl').sep
      rw [hsepL]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hvnb : isBaseB v = false := by cases h : isBaseB v; rfl; exact absurd ((isBaseB_iff v).mp h) hnb
      have hvnotS : v ∉ insert a (insert b U) := by
        simp only [Finset.mem_insert, not_or]; exact ⟨hva, hvb, hnu⟩
      have hvnotL : L.contains v = false := by
        cases h : L.contains v; rfl; exact absurd ((hS v).mp (List.mem_of_elem_eq_true h)) hvnotS
      have htry : ∀ x y (noXY noY noX : List Nat),
          ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
          noXY.Nodup → (∀ z, z ∈ noXY ↔ z ∈ insert a (insert b U) ∧ z ≠ x ∧ z ≠ y) →
          noY.Nodup → (∀ z, z ∈ noY ↔ z ∈ insert a (insert b U) ∧ z ≠ y) →
          noX.Nodup → (∀ z, z ∈ noX ↔ z ∈ insert a (insert b U) ∧ z ≠ x) →
          (let tryV (w : Nat) : Bool :=
             if isBaseB w || L.contains w then false
             else
               (!(decide (gR' + dg1 + dg2 = 1) && rem + 1 == 1) && canReachGen M nM os (rem + 1) (decide (gR' + dg1 + dg2 = 1)) (w :: noXY)) ||
               (decide (gR' + dg1 + dg2 = 1) && rem + 1 + 1 == L.length &&
                 ((!isBaseB x && canReachGen M nM os (rem + 1) false (w :: noY)) ||
                  (!isBaseB y && canReachGen M nM os (rem + 1) false (w :: noX))))
           tryV (x &&& y) || tryV (x ||| y)) = true := by
        intro x y noXY noY noX hxy hndXY hmemXY hndY hmemY hndX hmemX
        have hv_eq : bop op x y = v := by
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · cases op <;> [exact Nat.or_comm _ _; exact Nat.and_comm _ _]
        have hstep_ok :
            (!(decide (gR' + dg1 + dg2 = 1) && rem + 1 == 1) && canReachGen M nM os (rem + 1) (decide (gR' + dg1 + dg2 = 1)) (v :: noXY)) ||
            (decide (gR' + dg1 + dg2 = 1) && rem + 1 + 1 == L.length &&
              ((!isBaseB x && canReachGen M nM os (rem + 1) false (v :: noY)) ||
               (!isBaseB y && canReachGen M nM os (rem + 1) false (v :: noX)))) = true := by
          have hdg : (dg1 = 0 ∧ dg2 = 0) ∨ (dg1 = 1 ∧ dg2 = 0 ∧ gR' = 0) ∨ (dg1 = 0 ∧ dg2 = 1 ∧ gR' = 0) := by omega
          rcases hdg with ⟨hd1, hd2⟩ | ⟨hd1, hd2, hg0⟩ | ⟨hd1, hd2, hg0⟩
          ·
            have haU : a ∉ U := by intro h; by_cases hb' : a ∈ baseN; exact hal ⟨h, hb'⟩; simp [dg1, h, hb'] at hd1
            have hbU : b ∉ U := by intro h; by_cases hb' : b ∈ baseN; exact hbl ⟨h, hb'⟩; simp [dg2, h, hb'] at hd2
            rw [Bool.or_eq_true]; left
            rw [Bool.and_eq_true]
            constructor
            · by_cases h1 : gR' + dg1 + dg2 = 1 ∧ rem = 0
              · exfalso
                have hg1 : gR' = 1 := by omega
                have hrem0 : rem = 0 := h1.2
                subst hrem0 hg1 hlR0
                exact hl'.no_m1_g1
              · cases hgr : decide (gR' + dg1 + dg2 = 1) <;> cases hrem : (rem + 1 == 1) <;> simp_all
            · have hgr_eq : gR' + dg1 + dg2 = gR' := by omega
              rw [hgr_eq]
              refine ih hlR0 (by omega) (v :: noXY) ?_ ?_
              · exact List.nodup_cons.mpr ⟨fun hv => hvnotS (hmemXY v |>.mp hv).1, hndXY⟩
              · intro z
                rw [List.mem_cons, hmemXY, Finset.mem_insert]
                rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simp [Finset.mem_insert]; grind
                · simp [Finset.mem_insert]; grind
          ·
            have haU : a ∈ U ∧ a ∉ baseN := by by_contra h; simp [dg1, h] at hd1
            have hbU : b ∉ U := by intro h; by_cases hb' : b ∈ baseN; exact hbl ⟨h, hb'⟩; simp [dg2, h, hb'] at hd2
            have ha_nb : isBaseB a = false := by cases h : isBaseB a; rfl; exact absurd ((isBaseB_iff a).mp h) haU.2
            rw [Bool.or_eq_true]; right
            have hg1 : gR' + dg1 + dg2 = 1 := by omega
            have hlen_eq : rem + 1 + 1 = L.length := by omega
            simp only [hg1, decide_true, hlen_eq, beq_self_eq_true, Bool.and_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · left
              simp only [ha_nb, Bool.not_false, Bool.true_and]
              have := ih hlR0 (by omega) (v :: noY)
                (List.nodup_cons.mpr ⟨fun hv => hvnotS (hmemY v |>.mp hv).1, hndY⟩)
                (fun z => by rw [List.mem_cons, hmemY, Finset.mem_insert]; simp [Finset.mem_insert]; grind)
              simpa [hg0] using this
            · right
              simp only [ha_nb, Bool.not_false, Bool.true_and]
              have := ih hlR0 (by omega) (v :: noX)
                (List.nodup_cons.mpr ⟨fun hv => hvnotS (hmemX v |>.mp hv).1, hndX⟩)
                (fun z => by rw [List.mem_cons, hmemX, Finset.mem_insert]; simp [Finset.mem_insert]; grind)
              simpa [hg0] using this
          ·
            have hbU : b ∈ U ∧ b ∉ baseN := by by_contra h; simp [dg2, h] at hd2
            have haU : a ∉ U := by intro h; by_cases hb' : a ∈ baseN; exact hal ⟨h, hb'⟩; simp [dg1, h, hb'] at hd1
            have hb_nb : isBaseB b = false := by cases h : isBaseB b; rfl; exact absurd ((isBaseB_iff b).mp h) hbU.2
            rw [Bool.or_eq_true]; right
            have hg1 : gR' + dg1 + dg2 = 1 := by omega
            have hlen_eq : rem + 1 + 1 = L.length := by omega
            simp only [hg1, decide_true, hlen_eq, beq_self_eq_true, Bool.and_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · right
              simp only [hb_nb, Bool.not_false, Bool.true_and]
              have := ih hlR0 (by omega) (v :: noX)
                (List.nodup_cons.mpr ⟨fun hv => hvnotS (hmemX v |>.mp hv).1, hndX⟩)
                (fun z => by rw [List.mem_cons, hmemX, Finset.mem_insert]; simp [Finset.mem_insert]; grind)
              simpa [hg0] using this
            · left
              simp only [hb_nb, Bool.not_false, Bool.true_and]
              have := ih hlR0 (by omega) (v :: noY)
                (List.nodup_cons.mpr ⟨fun hv => hvnotS (hmemY v |>.mp hv).1, hndY⟩)
                (fun z => by rw [List.mem_cons, hmemY, Finset.mem_insert]; simp [Finset.mem_insert]; grind)
              simpa [hg0] using this
        dsimp only
        cases op
        · rw [Bool.or_eq_true]; right
          simp only [bop, Bool.false_eq_true, ↓reduceIte] at hv_eq
          rw [hv_eq, hvnb, hvnotL]; simpa using hstep_ok
        · rw [Bool.or_eq_true]; left
          simp only [bop, ↓reduceIte] at hv_eq
          rw [hv_eq, hvnb, hvnotL]; simpa using hstep_ok
      have hsplit_ok : ∀ x y p m s, L = p ++ x :: m ++ y :: s → ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
          anyPairWith (fun a_1 b_1 noAB noB noA =>
            let tryV (v_1 : Nat) : Bool :=
              if isBaseB v_1 || L.contains v_1 then false
              else
                (!(decide (gR' + dg1 + dg2 = 1) && rem + 1 == 1) && canReachGen M nM os (rem + 1) (decide (gR' + dg1 + dg2 = 1)) (v_1 :: noAB)) ||
                (decide (gR' + dg1 + dg2 = 1) && rem + 1 + 1 == L.length &&
                  ((!isBaseB a_1 && canReachGen M nM os (rem + 1) false (v_1 :: noB)) ||
                   (!isBaseB b_1 && canReachGen M nM os (rem + 1) false (v_1 :: noA))))
            tryV (a_1 &&& b_1) || tryV (a_1 ||| b_1)) [] L = true := by
        intro x y p m s hLeq hxy
        rw [hLeq] at hnd hS ⊢
        have hnd1 : (p ++ m ++ s).Nodup := by
          have : (p ++ m ++ s).Sublist (p ++ x :: m ++ y :: s) := by
            simp only [List.append_assoc]
            exact List.Sublist.append (List.Sublist.refl p) (List.Sublist.cons x (List.Sublist.append (List.Sublist.refl m) (List.Sublist.cons y (List.Sublist.refl s))))
          exact hnd.sublist this
        have hndY : (p ++ x :: m ++ s).Nodup := by
          have : (p ++ x :: m ++ s).Sublist (p ++ x :: m ++ y :: s) := by
            simp only [List.append_assoc]
            exact List.Sublist.append (List.Sublist.refl p) (List.Sublist.cons_cons x (List.Sublist.append (List.Sublist.refl m) (List.Sublist.cons y (List.Sublist.refl s))))
          exact hnd.sublist this
        have hndX : (p ++ m ++ y :: s).Nodup := by
          have : (p ++ m ++ y :: s).Sublist (p ++ x :: m ++ y :: s) := by
            simp only [List.append_assoc]
            exact List.Sublist.append (List.Sublist.refl p) (List.Sublist.cons x (List.Sublist.refl (m ++ y :: s)))
          exact hnd.sublist this
        have hmem_of_nd : ∀ z, (z ∈ p ++ m ++ s ↔ z ∈ insert a (insert b U) ∧ z ≠ x ∧ z ≠ y) ∧
                               (z ∈ p ++ x :: m ++ s ↔ z ∈ insert a (insert b U) ∧ z ≠ y) ∧
                               (z ∈ p ++ m ++ y :: s ↔ z ∈ insert a (insert b U) ∧ z ≠ x) := by
          intro z
          have hnd_p := hnd
          simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons] at hnd_p
          have hSz := hS z
          simp only [List.mem_append, List.mem_cons] at hSz ⊢
          grind
        refine anyPairWith_sound _ x y p m s ?_
        have hres := htry x y (p ++ m ++ s) (p ++ x :: m ++ s) (p ++ m ++ y :: s) hxy hnd1
          (fun z => (hmem_of_nd z).1) hndY (fun z => (hmem_of_nd z).2.1) hndX (fun z => (hmem_of_nd z).2.2)
        simpa [hLeq] using hres
      rcases list_nodup_split_pair hab L hnd ((hS a).mpr (by simp)) ((hS b).mpr (by simp)) with ⟨p, m, s, hLeq⟩ | ⟨p, m, s, hLeq⟩
      · exact hsplit_ok a b p m s hLeq (Or.inl ⟨rfl, rfl⟩)
      · exact hsplit_ok b a p m s hLeq (Or.inr ⟨rfl, rfl⟩)

theorem allSub3_sound {α : Type} {f : α → α → α → Bool} : ∀ {L : List α}, allSub3 L f = true →
    ∀ {a b c : α}, ∀ {p1 p2 p3 p4 : List α}, L = p1 ++ a :: p2 ++ b :: p3 ++ c :: p4 → f a b c = true
  | [], _, _, _, _, _, _, _, _, h => by simp at h
  | x :: xs, hall, a, b, c, p1, p2, p3, p4, heq => by
    simp only [allSub3, Bool.and_eq_true] at hall
    have hg2 : ∀ {L2 : List α}, allSub3.g2 f x L2 = true →
        ∀ {b' c' : α} {q1 q2 q3 : List α}, L2 = q1 ++ b' :: q2 ++ c' :: q3 → f x b' c' = true := by
      intro L2
      induction L2 with
      | nil => intro _ _ _ _ _ _ h; simp at h
      | cons y ys ih2 =>
        intro hg b' c' q1 q2 q3 hq
        simp only [allSub3.g2, Bool.and_eq_true, List.all_eq_true] at hg
        cases q1 with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hq
          obtain ⟨rfl, htail⟩ := hq
          exact hg.1 c' (by rw [htail]; simp)
        | cons z zs =>
          simp only [List.cons_append, List.cons.injEq] at hq
          exact ih2 hg.2 hq.2
    cases p1 with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, htail⟩ := heq
      exact hg2 hall.1 htail
    | cons z zs =>
      simp only [List.cons_append, List.cons.injEq] at heq
      exact allSub3_sound hall.2 heq.2

theorem allSub4_sound {α : Type} {f : α → α → α → α → Bool} : ∀ {L : List α}, allSub4 L f = true →
    ∀ {a b c d : α}, ∀ {p1 p2 p3 p4 p5 : List α}, L = p1 ++ a :: p2 ++ b :: p3 ++ c :: p4 ++ d :: p5 → f a b c d = true
  | [], _, _, _, _, _, _, _, _, _, _, h => by simp at h
  | x :: xs, hall, a, b, c, d, p1, p2, p3, p4, p5, heq => by
    simp only [allSub4, Bool.and_eq_true] at hall
    cases p1 with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, htail⟩ := heq
      exact allSub3_sound hall.1 htail
    | cons z zs =>
      simp only [List.cons_append, List.cons.injEq] at heq
      exact allSub4_sound hall.2 heq.2

theorem range_split {n k : Nat} (hk : k < n) :
    List.range n = List.range k ++ k :: (List.range (n - k - 1)).map (· + (k + 1)) := by
  have h1 : n = k + (1 + (n - k - 1)) := by omega
  conv_lhs => rw [h1]
  rw [List.range_add, List.range_add, List.range_one]
  simp only [List.map_cons, List.map_map, Function.comp_def,
    List.cons_append, List.nil_append, Nat.add_zero]
  congr 1; congr 1
  apply List.map_congr_left
  intro x _; omega

theorem range30_split3 {a b c : Nat} (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ 30) :
    ∃ p1 p2 p3 p4, cov5Pairs = p1 ++ (a, cov5 a) :: p2 ++ (b, cov5 b) :: p3 ++ (c, cov5 c) :: p4 := by
  have h1 : List.range 30 = List.range (a - 1) ++ (a - 1) ::
      (List.range (b - a - 1)).map (· + a) ++ (b - 1) ::
      (List.range (c - b - 1)).map (· + b) ++ (c - 1) ::
      (List.range (30 - c)).map (· + c) := by
    have s1 := range_split (n := 30) (k := a - 1) (by omega)
    have s2 := range_split (n := 30 - (a - 1) - 1) (k := b - a - 1) (by omega)
    have s3 := range_split (n := 30 - (a - 1) - 1 - (b - a - 1) - 1) (k := c - b - 1) (by omega)
    rw [s1, s2, s3]
    simp only [List.map_append, List.map_cons, List.map_map, Function.comp_def, List.append_assoc, List.cons_append]
    have hb1 : b - a - 1 + (a - 1 + 1) = b - 1 := by omega
    have hc1 : c - b - 1 + (b - a - 1 + 1) + (a - 1 + 1) = c - 1 := by omega
    have hr1 : 30 - (a - 1) - 1 - (b - a - 1) - 1 - (c - b - 1) - 1 = 30 - c := by omega
    rw [hb1, hc1, hr1]
    congr 1; congr 1; congr 1
    · apply List.map_congr_left; intro x _; omega
    · congr 1; congr 1
      · apply List.map_congr_left; intro x _; omega
      · congr 1; apply List.map_congr_left; intro x _; omega
  have hm := congrArg (List.map (fun i => (i + 1, cov5 (i + 1)))) h1
  simp only [List.map_append, List.map_cons, show a - 1 + 1 = a by omega,
    show b - 1 + 1 = b by omega, show c - 1 + 1 = c by omega] at hm
  rw [cov5Pairs_ok]
  exact ⟨_, _, _, _, hm⟩

theorem range30_split4 {a b c d : Nat} (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d ≤ 30) :
    ∃ p1 p2 p3 p4 p5, cov5Pairs = p1 ++ (a, cov5 a) :: p2 ++ (b, cov5 b) :: p3 ++ (c, cov5 c) :: p4 ++ (d, cov5 d) :: p5 := by
  have h1 : List.range 30 = List.range (a - 1) ++ (a - 1) ::
      (List.range (b - a - 1)).map (· + a) ++ (b - 1) ::
      (List.range (c - b - 1)).map (· + b) ++ (c - 1) ::
      (List.range (d - c - 1)).map (· + c) ++ (d - 1) ::
      (List.range (30 - d)).map (· + d) := by
    have s1 := range_split (n := 30) (k := a - 1) (by omega)
    have s2 := range_split (n := 30 - (a - 1) - 1) (k := b - a - 1) (by omega)
    have s3 := range_split (n := 30 - (a - 1) - 1 - (b - a - 1) - 1) (k := c - b - 1) (by omega)
    have s4 := range_split (n := 30 - (a - 1) - 1 - (b - a - 1) - 1 - (c - b - 1) - 1) (k := d - c - 1) (by omega)
    rw [s1, s2, s3, s4]
    simp only [List.map_append, List.map_cons, List.map_map, Function.comp_def, List.append_assoc, List.cons_append]
    have hb1 : b - a - 1 + (a - 1 + 1) = b - 1 := by omega
    have hc1 : c - b - 1 + (b - a - 1 + 1) + (a - 1 + 1) = c - 1 := by omega
    have hd1 : d - c - 1 + (c - b - 1 + 1) + (b - a - 1 + 1) + (a - 1 + 1) = d - 1 := by omega
    have hr1 : 30 - (a - 1) - 1 - (b - a - 1) - 1 - (c - b - 1) - 1 - (d - c - 1) - 1 = 30 - d := by omega
    rw [hb1, hc1, hd1, hr1]
    congr 1; congr 1; congr 1
    · apply List.map_congr_left; intro x _; omega
    · congr 1; congr 1
      · apply List.map_congr_left; intro x _; omega
      · congr 1; congr 1
        · apply List.map_congr_left; intro x _; omega
        · congr 1; apply List.map_congr_left; intro x _; omega
  have hm := congrArg (List.map (fun i => (i + 1, cov5 (i + 1)))) h1
  simp only [List.map_append, List.map_cons, show a - 1 + 1 = a by omega,
    show b - 1 + 1 = b by omega, show c - 1 + 1 = c by omega, show d - 1 + 1 = d by omega] at hm
  rw [cov5Pairs_ok]
  exact ⟨_, _, _, _, _, hm⟩

theorem finset_sorted_list (S : Finset Nat) :
    ∃ L : List Nat, L.Pairwise (· < ·) ∧ L.length = S.card ∧ ∀ x, x ∈ L ↔ x ∈ S := by
  refine ⟨S.sort (· ≤ ·), ?_, Finset.length_sort _, fun x => Finset.mem_sort _⟩
  have hnd := S.sort_nodup (· ≤ ·)
  have hpw := S.pairwise_sort (· ≤ ·)
  exact (hpw.and hnd).imp (fun h => Nat.lt_of_le_of_ne h.1 h.2)

theorem extract_3_sorted {S : Finset Nat} (hcard : S.card = 3) (hbnd : ∀ x ∈ S, 1 ≤ x ∧ x ≤ 30) :
    ∃ a b c, 1 ≤ a ∧ a < b ∧ b < c ∧ c ≤ 30 ∧ ∀ x, x ∈ [a, b, c] ↔ x ∈ S := by
  obtain ⟨L, hlt, hlen, hmem⟩ := finset_sorted_list S
  rw [hcard] at hlen
  match L, hlen, hlt, hmem with
  | [a, b, c], _, hlt, hmem =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil] at hlt
    exact ⟨a, b, c, (hbnd a ((hmem a).mp (by simp))).1, hlt.1.1, hlt.2.1, (hbnd c ((hmem c).mp (by simp))).2, hmem⟩

theorem extract_4_sorted {S : Finset Nat} (hcard : S.card = 4) (hbnd : ∀ x ∈ S, 1 ≤ x ∧ x ≤ 30) :
    ∃ a b c d, 1 ≤ a ∧ a < b ∧ b < c ∧ c < d ∧ d ≤ 30 ∧ ∀ x, x ∈ [a, b, c, d] ↔ x ∈ S := by
  obtain ⟨L, hlt, hlen, hmem⟩ := finset_sorted_list S
  rw [hcard] at hlen
  match L, hlen, hlt, hmem with
  | [a, b, c, d], _, hlt, hmem =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil] at hlt
    exact ⟨a, b, c, d, (hbnd a ((hmem a).mp (by simp))).1, hlt.1.1, hlt.2.1.1, hlt.2.2.1, (hbnd d ((hmem d).mp (by simp))).2, hmem⟩

theorem cov3_eq_graph {G a b c : Nat} (hG : G < 2 ^ 25)
    (hcov : ∀ i < 5, ∀ j < 5, G.testBit (5 * i + j) = true →
      (cov5 a).testBit (5 * i + j) = true ∨ (cov5 b).testBit (5 * i + j) = true ∨ (cov5 c).testBit (5 * i + j) = true) :
    ((cov5 a ||| cov5 b ||| cov5 c) &&& G) = G := by
  apply Nat.eq_of_testBit_eq; intro p
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or]
  cases hGp : G.testBit p with
  | false => simp
  | true =>
    have hp25 : p < 25 := by
      by_contra hge
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hG (Nat.pow_le_pow_right (by omega) (by omega : 25 ≤ p)))
      rw [this] at hGp; exact absurd hGp (by decide)
    have hpeq : p = 5 * (p / 5) + p % 5 := by omega
    rw [hpeq] at hGp ⊢
    rcases hcov (p / 5) (by omega) (p % 5) (by omega) hGp with h | h | h <;> simp [h]

theorem cov4_eq_graph {G a b c d : Nat} (hG : G < 2 ^ 25)
    (hcov : ∀ i < 5, ∀ j < 5, G.testBit (5 * i + j) = true →
      (cov5 a).testBit (5 * i + j) = true ∨ (cov5 b).testBit (5 * i + j) = true ∨
      (cov5 c).testBit (5 * i + j) = true ∨ (cov5 d).testBit (5 * i + j) = true) :
    ((cov5 a ||| cov5 b ||| cov5 c ||| cov5 d) &&& G) = G := by
  apply Nat.eq_of_testBit_eq; intro p
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or]
  cases hGp : G.testBit p with
  | false => simp
  | true =>
    have hp25 : p < 25 := by
      by_contra hge
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hG (Nat.pow_le_pow_right (by omega) (by omega : 25 ≤ p)))
      rw [this] at hGp; exact absurd hGp (by decide)
    have hpeq : p = 5 * (p / 5) + p % 5 := by omega
    rw [hpeq] at hGp ⊢
    rcases hcov (p / 5) (by omega) (p % 5) (by omega) hGp with h | h | h | h <;> simp [h]

theorem onesT_ok : ∀ bit ∈ onesT, ∃ p < 25, bit = 2 ^ p ∧ Tm.testBit p = true := by
  intro bit hbit
  simp only [onesT, List.mem_cons, List.not_mem_nil, or_false] at hbit
  rcases hbit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by omega, rfl, by decide⟩
  · exact ⟨1, by omega, rfl, by decide⟩
  · exact ⟨5, by omega, rfl, by decide⟩
  · exact ⟨7, by omega, rfl, by decide⟩
  · exact ⟨10, by omega, rfl, by decide⟩
  · exact ⟨13, by omega, rfl, by decide⟩
  · exact ⟨15, by omega, rfl, by decide⟩
  · exact ⟨16, by omega, rfl, by decide⟩
  · exact ⟨19, by omega, rfl, by decide⟩
  · exact ⟨21, by omega, rfl, by decide⟩
  · exact ⟨22, by omega, rfl, by decide⟩
  · exact ⟨23, by omega, rfl, by decide⟩
  · exact ⟨24, by omega, rfl, by decide⟩

theorem onesY1_ok : ∀ bit ∈ onesY1, ∃ p < 25, bit = 2 ^ p ∧ Y1.testBit p = true := by
  intro bit hbit
  simp only [onesY1, List.mem_cons, List.not_mem_nil, or_false] at hbit
  rcases hbit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by omega, rfl, by decide⟩
  · exact ⟨1, by omega, rfl, by decide⟩
  · exact ⟨2, by omega, rfl, by decide⟩
  · exact ⟨3, by omega, rfl, by decide⟩
  · exact ⟨5, by omega, rfl, by decide⟩
  · exact ⟨7, by omega, rfl, by decide⟩
  · exact ⟨10, by omega, rfl, by decide⟩
  · exact ⟨13, by omega, rfl, by decide⟩
  · exact ⟨15, by omega, rfl, by decide⟩
  · exact ⟨16, by omega, rfl, by decide⟩
  · exact ⟨17, by omega, rfl, by decide⟩
  · exact ⟨18, by omega, rfl, by decide⟩
  · exact ⟨19, by omega, rfl, by decide⟩
  · exact ⟨21, by omega, rfl, by decide⟩
  · exact ⟨22, by omega, rfl, by decide⟩
  · exact ⟨23, by omega, rfl, by decide⟩
  · exact ⟨24, by omega, rfl, by decide⟩

theorem rMask_ne_cMask {a b : Nat} (ha1 : 1 ≤ a) (ha30 : a ≤ 30) (hb1 : 1 ≤ b) (hb30 : b ≤ 30) :
    rMask a ≠ cMask b := by
  have hall : (List.range 30).all (fun i => (List.range 30).all (fun j => rMask (i + 1) != cMask (j + 1))) = true := by
    decide +kernel
  have h1 := List.all_eq_true.mp hall (a - 1) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (b - 1) (List.mem_range.mpr (by omega))
  rw [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega] at h2
  exact bne_iff_ne.mp h2

theorem no_live_Tm_caseA {m gR : Nat} {S : Finset Nat}
    (hl : LiveTrace Tm m gR 0 S) (hSbase : ∀ x ∈ S, x ∈ baseN)
    (hm : (m = 8 ∧ gR = 1) ∨ (m = 7 ∧ gR = 0)) : False := by
  have hcard := hl.card_eq
  have hScard : S.card = 8 := by rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  let L := S.toList
  have hLnd : L.Nodup := S.nodup_toList
  have hLmem : ∀ x, x ∈ L ↔ x ∈ S := fun x => Finset.mem_toList
  have hLbase : ∀ x ∈ L, x ∈ baseN := fun x hx => hSbase x ((hLmem x).mp hx)
  have hLsep : SepN {x | x ∈ L} Tm := by
    have hEq : ({x | x ∈ L} : Set Nat) = (S : Set Nat) := by ext x; simp [hLmem x]
    rw [hEq]; exact hl.sep
  have hRge4 : 4 ≤ (L.filter isNonTrivRow).length :=
    graph_lb_ge4 (rowGraph_lt Tm) (Nat.and_self _) Tm_minR
      (fun x hx => by obtain ⟨m, _, hm', rfl⟩ := rowMask_of_nonTriv (List.mem_filter.mp hx).2; exact ⟨m, by omega, rfl⟩)
      (list_row_cover hLbase hLsep)
  have hCge4 : 4 ≤ (L.filter isNonTrivCol).length :=
    graph_lb_ge4_col (colGraph_lt Tm) (Nat.and_self _) Tm_minC
      (fun x hx => by obtain ⟨m, _, hm', rfl⟩ := colMask_of_nonTriv (List.mem_filter.mp hx).2; exact ⟨m, by omega, rfl⟩)
      (list_col_cover hLbase hLsep)
  have hdisj := filter_disjoint_len isNonTrivRow isNonTrivCol nonTriv_disjoint L
  have hLlen : L.length = 8 := by rw [Finset.length_toList, hScard]
  have hRlen : (L.filter isNonTrivRow).length = 4 := by omega
  have hClen : (L.filter isNonTrivCol).length = 4 := by omega

  let SR : Finset Nat := (Finset.filter (fun m => 1 ≤ m ∧ m ≤ 30 ∧ rMask m ∈ S) (Finset.range 31))
  let SC : Finset Nat := (Finset.filter (fun m => 1 ≤ m ∧ m ≤ 30 ∧ cMask m ∈ S) (Finset.range 31))
  have hSR_img : SR.image rMask = (L.filter isNonTrivRow).toFinset := by
    ext x
    simp only [SR, Finset.mem_image, Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter, hLmem]
    constructor
    · rintro ⟨m, ⟨_, h1, h30, hmS⟩, rfl⟩
      refine ⟨hmS, ?_⟩
      exact (by decide : ∀ m < 32, 1 ≤ m → m ≤ 30 → isNonTrivRow (rMask m) = true) m (by omega) h1 h30
    · rintro ⟨hxS, hnt⟩
      obtain ⟨m, h1, h30, rfl⟩ := rowMask_of_nonTriv hnt
      exact ⟨m, ⟨by omega, h1, h30, hxS⟩, rfl⟩
  have hSC_img : SC.image cMask = (L.filter isNonTrivCol).toFinset := by
    ext x
    simp only [SC, Finset.mem_image, Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter, hLmem]
    constructor
    · rintro ⟨m, ⟨_, h1, h30, hmS⟩, rfl⟩
      refine ⟨hmS, ?_⟩
      exact (by decide : ∀ m < 32, 1 ≤ m → m ≤ 30 → isNonTrivCol (cMask m) = true) m (by omega) h1 h30
    · rintro ⟨hxS, hnt⟩
      obtain ⟨m, h1, h30, rfl⟩ := colMask_of_nonTriv hnt
      exact ⟨m, ⟨by omega, h1, h30, hxS⟩, rfl⟩
  have hSR_card : SR.card = 4 := by
    have hinj : Set.InjOn rMask (SR : Set Nat) := fun a ha b hb he =>
      rMask_inj (by simp [SR] at ha; omega) (by simp [SR] at hb; omega) he
    rw [← Finset.card_image_of_injOn hinj, hSR_img, List.toFinset_card_of_nodup (hLnd.filter _), hRlen]
  have hSC_card : SC.card = 4 := by
    have hinj : Set.InjOn cMask (SC : Set Nat) := fun a ha b hb he =>
      cMask_inj (by simp [SC] at ha; omega) (by simp [SC] at hb; omega) he
    rw [← Finset.card_image_of_injOn hinj, hSC_img, List.toFinset_card_of_nodup (hLnd.filter _), hClen]
  obtain ⟨r1, r2, r3, r4, hr1, hr12, hr23, hr34, hr4, hRmem⟩ :=
    extract_4_sorted hSR_card (fun x hx => by simp [SR] at hx; exact ⟨hx.2.1, hx.2.2.1⟩)
  obtain ⟨c1, c2, c3, c4, hc1, hc12, hc23, hc34, hc4, hCmem⟩ :=
    extract_4_sorted hSC_card (fun x hx => by simp [SC] at hx; exact ⟨hx.2.1, hx.2.2.1⟩)

  have hRs_in : [r1, r2, r3, r4] ∈ R4 := by
    obtain ⟨p1, p2, p3, p4, p5, hsp⟩ := range30_split4 hr1 hr12 hr23 hr34 hr4
    have hchk := allSub4_sound R4_complete hsp
    have hcov : ((cov5 r1 ||| cov5 r2 ||| cov5 r3 ||| cov5 r4) &&& rowGraph Tm) = rowGraph Tm := by
      refine cov4_eq_graph (rowGraph_lt Tm) fun i hi j hj hbit => ?_
      obtain ⟨x, hxF, m', hm', rfl, hcm⟩ := list_row_cover hLbase hLsep i hi j hj hbit
      have hmS : m' ∈ SR := by
        have hnt := (List.mem_filter.mp hxF).2
        obtain ⟨m'', h1, h30, heq⟩ := rowMask_of_nonTriv hnt
        have : m' = m'' := rMask_inj hm' (by omega) heq
        subst this
        simp only [SR, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, h1, h30, (hLmem _).mp (List.mem_filter.mp hxF).1⟩
      have hmL := (hRmem m').mpr hmS
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmL
      rcases hmL with rfl | rfl | rfl | rfl <;> [exact Or.inl hcm; exact Or.inr (Or.inl hcm); exact Or.inr (Or.inr (Or.inl hcm)); exact Or.inr (Or.inr (Or.inr hcm))]
    simp only [hcov, beq_self_eq_true, ↓reduceIte] at hchk
    exact List.mem_of_elem_eq_true hchk
  have hCs_in : [c1, c2, c3, c4] ∈ C4 := by
    obtain ⟨p1, p2, p3, p4, p5, hsp⟩ := range30_split4 hc1 hc12 hc23 hc34 hc4
    have hchk := allSub4_sound C4_complete hsp
    have hcov : ((cov5 c1 ||| cov5 c2 ||| cov5 c3 ||| cov5 c4) &&& colGraph Tm) = colGraph Tm := by
      refine cov4_eq_graph (colGraph_lt Tm) fun i hi j hj hbit => ?_
      obtain ⟨x, hxF, m', hm', rfl, hcm⟩ := list_col_cover hLbase hLsep i hi j hj hbit
      have hmS : m' ∈ SC := by
        have hnt := (List.mem_filter.mp hxF).2
        obtain ⟨m'', h1, h30, heq⟩ := colMask_of_nonTriv hnt
        have : m' = m'' := cMask_inj hm' (by omega) heq
        subst this
        simp only [SC, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, h1, h30, (hLmem _).mp (List.mem_filter.mp hxF).1⟩
      have hmL := (hCmem m').mpr hmS
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmL
      rcases hmL with rfl | rfl | rfl | rfl <;> [exact Or.inl hcm; exact Or.inr (Or.inl hcm); exact Or.inr (Or.inr (Or.inl hcm)); exact Or.inr (Or.inr (Or.inr hcm))]
    simp only [hcov, beq_self_eq_true, ↓reduceIte] at hchk
    exact List.mem_of_elem_eq_true hchk

  let L0 := [r1, r2, r3, r4].map rMask ++ [c1, c2, c3, c4].map cMask
  have hL0_sub : ∀ x ∈ L0, x ∈ S := by
    intro x hx
    rcases List.mem_append.mp hx with hr | hc
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
      have hmS := (hRmem m).mp hm; simp [SR] at hmS; exact hmS.2.2.2
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hc
      have hmS := (hCmem m).mp hm; simp [SC] at hmS; exact hmS.2.2.2
  have hL0_nd : L0.Nodup := by
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · refine List.Nodup.map_on (fun a ha b hb he => rMask_inj (by simp at ha; omega) (by simp at hb; omega) he) ?_
      simp; omega
    · refine List.Nodup.map_on (fun a ha b hb he => cMask_inj (by simp at ha; omega) (by simp at hb; omega) he) ?_
      simp; omega
    · intro x hx y hy he
      subst he
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, hb, heq⟩ := List.mem_map.mp hy
      have h1 : 1 ≤ a ∧ a ≤ 30 := by simp at ha; omega
      have h2 : 1 ≤ b ∧ b ≤ 30 := by simp at hb; omega
      exact rMask_ne_cMask h1.1 h1.2 h2.1 h2.2 heq.symm
  have hL0_eq : ∀ x, x ∈ L0 ↔ x ∈ S := by
    have hsub : L0.toFinset ⊆ S := fun x hx => hL0_sub x (List.mem_toFinset.mp hx)
    have hcard_eq : L0.toFinset.card = S.card := by
      rw [List.toFinset_card_of_nodup hL0_nd, hScard]; rfl
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro x; rw [← heq, List.mem_toFinset]

  have hkill : ∀ (rs cs : List Nat), (rs, cs) ∈ allSymPairs →
      ∀ (S' : Finset Nat), LiveTrace Tm m gR 0 S' →
      (rs.map rMask ++ cs.map cMask).Nodup →
      (∀ x, x ∈ rs.map rMask ++ cs.map cMask ↔ x ∈ S') → False := by
    intro rs cs hmem S' hl' hnd' hEq'
    have hreach := hl'.canReach (by decide : Tm < 2 ^ 25) (by decide : NTm = ALL ^^^ Tm) onesT_ok rfl (by rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega)
      (rs.map rMask ++ cs.map cMask) hnd' hEq'
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hno := List.all_eq_true.mp caseA_all (rs, cs) hmem
      simp only [Bool.not_eq_true', canReachT] at hno
      simp only [decide_true] at hreach
      rw [hno] at hreach; exact absurd hreach (by decide)
    · have hno := List.all_eq_true.mp case7_chk (rs, cs) hmem
      simp only [Bool.not_eq_true', canReachT] at hno
      simp only [show decide (0 = 1) = false by decide] at hreach
      rw [hno] at hreach; exact absurd hreach (by decide)
  rcases symPairs_cover hRs_in hCs_in with h1 | h2
  · exact hkill _ _ h1 S hl hL0_nd hL0_eq
  ·
    have hld := hl.dual (by decide : Tm < 2 ^ 25)
    rw [dualM_Tm] at hld
    set drs := sortList ([c1, c2, c3, c4].map rev5)
    set dcs := sortList ([r1, r2, r3, r4].map rev5)
    have hsort_mem : ∀ (L : List Nat) (x : Nat), x ∈ sortList L ↔ x ∈ L := by
      have hins : ∀ (a : Nat) (L : List Nat) (x : Nat), x ∈ insSort a L ↔ x = a ∨ x ∈ L := by
        intro a L
        induction L with
        | nil => intro x; simp [insSort]
        | cons y ys ih =>
          intro x; simp only [insSort]
          split_ifs
          · simp
          · simp only [List.mem_cons, ih]; grind
      intro L
      induction L with
      | nil => intro x; simp [sortList]
      | cons y ys ih => intro x; simp only [sortList, hins, List.mem_cons, ih]
    have hsort_len : ∀ (L : List Nat), (sortList L).length = L.length := by
      have hins : ∀ (a : Nat) (L : List Nat), (insSort a L).length = L.length + 1 := by
        intro a L; induction L with
        | nil => rfl
        | cons y ys ih => simp only [insSort]; split_ifs <;> simp [ih]
      intro L; induction L with
      | nil => rfl
      | cons y ys ih => simp [sortList, hins, ih]
    have hsort_nd : ∀ (L : List Nat), L.Nodup → (sortList L).Nodup := by
      have hins : ∀ (a : Nat) (L : List Nat), L.Nodup → a ∉ L → (insSort a L).Nodup := by
        intro a L
        induction L with
        | nil => intro _ _; simp [insSort]
        | cons y ys ih =>
          intro hnd hna
          obtain ⟨hny, hnd'⟩ := List.nodup_cons.mp hnd
          simp only [List.mem_cons, not_or] at hna
          simp only [insSort]
          split_ifs
          · exact List.nodup_cons.mpr ⟨by simp [hna.1, hna.2], hnd⟩
          · refine List.nodup_cons.mpr ⟨?_, ih hnd' hna.2⟩
            intro hy
            have := (by
              have hi : ∀ (a : Nat) (L : List Nat) (x : Nat), x ∈ insSort a L ↔ x = a ∨ x ∈ L := by
                intro a L; induction L with
                | nil => intro x; simp [insSort]
                | cons z zs ih2 => intro x; simp only [insSort]; split_ifs; simp; simp only [List.mem_cons, ih2]; grind
              exact (hi a ys y).mp hy)
            rcases this with rfl | hy'
            · exact hna.1 rfl
            · exact hny hy'
      intro L; induction L with
      | nil => intro _; simp [sortList]
      | cons y ys ih =>
        intro hnd
        obtain ⟨hny, hnd'⟩ := List.nodup_cons.mp hnd
        exact hins y (sortList ys) (ih hnd') (fun hy => hny ((hsort_mem ys y).mp hy))
    have hL1_nd : (drs.map rMask ++ dcs.map cMask).Nodup := by
      rw [List.nodup_append]
      have hdrs_bnd : ∀ m ∈ drs, 1 ≤ m ∧ m ≤ 30 := by
        intro m hm; rw [hsort_mem] at hm
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
        have hx' : 1 ≤ x ∧ x ≤ 30 := by simp at hx; omega
        exact (by decide : ∀ x < 32, 1 ≤ x → x ≤ 30 → 1 ≤ rev5 x ∧ rev5 x ≤ 30) x (by omega) hx'.1 hx'.2
      have hdcs_bnd : ∀ m ∈ dcs, 1 ≤ m ∧ m ≤ 30 := by
        intro m hm; rw [hsort_mem] at hm
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
        have hx' : 1 ≤ x ∧ x ≤ 30 := by simp at hx; omega
        exact (by decide : ∀ x < 32, 1 ≤ x → x ≤ 30 → 1 ≤ rev5 x ∧ rev5 x ≤ 30) x (by omega) hx'.1 hx'.2
      refine ⟨?_, ?_, ?_⟩
      · refine List.Nodup.map_on (fun a ha b hb he => rMask_inj (by have := hdrs_bnd a ha; omega) (by have := hdrs_bnd b hb; omega) he) ?_
        refine hsort_nd _ (List.Nodup.map_on (fun a ha b hb he => by
          have ha' : a < 32 := by simp at ha; omega
          have hb' : b < 32 := by simp at hb; omega
          rw [← rev5_rev5 a ha', ← rev5_rev5 b hb', he]) (by simp; omega))
      · refine List.Nodup.map_on (fun a ha b hb he => cMask_inj (by have := hdcs_bnd a ha; omega) (by have := hdcs_bnd b hb; omega) he) ?_
        refine hsort_nd _ (List.Nodup.map_on (fun a ha b hb he => by
          have ha' : a < 32 := by simp at ha; omega
          have hb' : b < 32 := by simp at hb; omega
          rw [← rev5_rev5 a ha', ← rev5_rev5 b hb', he]) (by simp; omega))
      · intro x hx y hy he; subst he
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        obtain ⟨b, hb, heq⟩ := List.mem_map.mp hy
        have h1 := hdrs_bnd a ha; have h2 := hdcs_bnd b hb
        exact rMask_ne_cMask h1.1 h1.2 h2.1 h2.2 heq.symm
    have hL1_eq : ∀ x, x ∈ drs.map rMask ++ dcs.map cMask ↔ x ∈ S.image dualM := by
      intro x
      simp only [drs, dcs, List.mem_append, List.mem_map, hsort_mem, Finset.mem_image, ← hL0_eq, L0]
      constructor
      · rintro (⟨m, ⟨c, hc, rfl⟩, rfl⟩ | ⟨m, ⟨r, hr, rfl⟩, rfl⟩)
        · exact ⟨cMask c, Or.inr ⟨c, hc, rfl⟩, dualM_cMask c (by simp at hc; omega)⟩
        · exact ⟨rMask r, Or.inl ⟨r, hr, rfl⟩, dualM_rMask r (by simp at hr; omega)⟩
      · rintro ⟨y, (⟨r, hr, rfl⟩ | ⟨c, hc, rfl⟩), rfl⟩
        · right; exact ⟨rev5 r, ⟨r, hr, rfl⟩, (dualM_rMask r (by simp at hr; omega)).symm⟩
        · left; exact ⟨rev5 c, ⟨c, hc, rfl⟩, (dualM_cMask c (by simp at hc; omega)).symm⟩
    exact hkill drs dcs h2 (S.image dualM) hld hL1_nd hL1_eq

theorem no_expr6_Y1 (e : Expr) (hg : e.gates ≤ 6) (he : e.eval = Y1) : False := by
  have hmem : Y1 ∈ e.toProg.foldl stepN baseN := he ▸ e.toProg_eval baseN Set.Subset.rfl
  obtain ⟨m, hm, gR, lR, S, hSbase, hl⟩ := LiveTrace.of_foldl Y1 (by decide : Y1 < 2 ^ 25) e.toProg baseN Set.Subset.rfl (fun _ hx => baseN_lt hx) hmem
  rw [e.toProg_len] at hm
  let L := S.toList
  have hLnd : L.Nodup := S.nodup_toList
  have hLmem : ∀ x, x ∈ L ↔ x ∈ S := fun x => Finset.mem_toList
  have hLbase : ∀ x ∈ L, x ∈ baseN := fun x hx => hSbase x ((hLmem x).mp hx)
  have hLsep : SepN {x | x ∈ L} Y1 := by
    have hEq : ({x | x ∈ L} : Set Nat) = (S : Set Nat) := by ext x; simp [hLmem x]
    rw [hEq]; exact hl.sep
  have hRge3 : 3 ≤ (L.filter isNonTrivRow).length :=
    graph_lb_ge3 (rowGraph_lt Y1) (Nat.and_self _) Y1_minR
      (fun x hx => by obtain ⟨m', _, hm', rfl⟩ := rowMask_of_nonTriv (List.mem_filter.mp hx).2; exact ⟨m', by omega, rfl⟩)
      (list_row_cover hLbase hLsep)
  have hCge4 : 4 ≤ (L.filter isNonTrivCol).length :=
    graph_lb_ge4_col (colGraph_lt Y1) (Nat.and_self _) Y1_minC
      (fun x hx => by obtain ⟨m', _, hm', rfl⟩ := colMask_of_nonTriv (List.mem_filter.mp hx).2; exact ⟨m', by omega, rfl⟩)
      (list_col_cover hLbase hLsep)
  have hdisj := filter_disjoint_len isNonTrivRow isNonTrivCol nonTriv_disjoint L
  have hcard := hl.card_eq
  have hLlen : L.length = S.card := Finset.length_toList S
  have hm6 : m = 6 := by omega
  have hgR0 : gR = 0 := by omega
  have hlR0 : lR = 0 := by omega
  have hScard : S.card = 7 := by omega
  have hRlen : (L.filter isNonTrivRow).length = 3 := by omega
  have hClen : (L.filter isNonTrivCol).length = 4 := by omega
  subst hm6 hgR0 hlR0
  let SR : Finset Nat := Finset.filter (fun m => 1 ≤ m ∧ m ≤ 30 ∧ rMask m ∈ S) (Finset.range 31)
  let SC : Finset Nat := Finset.filter (fun m => 1 ≤ m ∧ m ≤ 30 ∧ cMask m ∈ S) (Finset.range 31)
  have hSR_img : SR.image rMask = (L.filter isNonTrivRow).toFinset := by
    ext x
    simp only [SR, Finset.mem_image, Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter, hLmem]
    constructor
    · rintro ⟨m', ⟨_, h1, h30, hmS⟩, rfl⟩
      exact ⟨hmS, (by decide : ∀ m < 32, 1 ≤ m → m ≤ 30 → isNonTrivRow (rMask m) = true) m' (by omega) h1 h30⟩
    · rintro ⟨hxS, hnt⟩; obtain ⟨m', h1, h30, rfl⟩ := rowMask_of_nonTriv hnt; exact ⟨m', ⟨by omega, h1, h30, hxS⟩, rfl⟩
  have hSC_img : SC.image cMask = (L.filter isNonTrivCol).toFinset := by
    ext x
    simp only [SC, Finset.mem_image, Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter, hLmem]
    constructor
    · rintro ⟨m', ⟨_, h1, h30, hmS⟩, rfl⟩
      exact ⟨hmS, (by decide : ∀ m < 32, 1 ≤ m → m ≤ 30 → isNonTrivCol (cMask m) = true) m' (by omega) h1 h30⟩
    · rintro ⟨hxS, hnt⟩; obtain ⟨m', h1, h30, rfl⟩ := colMask_of_nonTriv hnt; exact ⟨m', ⟨by omega, h1, h30, hxS⟩, rfl⟩
  have hSR_card : SR.card = 3 := by
    have hinj : Set.InjOn rMask (SR : Set Nat) := fun a ha b hb he =>
      rMask_inj (by simp [SR] at ha; omega) (by simp [SR] at hb; omega) he
    rw [← Finset.card_image_of_injOn hinj, hSR_img, List.toFinset_card_of_nodup (hLnd.filter _), hRlen]
  have hSC_card : SC.card = 4 := by
    have hinj : Set.InjOn cMask (SC : Set Nat) := fun a ha b hb he =>
      cMask_inj (by simp [SC] at ha; omega) (by simp [SC] at hb; omega) he
    rw [← Finset.card_image_of_injOn hinj, hSC_img, List.toFinset_card_of_nodup (hLnd.filter _), hClen]
  obtain ⟨r1, r2, r3, hr1, hr12, hr23, hr3, hRmem⟩ :=
    extract_3_sorted hSR_card (fun x hx => by simp [SR] at hx; exact ⟨hx.2.1, hx.2.2.1⟩)
  obtain ⟨c1, c2, c3, c4, hc1, hc12, hc23, hc34, hc4, hCmem⟩ :=
    extract_4_sorted hSC_card (fun x hx => by simp [SC] at hx; exact ⟨hx.2.1, hx.2.2.1⟩)
  have hRs_in : [r1, r2, r3] ∈ Y1_R3 := by
    obtain ⟨p1, p2, p3, p4, hsp⟩ := range30_split3 hr1 hr12 hr23 hr3
    have hchk := allSub3_sound Y1_R3_complete hsp
    have hcov : ((cov5 r1 ||| cov5 r2 ||| cov5 r3) &&& rowGraph Y1) = rowGraph Y1 := by
      refine cov3_eq_graph (rowGraph_lt Y1) fun i hi j hj hbit => ?_
      obtain ⟨x, hxF, m', hm', rfl, hcm⟩ := list_row_cover hLbase hLsep i hi j hj hbit
      have hmS : m' ∈ SR := by
        obtain ⟨m'', h1, h30, heq⟩ := rowMask_of_nonTriv (List.mem_filter.mp hxF).2
        have : m' = m'' := rMask_inj hm' (by omega) heq; subst this
        simp only [SR, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, h1, h30, (hLmem _).mp (List.mem_filter.mp hxF).1⟩
      have hmL := (hRmem m').mpr hmS; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmL
      rcases hmL with rfl | rfl | rfl <;> [exact Or.inl hcm; exact Or.inr (Or.inl hcm); exact Or.inr (Or.inr hcm)]
    simp only [hcov, beq_self_eq_true, ↓reduceIte] at hchk; exact List.mem_of_elem_eq_true hchk
  have hCs_in : [c1, c2, c3, c4] ∈ Y1_C4_0 ++ Y1_C4_1 := by
    obtain ⟨p1, p2, p3, p4, p5, hsp⟩ := range30_split4 hc1 hc12 hc23 hc34 hc4
    have hchk := allSub4_sound Y1_C4_complete hsp
    have hcov : ((cov5 c1 ||| cov5 c2 ||| cov5 c3 ||| cov5 c4) &&& colGraph Y1) = colGraph Y1 := by
      refine cov4_eq_graph (colGraph_lt Y1) fun i hi j hj hbit => ?_
      obtain ⟨x, hxF, m', hm', rfl, hcm⟩ := list_col_cover hLbase hLsep i hi j hj hbit
      have hmS : m' ∈ SC := by
        obtain ⟨m'', h1, h30, heq⟩ := colMask_of_nonTriv (List.mem_filter.mp hxF).2
        have : m' = m'' := cMask_inj hm' (by omega) heq; subst this
        simp only [SC, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, h1, h30, (hLmem _).mp (List.mem_filter.mp hxF).1⟩
      have hmL := (hCmem m').mpr hmS; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmL
      rcases hmL with rfl | rfl | rfl | rfl <;> [exact Or.inl hcm; exact Or.inr (Or.inl hcm); exact Or.inr (Or.inr (Or.inl hcm)); exact Or.inr (Or.inr (Or.inr hcm))]
    simp only [hcov, beq_self_eq_true, ↓reduceIte] at hchk; exact List.mem_of_elem_eq_true hchk
  let L0 := [r1, r2, r3].map rMask ++ [c1, c2, c3, c4].map cMask
  have hL0_sub : ∀ x ∈ L0, x ∈ S := by
    intro x hx; rcases List.mem_append.mp hx with hr | hc
    · obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hr; have hmS := (hRmem m').mp hm'; simp [SR] at hmS; exact hmS.2.2.2
    · obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hc; have hmS := (hCmem m').mp hm'; simp [SC] at hmS; exact hmS.2.2.2
  have hL0_nd : L0.Nodup := by
    rw [List.nodup_append]
    refine ⟨List.Nodup.map_on (fun a ha b hb he => rMask_inj (by simp at ha; omega) (by simp at hb; omega) he) (by simp; omega),
            List.Nodup.map_on (fun a ha b hb he => cMask_inj (by simp at ha; omega) (by simp at hb; omega) he) (by simp; omega), ?_⟩
    intro x hx y hy he; subst he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; obtain ⟨b, hb, heq⟩ := List.mem_map.mp hy
    have h1 : 1 ≤ a ∧ a ≤ 30 := by simp at ha; omega
    have h2 : 1 ≤ b ∧ b ≤ 30 := by simp at hb; omega
    exact rMask_ne_cMask h1.1 h1.2 h2.1 h2.2 heq.symm
  have hL0_eq : ∀ x, x ∈ L0 ↔ x ∈ S := by
    have hsub : L0.toFinset ⊆ S := fun x hx => hL0_sub x (List.mem_toFinset.mp hx)
    have hcard_eq : L0.toFinset.card = S.card := by rw [List.toFinset_card_of_nodup hL0_nd, hScard]; rfl
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro x; rw [← heq, List.mem_toFinset]
  have hreach := hl.canReach (by decide : Y1 < 2 ^ 25) (by decide : NY1 = ALL ^^^ Y1) onesY1_ok rfl (by omega) L0 hL0_nd hL0_eq
  simp only [L0, show decide (0 = 1) = false by decide] at hreach
  rcases List.mem_append.mp hCs_in with hc0 | hc1'
  · have hno := List.all_eq_true.mp (List.all_eq_true.mp y1_chk0 [r1, r2, r3] hRs_in) [c1, c2, c3, c4] hc0
    simp only [Bool.not_eq_true', canReachY1] at hno; rw [hno] at hreach; exact absurd hreach (by decide)
  · have hno := List.all_eq_true.mp (List.all_eq_true.mp y1_chk1 [r1, r2, r3] hRs_in) [c1, c2, c3, c4] hc1'
    simp only [Bool.not_eq_true', canReachY1] at hno; rw [hno] at hreach; exact absurd hreach (by decide)

theorem no_expr6_Y2 (e : Expr) (hg : e.gates ≤ 6) (he : e.eval = Y2) : False :=
  no_expr6_Y1 e.dual (by rw [e.dual_gates]; exact hg) (by rw [e.dual_eval, he, dualM_Y2])

theorem no_expr7_Tm (e : Expr) (hg : e.gates ≤ 7) (he : e.eval = Tm) : False := by
  have hmem : Tm ∈ e.toProg.foldl stepN baseN := he ▸ e.toProg_eval baseN Set.Subset.rfl
  obtain ⟨m, hm, gR, lR, S, hSbase, hl⟩ := LiveTrace.of_foldl Tm (by decide : Tm < 2 ^ 25) e.toProg baseN Set.Subset.rfl (fun _ hx => baseN_lt hx) hmem
  rw [e.toProg_len] at hm
  have hlen : 8 ≤ S.toList.length := by
    have hLsep : SepN {x | x ∈ S.toList} Tm := by
      have hEq : ({x | x ∈ S.toList} : Set Nat) = (S : Set Nat) := by ext x; simp
      rw [hEq]; exact hl.sep
    have hRge4 := graph_lb_ge4 (rowGraph_lt Tm) (Nat.and_self _) Tm_minR
      (fun x hx => by obtain ⟨m', _, hm', rfl⟩ := rowMask_of_nonTriv (List.mem_filter.mp hx).2; exact ⟨m', by omega, rfl⟩)
      (list_row_cover (fun x hx => hSbase x (Finset.mem_toList.mp hx)) hLsep)
    have hCge4 := graph_lb_ge4_col (colGraph_lt Tm) (Nat.and_self _) Tm_minC
      (fun x hx => by obtain ⟨m', _, hm', rfl⟩ := colMask_of_nonTriv (List.mem_filter.mp hx).2; exact ⟨m', by omega, rfl⟩)
      (list_col_cover (fun x hx => hSbase x (Finset.mem_toList.mp hx)) hLsep)
    have hd := filter_disjoint_len isNonTrivRow isNonTrivCol nonTriv_disjoint S.toList
    omega
  rw [Finset.length_toList] at hlen
  have hcard := hl.card_eq
  have hlR0 : lR = 0 := by omega
  have hgR0 : gR = 0 := by omega
  have hm7 : m = 7 := by omega
  subst hlR0 hgR0 hm7
  exact no_live_Tm_caseA hl hSbase (Or.inr ⟨rfl, rfl⟩)

theorem no_expr8_Tm (e : Expr) (hg : e.gates ≤ 8) (he : e.eval = Tm) : False := by
  by_cases h7 : e.gates ≤ 7
  · exact no_expr7_Tm e h7 he
  · cases e with
    | row _ => simp [Expr.gates] at h7
    | col _ => simp [Expr.gates] at h7
    | node op l r =>
      simp only [Expr.gates] at hg h7
      have hsum : l.gates + r.gates = 7 := by omega
      have hsplit : ∀ (a b : Expr), a.gates ≤ 3 → a.gates + b.gates = 7 → bop op a.eval b.eval = Tm → False := by
        intro a b ha hab heval
        cases op
        · simp only [bop, Bool.false_eq_true, ↓reduceIte] at heval
          have hsub_ab : subM a.eval Tm ∧ subM b.eval Tm :=
            (subM_or_iff a.eval_lt b.eval_lt).mp (by rw [heval]; unfold subM; decide)
          by_cases ha2 : a.gates ≤ 2
          · obtain ⟨M, hM, hMlt, hMT, haM⟩ := rect_in_maxRects (expr_le2_sub ha2 hsub_ab.1) hsub_ab.1
            have hMY : M ||| b.eval = Tm := or_eq_of_sub a.eval_lt hMlt b.eval_lt haM hMT heval
            have hg4 : hasG4 b.eval = true :=
              checkAllSubY_sound hMlt hMT b.eval_lt hsub_ab.2 hMY (List.all_eq_true.mp l1_sub_ok M hM)
            by_cases ha0 : a.gates = 0
            · have ha_zero : a.eval = 0 := base_isRect_of_sub (base_of_gates0 ha0) hsub_ab.1
              rw [ha_zero, Nat.zero_or] at heval
              exact no_expr7_Tm b (by omega) heval
            · exact no_expr6_of_hasG4 hg4 b (by omega) rfl
          · have hb4 : b.gates ≤ 4 := by omega
            obtain ⟨r1, r2, hr1, hr2, hs1, hs2, haeq⟩ := expr_le3_sub ha hsub_ab.1
            obtain ⟨M1, hM1, hM1lt, hM1T, hr1M1⟩ := rect_in_maxRects hr1 hs1
            obtain ⟨M2, hM2, hM2lt, hM2T, hr2M2⟩ := rect_in_maxRects hr2 hs2
            have haM : subM a.eval (M1 ||| M2) := by
              rw [haeq, subM_testBit (Nat.or_lt_two_pow (by obtain ⟨u, _, v, _, rfl⟩ := hr1; exact Nat.and_lt_two_pow _ (cMask_lt v))
                (by obtain ⟨u, _, v, _, rfl⟩ := hr2; exact Nat.and_lt_two_pow _ (cMask_lt v)))]
              intro p hp hbit
              rw [Nat.testBit_or, Bool.or_eq_true] at hbit ⊢
              rcases hbit with h | h
              · exact Or.inl ((subM_testBit (by obtain ⟨u, _, v, _, rfl⟩ := hr1; exact Nat.and_lt_two_pow _ (cMask_lt v))).mp hr1M1 p hp h)
              · exact Or.inr ((subM_testBit (by obtain ⟨u, _, v, _, rfl⟩ := hr2; exact Nat.and_lt_two_pow _ (cMask_lt v))).mp hr2M2 p hp h)
            have hM12T : subM (M1 ||| M2) Tm := (subM_or_iff hM1lt hM2lt).mpr ⟨hM1T, hM2T⟩
            have hMY : (M1 ||| M2) ||| b.eval = Tm := or_eq_of_sub a.eval_lt (Nat.or_lt_two_pow hM1lt hM2lt) b.eval_lt haM hM12T heval
            have hg3 : hasG3 b.eval = true :=
              checkAllSubY_sound (Nat.or_lt_two_pow hM1lt hM2lt) hM12T b.eval_lt hsub_ab.2 hMY
                (checkPairsMax_sound l3_sub_ok M1 hM1 M2 hM2)
            exact no_expr4_of_hasG3 hg3 b hb4 rfl
        · simp only [bop, ↓reduceIte] at heval
          have hsup_ab : subM Tm a.eval ∧ subM Tm b.eval :=
            (subM_and_iff (by decide : Tm < 2 ^ 25)).mp (by rw [heval]; unfold subM; decide)
          by_cases ha2 : a.gates ≤ 2
          · obtain ⟨N, hN, hNlt, hTN, hNa⟩ := corect_in_minCorects (expr_le2_sup ha2 hsup_ab.1) hsup_ab.1
            have hNY : N &&& b.eval = Tm := and_eq_of_sup hNlt b.eval_lt hNa hTN heval
            have hchk := checkAllSupY_sound hNlt hTN b.eval_lt hsup_ab.2 hNY (List.all_eq_true.mp l1_sup_ok N hN)
            by_cases ha0 : a.gates = 0
            · have ha_all : a.eval = ALL := base_isCorect_of_sup (base_of_gates0 ha0) hsup_ab.1
              rw [ha_all, ALL_and_eq b.eval_lt] at heval
              exact no_expr7_Tm b (by omega) heval
            · simp only [Bool.or_eq_true, beq_iff_eq] at hchk
              rcases hchk with (h1 | h2) | hg4
              · exact no_expr6_Y1 b (by omega) h1
              · exact no_expr6_Y2 b (by omega) h2
              · exact no_expr6_of_hasG4 hg4 b (by omega) rfl
          · have hb4 : b.gates ≤ 4 := by omega
            obtain ⟨c1, c2, hc1, hc2, hs1, hs2, haeq⟩ := expr_le3_sup ha hsup_ab.1
            obtain ⟨N1, hN1, hN1lt, hTN1, hN1c1⟩ := corect_in_minCorects hc1 hs1
            obtain ⟨N2, hN2, hN2lt, hTN2, hN2c2⟩ := corect_in_minCorects hc2 hs2
            have hNa : subM (N1 &&& N2) a.eval := by
              rw [haeq, subM_testBit (Nat.and_lt_two_pow _ hN2lt)]
              intro p hp hbit
              rw [Nat.testBit_and, Bool.and_eq_true] at hbit ⊢
              exact ⟨(subM_testBit hN1lt).mp hN1c1 p hp hbit.1, (subM_testBit hN2lt).mp hN2c2 p hp hbit.2⟩
            have hTN12 : subM Tm (N1 &&& N2) := (subM_and_iff (by decide : Tm < 2 ^ 25)).mpr ⟨hTN1, hTN2⟩
            have hNY : (N1 &&& N2) &&& b.eval = Tm := and_eq_of_sup (Nat.and_lt_two_pow _ hN2lt) b.eval_lt hNa hTN12 heval
            have hg3 : hasG3 b.eval = true :=
              checkAllSupY_sound (Nat.and_lt_two_pow _ hN2lt) hTN12 b.eval_lt hsup_ab.2 hNY
                (checkPairsMin_sound l3_sup_ok N1 hN1 N2 hN2)
            exact no_expr4_of_hasG3 hg3 b hb4 rfl
      by_cases hl3 : l.gates ≤ 3
      · exact hsplit l r hl3 hsum he
      · have hr3 : r.gates ≤ 3 := by omega
        have he' : bop op r.eval l.eval = Tm := by
          cases op <;> simp only [bop, ↓reduceIte, Bool.false_eq_true] at he ⊢ <;>
            [rw [Nat.or_comm]; rw [Nat.and_comm]] <;> exact he
        exact hsplit r l hr3 (by omega) he'

theorem refute_nat (gsN : List (Nat × Nat × Bool)) (hlen : gsN.length ≤ 8)
    (hmemN : Tm ∈ gsN.foldl stepN baseN) : False := by
  obtain ⟨m, hm_le, gR, lR, S, hSbase, hl⟩ :=
    LiveTrace.of_foldl Tm (by decide : Tm < 2 ^ 25) gsN
      baseN Set.Subset.rfl (fun _ hx => baseN_lt hx) hmemN
  by_cases hg0 : gR = 0
  · subst hg0
    obtain ⟨e, hev, hge⟩ := hl.toExpr_base hSbase
    exact no_expr8_Tm e (by omega) hev
  · have hlen8 : 8 ≤ S.toList.length := by
      have hLsep : SepN {x | x ∈ S.toList} Tm := by
        have hEq : ({x | x ∈ S.toList} : Set Nat) = (S : Set Nat) := by ext x; simp
        rw [hEq]; exact hl.sep
      have hRge4 := graph_lb_ge4 (rowGraph_lt Tm) (Nat.and_self _) Tm_minR
        (fun x hx => by obtain ⟨m', _, hm', rfl⟩ := rowMask_of_nonTriv (List.mem_filter.mp hx).2; exact ⟨m', by omega, rfl⟩)
        (list_row_cover (fun x hx => hSbase x (Finset.mem_toList.mp hx)) hLsep)
      have hCge4 := graph_lb_ge4_col (colGraph_lt Tm) (Nat.and_self _) Tm_minC
        (fun x hx => by obtain ⟨m', _, hm', rfl⟩ := colMask_of_nonTriv (List.mem_filter.mp hx).2; exact ⟨m', by omega, rfl⟩)
        (list_col_cover (fun x hx => hSbase x (Finset.mem_toList.mp hx)) hLsep)
      have hd := filter_disjoint_len isNonTrivRow isNonTrivCol nonTriv_disjoint S.toList
      omega
    rw [Finset.length_toList] at hlen8
    have hcard := hl.card_eq
    have hlR0 : lR = 0 := by omega
    have hgR1 : gR = 1 := by omega
    have hm8 : m = 8 := by omega
    subst hlR0 hgR1 hm8
    exact no_live_Tm_caseA hl hSbase (Or.inl ⟨rfl, rfl⟩)

theorem refute (gs : List (Set U × Set U × Bool)) (hlen : gs.length ≤ 8)
    (hm : {p : U | Nat.testBit Tm (5 * p.1.val + p.2.val) = true} ∈
      gs.foldl
        (fun (A : Set (Set U)) (g : Set U × Set U × Bool) =>
          A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
        {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) :
    False :=
  refute_nat (gs.map (fun g => (enc g.1, enc g.2.1, g.2.2))) (by simpa using hlen)
    (by rw [← enc_T]; exact foldl_enc gs _ baseN base_enc _ hm)

end PEqualNP.Outside.L_meta_69740

theorem PEqualNP.Outside.L_meta_69740 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 8 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 32089251 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  rintro ⟨gs, hlen, hm⟩
  exact PEqualNP.Outside.L_meta_69740.refute gs hlen hm

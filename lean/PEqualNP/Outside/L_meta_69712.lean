import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity

namespace PEqualNP.Outside.L_meta_69712_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

private def g0 : List Gate := [
  ⟨GateOp.not, [0]⟩,
  ⟨GateOp.not, [1]⟩,
  ⟨GateOp.not, [2]⟩,
  ⟨GateOp.not, [3]⟩,
  ⟨GateOp.not, [4]⟩,
  ⟨GateOp.and, [0, 4]⟩,
  ⟨GateOp.and, [2, 11]⟩,
  ⟨GateOp.and, [1, 12]⟩,
  ⟨GateOp.and, [1, 2]⟩,
  ⟨GateOp.and, [3, 10]⟩,
  ⟨GateOp.and, [11, 12]⟩,
  ⟨GateOp.and, [13, 14]⟩,
  ⟨GateOp.and, [3, 15]⟩,
  ⟨GateOp.and, [10, 20]⟩,
  ⟨GateOp.and, [10, 18]⟩,
  ⟨GateOp.and, [14, 19]⟩,
  ⟨GateOp.and, [0, 14]⟩,
  ⟨GateOp.and, [0, 3]⟩,
  ⟨GateOp.and, [0, 13]⟩,
  ⟨GateOp.and, [16, 21]⟩
]

private def g1 : List Gate := [
  ⟨GateOp.and, [17, 21]⟩,
  ⟨GateOp.and, [13, 15]⟩,
  ⟨GateOp.and, [10, 14]⟩,
  ⟨GateOp.and, [10, 16]⟩,
  ⟨GateOp.and, [10, 17]⟩,
  ⟨GateOp.and, [10, 21]⟩,
  ⟨GateOp.and, [13, 23]⟩,
  ⟨GateOp.and, [4, 23]⟩,
  ⟨GateOp.and, [16, 19]⟩,
  ⟨GateOp.and, [17, 19]⟩,
  ⟨GateOp.and, [13, 24]⟩,
  ⟨GateOp.and, [4, 24]⟩,
  ⟨GateOp.and, [20, 27]⟩,
  ⟨GateOp.and, [20, 26]⟩,
  ⟨GateOp.and, [15, 20]⟩,
  ⟨GateOp.and, [16, 28]⟩,
  ⟨GateOp.and, [16, 26]⟩,
  ⟨GateOp.and, [11, 22]⟩,
  ⟨GateOp.and, [17, 28]⟩,
  ⟨GateOp.and, [17, 26]⟩
]

private def g2 : List Gate := [
  ⟨GateOp.and, [18, 27]⟩,
  ⟨GateOp.and, [15, 18]⟩,
  ⟨GateOp.and, [1, 22]⟩,
  ⟨GateOp.and, [18, 21]⟩,
  ⟨GateOp.and, [16, 25]⟩,
  ⟨GateOp.and, [17, 25]⟩,
  ⟨GateOp.and, [0, 29]⟩,
  ⟨GateOp.and, [16, 31]⟩,
  ⟨GateOp.and, [0, 30]⟩,
  ⟨GateOp.and, [17, 31]⟩,
  ⟨GateOp.and, [18, 22]⟩,
  ⟨GateOp.or, [38, 39]⟩,
  ⟨GateOp.or, [40, 42]⟩,
  ⟨GateOp.or, [36, 54]⟩,
  ⟨GateOp.or, [55, 60]⟩,
  ⟨GateOp.or, [63, 64]⟩,
  ⟨GateOp.or, [25, 50]⟩,
  ⟨GateOp.or, [57, 59]⟩,
  ⟨GateOp.or, [61, 66]⟩,
  ⟨GateOp.or, [67, 68]⟩
]

private def g3 : List Gate := [
  ⟨GateOp.or, [15, 19]⟩,
  ⟨GateOp.or, [32, 45]⟩,
  ⟨GateOp.or, [48, 50]⟩,
  ⟨GateOp.or, [70, 71]⟩,
  ⟨GateOp.or, [72, 73]⟩,
  ⟨GateOp.or, [24, 43]⟩,
  ⟨GateOp.or, [61, 75]⟩,
  ⟨GateOp.or, [22, 51]⟩,
  ⟨GateOp.or, [44, 52]⟩,
  ⟨GateOp.or, [44, 47]⟩,
  ⟨GateOp.or, [37, 51]⟩,
  ⟨GateOp.or, [23, 53]⟩,
  ⟨GateOp.or, [38, 49]⟩,
  ⟨GateOp.or, [39, 46]⟩,
  ⟨GateOp.or, [34, 59]⟩,
  ⟨GateOp.or, [33, 57]⟩,
  ⟨GateOp.or, [41, 44]⟩,
  ⟨GateOp.or, [56, 58]⟩,
  ⟨GateOp.or, [86, 87]⟩,
  ⟨GateOp.not, [62]⟩
]

private def g4 : List Gate := [
  ⟨GateOp.not, [5]⟩,
  ⟨GateOp.not, [6]⟩,
  ⟨GateOp.not, [7]⟩,
  ⟨GateOp.not, [8]⟩,
  ⟨GateOp.not, [9]⟩,
  ⟨GateOp.and, [5, 9]⟩,
  ⟨GateOp.and, [7, 91]⟩,
  ⟨GateOp.and, [6, 92]⟩,
  ⟨GateOp.and, [6, 7]⟩,
  ⟨GateOp.and, [8, 90]⟩,
  ⟨GateOp.and, [91, 92]⟩,
  ⟨GateOp.and, [93, 94]⟩,
  ⟨GateOp.and, [8, 95]⟩,
  ⟨GateOp.and, [90, 100]⟩,
  ⟨GateOp.and, [90, 98]⟩,
  ⟨GateOp.and, [94, 99]⟩,
  ⟨GateOp.and, [5, 94]⟩,
  ⟨GateOp.and, [5, 8]⟩,
  ⟨GateOp.and, [5, 93]⟩,
  ⟨GateOp.and, [96, 101]⟩
]

private def g5 : List Gate := [
  ⟨GateOp.and, [97, 101]⟩,
  ⟨GateOp.and, [93, 95]⟩,
  ⟨GateOp.and, [90, 94]⟩,
  ⟨GateOp.and, [90, 96]⟩,
  ⟨GateOp.and, [90, 97]⟩,
  ⟨GateOp.and, [90, 101]⟩,
  ⟨GateOp.and, [93, 103]⟩,
  ⟨GateOp.and, [9, 103]⟩,
  ⟨GateOp.and, [96, 99]⟩,
  ⟨GateOp.and, [97, 99]⟩,
  ⟨GateOp.and, [93, 104]⟩,
  ⟨GateOp.and, [9, 104]⟩,
  ⟨GateOp.and, [100, 107]⟩,
  ⟨GateOp.and, [100, 106]⟩,
  ⟨GateOp.and, [95, 100]⟩,
  ⟨GateOp.and, [96, 108]⟩,
  ⟨GateOp.and, [96, 106]⟩,
  ⟨GateOp.and, [91, 102]⟩,
  ⟨GateOp.and, [97, 108]⟩,
  ⟨GateOp.and, [97, 106]⟩
]

private def g6 : List Gate := [
  ⟨GateOp.and, [98, 107]⟩,
  ⟨GateOp.and, [95, 98]⟩,
  ⟨GateOp.and, [6, 102]⟩,
  ⟨GateOp.and, [98, 101]⟩,
  ⟨GateOp.and, [96, 105]⟩,
  ⟨GateOp.and, [97, 105]⟩,
  ⟨GateOp.and, [5, 109]⟩,
  ⟨GateOp.and, [96, 111]⟩,
  ⟨GateOp.and, [5, 110]⟩,
  ⟨GateOp.and, [97, 111]⟩,
  ⟨GateOp.and, [98, 102]⟩,
  ⟨GateOp.or, [118, 119]⟩,
  ⟨GateOp.or, [120, 122]⟩,
  ⟨GateOp.or, [116, 134]⟩,
  ⟨GateOp.or, [135, 140]⟩,
  ⟨GateOp.or, [143, 144]⟩,
  ⟨GateOp.or, [105, 130]⟩,
  ⟨GateOp.or, [137, 139]⟩,
  ⟨GateOp.or, [141, 146]⟩,
  ⟨GateOp.or, [147, 148]⟩
]

private def g7 : List Gate := [
  ⟨GateOp.or, [95, 99]⟩,
  ⟨GateOp.or, [112, 125]⟩,
  ⟨GateOp.or, [128, 130]⟩,
  ⟨GateOp.or, [150, 151]⟩,
  ⟨GateOp.or, [152, 153]⟩,
  ⟨GateOp.or, [104, 123]⟩,
  ⟨GateOp.or, [141, 155]⟩,
  ⟨GateOp.or, [102, 131]⟩,
  ⟨GateOp.or, [124, 132]⟩,
  ⟨GateOp.or, [124, 127]⟩,
  ⟨GateOp.or, [117, 131]⟩,
  ⟨GateOp.or, [103, 133]⟩,
  ⟨GateOp.or, [118, 129]⟩,
  ⟨GateOp.or, [119, 126]⟩,
  ⟨GateOp.or, [114, 139]⟩,
  ⟨GateOp.or, [113, 137]⟩,
  ⟨GateOp.or, [121, 124]⟩,
  ⟨GateOp.or, [136, 138]⟩,
  ⟨GateOp.or, [166, 167]⟩,
  ⟨GateOp.not, [142]⟩
]

private def g8 : List Gate := [
  ⟨GateOp.and, [89, 169]⟩,
  ⟨GateOp.or, [65, 145]⟩,
  ⟨GateOp.and, [69, 154]⟩,
  ⟨GateOp.or, [171, 172]⟩,
  ⟨GateOp.and, [74, 149]⟩,
  ⟨GateOp.or, [173, 174]⟩,
  ⟨GateOp.and, [76, 156]⟩,
  ⟨GateOp.or, [175, 176]⟩,
  ⟨GateOp.and, [30, 110]⟩,
  ⟨GateOp.or, [177, 178]⟩,
  ⟨GateOp.and, [29, 109]⟩,
  ⟨GateOp.or, [179, 180]⟩,
  ⟨GateOp.and, [35, 157]⟩,
  ⟨GateOp.or, [181, 182]⟩,
  ⟨GateOp.and, [77, 115]⟩,
  ⟨GateOp.or, [183, 184]⟩,
  ⟨GateOp.and, [78, 158]⟩,
  ⟨GateOp.or, [185, 186]⟩,
  ⟨GateOp.and, [79, 159]⟩,
  ⟨GateOp.or, [187, 188]⟩
]

private def g9 : List Gate := [
  ⟨GateOp.and, [80, 160]⟩,
  ⟨GateOp.or, [189, 190]⟩,
  ⟨GateOp.and, [81, 161]⟩,
  ⟨GateOp.or, [191, 192]⟩,
  ⟨GateOp.and, [82, 162]⟩,
  ⟨GateOp.or, [193, 194]⟩,
  ⟨GateOp.and, [83, 163]⟩,
  ⟨GateOp.or, [195, 196]⟩,
  ⟨GateOp.and, [84, 164]⟩,
  ⟨GateOp.or, [197, 198]⟩,
  ⟨GateOp.and, [85, 165]⟩,
  ⟨GateOp.or, [199, 200]⟩,
  ⟨GateOp.and, [41, 168]⟩,
  ⟨GateOp.or, [201, 202]⟩,
  ⟨GateOp.and, [88, 121]⟩,
  ⟨GateOp.or, [203, 204]⟩,
  ⟨GateOp.and, [170, 205]⟩
]

private def cGates : List Gate := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9

private def circ : Circuit := ⟨cGates, 206⟩

private structure V1024 where
  p0 : BitVec 128
  p1 : BitVec 128
  p2 : BitVec 128
  p3 : BitVec 128
  p4 : BitVec 128
  p5 : BitVec 128
  p6 : BitVec 128
  p7 : BitVec 128
  deriving DecidableEq

private def V1024.zero : V1024 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
private def V1024.ones : V1024 :=
  let o := BitVec.allOnes 128
  ⟨o, o, o, o, o, o, o, o⟩

private def V1024.and (a b : V1024) : V1024 :=
  ⟨a.p0 &&& b.p0, a.p1 &&& b.p1, a.p2 &&& b.p2, a.p3 &&& b.p3,
   a.p4 &&& b.p4, a.p5 &&& b.p5, a.p6 &&& b.p6, a.p7 &&& b.p7⟩

private def V1024.or (a b : V1024) : V1024 :=
  ⟨a.p0 ||| b.p0, a.p1 ||| b.p1, a.p2 ||| b.p2, a.p3 ||| b.p3,
   a.p4 ||| b.p4, a.p5 ||| b.p5, a.p6 ||| b.p6, a.p7 ||| b.p7⟩

private def V1024.not (a : V1024) : V1024 :=
  ⟨~~~a.p0, ~~~a.p1, ~~~a.p2, ~~~a.p3, ~~~a.p4, ~~~a.p5, ~~~a.p6, ~~~a.p7⟩

private def V1024.getChunk (v : V1024) (c : ℕ) : BitVec 128 :=
  match c with
  | 0 => v.p0
  | 1 => v.p1
  | 2 => v.p2
  | 3 => v.p3
  | 4 => v.p4
  | 5 => v.p5
  | 6 => v.p6
  | 7 => v.p7
  | _ => 0

private def V1024.getBit (v : V1024) (k : ℕ) : Bool :=
  (v.getChunk (k / 128)).getLsbD (k % 128)

private lemma bv0_lsb (k : ℕ) : (0 : BitVec 128).getLsbD k = false := by simp

private lemma V1024.getBit_zero (k : ℕ) : V1024.zero.getBit k = false := by
  unfold V1024.getBit V1024.getChunk V1024.zero
  split <;> exact bv0_lsb _

private lemma V1024.getBit_ones (k : ℕ) (hk : k < 1024) : V1024.ones.getBit k = true := by
  unfold V1024.getBit V1024.getChunk V1024.ones
  have hq : k / 128 < 8 := by omega
  have hr : k % 128 < 128 := Nat.mod_lt _ (by omega)
  have hcases : k / 128 = 0 ∨ k / 128 = 1 ∨ k / 128 = 2 ∨ k / 128 = 3 ∨
      k / 128 = 4 ∨ k / 128 = 5 ∨ k / 128 = 6 ∨ k / 128 = 7 := by omega
  rcases hcases with h | h | h | h | h | h | h | h <;>
    simp only [h, BitVec.getLsbD_allOnes, hr, decide_true]

private lemma V1024.getBit_and (a b : V1024) (k : ℕ) :
    (a.and b).getBit k = (a.getBit k && b.getBit k) := by
  unfold V1024.getBit V1024.getChunk V1024.and
  split <;> simp [BitVec.getLsbD_and]

private lemma V1024.getBit_or (a b : V1024) (k : ℕ) :
    (a.or b).getBit k = (a.getBit k || b.getBit k) := by
  unfold V1024.getBit V1024.getChunk V1024.or
  split <;> simp [BitVec.getLsbD_or]

private lemma V1024.getBit_not (a : V1024) (k : ℕ) (hk : k < 1024) :
    a.not.getBit k = !(a.getBit k) := by
  unfold V1024.getBit V1024.getChunk V1024.not
  have hr : k % 128 < 128 := Nat.mod_lt _ (by omega)
  have hcases : k / 128 = 0 ∨ k / 128 = 1 ∨ k / 128 = 2 ∨ k / 128 = 3 ∨
      k / 128 = 4 ∨ k / 128 = 5 ∨ k / 128 = 6 ∨ k / 128 = 7 := by omega
  rcases hcases with h | h | h | h | h | h | h | h <;>
    simp only [h, BitVec.getLsbD_not, hr, decide_true, Bool.true_and]

private def blockMask (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    if i = m then ((2 ^ (2 ^ m) - 1) <<< (2 ^ m))
    else blockMask i m ||| (blockMask i m <<< (2 ^ m))

private lemma blockMask_lt (i m : ℕ) : blockMask i m < 2 ^ (2 ^ m) := by
  induction m with
  | zero => simp [blockMask]
  | succ m ih =>
    unfold blockMask
    split_ifs with h
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, Nat.pow_mul]
      have h1 : 1 ≤ 2 ^ (2 ^ m) := Nat.one_le_two_pow
      nlinarith [Nat.sub_add_cancel h1]
    · apply Nat.or_lt_two_pow
      · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (by omega)))
      · rw [Nat.shiftLeft_eq, Nat.pow_succ, Nat.pow_mul]
        nlinarith

private lemma testBit_blockMask (i m k : ℕ) (hk : k < 2 ^ m) :
    Nat.testBit (blockMask i m) k = Nat.testBit k i := by
  induction m generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp [blockMask]
  | succ m ih =>
    unfold blockMask
    split_ifs with him
    · subst him
      rw [Nat.testBit_shiftLeft]
      by_cases hge : 2 ^ i ≤ k
      · have hlt : k - 2 ^ i < 2 ^ i := by
          rw [Nat.pow_succ] at hk
          omega
        have htb : Nat.testBit (2 ^ (2 ^ i) - 1) (k - 2 ^ i) = true := by
          rw [Nat.testBit_two_pow_sub_one]
          exact decide_eq_true hlt
        have hki : Nat.testBit k i = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hd : k / 2 ^ i = 1 := by
            have h2 : k < 2 * 2 ^ i := by rw [Nat.pow_succ] at hk; omega
            exact Nat.div_eq_of_lt_le (by omega) (by omega)
          simp [hd]
        simp [hge, htb, hki]
      · have hki : Nat.testBit k i = false := Nat.testBit_lt_two_pow (by omega)
        simp [hge, hki]
    · have hbm : blockMask i m < 2 ^ (2 ^ m) := blockMask_lt i m
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hlt : k < 2 ^ m
      · simp [Nat.not_le.mpr hlt, ih k hlt]
      · have hge : 2 ^ m ≤ k := Nat.le_of_not_lt hlt
        have hr : k - 2 ^ m < 2 ^ m := by rw [Nat.pow_succ] at hk; omega
        have hlow : Nat.testBit (blockMask i m) k = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hbm (Nat.pow_le_pow_right (by omega) hge))
        rw [hlow, Bool.false_or, decide_eq_true hge, Bool.true_and, ih (k - 2 ^ m) hr]
        by_cases hilt : i < m
        · have hpow : 2 ^ m = 2 ^ i * 2 ^ (m - i) := by
            rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hilt)]
          have h2 : 2 ∣ 2 ^ (m - i) := dvd_pow_self 2 (by omega)
          rcases h2 with ⟨q, hq⟩
          have hk_eq : k = (k - 2 ^ m) + 2 ^ i * (2 * q) := by
            rw [← hq, ← hpow]; omega
          conv_rhs => rw [hk_eq]
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
              Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
          have hmod : ((k - 2 ^ m) / 2 ^ i + 2 * q) % 2 = ((k - 2 ^ m) / 2 ^ i) % 2 := by omega
          rw [hmod]
        · have hgt : m < i := by omega
          have h1 : k < 2 ^ i := lt_of_lt_of_le hk (Nat.pow_le_pow_right (by omega) hgt)
          have h2 : k - 2 ^ m < 2 ^ i := lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) (by omega))
          rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

private def inputV1024 (i : ℕ) : V1024 :=
  if i < 7 then
    let b := BitVec.ofNat 128 (blockMask i 7)
    ⟨b, b, b, b, b, b, b, b⟩
  else if i = 7 then
    let o := BitVec.allOnes 128
    ⟨0, o, 0, o, 0, o, 0, o⟩
  else if i = 8 then
    let o := BitVec.allOnes 128
    ⟨0, 0, o, o, 0, 0, o, o⟩
  else
    let o := BitVec.allOnes 128
    ⟨0, 0, 0, 0, o, o, o, o⟩

private lemma inputV1024_getBit (i k : ℕ) (hi : i < 10) (hk : k < 1024) :
    (inputV1024 i).getBit k = Nat.testBit k i := by
  have hr : k % 128 < 128 := Nat.mod_lt _ (by omega)
  have hq : k / 128 = 0 ∨ k / 128 = 1 ∨ k / 128 = 2 ∨ k / 128 = 3 ∨
      k / 128 = 4 ∨ k / 128 = 5 ∨ k / 128 = 6 ∨ k / 128 = 7 := by omega
  by_cases h7 : i < 7
  · unfold inputV1024 V1024.getBit V1024.getChunk
    simp only [h7, ite_true]
    have hchunk : (match k / 128 with
        | 0 => BitVec.ofNat 128 (blockMask i 7)
        | 1 => BitVec.ofNat 128 (blockMask i 7)
        | 2 => BitVec.ofNat 128 (blockMask i 7)
        | 3 => BitVec.ofNat 128 (blockMask i 7)
        | 4 => BitVec.ofNat 128 (blockMask i 7)
        | 5 => BitVec.ofNat 128 (blockMask i 7)
        | 6 => BitVec.ofNat 128 (blockMask i 7)
        | 7 => BitVec.ofNat 128 (blockMask i 7)
        | _ => 0) = BitVec.ofNat 128 (blockMask i 7) := by
      rcases hq with h | h | h | h | h | h | h | h <;> (rw [h]; rfl)
    rw [hchunk, BitVec.getLsbD_ofNat]
    simp only [hr, decide_true, Bool.true_and]
    rw [testBit_blockMask i 7 (k % 128) hr]
    have hdiv : 2 ^ i ∣ 128 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hpow : 128 = 2 ^ i * (2 * (128 / (2 * 2 ^ i))) := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hk_eq : k = k % 128 + 2 ^ i * (2 * ((128 / (2 * 2 ^ i)) * (k / 128))) := by
      have h1 := Nat.mod_add_div k 128
      calc k = k % 128 + 128 * (k / 128) := h1.symm
        _ = k % 128 + 2 ^ i * (2 * (128 / (2 * 2 ^ i))) * (k / 128) := by rw [← hpow]
        _ = k % 128 + 2 ^ i * (2 * ((128 / (2 * 2 ^ i)) * (k / 128))) := by ring
    conv_rhs => rw [hk_eq]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    have hmod : (k % 128 / 2 ^ i + 2 * ((128 / (2 * 2 ^ i)) * (k / 128))) % 2 = (k % 128 / 2 ^ i) % 2 := by omega
    rw [hmod]
  · have hi3 : i = 7 ∨ i = 8 ∨ i = 9 := by omega
    rcases hi3 with rfl | rfl | rfl
    · have hval : inputV1024 7 = ⟨0, BitVec.allOnes 128, 0, BitVec.allOnes 128,
          0, BitVec.allOnes 128, 0, BitVec.allOnes 128⟩ := rfl
      rw [hval, Nat.testBit_eq_decide_div_mod_eq]
      unfold V1024.getBit V1024.getChunk
      have hd : k / 2 ^ 7 = k / 128 := rfl
      rw [hd]
      rcases hq with h | h | h | h | h | h | h | h <;> rw [h] <;>
        simp only [BitVec.getLsbD_allOnes, hr, decide_true, bv0_lsb] <;> rfl
    · have hval : inputV1024 8 = ⟨0, 0, BitVec.allOnes 128, BitVec.allOnes 128,
          0, 0, BitVec.allOnes 128, BitVec.allOnes 128⟩ := rfl
      rw [hval, Nat.testBit_eq_decide_div_mod_eq]
      unfold V1024.getBit V1024.getChunk
      have hd : k / 2 ^ 8 = (k / 128) / 2 := by change k / 256 = (k / 128) / 2; omega
      rw [hd]
      rcases hq with h | h | h | h | h | h | h | h <;> rw [h] <;>
        simp only [BitVec.getLsbD_allOnes, hr, decide_true, bv0_lsb] <;> rfl
    · have hval : inputV1024 9 = ⟨0, 0, 0, 0, BitVec.allOnes 128, BitVec.allOnes 128,
          BitVec.allOnes 128, BitVec.allOnes 128⟩ := rfl
      rw [hval, Nat.testBit_eq_decide_div_mod_eq]
      unfold V1024.getBit V1024.getChunk
      have hd : k / 2 ^ 9 = (k / 128) / 4 := by change k / 512 = (k / 128) / 4; omega
      rw [hd]
      rcases hq with h | h | h | h | h | h | h | h <;> rw [h] <;>
        simp only [BitVec.getLsbD_allOnes, hr, decide_true, bv0_lsb] <;> rfl

private inductive VTree
  | empty
  | leaf (v : V1024)
  | node (l r : VTree)

private def VTree.get : ℕ → VTree → ℕ → V1024
  | _, VTree.empty, _ => V1024.zero
  | 0, VTree.leaf v, _ => v
  | 0, VTree.node _ _, _ => V1024.zero
  | _ + 1, VTree.leaf _, _ => V1024.zero
  | d + 1, VTree.node l r, i =>
    if i % 2 = 0 then VTree.get d l (i / 2) else VTree.get d r (i / 2)

private def vt0 : VTree := (VTree.node (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 226854911280625642308916404954512140970, BitVec.ofNat 128 226854911280625642308916404954512140970, BitVec.ofNat 128 226854911280625642308916404954512140970, BitVec.ofNat 128 226854911280625642308916404954512140970, BitVec.ofNat 128 226854911280625642308916404954512140970, BitVec.ofNat 128 226854911280625642308916404954512140970, BitVec.ofNat 128 226854911280625642308916404954512140970, BitVec.ofNat 128 226854911280625642308916404954512140970⟩) (VTree.leaf ⟨BitVec.ofNat 128 340282366841710300949110269838224261120, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366841710300949110269838224261120, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 170141264629721746494190476217290851328, BitVec.ofNat 128 170141264629721746494190476217290851328, BitVec.ofNat 128 170141264629721746494190476217290851328, BitVec.ofNat 128 170141264629721746494190476217290851328, BitVec.ofNat 128 170141264629721746494190476217290851328, BitVec.ofNat 128 170141264629721746494190476217290851328, BitVec.ofNat 128 170141264629721746494190476217290851328, BitVec.ofNat 128 170141264629721746494190476217290851328⟩) (VTree.leaf ⟨BitVec.ofNat 128 16843201, BitVec.ofNat 128 1334455866399121823448965851331428352, BitVec.ofNat 128 16843201, BitVec.ofNat 128 0, BitVec.ofNat 128 16843201, BitVec.ofNat 128 0, BitVec.ofNat 128 16843201, BitVec.ofNat 128 0⟩))) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 1730739210527073579114976310744405, BitVec.ofNat 128 1730739210527073579114976310744405, BitVec.ofNat 128 1730739210527073579114976310744405, BitVec.ofNat 128 1730739210527073579114976310744405, BitVec.ofNat 128 1730739210527073579114976310744405, BitVec.ofNat 128 1730739210527073579114976310744405, BitVec.ofNat 128 1730739210527073579114976310744405, BitVec.ofNat 128 1730739210527073579114976310744405⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 4294967295, BitVec.ofNat 128 340282366841710300949110269838224261120, BitVec.ofNat 128 4294967295, BitVec.ofNat 128 340282366841710300949110269838224261120⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 18446744073709551615, BitVec.ofNat 128 0, BitVec.ofNat 128 18446744073709551615, BitVec.ofNat 128 0, BitVec.ofNat 128 18446744073709551615, BitVec.ofNat 128 0, BitVec.ofNat 128 18446744073709551615⟩) VTree.empty))) (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 64053151420411946063694043751862251568, BitVec.ofNat 128 64053151420411946063694043751862251568, BitVec.ofNat 128 64053151420411946063694043751862251568, BitVec.ofNat 128 64053151420411946063694043751862251568, BitVec.ofNat 128 64053151420411946063694043751862251568, BitVec.ofNat 128 64053151420411946063694043751862251568, BitVec.ofNat 128 64053151420411946063694043751862251568, BitVec.ofNat 128 64053151420411946063694043751862251568⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366841710300949110269838224261120⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 172140217791084658075687085736728788992, BitVec.ofNat 128 172140217791084658075687085736728788992, BitVec.ofNat 128 172140217791084658075687085736728788992, BitVec.ofNat 128 172140217791084658075687085736728788992, BitVec.ofNat 128 172140217791084658075687085736728788992, BitVec.ofNat 128 172140217791084658075687085736728788992, BitVec.ofNat 128 172140217791084658075687085736728788992, BitVec.ofNat 128 172140217791084658075687085736728788992⟩) VTree.empty)) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 41539008703250289276066176233373704, BitVec.ofNat 128 41539008703250289276066176233373704, BitVec.ofNat 128 41539008703250289276066176233373704, BitVec.ofNat 128 41539008703250289276066176233373704, BitVec.ofNat 128 41539008703250289276066176233373704, BitVec.ofNat 128 41539008703250289276066176233373704, BitVec.ofNat 128 41539008703250289276066176233373704, BitVec.ofNat 128 41539008703250289276066176233373704⟩) (VTree.leaf ⟨BitVec.ofNat 128 6070947139163258880, BitVec.ofNat 128 26074519418450957694381588480, BitVec.ofNat 128 26074519424521904833544847360, BitVec.ofNat 128 26074519418450957695795091010, BitVec.ofNat 128 0, BitVec.ofNat 128 26074519418450957694381588480, BitVec.ofNat 128 26074519418450957694381588480, BitVec.ofNat 128 26074519418450957695795091010⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 79228162495817593524129366015, BitVec.ofNat 128 79228162495817593524129366015, BitVec.ofNat 128 79228162495817593524129366015, BitVec.ofNat 128 79228162495817593524129366015, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩) VTree.empty))))
private def vt1 : VTree := (VTree.node (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 272225893536750770770699685945414569164, BitVec.ofNat 128 272225893536750770770699685945414569164, BitVec.ofNat 128 272225893536750770770699685945414569164, BitVec.ofNat 128 272225893536750770770699685945414569164, BitVec.ofNat 128 272225893536750770770699685945414569164, BitVec.ofNat 128 272225893536750770770699685945414569164, BitVec.ofNat 128 272225893536750770770699685945414569164, BitVec.ofNat 128 272225893536750770770699685945414569164⟩) (VTree.leaf ⟨BitVec.ofNat 128 340282366841710300949110269838224261120, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366841710300949110269838224261120, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 170146781524363386764940511151850066945, BitVec.ofNat 128 170146781524363386764940511151850066945, BitVec.ofNat 128 170146781524363386764940511151850066945, BitVec.ofNat 128 170146781524363386764940511151850066945, BitVec.ofNat 128 170146781524363386764940511151850066945, BitVec.ofNat 128 170146781524363386764940511151850066945, BitVec.ofNat 128 170146781524363386764940511151850066945, BitVec.ofNat 128 170146781524363386764940511151850066945⟩) (VTree.leaf ⟨BitVec.ofNat 128 196942948789586634062503444992057409535, BitVec.ofNat 128 171476045053951100507314110989649696049, BitVec.ofNat 128 170146781563976164618100844930196559357, BitVec.ofNat 128 339845351823932687936598435427665313791, BitVec.ofNat 128 339845351784344279866223480589634240511, BitVec.ofNat 128 198936796494374052088430440706891387905, BitVec.ofNat 128 210245619065776889762383348652684465601, BitVec.ofNat 128 340282366907449076800147450487726921599⟩))) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 21351050473470648687898014583954083856, BitVec.ofNat 128 21351050473470648687898014583954083856, BitVec.ofNat 128 21351050473470648687898014583954083856, BitVec.ofNat 128 21351050473470648687898014583954083856, BitVec.ofNat 128 21351050473470648687898014583954083856, BitVec.ofNat 128 21351050473470648687898014583954083856, BitVec.ofNat 128 21351050473470648687898014583954083856, BitVec.ofNat 128 21351050473470648687898014583954083856⟩) (VTree.leaf ⟨BitVec.ofNat 128 4294967295, BitVec.ofNat 128 340282366920938463444927863358058659840, BitVec.ofNat 128 4294967295, BitVec.ofNat 128 0, BitVec.ofNat 128 4294967295, BitVec.ofNat 128 0, BitVec.ofNat 128 4294967295, BitVec.ofNat 128 0⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 340282366920938463444927863358058659840, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366920938463444927863358058659840, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366920938463444927863358058659840, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366920938463444927863358058659840, BitVec.ofNat 128 0⟩) VTree.empty))) (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 16013287855102986515923510937965562892, BitVec.ofNat 128 16013287855102986515923510937965562892, BitVec.ofNat 128 16013287855102986515923510937965562892, BitVec.ofNat 128 16013287855102986515923510937965562892, BitVec.ofNat 128 16013287855102986515923510937965562892, BitVec.ofNat 128 16013287855102986515923510937965562892, BitVec.ofNat 128 16013287855102986515923510937965562892, BitVec.ofNat 128 16013287855102986515923510937965562892⟩) (VTree.leaf ⟨BitVec.ofNat 128 4294967295, BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 4294967295, BitVec.ofNat 128 4294967295, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366841710300949110269838224261120⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 1334455866399121823521306848803226049, BitVec.ofNat 128 1334455866399121823521306848803226049, BitVec.ofNat 128 1334455866399121823521306848803226049, BitVec.ofNat 128 1334455866399121823521306848803226049, BitVec.ofNat 128 1334455866399121823521306848803226049, BitVec.ofNat 128 1334455866399121823521306848803226049, BitVec.ofNat 128 1334455866399121823521306848803226049, BitVec.ofNat 128 1334455866399121823521306848803226049⟩) VTree.empty)) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 162893102167253983916703652775944, BitVec.ofNat 128 162893102167253983916703652775944, BitVec.ofNat 128 162893102167253983916703652775944, BitVec.ofNat 128 162893102167253983916703652775944, BitVec.ofNat 128 162893102167253983916703652775944, BitVec.ofNat 128 162893102167253983916703652775944, BitVec.ofNat 128 162893102167253983916703652775944, BitVec.ofNat 128 162893102167253983916703652775944⟩) (VTree.leaf ⟨BitVec.ofNat 128 196942947825695570752563299564212191231, BitVec.ofNat 128 170146781550486777955575309890457556225, BitVec.ofNat 128 170146781563976164618100844930196559229, BitVec.ofNat 128 339845351823932687936598435427665313791, BitVec.ofNat 128 339845351784344279863196498690087845887, BitVec.ofNat 128 196942947845531027080870372258779042817, BitVec.ofNat 128 196942947859045010176856876939181937921, BitVec.ofNat 128 340282366907449076797696928979706697599⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 4294967295, BitVec.ofNat 128 0, BitVec.ofNat 128 4294967295, BitVec.ofNat 128 0, BitVec.ofNat 128 4294967295, BitVec.ofNat 128 0, BitVec.ofNat 128 4294967295⟩) VTree.empty))))
private def vt2 : VTree := (VTree.node (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 320265757102059730318470218759311257840, BitVec.ofNat 128 320265757102059730318470218759311257840, BitVec.ofNat 128 320265757102059730318470218759311257840, BitVec.ofNat 128 320265757102059730318470218759311257840, BitVec.ofNat 128 320265757102059730318470218759311257840, BitVec.ofNat 128 320265757102059730318470218759311257840, BitVec.ofNat 128 320265757102059730318470218759311257840, BitVec.ofNat 128 320265757102059730318470218759311257840⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366841710300949110269838224261120, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366841710300949110269838224261120⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 170145503653329896667904230746589549824, BitVec.ofNat 128 170145503653329896667904230746589549824, BitVec.ofNat 128 170145503653329896667904230746589549824, BitVec.ofNat 128 170145503653329896667904230746589549824, BitVec.ofNat 128 170145503653329896667904230746589549824, BitVec.ofNat 128 170145503653329896667904230746589549824, BitVec.ofNat 128 170145503653329896667904230746589549824, BitVec.ofNat 128 170145503653329896667904230746589549824⟩) (VTree.leaf ⟨BitVec.ofNat 128 21268135344214441720665788446867980288, BitVec.ofNat 128 0, BitVec.ofNat 128 21268135344214441720665788446867980288, BitVec.ofNat 128 268441608, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 268441608⟩))) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 5337762618367662171974503645988520964, BitVec.ofNat 128 5337762618367662171974503645988520964, BitVec.ofNat 128 5337762618367662171974503645988520964, BitVec.ofNat 128 5337762618367662171974503645988520964, BitVec.ofNat 128 5337762618367662171974503645988520964, BitVec.ofNat 128 5337762618367662171974503645988520964, BitVec.ofNat 128 5337762618367662171974503645988520964, BitVec.ofNat 128 5337762618367662171974503645988520964⟩) (VTree.leaf ⟨BitVec.ofNat 128 340282366841710300949110269838224261120, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366841710300949110269838224261120, BitVec.ofNat 128 4294967295, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 4294967295⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 340282366920938463444927863358058659840, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366920938463444927863358058659840, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366920938463444927863358058659840, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366920938463444927863358058659840⟩) VTree.empty))) (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 256212605681647784254776175007449006272, BitVec.ofNat 128 256212605681647784254776175007449006272, BitVec.ofNat 128 256212605681647784254776175007449006272, BitVec.ofNat 128 256212605681647784254776175007449006272, BitVec.ofNat 128 256212605681647784254776175007449006272, BitVec.ofNat 128 256212605681647784254776175007449006272, BitVec.ofNat 128 256212605681647784254776175007449006272, BitVec.ofNat 128 256212605681647784254776175007449006272⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593524129366015, BitVec.ofNat 128 340282366920938463444927863362353627135, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366841710300949110269838224261120⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 21268135349166315363329798935140112392, BitVec.ofNat 128 21268135349166315363329798935140112392, BitVec.ofNat 128 21268135349166315363329798935140112392, BitVec.ofNat 128 21268135349166315363329798935140112392, BitVec.ofNat 128 21268135349166315363329798935140112392, BitVec.ofNat 128 21268135349166315363329798935140112392, BitVec.ofNat 128 21268135349166315363329798935140112392, BitVec.ofNat 128 21268135349166315363329798935140112392⟩) VTree.empty)) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 170143779648513184874767057851898691584, BitVec.ofNat 128 170143779648513184874767057851898691584, BitVec.ofNat 128 170143779648513184874767057851898691584, BitVec.ofNat 128 170143779648513184874767057851898691584, BitVec.ofNat 128 170143779648513184874767057851898691584, BitVec.ofNat 128 170143779648513184874767057851898691584, BitVec.ofNat 128 170143779648513184874767057851898691584, BitVec.ofNat 128 170143779648513184874767057851898691584⟩) (VTree.leaf ⟨BitVec.ofNat 128 950737950392532980007042023424, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 0⟩) VTree.empty))))
private def vt3 : VTree := (VTree.node (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 338958311018522360492699998064329424640, BitVec.ofNat 128 338958311018522360492699998064329424640, BitVec.ofNat 128 338958311018522360492699998064329424640, BitVec.ofNat 128 338958311018522360492699998064329424640, BitVec.ofNat 128 338958311018522360492699998064329424640, BitVec.ofNat 128 338958311018522360492699998064329424640, BitVec.ofNat 128 338958311018522360492699998064329424640, BitVec.ofNat 128 338958311018522360492699998064329424640⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366841710300949110269838224261120, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366841710300949110269838224261120⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 207691874389750137937064019228098560, BitVec.ofNat 128 207691874389750137937064019228098560, BitVec.ofNat 128 207691874389750137937064019228098560, BitVec.ofNat 128 207691874389750137937064019228098560, BitVec.ofNat 128 207691874389750137937064019228098560, BitVec.ofNat 128 207691874389750137937064019228098560, BitVec.ofNat 128 207691874389750137937064019228098560, BitVec.ofNat 128 207691874389750137937064019228098560⟩) (VTree.leaf ⟨BitVec.ofNat 128 196943111048863463275866836570067697663, BitVec.ofNat 128 171476045053951100507314110989649696049, BitVec.ofNat 128 191414592389636947912039850221043963389, BitVec.ofNat 128 339845351823932687936598435427665313791, BitVec.ofNat 128 339845351784344279866223480589634240511, BitVec.ofNat 128 198936796494374052088430440706891387905, BitVec.ofNat 128 210245619065776889762383348652684465601, BitVec.ofNat 128 340282366907449076800147450487726923647⟩))) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 6734393815280441942081619886165, BitVec.ofNat 128 6734393815280441942081619886165, BitVec.ofNat 128 6734393815280441942081619886165, BitVec.ofNat 128 6734393815280441942081619886165, BitVec.ofNat 128 6734393815280441942081619886165, BitVec.ofNat 128 6734393815280441942081619886165, BitVec.ofNat 128 6734393815280441942081619886165, BitVec.ofNat 128 6734393815280441942081619886165⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 0⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593524129366015, BitVec.ofNat 128 79228162495817593524129366015, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593524129366015, BitVec.ofNat 128 79228162495817593524129366015⟩) VTree.empty))) (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 112986103672840786830899999354776474880, BitVec.ofNat 128 112986103672840786830899999354776474880, BitVec.ofNat 128 112986103672840786830899999354776474880, BitVec.ofNat 128 112986103672840786830899999354776474880, BitVec.ofNat 128 112986103672840786830899999354776474880, BitVec.ofNat 128 112986103672840786830899999354776474880, BitVec.ofNat 128 112986103672840786830899999354776474880, BitVec.ofNat 128 112986103672840786830899999354776474880⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366841710300949110269838224261120, BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 5317644686424706043272137372482937888, BitVec.ofNat 128 5317644686424706043272137372482937888, BitVec.ofNat 128 5317644686424706043272137372482937888, BitVec.ofNat 128 5317644686424706043272137372482937888, BitVec.ofNat 128 5317644686424706043272137372482937888, BitVec.ofNat 128 5317644686424706043272137372482937888, BitVec.ofNat 128 5317644686424706043272137372482937888, BitVec.ofNat 128 5317644686424706043272137372482937888⟩) VTree.empty)) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 170805797498130513439441449413188255744, BitVec.ofNat 128 170805797498130513439441449413188255744, BitVec.ofNat 128 170805797498130513439441449413188255744, BitVec.ofNat 128 170805797498130513439441449413188255744, BitVec.ofNat 128 170805797498130513439441449413188255744, BitVec.ofNat 128 170805797498130513439441449413188255744, BitVec.ofNat 128 170805797498130513439441449413188255744, BitVec.ofNat 128 170805797498130513439441449413188255744⟩) (VTree.leaf ⟨BitVec.ofNat 128 196942948776433521145096279571254214655, BitVec.ofNat 128 170146781550486777955575309890457556225, BitVec.ofNat 128 170146781563976164618100844930196559229, BitVec.ofNat 128 339845351823932687936598435427665313791, BitVec.ofNat 128 339845351784344279863196498690087845887, BitVec.ofNat 128 196942947845531027080870372258779042817, BitVec.ofNat 128 196942947859045010176856876939181937921, BitVec.ofNat 128 340282366907449076797696928979706697599⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 79228162495817593524129366015, BitVec.ofNat 128 79228162495817593524129366015, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩) VTree.empty))))
private def vt4 : VTree := (VTree.node (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 340277174703306882242637262502835978240, BitVec.ofNat 128 340277174703306882242637262502835978240, BitVec.ofNat 128 340277174703306882242637262502835978240, BitVec.ofNat 128 340277174703306882242637262502835978240, BitVec.ofNat 128 340277174703306882242637262502835978240, BitVec.ofNat 128 340277174703306882242637262502835978240, BitVec.ofNat 128 340277174703306882242637262502835978240, BitVec.ofNat 128 340277174703306882242637262502835978240⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366841710300949110269838224261120, BitVec.ofNat 128 340282366841710300949110269838224261120⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 196730063575217914323848425207786165504, BitVec.ofNat 128 196730063575217914323848425207786165504, BitVec.ofNat 128 196730063575217914323848425207786165504, BitVec.ofNat 128 196730063575217914323848425207786165504, BitVec.ofNat 128 196730063575217914323848425207786165504, BitVec.ofNat 128 196730063575217914323848425207786165504, BitVec.ofNat 128 196730063575217914323848425207786165504, BitVec.ofNat 128 196730063575217914323848425207786165504⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 288270096009265152, BitVec.ofNat 128 1238110634774573940832468992, BitVec.ofNat 128 288270096009265152, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 1238110634774573940832468992, BitVec.ofNat 128 0⟩))) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 5192376087906286159508272029171713, BitVec.ofNat 128 5192376087906286159508272029171713, BitVec.ofNat 128 5192376087906286159508272029171713, BitVec.ofNat 128 5192376087906286159508272029171713, BitVec.ofNat 128 5192376087906286159508272029171713, BitVec.ofNat 128 5192376087906286159508272029171713, BitVec.ofNat 128 5192376087906286159508272029171713, BitVec.ofNat 128 5192376087906286159508272029171713⟩) (VTree.leaf ⟨BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366920938463444927863358058659840, BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 0⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 18446744073709551615, BitVec.ofNat 128 0, BitVec.ofNat 128 18446744073709551615, BitVec.ofNat 128 0, BitVec.ofNat 128 18446744073709551615, BitVec.ofNat 128 0, BitVec.ofNat 128 18446744073709551615, BitVec.ofNat 128 0⟩) VTree.empty))) (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 4003321963775746628980877734491390723, BitVec.ofNat 128 4003321963775746628980877734491390723, BitVec.ofNat 128 4003321963775746628980877734491390723, BitVec.ofNat 128 4003321963775746628980877734491390723, BitVec.ofNat 128 4003321963775746628980877734491390723, BitVec.ofNat 128 4003321963775746628980877734491390723, BitVec.ofNat 128 4003321963775746628980877734491390723, BitVec.ofNat 128 4003321963775746628980877734491390723⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593524129366015, BitVec.ofNat 128 340282366920938463444927863362353627135, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 340282366841710300949110269842519228415⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 5379300993245612199561916449834140676, BitVec.ofNat 128 5379300993245612199561916449834140676, BitVec.ofNat 128 5379300993245612199561916449834140676, BitVec.ofNat 128 5379300993245612199561916449834140676, BitVec.ofNat 128 5379300993245612199561916449834140676, BitVec.ofNat 128 5379300993245612199561916449834140676, BitVec.ofNat 128 5379300993245612199561916449834140676, BitVec.ofNat 128 5379300993245612199561916449834140676⟩) VTree.empty)) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 180775007468838520060420522336136986624, BitVec.ofNat 128 180775007468838520060420522336136986624, BitVec.ofNat 128 180775007468838520060420522336136986624, BitVec.ofNat 128 180775007468838520060420522336136986624, BitVec.ofNat 128 180775007468838520060420522336136986624, BitVec.ofNat 128 180775007468838520060420522336136986624, BitVec.ofNat 128 180775007468838520060420522336136986624, BitVec.ofNat 128 180775007468838520060420522336136986624⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 206158430256, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 4294967295, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 4294967295, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩) VTree.empty))))
private def vt5 : VTree := (VTree.node (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 340282366841710300967557013907638845440⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 340282366920938463444927863358058659840, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 196937755449607664461785489227014264064, BitVec.ofNat 128 196937755449607664461785489227014264064, BitVec.ofNat 128 196937755449607664461785489227014264064, BitVec.ofNat 128 196937755449607664461785489227014264064, BitVec.ofNat 128 196937755449607664461785489227014264064, BitVec.ofNat 128 196937755449607664461785489227014264064, BitVec.ofNat 128 196937755449607664461785489227014264064, BitVec.ofNat 128 196937755449607664461785489227014264064⟩) (VTree.leaf ⟨BitVec.ofNat 128 196943111048863463275866836570067697663, BitVec.ofNat 128 171476045053951100507314146174021784881, BitVec.ofNat 128 191414592389636947912039850221043963389, BitVec.ofNat 128 339845351823932687936886701125628067839, BitVec.ofNat 128 339845351784344279866223480589634240511, BitVec.ofNat 128 198936796494374052088430440706891387905, BitVec.ofNat 128 210245619065777040878110800481331303873, BitVec.ofNat 128 340282366907449076800147450487726923647⟩))) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 1334420292954144636245636323540533248, BitVec.ofNat 128 1334420292954144636245636323540533248, BitVec.ofNat 128 1334420292954144636245636323540533248, BitVec.ofNat 128 1334420292954144636245636323540533248, BitVec.ofNat 128 1334420292954144636245636323540533248, BitVec.ofNat 128 1334420292954144636245636323540533248, BitVec.ofNat 128 1334420292954144636245636323540533248, BitVec.ofNat 128 1334420292954144636245636323540533248⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 4294967295, BitVec.ofNat 128 0, BitVec.ofNat 128 4294967295, BitVec.ofNat 128 0, BitVec.ofNat 128 18446744073709551615, BitVec.ofNat 128 0, BitVec.ofNat 128 4294967295⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩) VTree.empty))) (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 20203181445841325826244859658495, BitVec.ofNat 128 20203181445841325826244859658495, BitVec.ofNat 128 20203181445841325826244859658495, BitVec.ofNat 128 20203181445841325826244859658495, BitVec.ofNat 128 20203181445841325826244859658495, BitVec.ofNat 128 20203181445841325826244859658495, BitVec.ofNat 128 20203181445841325826244859658495, BitVec.ofNat 128 20203181445841325826244859658495⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593524129366015, BitVec.ofNat 128 340282366920938463444927863362353627135, BitVec.ofNat 128 340282366841710300949110269838224261120, BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 340282366841710300949110269842519228415⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 21517203972982448798247665799336562704, BitVec.ofNat 128 21517203972982448798247665799336562704, BitVec.ofNat 128 21517203972982448798247665799336562704, BitVec.ofNat 128 21517203972982448798247665799336562704, BitVec.ofNat 128 21517203972982448798247665799336562704, BitVec.ofNat 128 21517203972982448798247665799336562704, BitVec.ofNat 128 21517203972982448798247665799336562704, BitVec.ofNat 128 21517203972982448798247665799336562704⟩) VTree.empty)) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 15211807206280527680937306095808, BitVec.ofNat 128 15211807206280527680937306095808, BitVec.ofNat 128 15211807206280527680937306095808, BitVec.ofNat 128 15211807206280527680937306095808, BitVec.ofNat 128 15211807206280527680937306095808, BitVec.ofNat 128 15211807206280527680937306095808, BitVec.ofNat 128 15211807206280527680937306095808, BitVec.ofNat 128 15211807206280527680937306095808⟩) (VTree.leaf ⟨BitVec.ofNat 128 196942948776433521145096279571254214655, BitVec.ofNat 128 170146781550486777955575310096615986481, BitVec.ofNat 128 170146781563976164618100844930196559229, BitVec.ofNat 128 339845351823932687936598435427665313791, BitVec.ofNat 128 339845351784344279863196498690087845887, BitVec.ofNat 128 196942947845531027080870372258779042817, BitVec.ofNat 128 196942947859045010176856876939181937921, BitVec.ofNat 128 340282366907449076797696928979706697599⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 4294967295, BitVec.ofNat 128 0, BitVec.ofNat 128 4294967295, BitVec.ofNat 128 0⟩) VTree.empty))))
private def vt6 : VTree := (VTree.node (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 340282366920938463444927863358058659840, BitVec.ofNat 128 340282366920938463444927863358058659840, BitVec.ofNat 128 340282366920938463444927863358058659840, BitVec.ofNat 128 340282366920938463444927863358058659840, BitVec.ofNat 128 340282366920938463444927863358058659840, BitVec.ofNat 128 340282366920938463444927863358058659840, BitVec.ofNat 128 340282366920938463444927863358058659840, BitVec.ofNat 128 340282366920938463444927863358058659840⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 4294967295, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 339837553475045374992658174356667127040, BitVec.ofNat 128 339837553475045374992658174356667127040, BitVec.ofNat 128 339837553475045374992658174356667127040, BitVec.ofNat 128 339837553475045374992658174356667127040, BitVec.ofNat 128 339837553475045374992658174356667127040, BitVec.ofNat 128 339837553475045374992658174356667127040, BitVec.ofNat 128 339837553475045374992658174356667127040, BitVec.ofNat 128 339837553475045374992658174356667127040⟩) (VTree.leaf ⟨BitVec.ofNat 128 1252466112373663598414659584, BitVec.ofNat 128 0, BitVec.ofNat 128 1252466112373663598414659584, BitVec.ofNat 128 0, BitVec.ofNat 128 5379300993245612199270303958667624448, BitVec.ofNat 128 0, BitVec.ofNat 128 1252466112373663598414659584, BitVec.ofNat 128 0⟩))) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 21267972456064148109345882231487336448, BitVec.ofNat 128 21267972456064148109345882231487336448, BitVec.ofNat 128 21267972456064148109345882231487336448, BitVec.ofNat 128 21267972456064148109345882231487336448, BitVec.ofNat 128 21267972456064148109345882231487336448, BitVec.ofNat 128 21267972456064148109345882231487336448, BitVec.ofNat 128 21267972456064148109345882231487336448, BitVec.ofNat 128 21267972456064148109345882231487336448⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 79228162495817593519834398720⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 340282366841710300967557013907638845440⟩) VTree.empty))) (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 225968759336048150075525652920171233280, BitVec.ofNat 128 225968759336048150075525652920171233280, BitVec.ofNat 128 225968759336048150075525652920171233280, BitVec.ofNat 128 225968759336048150075525652920171233280, BitVec.ofNat 128 225968759336048150075525652920171233280, BitVec.ofNat 128 225968759336048150075525652920171233280, BitVec.ofNat 128 225968759336048150075525652920171233280, BitVec.ofNat 128 225968759336048150075525652920171233280⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593524129366015, BitVec.ofNat 128 79228162495817593524129366015, BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 340282366920938463463374607431768211455⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 88071739334973545992211997353675194368, BitVec.ofNat 128 88071739334973545992211997353675194368, BitVec.ofNat 128 88071739334973545992211997353675194368, BitVec.ofNat 128 88071739334973545992211997353675194368, BitVec.ofNat 128 88071739334973545992211997353675194368, BitVec.ofNat 128 88071739334973545992211997353675194368, BitVec.ofNat 128 88071739334973545992211997353675194368, BitVec.ofNat 128 88071739334973545992211997353675194368⟩) VTree.empty)) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 324518553733984590526662530043904, BitVec.ofNat 128 324518553733984590526662530043904, BitVec.ofNat 128 324518553733984590526662530043904, BitVec.ofNat 128 324518553733984590526662530043904, BitVec.ofNat 128 324518553733984590526662530043904, BitVec.ofNat 128 324518553733984590526662530043904, BitVec.ofNat 128 324518553733984590526662530043904, BitVec.ofNat 128 324518553733984590526662530043904⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 6734393813712468695451235778560, BitVec.ofNat 128 6734393813712468695816307998720, BitVec.ofNat 128 6734393813712468695816307998720⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 4294967295, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 4294967295⟩) VTree.empty))))
private def vt7 : VTree := (VTree.node (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366920938463463374607431768211455⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 167886774023528230683379681244239221, BitVec.ofNat 128 167886774023528230683379681244239221, BitVec.ofNat 128 167886774023528230683379681244239221, BitVec.ofNat 128 167886774023528230683379681244239221, BitVec.ofNat 128 167886774023528230683379681244239221, BitVec.ofNat 128 167886774023528230683379681244239221, BitVec.ofNat 128 167886774023528230683379681244239221, BitVec.ofNat 128 167886774023528230683379681244239221⟩) (VTree.leaf ⟨BitVec.ofNat 128 196943111048868298979145295086766522367, BitVec.ofNat 128 171476045053951100507314146174021784881, BitVec.ofNat 128 191414592389636947912039850221043963389, BitVec.ofNat 128 339845351823932687936886701125628067839, BitVec.ofNat 128 339866120973030866399645334694784925695, BitVec.ofNat 128 198936796494374052088430440706891387905, BitVec.ofNat 128 210245619065781876581389258998030128577, BitVec.ofNat 128 340282366907449076800147450487726923647⟩))) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 5316993114016037027336470557871834112, BitVec.ofNat 128 5316993114016037027336470557871834112, BitVec.ofNat 128 5316993114016037027336470557871834112, BitVec.ofNat 128 5316993114016037027336470557871834112, BitVec.ofNat 128 5316993114016037027336470557871834112, BitVec.ofNat 128 5316993114016037027336470557871834112, BitVec.ofNat 128 5316993114016037027336470557871834112, BitVec.ofNat 128 5316993114016037027336470557871834112⟩) (VTree.leaf ⟨BitVec.ofNat 128 340282366841710300949110269838224261120, BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 4294967295, BitVec.ofNat 128 0, BitVec.ofNat 128 4294967295, BitVec.ofNat 128 0, BitVec.ofNat 128 4294967295, BitVec.ofNat 128 0, BitVec.ofNat 128 4294967295, BitVec.ofNat 128 0⟩) VTree.empty))) (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 1334440654591915542993625911497130241, BitVec.ofNat 128 1334440654591915542993625911497130241, BitVec.ofNat 128 1334440654591915542993625911497130241, BitVec.ofNat 128 1334440654591915542993625911497130241, BitVec.ofNat 128 1334440654591915542993625911497130241, BitVec.ofNat 128 1334440654591915542993625911497130241, BitVec.ofNat 128 1334440654591915542993625911497130241, BitVec.ofNat 128 1334440654591915542993625911497130241⟩) (VTree.leaf ⟨BitVec.ofNat 128 79228162495817593524129366015, BitVec.ofNat 128 79228162514264337593543950335, BitVec.ofNat 128 79228162495817593524129366015, BitVec.ofNat 128 79228162495817593524129366015, BitVec.ofNat 128 0, BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 3169126501308443266861938769960, BitVec.ofNat 128 3169126501308443266861938769960, BitVec.ofNat 128 3169126501308443266861938769960, BitVec.ofNat 128 3169126501308443266861938769960, BitVec.ofNat 128 3169126501308443266861938769960, BitVec.ofNat 128 3169126501308443266861938769960, BitVec.ofNat 128 3169126501308443266861938769960, BitVec.ofNat 128 3169126501308443266861938769960⟩) VTree.empty)) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 81129638433496147631665632510976, BitVec.ofNat 128 81129638433496147631665632510976, BitVec.ofNat 128 81129638433496147631665632510976, BitVec.ofNat 128 81129638433496147631665632510976, BitVec.ofNat 128 81129638433496147631665632510976, BitVec.ofNat 128 81129638433496147631665632510976, BitVec.ofNat 128 81129638433496147631665632510976, BitVec.ofNat 128 81129638433496147631665632510976⟩) (VTree.leaf ⟨BitVec.ofNat 128 196942948776433521145096279571254214655, BitVec.ofNat 128 170146781550486777955575310096615986481, BitVec.ofNat 128 170146781563976164618100844930196559229, BitVec.ofNat 128 339845351823932687936598435427665313791, BitVec.ofNat 128 339845351784344279863196498690087845887, BitVec.ofNat 128 196942954500696678279074730116470871041, BitVec.ofNat 128 196942954514210661375061235157651019009, BitVec.ofNat 128 340282366907449076797696929340483950463⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 0⟩) VTree.empty))))
private def vt8 : VTree := (VTree.node (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 340282366920938463463374607431768211455⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 170185318657216435164043124028132065288, BitVec.ofNat 128 170185318657216435164043124028132065288, BitVec.ofNat 128 170185318657216435164043124028132065288, BitVec.ofNat 128 170185318657216435164043124028132065288, BitVec.ofNat 128 170185318657216435164043124028132065288, BitVec.ofNat 128 170185318657216435164043124028132065288, BitVec.ofNat 128 170185318657216435164043124028132065288, BitVec.ofNat 128 170185318657216435164043124028132065288⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 271585296, BitVec.ofNat 128 0, BitVec.ofNat 128 271585296, BitVec.ofNat 128 0, BitVec.ofNat 128 1166449964666064912, BitVec.ofNat 128 0, BitVec.ofNat 128 271585296⟩))) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 332312069626002314208529409866989632, BitVec.ofNat 128 332312069626002314208529409866989632, BitVec.ofNat 128 332312069626002314208529409866989632, BitVec.ofNat 128 332312069626002314208529409866989632, BitVec.ofNat 128 332312069626002314208529409866989632, BitVec.ofNat 128 332312069626002314208529409866989632, BitVec.ofNat 128 332312069626002314208529409866989632, BitVec.ofNat 128 332312069626002314208529409866989632⟩) (VTree.leaf ⟨BitVec.ofNat 128 340282366841710300949110269838224261120, BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 79228162495817593519834398720⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593519834398720⟩) VTree.empty))) (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 85404201893882594751592058335816335424, BitVec.ofNat 128 85404201893882594751592058335816335424, BitVec.ofNat 128 85404201893882594751592058335816335424, BitVec.ofNat 128 85404201893882594751592058335816335424, BitVec.ofNat 128 85404201893882594751592058335816335424, BitVec.ofNat 128 85404201893882594751592058335816335424, BitVec.ofNat 128 85404201893882594751592058335816335424, BitVec.ofNat 128 85404201893882594751592058335816335424⟩) (VTree.leaf ⟨BitVec.ofNat 128 340282366841710300949110269838224261120, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366841710300949110269838224261120, BitVec.ofNat 128 340282366841710300949110269838224261120, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366841710300949110269838224261120⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 88071742504100047300655264215613964328, BitVec.ofNat 128 88071742504100047300655264215613964328, BitVec.ofNat 128 88071742504100047300655264215613964328, BitVec.ofNat 128 88071742504100047300655264215613964328, BitVec.ofNat 128 88071742504100047300655264215613964328, BitVec.ofNat 128 88071742504100047300655264215613964328, BitVec.ofNat 128 88071742504100047300655264215613964328, BitVec.ofNat 128 88071742504100047300655264215613964328⟩) VTree.empty)) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 2535301201046754613489551015968, BitVec.ofNat 128 2535301201046754613489551015968, BitVec.ofNat 128 2535301201046754613489551015968, BitVec.ofNat 128 2535301201046754613489551015968, BitVec.ofNat 128 2535301201046754613489551015968, BitVec.ofNat 128 2535301201046754613489551015968, BitVec.ofNat 128 2535301201046754613489551015968, BitVec.ofNat 128 2535301201046754613489551015968⟩) (VTree.leaf ⟨BitVec.ofNat 128 52767194174539334220435685376, BitVec.ofNat 128 52767194174539334220435685376, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩) VTree.empty))))
private def vt9 : VTree := (VTree.node (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 340282366920938463463374607431768211455⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 339837562744740391319854729927838029173, BitVec.ofNat 128 339837562744740391319854729927838029173, BitVec.ofNat 128 339837562744740391319854729927838029173, BitVec.ofNat 128 339837562744740391319854729927838029173, BitVec.ofNat 128 339837562744740391319854729927838029173, BitVec.ofNat 128 339837562744740391319854729927838029173, BitVec.ofNat 128 339837562744740391319854729927838029173, BitVec.ofNat 128 339837562744740391319854729927838029173⟩) (VTree.leaf ⟨BitVec.ofNat 128 196943111048868298979145295086766522367, BitVec.ofNat 128 171476045053951100507314146174022833457, BitVec.ofNat 128 191414592389636947912039850221043963389, BitVec.ofNat 128 339845351823932687936886701125628067839, BitVec.ofNat 128 339866120973030866399645334694784925695, BitVec.ofNat 128 198936796494374052088434944306790339601, BitVec.ofNat 128 210245619065781876581389258998030128577, BitVec.ofNat 128 340282366907449076800147450487727972223⟩))) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 85402898749065256719720724706594127872, BitVec.ofNat 128 85402898749065256719720724706594127872, BitVec.ofNat 128 85402898749065256719720724706594127872, BitVec.ofNat 128 85402898749065256719720724706594127872, BitVec.ofNat 128 85402898749065256719720724706594127872, BitVec.ofNat 128 85402898749065256719720724706594127872, BitVec.ofNat 128 85402898749065256719720724706594127872, BitVec.ofNat 128 85402898749065256719720724706594127872⟩) (VTree.leaf ⟨BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 340282366841710300967557013911933812735, BitVec.ofNat 128 340282366920938463444927863362353627135, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 340282366841710300967557013911933812735, BitVec.ofNat 128 340282366920938463444927863362353627135, BitVec.ofNat 128 340282366920938463463374607431768211455⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593524129366015, BitVec.ofNat 128 79228162495817593524129366015, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩) VTree.empty))) (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 1724004816711793137172894690858240, BitVec.ofNat 128 1724004816711793137172894690858240, BitVec.ofNat 128 1724004816711793137172894690858240, BitVec.ofNat 128 1724004816711793137172894690858240, BitVec.ofNat 128 1724004816711793137172894690858240, BitVec.ofNat 128 1724004816711793137172894690858240, BitVec.ofNat 128 1724004816711793137172894690858240, BitVec.ofNat 128 1724004816711793137172894690858240⟩) (VTree.leaf ⟨BitVec.ofNat 128 79228162495817593524129366015, BitVec.ofNat 128 79228162514264337593543950335, BitVec.ofNat 128 79228162495817593524129366015, BitVec.ofNat 128 79228162495817593524129366015, BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 340282366920938463463374607431768211455⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 337291558294304442635497842742965304767, BitVec.ofNat 128 337291558294304442635497842742965304767, BitVec.ofNat 128 337291558294304442635497842742965304767, BitVec.ofNat 128 337291558294304442635497842742965304767, BitVec.ofNat 128 337291558294304442635497842742965304767, BitVec.ofNat 128 337291558294304442635497842742965304767, BitVec.ofNat 128 337291558294304442635497842742965304767, BitVec.ofNat 128 337291558294304442635497842742965304767⟩) VTree.empty)) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 166153499511800110349651215382478848, BitVec.ofNat 128 166153499511800110349651215382478848, BitVec.ofNat 128 166153499511800110349651215382478848, BitVec.ofNat 128 166153499511800110349651215382478848, BitVec.ofNat 128 166153499511800110349651215382478848, BitVec.ofNat 128 166153499511800110349651215382478848, BitVec.ofNat 128 166153499511800110349651215382478848, BitVec.ofNat 128 166153499511800110349651215382478848⟩) (VTree.leaf ⟨BitVec.ofNat 128 196942948789586634062503444992057409535, BitVec.ofNat 128 170146781563639890872982475518132213041, BitVec.ofNat 128 170146781563976164618100844930196559229, BitVec.ofNat 128 339845351823932687936598435427665313791, BitVec.ofNat 128 339845351784344279863196498690087845887, BitVec.ofNat 128 196942954500696678279074730116470871041, BitVec.ofNat 128 196942954514210661375061235157651019009, BitVec.ofNat 128 340282366907449076797696929340483950463⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593519834398720⟩) VTree.empty))))
private def vt10 : VTree := (VTree.node (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 113427455640312821154458202477256070485, BitVec.ofNat 128 113427455640312821154458202477256070485, BitVec.ofNat 128 113427455640312821154458202477256070485, BitVec.ofNat 128 113427455640312821154458202477256070485, BitVec.ofNat 128 113427455640312821154458202477256070485, BitVec.ofNat 128 113427455640312821154458202477256070485, BitVec.ofNat 128 113427455640312821154458202477256070485, BitVec.ofNat 128 113427455640312821154458202477256070485⟩) (VTree.leaf ⟨BitVec.ofNat 128 340282366841710300949110269838224261120, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 339840159526995563458267596600466134397, BitVec.ofNat 128 339840159526995563458267596600466134397, BitVec.ofNat 128 339840159526995563458267596600466134397, BitVec.ofNat 128 339840159526995563458267596600466134397, BitVec.ofNat 128 339840159526995563458267596600466134397, BitVec.ofNat 128 339840159526995563458267596600466134397, BitVec.ofNat 128 339840159526995563458267596600466134397, BitVec.ofNat 128 339840159526995563458267596600466134397⟩) (VTree.leaf ⟨BitVec.ofNat 128 85402898729180844834069603623012139008, BitVec.ofNat 128 4629700416936869888, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 4629700416936869888, BitVec.ofNat 128 19884411881021420665567182848, BitVec.ofNat 128 4629700416936869888, BitVec.ofNat 128 19884411881021420665567182848⟩))) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 2658496557008018513668235278935917056, BitVec.ofNat 128 2658496557008018513668235278935917056, BitVec.ofNat 128 2658496557008018513668235278935917056, BitVec.ofNat 128 2658496557008018513668235278935917056, BitVec.ofNat 128 2658496557008018513668235278935917056, BitVec.ofNat 128 2658496557008018513668235278935917056, BitVec.ofNat 128 2658496557008018513668235278935917056, BitVec.ofNat 128 2658496557008018513668235278935917056⟩) (VTree.leaf ⟨BitVec.ofNat 128 337291558294304442635497842742965304767, BitVec.ofNat 128 337291558215772632037102862084463394239, BitVec.ofNat 128 337291558294304442617213230734037220799, BitVec.ofNat 128 337291558294304442635497842742965304767, BitVec.ofNat 128 337291558294304442635497842742965304767, BitVec.ofNat 128 337291558215772632037102862084463394239, BitVec.ofNat 128 337291558294304442617213230734037220799, BitVec.ofNat 128 337291558294304442635497842742965304767⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩) VTree.empty))) (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 3461478421054147158229952621488810, BitVec.ofNat 128 3461478421054147158229952621488810, BitVec.ofNat 128 3461478421054147158229952621488810, BitVec.ofNat 128 3461478421054147158229952621488810, BitVec.ofNat 128 3461478421054147158229952621488810, BitVec.ofNat 128 3461478421054147158229952621488810, BitVec.ofNat 128 3461478421054147158229952621488810, BitVec.ofNat 128 3461478421054147158229952621488810⟩) (VTree.leaf ⟨BitVec.ofNat 128 340282366920938463444927863362353627135, BitVec.ofNat 128 79228162514264337593543950335, BitVec.ofNat 128 79228162495817593524129366015, BitVec.ofNat 128 340282366920938463444927863362353627135, BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 340282366920938463463374607431768211455⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 79228162495817593524129366015, BitVec.ofNat 128 79228162495817593524129366015, BitVec.ofNat 128 79228162495817593524129366015, BitVec.ofNat 128 79228162495817593524129366015, BitVec.ofNat 128 79228162495817593524129366015, BitVec.ofNat 128 79228162495817593524129366015, BitVec.ofNat 128 79228162495817593524129366015, BitVec.ofNat 128 79228162495817593524129366015⟩) VTree.empty)) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 633825300261688653372387753992, BitVec.ofNat 128 633825300261688653372387753992, BitVec.ofNat 128 633825300261688653372387753992, BitVec.ofNat 128 633825300261688653372387753992, BitVec.ofNat 128 633825300261688653372387753992, BitVec.ofNat 128 633825300261688653372387753992, BitVec.ofNat 128 633825300261688653372387753992, BitVec.ofNat 128 633825300261688653372387753992⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 9944510927187476480, BitVec.ofNat 128 0, BitVec.ofNat 128 183443848012035460125926946238533468160, BitVec.ofNat 128 183443848012035460115982435311345991680⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 0⟩) VTree.empty))))
private def vt11 : VTree := (VTree.node (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 68056473384187692692674921486353642291, BitVec.ofNat 128 68056473384187692692674921486353642291, BitVec.ofNat 128 68056473384187692692674921486353642291, BitVec.ofNat 128 68056473384187692692674921486353642291, BitVec.ofNat 128 68056473384187692692674921486353642291, BitVec.ofNat 128 68056473384187692692674921486353642291, BitVec.ofNat 128 68056473384187692692674921486353642291, BitVec.ofNat 128 68056473384187692692674921486353642291⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366841710300949110269838224261120, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 85404242617158136565088037511729529410, BitVec.ofNat 128 85404242617158136565088037511729529410, BitVec.ofNat 128 85404242617158136565088037511729529410, BitVec.ofNat 128 85404242617158136565088037511729529410, BitVec.ofNat 128 85404242617158136565088037511729529410, BitVec.ofNat 128 85404242617158136565088037511729529410, BitVec.ofNat 128 85404242617158136565088037511729529410, BitVec.ofNat 128 85404242617158136565088037511729529410⟩) (VTree.leaf ⟨BitVec.ofNat 128 282346009778049143813214898709778661375, BitVec.ofNat 128 171476045053951100511943846590959703345, BitVec.ofNat 128 191414592389636947912039850221043963389, BitVec.ofNat 128 339845351823932687936886701125628067839, BitVec.ofNat 128 339866120973030866404275035111721795583, BitVec.ofNat 128 198936796494374052088434944306790339601, BitVec.ofNat 128 210245619065781876586018959414966998465, BitVec.ofNat 128 340282366907449076800147450487727972223⟩))) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 40723275541813495979175913193986, BitVec.ofNat 128 40723275541813495979175913193986, BitVec.ofNat 128 40723275541813495979175913193986, BitVec.ofNat 128 40723275541813495979175913193986, BitVec.ofNat 128 40723275541813495979175913193986, BitVec.ofNat 128 40723275541813495979175913193986, BitVec.ofNat 128 40723275541813495979175913193986, BitVec.ofNat 128 40723275541813495979175913193986⟩) (VTree.leaf ⟨BitVec.ofNat 128 170146781524363386764940511153997479935, BitVec.ofNat 128 170146781524363386764940511151850066945, BitVec.ofNat 128 170146781563976164612029919779123958785, BitVec.ofNat 128 170146781524363386764940511153997479935, BitVec.ofNat 128 170146781524363386764940511153997479935, BitVec.ofNat 128 170146781524363386764940511151850066945, BitVec.ofNat 128 170146781524363386764940511151850066945, BitVec.ofNat 128 340282366881325685607062130239291331585⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 340282366841710300967557013907638845440⟩) VTree.empty))) (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 225972207345681573661799998709552949760, BitVec.ofNat 128 225972207345681573661799998709552949760, BitVec.ofNat 128 225972207345681573661799998709552949760, BitVec.ofNat 128 225972207345681573661799998709552949760, BitVec.ofNat 128 225972207345681573661799998709552949760, BitVec.ofNat 128 225972207345681573661799998709552949760, BitVec.ofNat 128 225972207345681573661799998709552949760, BitVec.ofNat 128 225972207345681573661799998709552949760⟩) (VTree.leaf ⟨BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593519834398720⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 18446744073709551615, BitVec.ofNat 128 18446744073709551615, BitVec.ofNat 128 18446744073709551615, BitVec.ofNat 128 18446744073709551615, BitVec.ofNat 128 18446744073709551615, BitVec.ofNat 128 18446744073709551615, BitVec.ofNat 128 18446744073709551615, BitVec.ofNat 128 18446744073709551615⟩) VTree.empty)) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 41538374877950027587412803845619712, BitVec.ofNat 128 41538374877950027587412803845619712, BitVec.ofNat 128 41538374877950027587412803845619712, BitVec.ofNat 128 41538374877950027587412803845619712, BitVec.ofNat 128 41538374877950027587412803845619712, BitVec.ofNat 128 41538374877950027587412803845619712, BitVec.ofNat 128 41538374877950027587412803845619712, BitVec.ofNat 128 41538374877950027587412803845619712⟩) (VTree.leaf ⟨BitVec.ofNat 128 196942948789586634062503444992057409535, BitVec.ofNat 128 170146781563639890872982475518132213041, BitVec.ofNat 128 170146781563976164618100844930196559229, BitVec.ofNat 128 339845351823932687936598435427665313791, BitVec.ofNat 128 339845351784344279863917637580420546559, BitVec.ofNat 128 196942954500696678279074730116470871041, BitVec.ofNat 128 210245619065776889760077505643445605633, BitVec.ofNat 128 340282366907449076797696929340483950463⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 0, BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩) VTree.empty))))
private def vt12 : VTree := (VTree.node (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 20016609818878733144904388672456953615, BitVec.ofNat 128 20016609818878733144904388672456953615, BitVec.ofNat 128 20016609818878733144904388672456953615, BitVec.ofNat 128 20016609818878733144904388672456953615, BitVec.ofNat 128 20016609818878733144904388672456953615, BitVec.ofNat 128 20016609818878733144904388672456953615, BitVec.ofNat 128 20016609818878733144904388672456953615, BitVec.ofNat 128 20016609818878733144904388672456953615⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366841710300949110269838224261120⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 111989208187238321701770390301088699970, BitVec.ofNat 128 111989208187238321701770390301088699970, BitVec.ofNat 128 111989208187238321701770390301088699970, BitVec.ofNat 128 111989208187238321701770390301088699970, BitVec.ofNat 128 111989208187238321701770390301088699970, BitVec.ofNat 128 111989208187238321701770390301088699970, BitVec.ofNat 128 111989208187238321701770390301088699970, BitVec.ofNat 128 111989208187238321701770390301088699970⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 20505800490173103009748221952, BitVec.ofNat 128 0, BitVec.ofNat 128 20505800490173103009748221952⟩))) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 2668840585908289272491272647081066496, BitVec.ofNat 128 2668840585908289272491272647081066496, BitVec.ofNat 128 2668840585908289272491272647081066496, BitVec.ofNat 128 2668840585908289272491272647081066496, BitVec.ofNat 128 2668840585908289272491272647081066496, BitVec.ofNat 128 2668840585908289272491272647081066496, BitVec.ofNat 128 2668840585908289272491272647081066496, BitVec.ofNat 128 2668840585908289272491272647081066496⟩) (VTree.leaf ⟨BitVec.ofNat 128 196937755449607664451109472114355787008, BitVec.ofNat 128 45853144361080523687830541568, BitVec.ofNat 128 45853144350404506575172064512, BitVec.ofNat 128 196937755449607664451109472114355787008, BitVec.ofNat 128 196937755403754520111380982651842199552, BitVec.ofNat 128 196937755403754520111380982651842199552, BitVec.ofNat 128 196937755449607664461785489227014264064, BitVec.ofNat 128 196937755449607664461785489227014264064⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩) VTree.empty))) (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 882703934944068647116406244959191210, BitVec.ofNat 128 882703934944068647116406244959191210, BitVec.ofNat 128 882703934944068647116406244959191210, BitVec.ofNat 128 882703934944068647116406244959191210, BitVec.ofNat 128 882703934944068647116406244959191210, BitVec.ofNat 128 882703934944068647116406244959191210, BitVec.ofNat 128 882703934944068647116406244959191210, BitVec.ofNat 128 882703934944068647116406244959191210⟩) (VTree.leaf ⟨BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 79228162514264337589248983040, BitVec.ofNat 128 79228162495817593524129366015, BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 79228162495817593524129366015⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 0⟩) VTree.empty)) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 170141183500083312998042844551658340352, BitVec.ofNat 128 170141183500083312998042844551658340352, BitVec.ofNat 128 170141183500083312998042844551658340352, BitVec.ofNat 128 170141183500083312998042844551658340352, BitVec.ofNat 128 170141183500083312998042844551658340352, BitVec.ofNat 128 170141183500083312998042844551658340352, BitVec.ofNat 128 170141183500083312998042844551658340352, BitVec.ofNat 128 170141183500083312998042844551658340352⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 2450521147242971136, BitVec.ofNat 128 0, BitVec.ofNat 128 2450521147242971136, BitVec.ofNat 128 2450521147242971136⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 0, BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 0⟩) VTree.empty))))
private def vt13 : VTree := (VTree.node (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 1324055902416102970674609367438786815, BitVec.ofNat 128 1324055902416102970674609367438786815, BitVec.ofNat 128 1324055902416102970674609367438786815, BitVec.ofNat 128 1324055902416102970674609367438786815, BitVec.ofNat 128 1324055902416102970674609367438786815, BitVec.ofNat 128 1324055902416102970674609367438786815, BitVec.ofNat 128 1324055902416102970674609367438786815, BitVec.ofNat 128 1324055902416102970674609367438786815⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 4294967295, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 4294967295⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 226633373334095350516924257781701148672, BitVec.ofNat 128 226633373334095350516924257781701148672, BitVec.ofNat 128 226633373334095350516924257781701148672, BitVec.ofNat 128 226633373334095350516924257781701148672, BitVec.ofNat 128 226633373334095350516924257781701148672, BitVec.ofNat 128 226633373334095350516924257781701148672, BitVec.ofNat 128 226633373334095350516924257781701148672, BitVec.ofNat 128 226633373334095350516924257781701148672⟩) (VTree.leaf ⟨BitVec.ofNat 128 282346009778049143813214898709778661375, BitVec.ofNat 128 171476045053951100511943846590959703345, BitVec.ofNat 128 191414592389636947912039850221043963389, BitVec.ofNat 128 339845351823932687936886701125628067839, BitVec.ofNat 128 339866120973030866404275035111721795583, BitVec.ofNat 128 198936796494995440697586626650971378705, BitVec.ofNat 128 210245619065781876586018959414966998465, BitVec.ofNat 128 340282366908070465409299132831909011327⟩))) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 166156034813001157104264704933494816, BitVec.ofNat 128 166156034813001157104264704933494816, BitVec.ofNat 128 166156034813001157104264704933494816, BitVec.ofNat 128 166156034813001157104264704933494816, BitVec.ofNat 128 166156034813001157104264704933494816, BitVec.ofNat 128 166156034813001157104264704933494816, BitVec.ofNat 128 166156034813001157104264704933494816, BitVec.ofNat 128 166156034813001157104264704933494816⟩) (VTree.leaf ⟨BitVec.ofNat 128 196942947825695570746492374415281487871, BitVec.ofNat 128 170146781530602355412335814620769539329, BitVec.ofNat 128 170146781563976164612029919779462173953, BitVec.ofNat 128 196942947825695570746492374415281487871, BitVec.ofNat 128 196942947819456602102002317117842522111, BitVec.ofNat 128 196942947819456602102002317115695109121, BitVec.ofNat 128 196942947825695570747944997499043435777, BitVec.ofNat 128 340282366887564654254457433708210803969⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 18446744073709551615, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩) VTree.empty))) (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 3802951801570131920234326523952, BitVec.ofNat 128 3802951801570131920234326523952, BitVec.ofNat 128 3802951801570131920234326523952, BitVec.ofNat 128 3802951801570131920234326523952, BitVec.ofNat 128 3802951801570131920234326523952, BitVec.ofNat 128 3802951801570131920234326523952, BitVec.ofNat 128 3802951801570131920234326523952, BitVec.ofNat 128 3802951801570131920234326523952⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366841710300949110269838224261120, BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 340282366841710300967557013907638845440⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩) VTree.empty)) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 26584965570080185136682352789359170560, BitVec.ofNat 128 26584965570080185136682352789359170560, BitVec.ofNat 128 26584965570080185136682352789359170560, BitVec.ofNat 128 26584965570080185136682352789359170560, BitVec.ofNat 128 26584965570080185136682352789359170560, BitVec.ofNat 128 26584965570080185136682352789359170560, BitVec.ofNat 128 26584965570080185136682352789359170560, BitVec.ofNat 128 26584965570080185136682352789359170560⟩) (VTree.leaf ⟨BitVec.ofNat 128 196942948789586634062503444992057409535, BitVec.ofNat 128 170146781563639890872982475518132213041, BitVec.ofNat 128 170146781563976164618100844930196559229, BitVec.ofNat 128 339845351823932687936598435427665313791, BitVec.ofNat 128 339845351784344279866223480589634240511, BitVec.ofNat 128 196942954500696678279074730116470871041, BitVec.ofNat 128 210245619065776889762383348652659299585, BitVec.ofNat 128 340282366907449076800147450487726921599⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩) VTree.empty))))
private def vt14 : VTree := (VTree.node (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 5192217631581220737344928932233215, BitVec.ofNat 128 5192217631581220737344928932233215, BitVec.ofNat 128 5192217631581220737344928932233215, BitVec.ofNat 128 5192217631581220737344928932233215, BitVec.ofNat 128 5192217631581220737344928932233215, BitVec.ofNat 128 5192217631581220737344928932233215, BitVec.ofNat 128 5192217631581220737344928932233215, BitVec.ofNat 128 5192217631581220737344928932233215⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 79228162495817593519834398720, BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 0⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 183443848054746809332911794983218053120, BitVec.ofNat 128 183443848054746809332911794983218053120, BitVec.ofNat 128 183443848054746809332911794983218053120, BitVec.ofNat 128 183443848054746809332911794983218053120, BitVec.ofNat 128 183443848054746809332911794983218053120, BitVec.ofNat 128 183443848054746809332911794983218053120, BitVec.ofNat 128 183443848054746809332911794983218053120, BitVec.ofNat 128 183443848054746809332911794983218053120⟩) (VTree.leaf ⟨BitVec.ofNat 128 282013702778483944825328239934810619327, BitVec.ofNat 128 171476039904147323472686113735994627377, BitVec.ofNat 128 191414592388940595999322636704388208061, BitVec.ofNat 128 337186890761064103380738868156884319679, BitVec.ofNat 128 337207659910858633745387685417725197759, BitVec.ofNat 128 198936791358081841555523737662985933841, BitVec.ofNat 128 207587158002913292011538145177070327169, BitVec.ofNat 128 337291558281436444581440384740638842175⟩))) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 651572408669015935666814611103776, BitVec.ofNat 128 651572408669015935666814611103776, BitVec.ofNat 128 651572408669015935666814611103776, BitVec.ofNat 128 651572408669015935666814611103776, BitVec.ofNat 128 651572408669015935666814611103776, BitVec.ofNat 128 651572408669015935666814611103776, BitVec.ofNat 128 651572408669015935666814611103776, BitVec.ofNat 128 651572408669015935666814611103776⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 79125203063681339936933074301, BitVec.ofNat 128 339840159526995563439844824641906070909, BitVec.ofNat 128 339840159447870360376163484704972996608, BitVec.ofNat 128 18422771958560063488, BitVec.ofNat 128 79125203063681339932643688448, BitVec.ofNat 128 339840159447870360376163484709262382461⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 340282366920938463444927863358058659840, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩) VTree.empty))) (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 950737950392532980058581630988, BitVec.ofNat 128 950737950392532980058581630988, BitVec.ofNat 128 950737950392532980058581630988, BitVec.ofNat 128 950737950392532980058581630988, BitVec.ofNat 128 950737950392532980058581630988, BitVec.ofNat 128 950737950392532980058581630988, BitVec.ofNat 128 950737950392532980058581630988, BitVec.ofNat 128 950737950392532980058581630988⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 340282366841710300949110269838224261120⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩) VTree.empty)) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 2990808626634020827876764688802906688, BitVec.ofNat 128 2990808626634020827876764688802906688, BitVec.ofNat 128 2990808626634020827876764688802906688, BitVec.ofNat 128 2990808626634020827876764688802906688, BitVec.ofNat 128 2990808626634020827876764688802906688, BitVec.ofNat 128 2990808626634020827876764688802906688, BitVec.ofNat 128 2990808626634020827876764688802906688, BitVec.ofNat 128 2990808626634020827876764688802906688⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 2172715008, BitVec.ofNat 128 172140217751005140368671544802633842688, BitVec.ofNat 128 2172715008, BitVec.ofNat 128 172140217751005140368671544802633842688⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 0, BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩) VTree.empty))))
private def vt15 : VTree := (VTree.node (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 226851449802204588161758175001890652160, BitVec.ofNat 128 226851449802204588161758175001890652160, BitVec.ofNat 128 226851449802204588161758175001890652160, BitVec.ofNat 128 226851449802204588161758175001890652160, BitVec.ofNat 128 226851449802204588161758175001890652160, BitVec.ofNat 128 226851449802204588161758175001890652160, BitVec.ofNat 128 226851449802204588161758175001890652160, BitVec.ofNat 128 226851449802204588161758175001890652160⟩) (VTree.leaf ⟨BitVec.ofNat 128 4294967295, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 4294967295, BitVec.ofNat 128 4294967295, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 45204136460929117522001983784995651584, BitVec.ofNat 128 45204136460929117522001983784995651584, BitVec.ofNat 128 45204136460929117522001983784995651584, BitVec.ofNat 128 45204136460929117522001983784995651584, BitVec.ofNat 128 45204136460929117522001983784995651584, BitVec.ofNat 128 45204136460929117522001983784995651584, BitVec.ofNat 128 45204136460929117522001983784995651584, BitVec.ofNat 128 45204136460929117522001983784995651584⟩) VTree.empty)) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 45193751867209630015105130584034246656, BitVec.ofNat 128 45193751867209630015105130584034246656, BitVec.ofNat 128 45193751867209630015105130584034246656, BitVec.ofNat 128 45193751867209630015105130584034246656, BitVec.ofNat 128 45193751867209630015105130584034246656, BitVec.ofNat 128 45193751867209630015105130584034246656, BitVec.ofNat 128 45193751867209630015105130584034246656, BitVec.ofNat 128 45193751867209630015105130584034246656⟩) (VTree.leaf ⟨BitVec.ofNat 128 196942947825695570746492374415281487871, BitVec.ofNat 128 170146781530602355412335814620769539329, BitVec.ofNat 128 170146781563976164612029919781265855869, BitVec.ofNat 128 339845351823855307202516645273774587903, BitVec.ofNat 128 339845351784344279863196498690087845887, BitVec.ofNat 128 196942947819456602109749071957301728257, BitVec.ofNat 128 196942947858967629442775086785291212033, BitVec.ofNat 128 340282366887564654254457433710014485885⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 0, BitVec.ofNat 128 0⟩) VTree.empty))) (VTree.node (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 882690466156438086232522081719418880, BitVec.ofNat 128 882690466156438086232522081719418880, BitVec.ofNat 128 882690466156438086232522081719418880, BitVec.ofNat 128 882690466156438086232522081719418880, BitVec.ofNat 128 882690466156438086232522081719418880, BitVec.ofNat 128 882690466156438086232522081719418880, BitVec.ofNat 128 882690466156438086232522081719418880, BitVec.ofNat 128 882690466156438086232522081719418880⟩) (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 0, BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 18446744069414584320⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 340282366841710300967557013907638845440, BitVec.ofNat 128 340282366841710300967557013907638845440⟩) VTree.empty)) (VTree.node (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 5516894641640270750034934559215617, BitVec.ofNat 128 5516894641640270750034934559215617, BitVec.ofNat 128 5516894641640270750034934559215617, BitVec.ofNat 128 5516894641640270750034934559215617, BitVec.ofNat 128 5516894641640270750034934559215617, BitVec.ofNat 128 5516894641640270750034934559215617, BitVec.ofNat 128 5516894641640270750034934559215617, BitVec.ofNat 128 5516894641640270750034934559215617⟩) (VTree.leaf ⟨BitVec.ofNat 128 196942948789586634062503444992057409535, BitVec.ofNat 128 170146781563639890872982475518132213041, BitVec.ofNat 128 170146781563976164618100844930196559229, BitVec.ofNat 128 339845351823932687936598435427665313791, BitVec.ofNat 128 339845351784344279866223480589634240511, BitVec.ofNat 128 198936796494374052088430440706891387905, BitVec.ofNat 128 210245619065776889762383348652684465409, BitVec.ofNat 128 340282366907449076800147450487726921599⟩)) (VTree.node (VTree.leaf ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 18446744069414584320, BitVec.ofNat 128 18446744069414584320⟩) VTree.empty))))

private def valTree : VTree := (VTree.node (VTree.node (VTree.node (VTree.node vt0 vt8) (VTree.node vt4 vt12)) (VTree.node (VTree.node vt2 vt10) (VTree.node vt6 vt14))) (VTree.node (VTree.node (VTree.node vt1 vt9) (VTree.node vt5 vt13)) (VTree.node (VTree.node vt3 vt11) (VTree.node vt7 vt15))))


private def evalGateVec (op : GateOp) (xs : List V1024) : V1024 :=
  match op with
  | GateOp.and => xs.foldr V1024.and V1024.ones
  | GateOp.or => xs.foldr V1024.or V1024.zero
  | GateOp.not => (xs.headD V1024.zero).not
  | _ => V1024.zero

private lemma getBit_evalGateVec (op : GateOp) (xs : List V1024) (k : ℕ) (hk : k < 1024)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) :
    (evalGateVec op xs).getBit k = op.eval (xs.map fun v => v.getBit k) := by
  rcases hop with rfl | rfl | rfl
  · induction xs with
    | nil =>
      simp only [evalGateVec, GateOp.eval, List.foldr_nil, List.map_nil, List.all_nil,
        V1024.getBit_ones k hk]
    | cons a l ih =>
      simp only [evalGateVec, GateOp.eval, List.foldr_cons, List.map_cons, List.all_cons,
        V1024.getBit_and, id_eq] at ih ⊢
      rw [ih]
  · induction xs with
    | nil =>
      simp only [evalGateVec, GateOp.eval, List.foldr_nil, List.map_nil, List.any_nil,
        V1024.getBit_zero]
    | cons a l ih =>
      simp only [evalGateVec, GateOp.eval, List.foldr_cons, List.map_cons, List.any_cons,
        V1024.getBit_or, id_eq] at ih ⊢
      rw [ih]
  · cases xs with
    | nil =>
      simp only [evalGateVec, GateOp.eval, List.headD_nil, List.map_nil,
        V1024.getBit_not _ k hk, V1024.getBit_zero, Bool.not_false]
    | cons a l =>
      simp only [evalGateVec, GateOp.eval, List.headD_cons, List.map_cons,
        V1024.getBit_not _ k hk]

private def checkOne (idx : ℕ) (g : Gate) : Bool :=
  (match g.op with
   | GateOp.and => true
   | GateOp.or => true
   | GateOp.not => true
   | _ => false) &&
  decide (g.inputs.length ≤ 2) &&
  g.inputs.all (fun i => decide (i < idx)) &&
  decide (evalGateVec g.op (g.inputs.map fun i => VTree.get 8 valTree i) = VTree.get 8 valTree idx)

private def checkChunk : ℕ → List Gate → Bool
  | _, [] => true
  | idx, g :: gs => checkOne idx g && checkChunk (idx + 1) gs

private lemma checkChunk_append (s : ℕ) (a b : List Gate) :
    checkChunk s (a ++ b) = (checkChunk s a && checkChunk (s + a.length) b) := by
  induction a generalizing s with
  | nil => simp [checkChunk]
  | cons g gs ih =>
    simp only [List.cons_append, checkChunk, List.length_cons, ih, Bool.and_assoc]
    have h : s + 1 + gs.length = s + (gs.length + 1) := by omega
    rw [h]

private lemma checkOne_ok {idx : ℕ} {g : Gate} (h : checkOne idx g = true) :
    (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
    g.inputs.length ≤ 2 ∧
    (∀ i ∈ g.inputs, i < idx) ∧
    evalGateVec g.op (g.inputs.map fun i => VTree.get 8 valTree i) = VTree.get 8 valTree idx := by
  unfold checkOne at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨hop, hlen⟩, hin⟩, heq⟩
  refine ⟨?_, hlen, hin, heq⟩
  cases ho : g.op <;> simp [ho] at hop ⊢

private lemma checkChunk_fanInTwo (s : ℕ) (gs : List Gate) (h : checkChunk s gs = true) :
    ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction gs generalizing s with
  | nil => intro g hg; cases hg
  | cons g gs ih =>
    simp only [checkChunk, Bool.and_eq_true] at h
    intro g' hg'
    rcases List.mem_cons.mp hg' with rfl | hmem
    · have ho := checkOne_ok h.1
      refine ⟨?_, ho.2.1⟩
      rcases ho.1 with h1 | h1 | h1 <;> simp [h1]
    · exact ih (s + 1) h.2 g' hmem

private lemma checkChunk_eval (gs : List Gate) (w : List Bool) (k : ℕ) (hk : k < 1024)
    (hck : checkChunk w.length gs = true)
    (hinv : ∀ j < w.length, (VTree.get 8 valTree j).getBit k = w.getD j false) :
    ∀ j < w.length + gs.length,
      (VTree.get 8 valTree j).getBit k =
        (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w).getD j false := by
  induction gs generalizing w with
  | nil =>
    intro j hj
    exact hinv j hj
  | cons g gs ih =>
    simp only [checkChunk, Bool.and_eq_true] at hck
    have ho := checkOne_ok hck.1
    let w' := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
    have hw'len : w'.length = w.length + 1 := by simp [w']
    have hck' : checkChunk w'.length gs = true := by rw [hw'len]; exact hck.2
    have hinv' : ∀ j < w'.length, (VTree.get 8 valTree j).getBit k = w'.getD j false := by
      intro j hj
      rw [hw'len] at hj
      by_cases hlt : j < w.length
      · rw [hinv j hlt]
        simp [w', List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      · have hje : j = w.length := by omega
        subst hje
        rw [← ho.2.2.2, getBit_evalGateVec g.op _ k hk ho.1, List.map_map]
        have hmaps : List.map ((fun v => v.getBit k) ∘ fun i => VTree.get 8 valTree i) g.inputs =
            List.map (fun i => w.getD i false) g.inputs := by
          apply List.map_congr_left
          intro i hi
          exact hinv i (ho.2.2.1 i hi)
        rw [hmaps]
        simp [w', List.getD_eq_getElem?_getD]
    have hres := ih w' hck' hinv'
    intro j hj
    simp only [List.foldl_cons]
    exact hres j (by simp only [List.length_cons] at hj; omega)

private lemma idx_lt : ∀ (n : ℕ) (x : Fin n → Bool),
    (∑ i : Fin n, if x i then 2 ^ (i : ℕ) else 0) < 2 ^ n
  | 0, _ => by simp
  | n + 1, x => by
    rw [Fin.sum_univ_castSucc, Nat.pow_succ]
    have ih := idx_lt n (fun i => x i.castSucc)
    cases x (Fin.last n) <;> simp <;> omega

private lemma testBit_idx : ∀ (n : ℕ) (x : Fin n → Bool) (j : Fin n),
    Nat.testBit (∑ i : Fin n, if x i then 2 ^ (i : ℕ) else 0) j.val = x j
  | 0, _, j => Fin.elim0 j
  | n + 1, x, j => by
    rw [Fin.sum_univ_castSucc]
    have hlt : (∑ i : Fin n, if x i.castSucc = true then 2 ^ (i : ℕ) else 0) < 2 ^ n :=
      idx_lt n (fun i => x i.castSucc)
    refine Fin.lastCases ?_ ?_ j
    · cases hlast : x (Fin.last n)
      · simp only [Fin.val_last, Fin.val_castSucc, Bool.false_eq_true, ite_false, Nat.add_zero]
        exact Nat.testBit_lt_two_pow hlt
      · simp only [Fin.val_last, Fin.val_castSucc, ite_true]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hd : ((∑ i : Fin n, if x i.castSucc = true then 2 ^ (i : ℕ) else 0) + 2 ^ n) / 2 ^ n = 1 :=
          Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [hd]
        rfl
    · intro i
      have ih := testBit_idx n (fun r => x r.castSucc) i
      cases hlast : x (Fin.last n)
      · simp only [Fin.val_castSucc, Bool.false_eq_true, ite_false, Nat.add_zero]
        exact ih
      · simp only [Fin.val_castSucc, Fin.val_last, ite_true]
        have hpow : 2 ^ n = 2 ^ i.val * 2 ^ (n - i.val) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt i.isLt)]
        have h2 : 2 ∣ 2 ^ (n - i.val) := dvd_pow_self 2 (by omega)
        rcases h2 with ⟨q, hq⟩
        rw [Nat.testBit_eq_decide_div_mod_eq, hpow, hq,
            Nat.add_mul_div_left _ _ (Nat.two_pow_pos i.val)]
        have hmod : ((∑ r : Fin n, if x r.castSucc = true then 2 ^ (r : ℕ) else 0) / 2 ^ i.val + 2 * q) % 2 =
            ((∑ r : Fin n, if x r.castSucc = true then 2 ^ (r : ℕ) else 0) / 2 ^ i.val) % 2 := by omega
        rw [hmod, ← Nat.testBit_eq_decide_div_mod_eq]
        exact ih

private lemma in0 : VTree.get 8 valTree 0 = inputV1024 0 := rfl
private lemma in1 : VTree.get 8 valTree 1 = inputV1024 1 := rfl
private lemma in2 : VTree.get 8 valTree 2 = inputV1024 2 := rfl
private lemma in3 : VTree.get 8 valTree 3 = inputV1024 3 := rfl
private lemma in4 : VTree.get 8 valTree 4 = inputV1024 4 := rfl
private lemma in5 : VTree.get 8 valTree 5 = inputV1024 5 := rfl
private lemma in6 : VTree.get 8 valTree 6 = inputV1024 6 := rfl
private lemma in7 : VTree.get 8 valTree 7 = inputV1024 7 := rfl
private lemma in8 : VTree.get 8 valTree 8 = inputV1024 8 := rfl
private lemma in9 : VTree.get 8 valTree 9 = inputV1024 9 := rfl

private lemma valTree_inputs (j : ℕ) (hj : j < 10) :
    VTree.get 8 valTree j = inputV1024 j := by
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact in0
  · exact in1
  · exact in2
  · exact in3
  · exact in4
  · exact in5
  · exact in6
  · exact in7
  · exact in8
  · exact in9

private lemma valTree_inv (x : Fin 10 → Bool) :
    let k := ∑ i : Fin 10, if x i then 2 ^ (i : ℕ) else 0
    ∀ j < (List.ofFn x).length, (VTree.get 8 valTree j).getBit k = (List.ofFn x).getD j false := by
  intro k j hj
  rw [List.length_ofFn] at hj
  have hk : k < 1024 := idx_lt 10 x
  rw [valTree_inputs j hj, inputV1024_getBit j k hj hk, testBit_idx 10 x ⟨j, hj⟩]
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs
  rfl

private lemma g0_len : g0.length = 20 := rfl
private lemma g0_ok : checkChunk 10 g0 = true := rfl
private lemma g1_len : g1.length = 20 := rfl
private lemma g1_ok : checkChunk 30 g1 = true := rfl
private lemma g2_len : g2.length = 20 := rfl
private lemma g2_ok : checkChunk 50 g2 = true := rfl
private lemma g3_len : g3.length = 20 := rfl
private lemma g3_ok : checkChunk 70 g3 = true := rfl
private lemma g4_len : g4.length = 20 := rfl
private lemma g4_ok : checkChunk 90 g4 = true := rfl
private lemma g5_len : g5.length = 20 := rfl
private lemma g5_ok : checkChunk 110 g5 = true := rfl
private lemma g6_len : g6.length = 20 := rfl
private lemma g6_ok : checkChunk 130 g6 = true := rfl
private lemma g7_len : g7.length = 20 := rfl
private lemma g7_ok : checkChunk 150 g7 = true := rfl
private lemma g8_len : g8.length = 20 := rfl
private lemma g8_ok : checkChunk 170 g8 = true := rfl
private lemma g9_len : g9.length = 17 := rfl
private lemma g9_ok : checkChunk 190 g9 = true := rfl

private lemma ck0 : checkChunk 10 g0 = true := g0_ok
private lemma ck1 : checkChunk 10 (g0 ++ g1) = true := by
  rw [checkChunk_append, ck0, Bool.true_and]
  have hl : (g0).length = 20 := by simp only [List.length_append, g0_len]
  rw [hl]
  exact g1_ok
private lemma ck2 : checkChunk 10 ((g0 ++ g1) ++ g2) = true := by
  rw [checkChunk_append, ck1, Bool.true_and]
  have hl : ((g0 ++ g1)).length = 40 := by simp only [List.length_append, g0_len, g1_len]
  rw [hl]
  exact g2_ok
private lemma ck3 : checkChunk 10 (((g0 ++ g1) ++ g2) ++ g3) = true := by
  rw [checkChunk_append, ck2, Bool.true_and]
  have hl : (((g0 ++ g1) ++ g2)).length = 60 := by simp only [List.length_append, g0_len, g1_len, g2_len]
  rw [hl]
  exact g3_ok
private lemma ck4 : checkChunk 10 ((((g0 ++ g1) ++ g2) ++ g3) ++ g4) = true := by
  rw [checkChunk_append, ck3, Bool.true_and]
  have hl : ((((g0 ++ g1) ++ g2) ++ g3)).length = 80 := by simp only [List.length_append, g0_len, g1_len, g2_len, g3_len]
  rw [hl]
  exact g4_ok
private lemma ck5 : checkChunk 10 (((((g0 ++ g1) ++ g2) ++ g3) ++ g4) ++ g5) = true := by
  rw [checkChunk_append, ck4, Bool.true_and]
  have hl : (((((g0 ++ g1) ++ g2) ++ g3) ++ g4)).length = 100 := by simp only [List.length_append, g0_len, g1_len, g2_len, g3_len, g4_len]
  rw [hl]
  exact g5_ok
private lemma ck6 : checkChunk 10 ((((((g0 ++ g1) ++ g2) ++ g3) ++ g4) ++ g5) ++ g6) = true := by
  rw [checkChunk_append, ck5, Bool.true_and]
  have hl : ((((((g0 ++ g1) ++ g2) ++ g3) ++ g4) ++ g5)).length = 120 := by simp only [List.length_append, g0_len, g1_len, g2_len, g3_len, g4_len, g5_len]
  rw [hl]
  exact g6_ok
private lemma ck7 : checkChunk 10 (((((((g0 ++ g1) ++ g2) ++ g3) ++ g4) ++ g5) ++ g6) ++ g7) = true := by
  rw [checkChunk_append, ck6, Bool.true_and]
  have hl : (((((((g0 ++ g1) ++ g2) ++ g3) ++ g4) ++ g5) ++ g6)).length = 140 := by simp only [List.length_append, g0_len, g1_len, g2_len, g3_len, g4_len, g5_len, g6_len]
  rw [hl]
  exact g7_ok
private lemma ck8 : checkChunk 10 ((((((((g0 ++ g1) ++ g2) ++ g3) ++ g4) ++ g5) ++ g6) ++ g7) ++ g8) = true := by
  rw [checkChunk_append, ck7, Bool.true_and]
  have hl : ((((((((g0 ++ g1) ++ g2) ++ g3) ++ g4) ++ g5) ++ g6) ++ g7)).length = 160 := by simp only [List.length_append, g0_len, g1_len, g2_len, g3_len, g4_len, g5_len, g6_len, g7_len]
  rw [hl]
  exact g8_ok
private lemma ck9 : checkChunk 10 (((((((((g0 ++ g1) ++ g2) ++ g3) ++ g4) ++ g5) ++ g6) ++ g7) ++ g8) ++ g9) = true := by
  rw [checkChunk_append, ck8, Bool.true_and]
  have hl : (((((((((g0 ++ g1) ++ g2) ++ g3) ++ g4) ++ g5) ++ g6) ++ g7) ++ g8)).length = 180 := by simp only [List.length_append, g0_len, g1_len, g2_len, g3_len, g4_len, g5_len, g6_len, g7_len, g8_len]
  rw [hl]
  exact g9_ok

private lemma cGates_len : cGates.length = 197 := by
  simp only [cGates, List.length_append, g0_len, g1_len, g2_len, g3_len, g4_len, g5_len, g6_len, g7_len, g8_len, g9_len]

private lemma cGates_ok : checkChunk 10 cGates = true := ck9

private lemma circ_fanInTwo : FanInTwo circ :=
  checkChunk_fanInTwo 10 cGates cGates_ok

private lemma circ_size_le : circ.size ≤ 262 := by
  unfold Circuit.size circ
  rw [cGates_len]
  omega

private def targetV : V1024 := ⟨BitVec.ofNat 128 282013702778483944825328239934810619327, BitVec.ofNat 128 171476039904147323472686113735994627377, BitVec.ofNat 128 191414592388940595999322636704388208061, BitVec.ofNat 128 337186890761064103380738868156884319679, BitVec.ofNat 128 337207659910858633745387685417725197759, BitVec.ofNat 128 198936791358081841555523737662985933841, BitVec.ofNat 128 207587158002913292011538145177070327169, BitVec.ofNat 128 337291558281436444581440384740638842175⟩

private lemma out_eq : VTree.get 8 valTree 206 = targetV := rfl

private lemma T_chunk_eq (r : ℕ) (hr : r < 8) :
    (targetV.getChunk r).toNat = (178189285638309374843275186947559873094829164134117715721627731678731232224819810941989424965943414637090680921956765989056386150179846161375510179421050277996288960218541823846571878995981649456673398292775856446063087575894225953763849819681949810451849286870785522867112447779572272543062481947239823441343 / (2 ^ 128) ^ r) % 2 ^ 128 := by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma targetV_getBit (k : ℕ) (hk : k < 1024) :
    targetV.getBit k = Nat.testBit 178189285638309374843275186947559873094829164134117715721627731678731232224819810941989424965943414637090680921956765989056386150179846161375510179421050277996288960218541823846571878995981649456673398292775856446063087575894225953763849819681949810451849286870785522867112447779572272543062481947239823441343 k := by
  unfold V1024.getBit
  have hr : k % 128 < 128 := Nat.mod_lt _ (by omega)
  have hq : k / 128 < 8 := by omega
  rw [BitVec.getLsbD_eq_getElem hr, BitVec.getElem_eq_testBit_toNat, T_chunk_eq (k / 128) hq]
  rw [Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul]
  have hpow : (2 ^ 128) ^ (k / 128) * 2 ^ (k % 128) = 2 ^ k := by
    rw [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
  rw [hpow]

end PEqualNP.Outside.L_meta_69712_aux

theorem PEqualNP.Outside.L_meta_69712 : PEqualNP.MetaComplexity.HasCircuitSize 10 (fun x : Fin 10 → Bool => Nat.testBit 178189285638309374843275186947559873094829164134117715721627731678731232224819810941989424965943414637090680921956765989056386150179846161375510179421050277996288960218541823846571878995981649456673398292775856446063087575894225953763849819681949810451849286870785522867112447779572272543062481947239823441343 (∑ i : Fin 10, if x i then 2 ^ (i : ℕ) else 0)) 262 := by
  refine ⟨PEqualNP.Outside.L_meta_69712_aux.circ,
    PEqualNP.Outside.L_meta_69712_aux.circ_fanInTwo,
    PEqualNP.Outside.L_meta_69712_aux.circ_size_le, ?_⟩
  intro x
  set k := ∑ i : Fin 10, if x i then 2 ^ (i : ℕ) else 0
  have hk : k < 1024 := PEqualNP.Outside.L_meta_69712_aux.idx_lt 10 x
  have hck : PEqualNP.Outside.L_meta_69712_aux.checkChunk (List.ofFn x).length
      PEqualNP.Outside.L_meta_69712_aux.cGates = true := by
    rw [List.length_ofFn]
    exact PEqualNP.Outside.L_meta_69712_aux.cGates_ok
  have hcorr := PEqualNP.Outside.L_meta_69712_aux.checkChunk_eval
    PEqualNP.Outside.L_meta_69712_aux.cGates (List.ofFn x) k hk hck
    (PEqualNP.Outside.L_meta_69712_aux.valTree_inv x)
    206 (by rw [List.length_ofFn, PEqualNP.Outside.L_meta_69712_aux.cGates_len]; omega)
  change (PEqualNP.Outside.L_meta_69712_aux.cGates.foldl
    (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (List.ofFn x)).getD 206 false =
    Nat.testBit 178189285638309374843275186947559873094829164134117715721627731678731232224819810941989424965943414637090680921956765989056386150179846161375510179421050277996288960218541823846571878995981649456673398292775856446063087575894225953763849819681949810451849286870785522867112447779572272543062481947239823441343 k
  rw [← hcorr, PEqualNP.Outside.L_meta_69712_aux.out_eq,
      PEqualNP.Outside.L_meta_69712_aux.targetV_getBit k hk]

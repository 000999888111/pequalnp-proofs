import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7510

open PEqualNP.UniformTemplate

def T : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 78, PEqualNP.UniformTemplate.Rule.prev 66, PEqualNP.UniformTemplate.Rule.prev 71, PEqualNP.UniformTemplate.Rule.prev 72, PEqualNP.UniformTemplate.Rule.prev 73, PEqualNP.UniformTemplate.Rule.prev 79, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.and 12 10, PEqualNP.UniformTemplate.Rule.or 11 13, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.and 7 15, PEqualNP.UniformTemplate.Rule.ex 2 16, PEqualNP.UniformTemplate.Rule.and 8 17, PEqualNP.UniformTemplate.Rule.ex 1 18, PEqualNP.UniformTemplate.Rule.not 19, PEqualNP.UniformTemplate.Rule.and 15 20, PEqualNP.UniformTemplate.Rule.not 5, PEqualNP.UniformTemplate.Rule.and 21 14, PEqualNP.UniformTemplate.Rule.ex 2 23, PEqualNP.UniformTemplate.Rule.and 21 3, PEqualNP.UniformTemplate.Rule.ex 2 25, PEqualNP.UniformTemplate.Rule.and 22 24, PEqualNP.UniformTemplate.Rule.and 22 26, PEqualNP.UniformTemplate.Rule.or 27 28, PEqualNP.UniformTemplate.Rule.and 7 29, PEqualNP.UniformTemplate.Rule.ex 1 30, PEqualNP.UniformTemplate.Rule.and 9 31, PEqualNP.UniformTemplate.Rule.ex 2 32, PEqualNP.UniformTemplate.Rule.not 33, PEqualNP.UniformTemplate.Rule.and 29 34, PEqualNP.UniformTemplate.Rule.and 35 28, PEqualNP.UniformTemplate.Rule.ex 1 36, PEqualNP.UniformTemplate.Rule.not 37, PEqualNP.UniformTemplate.Rule.and 35 14, PEqualNP.UniformTemplate.Rule.ex 1 39, PEqualNP.UniformTemplate.Rule.and 35 3, PEqualNP.UniformTemplate.Rule.ex 1 41, PEqualNP.UniformTemplate.Rule.and 38 40, PEqualNP.UniformTemplate.Rule.and 37 42, PEqualNP.UniformTemplate.Rule.or 43 44, PEqualNP.UniformTemplate.Rule.and 38 42, PEqualNP.UniformTemplate.Rule.and 37 40, PEqualNP.UniformTemplate.Rule.or 46 47, PEqualNP.UniformTemplate.Rule.not 35, PEqualNP.UniformTemplate.Rule.and 27 49, PEqualNP.UniformTemplate.Rule.and 28 49, PEqualNP.UniformTemplate.Rule.and 50 48, PEqualNP.UniformTemplate.Rule.and 51 45, PEqualNP.UniformTemplate.Rule.or 52 53, PEqualNP.UniformTemplate.Rule.and 50 45, PEqualNP.UniformTemplate.Rule.and 51 48, PEqualNP.UniformTemplate.Rule.or 55 56, PEqualNP.UniformTemplate.Rule.or 14 3, PEqualNP.UniformTemplate.Rule.not 58, PEqualNP.UniformTemplate.Rule.or 54 57, PEqualNP.UniformTemplate.Rule.not 60, PEqualNP.UniformTemplate.Rule.and 59 54, PEqualNP.UniformTemplate.Rule.and 14 61, PEqualNP.UniformTemplate.Rule.or 62 63, PEqualNP.UniformTemplate.Rule.and 3 57, PEqualNP.UniformTemplate.Rule.or 64 65, PEqualNP.UniformTemplate.Rule.and 59 57, PEqualNP.UniformTemplate.Rule.and 3 61, PEqualNP.UniformTemplate.Rule.or 67 68, PEqualNP.UniformTemplate.Rule.and 14 54, PEqualNP.UniformTemplate.Rule.or 69 70, PEqualNP.UniformTemplate.Rule.or 4 21, PEqualNP.UniformTemplate.Rule.or 5 35, PEqualNP.UniformTemplate.Rule.ex 2 21, PEqualNP.UniformTemplate.Rule.ex 1 29, PEqualNP.UniformTemplate.Rule.not 75, PEqualNP.UniformTemplate.Rule.and 74 76, PEqualNP.UniformTemplate.Rule.eq 1 1, PEqualNP.UniformTemplate.Rule.or 6 77]

-- a long number written in base 2^60, lowest chunk first
def pk : List Nat → Nat
  | [] => 0
  | c :: l => c + 2 ^ 60 * pk l

theorem iter_succ (n r m : Nat) (rs : List Rule) (k : Nat) (s : List Nat) :
    iter n r m rs (k + 1) s = iter n r m rs k (round n r m rs s) := rfl

theorem iter_add (n r m : Nat) (rs : List Rule) (a : Nat) : ∀ (b : Nat) (s : List Nat),
    iter n r m rs (a + b) s = iter n r m rs a (iter n r m rs b s)
  | 0, s => rfl
  | b + 1, s => by
    show iter n r m rs (a + b + 1) s = iter n r m rs a (iter n r m rs b (round n r m rs s))
    rw [← iter_add n r m rs a b (round n r m rs s)]
    rfl

theorem iter_fix (n r m : Nat) (rs : List Rule) (s : List Nat) (h : round n r m rs s = s) :
    ∀ k : Nat, iter n r m rs k s = s
  | 0 => rfl
  | k + 1 => by rw [iter_succ, h, iter_fix n r m rs s h k]

theorem answer_eq (n r m : Nat) (rs : List Rule) : answer n r m rs =
    (getRel (iter n r m rs (rs.length * n ^ r) (rs.map fun _ => 0)) rs.length == 2 ^ (n ^ r) - 1) :=
  rfl

theorem len : T.length = 79 := by decide

theorem formed : WellFormed 2 true T = true := by decide +kernel

-- run on 3 vertices, mask 7: a fixed point after 4 rounds
def G0S0 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def G0S1 : List Nat := [0, 0, 0, 0, 0, 0, 273, 200, 38, 238, 0, 511, 238, 238, 511, 273, 511, 200, 504, 7, 7, 511, 6, 438, 0, 0, 438, 0, 438, 272, 504, 32, 292, 219, 146, 0, 0, 511, 130, 455, 0, 0, 455, 0, 455, 0, 0, 0, 365, 292, 0, 0, 0, 0, 260, 0, 260, 238, 273, 260, 251, 0, 234, 234, 0, 234, 256, 0, 256, 0, 256, 7, 146, 511, 511, 0, 0, 511, 0]

def G0S2 : List Nat := [511, 234, 256, 7, 146, 0, 273, 200, 38, 238, 234, 0, 0, 234, 504, 272, 438, 128, 448, 63, 56, 365, 40, 365, 0, 0, 365, 0, 365, 257, 455, 6, 438, 73, 73, 0, 0, 511, 72, 504, 0, 0, 504, 0, 504, 0, 0, 0, 438, 292, 0, 0, 0, 0, 288, 0, 288, 490, 21, 288, 223, 0, 202, 202, 256, 458, 0, 0, 0, 0, 0, 63, 219, 511, 511, 0, 0, 511, 0]

def G0S3 : List Nat := [511, 458, 0, 63, 219, 0, 273, 200, 38, 238, 458, 0, 0, 458, 448, 256, 292, 0, 0, 511, 448, 292, 448, 511, 0, 0, 292, 0, 292, 256, 448, 0, 0, 511, 292, 0, 0, 511, 256, 448, 0, 0, 448, 0, 448, 0, 0, 0, 219, 0, 0, 0, 0, 0, 0, 0, 0, 458, 53, 0, 511, 0, 458, 458, 0, 458, 0, 0, 0, 0, 0, 511, 511, 511, 511, 0, 0, 511, 0]

def G0S4 : List Nat := [511, 458, 0, 511, 511, 0, 273, 200, 38, 238, 458, 0, 0, 458, 0, 0, 0, 0, 0, 511, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 511, 0, 0, 0, 511, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 511, 0, 0, 0, 0, 0, 0, 0, 0, 458, 53, 0, 511, 0, 458, 458, 0, 458, 0, 0, 0, 0, 0, 511, 511, 0, 0, 511, 0, 511, 0]

theorem G0init : (T.map fun _ => 0) = G0S0 := by decide +kernel

theorem G0r0 : round 3 2 7 T G0S0 = G0S1 := by decide +kernel

theorem G0r1 : round 3 2 7 T G0S1 = G0S2 := by decide +kernel

theorem G0r2 : round 3 2 7 T G0S2 = G0S3 := by decide +kernel

theorem G0r3 : round 3 2 7 T G0S3 = G0S4 := by decide +kernel

theorem G0r4 : round 3 2 7 T G0S4 = G0S4 := by decide +kernel

theorem G0reach : iter 3 2 7 T 4 G0S0 = G0S4 := by
  rw [iter_succ, G0r0, iter_succ, G0r1, iter_succ, G0r2, iter_succ, G0r3]
  rfl

theorem G0run : iter 3 2 7 T (T.length * 3 ^ 2) (T.map fun _ => 0) = G0S4 := by
  rw [len, G0init, show 79 * 3 ^ 2 = 707 + 4 by norm_num, iter_add, G0reach]
  exact iter_fix 3 2 7 T _ G0r4 _

theorem G0last : (getRel G0S4 79 == 2 ^ (3 ^ 2) - 1) = false := by decide +kernel

theorem G0ans : answer 3 2 7 T = false := by
  rw [answer_eq, G0run, len]
  exact G0last

-- run on 4 vertices, mask 63: a fixed point after 5 rounds
def G1S0 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def G1S1 : List Nat := [0, 0, 0, 0, 0, 0, 33825, 29456, 2254, 31710, 0, 65535, 31710, 31710, 65535, 33825, 65535, 29456, 65520, 15, 15, 65535, 14, 61166, 0, 0, 61166, 0, 61166, 33824, 65520, 2240, 52428, 13107, 8738, 0, 0, 65535, 8706, 65295, 0, 0, 65295, 0, 65295, 0, 0, 0, 56797, 52428, 0, 0, 0, 0, 52236, 0, 52236, 31710, 33825, 52236, 13299, 0, 13266, 13266, 0, 13266, 33792, 0, 33792, 0, 33792, 15, 8738, 65535, 65535, 0, 0, 65535, 0]

def G1S2 : List Nat := [65535, 13266, 33792, 15, 8738, 0, 33825, 29456, 2254, 31710, 13266, 0, 0, 13266, 65520, 33824, 61166, 25088, 65280, 255, 240, 56797, 208, 56797, 0, 0, 56797, 0, 56797, 33793, 65295, 2062, 61166, 4369, 4369, 0, 0, 65535, 4368, 65520, 0, 0, 65520, 0, 65520, 0, 0, 0, 61166, 52428, 0, 0, 0, 0, 52416, 0, 52416, 47058, 18477, 52416, 13119, 0, 13074, 13074, 33792, 46866, 18432, 0, 18432, 0, 18432, 255, 13107, 65535, 65535, 0, 0, 65535, 0]

def G1S3 : List Nat := [65535, 46866, 18432, 255, 13107, 0, 33825, 29456, 2254, 31710, 46866, 0, 0, 46866, 65280, 33792, 52428, 16384, 61440, 4095, 3840, 52428, 1792, 30583, 2048, 34952, 17476, 34952, 52428, 33792, 65280, 2048, 34952, 30583, 17476, 0, 0, 65535, 1024, 3840, 16384, 61440, 3840, 0, 3840, 61440, 0, 61440, 48059, 0, 34952, 0, 2048, 2048, 0, 32768, 32768, 65298, 237, 34816, 30719, 0, 14098, 14098, 0, 14098, 0, 16384, 16384, 0, 16384, 4095, 30583, 65535, 65535, 0, 0, 65535, 0]

def G1S4 : List Nat := [65535, 14098, 16384, 4095, 30583, 0, 33825, 29456, 2254, 31710, 14098, 0, 0, 14098, 61440, 32768, 34952, 0, 0, 65535, 61440, 34952, 12288, 13107, 16384, 17476, 0, 0, 0, 0, 0, 0, 0, 65535, 0, 0, 0, 65535, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 65535, 0, 0, 0, 0, 0, 0, 0, 0, 30482, 35053, 0, 65535, 0, 14098, 14098, 0, 14098, 0, 16384, 16384, 0, 16384, 65535, 30583, 65535, 0, 65535, 65535, 65535, 65535]

def G1S5 : List Nat := [65535, 14098, 16384, 65535, 30583, 65535, 33825, 29456, 2254, 31710, 14098, 0, 0, 14098, 0, 0, 0, 0, 0, 65535, 0, 34952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 65535, 0, 0, 0, 65535, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 65535, 0, 0, 0, 0, 0, 0, 0, 0, 30482, 35053, 0, 65535, 0, 14098, 14098, 0, 14098, 0, 16384, 16384, 0, 16384, 65535, 30583, 0, 0, 65535, 0, 65535, 65535]

theorem G1init : (T.map fun _ => 0) = G1S0 := by decide +kernel

theorem G1r0 : round 4 2 63 T G1S0 = G1S1 := by decide +kernel

theorem G1r1 : round 4 2 63 T G1S1 = G1S2 := by decide +kernel

theorem G1r2 : round 4 2 63 T G1S2 = G1S3 := by decide +kernel

theorem G1r3 : round 4 2 63 T G1S3 = G1S4 := by decide +kernel

theorem G1r4 : round 4 2 63 T G1S4 = G1S5 := by decide +kernel

theorem G1r5 : round 4 2 63 T G1S5 = G1S5 := by decide +kernel

theorem G1reach : iter 4 2 63 T 5 G1S0 = G1S5 := by
  rw [iter_succ, G1r0, iter_succ, G1r1, iter_succ, G1r2, iter_succ, G1r3, iter_succ, G1r4]
  rfl

theorem G1run : iter 4 2 63 T (T.length * 4 ^ 2) (T.map fun _ => 0) = G1S5 := by
  rw [len, G1init, show 79 * 4 ^ 2 = 1259 + 5 by norm_num, iter_add, G1reach]
  exact iter_fix 4 2 63 T _ G1r5 _

theorem G1last : (getRel G1S5 79 == 2 ^ (4 ^ 2) - 1) = true := by decide +kernel

theorem G1ans : answer 4 2 63 T = true := by
  rw [answer_eq, G1run, len]
  exact G1last


end PEqualNP.Outside.L_lib_7510

open PEqualNP.Outside.L_lib_7510 in
theorem PEqualNP.Outside.L_lib_7510 : (let T : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 78, PEqualNP.UniformTemplate.Rule.prev 66, PEqualNP.UniformTemplate.Rule.prev 71, PEqualNP.UniformTemplate.Rule.prev 72, PEqualNP.UniformTemplate.Rule.prev 73, PEqualNP.UniformTemplate.Rule.prev 79, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.and 12 10, PEqualNP.UniformTemplate.Rule.or 11 13, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.and 7 15, PEqualNP.UniformTemplate.Rule.ex 2 16, PEqualNP.UniformTemplate.Rule.and 8 17, PEqualNP.UniformTemplate.Rule.ex 1 18, PEqualNP.UniformTemplate.Rule.not 19, PEqualNP.UniformTemplate.Rule.and 15 20, PEqualNP.UniformTemplate.Rule.not 5, PEqualNP.UniformTemplate.Rule.and 21 14, PEqualNP.UniformTemplate.Rule.ex 2 23, PEqualNP.UniformTemplate.Rule.and 21 3, PEqualNP.UniformTemplate.Rule.ex 2 25, PEqualNP.UniformTemplate.Rule.and 22 24, PEqualNP.UniformTemplate.Rule.and 22 26, PEqualNP.UniformTemplate.Rule.or 27 28, PEqualNP.UniformTemplate.Rule.and 7 29, PEqualNP.UniformTemplate.Rule.ex 1 30, PEqualNP.UniformTemplate.Rule.and 9 31, PEqualNP.UniformTemplate.Rule.ex 2 32, PEqualNP.UniformTemplate.Rule.not 33, PEqualNP.UniformTemplate.Rule.and 29 34, PEqualNP.UniformTemplate.Rule.and 35 28, PEqualNP.UniformTemplate.Rule.ex 1 36, PEqualNP.UniformTemplate.Rule.not 37, PEqualNP.UniformTemplate.Rule.and 35 14, PEqualNP.UniformTemplate.Rule.ex 1 39, PEqualNP.UniformTemplate.Rule.and 35 3, PEqualNP.UniformTemplate.Rule.ex 1 41, PEqualNP.UniformTemplate.Rule.and 38 40, PEqualNP.UniformTemplate.Rule.and 37 42, PEqualNP.UniformTemplate.Rule.or 43 44, PEqualNP.UniformTemplate.Rule.and 38 42, PEqualNP.UniformTemplate.Rule.and 37 40, PEqualNP.UniformTemplate.Rule.or 46 47, PEqualNP.UniformTemplate.Rule.not 35, PEqualNP.UniformTemplate.Rule.and 27 49, PEqualNP.UniformTemplate.Rule.and 28 49, PEqualNP.UniformTemplate.Rule.and 50 48, PEqualNP.UniformTemplate.Rule.and 51 45, PEqualNP.UniformTemplate.Rule.or 52 53, PEqualNP.UniformTemplate.Rule.and 50 45, PEqualNP.UniformTemplate.Rule.and 51 48, PEqualNP.UniformTemplate.Rule.or 55 56, PEqualNP.UniformTemplate.Rule.or 14 3, PEqualNP.UniformTemplate.Rule.not 58, PEqualNP.UniformTemplate.Rule.or 54 57, PEqualNP.UniformTemplate.Rule.not 60, PEqualNP.UniformTemplate.Rule.and 59 54, PEqualNP.UniformTemplate.Rule.and 14 61, PEqualNP.UniformTemplate.Rule.or 62 63, PEqualNP.UniformTemplate.Rule.and 3 57, PEqualNP.UniformTemplate.Rule.or 64 65, PEqualNP.UniformTemplate.Rule.and 59 57, PEqualNP.UniformTemplate.Rule.and 3 61, PEqualNP.UniformTemplate.Rule.or 67 68, PEqualNP.UniformTemplate.Rule.and 14 54, PEqualNP.UniformTemplate.Rule.or 69 70, PEqualNP.UniformTemplate.Rule.or 4 21, PEqualNP.UniformTemplate.Rule.or 5 35, PEqualNP.UniformTemplate.Rule.ex 2 21, PEqualNP.UniformTemplate.Rule.ex 1 29, PEqualNP.UniformTemplate.Rule.not 75, PEqualNP.UniformTemplate.Rule.and 74 76, PEqualNP.UniformTemplate.Rule.eq 1 1, PEqualNP.UniformTemplate.Rule.or 6 77]
(PEqualNP.UniformTemplate.WellFormed 2 true T = true ∧
  PEqualNP.UniformTemplate.answer 3 2 7 T = false ∧
  PEqualNP.UniformTemplate.answer 4 2 63 T = true)) := by
  intro T
  exact ⟨formed, G0ans, G1ans⟩

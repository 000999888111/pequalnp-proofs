import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.UniformTemplate

namespace PEqualNP.Outside.L_lib_7439

open PEqualNP.UniformTemplate

def rules : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 42, PEqualNP.UniformTemplate.Rule.prev 43, PEqualNP.UniformTemplate.Rule.prev 44, PEqualNP.UniformTemplate.Rule.prev 45, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.or 1 2, PEqualNP.UniformTemplate.Rule.or 8 3, PEqualNP.UniformTemplate.Rule.and 5 9, PEqualNP.UniformTemplate.Rule.ex 1 10, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 6 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.and 12 16, PEqualNP.UniformTemplate.Rule.and 5 1, PEqualNP.UniformTemplate.Rule.ex 1 18, PEqualNP.UniformTemplate.Rule.and 7 19, PEqualNP.UniformTemplate.Rule.ex 2 20, PEqualNP.UniformTemplate.Rule.and 5 2, PEqualNP.UniformTemplate.Rule.ex 1 22, PEqualNP.UniformTemplate.Rule.and 7 23, PEqualNP.UniformTemplate.Rule.ex 2 24, PEqualNP.UniformTemplate.Rule.and 5 3, PEqualNP.UniformTemplate.Rule.ex 1 26, PEqualNP.UniformTemplate.Rule.and 7 27, PEqualNP.UniformTemplate.Rule.ex 2 28, PEqualNP.UniformTemplate.Rule.not 21, PEqualNP.UniformTemplate.Rule.and 17 30, PEqualNP.UniformTemplate.Rule.not 25, PEqualNP.UniformTemplate.Rule.and 21 32, PEqualNP.UniformTemplate.Rule.and 17 33, PEqualNP.UniformTemplate.Rule.not 29, PEqualNP.UniformTemplate.Rule.and 21 25, PEqualNP.UniformTemplate.Rule.and 36 35, PEqualNP.UniformTemplate.Rule.and 17 37, PEqualNP.UniformTemplate.Rule.and 36 29, PEqualNP.UniformTemplate.Rule.and 17 39, PEqualNP.UniformTemplate.Rule.ex 1 40, PEqualNP.UniformTemplate.Rule.or 1 31, PEqualNP.UniformTemplate.Rule.or 2 34, PEqualNP.UniformTemplate.Rule.or 3 38, PEqualNP.UniformTemplate.Rule.or 4 41, PEqualNP.UniformTemplate.Rule.not 45]

theorem formed : WellFormed 2 true rules = true := by decide +kernel

theorem colour : threeCol 5 753 = true := by decide +kernel

/-- the states after k rounds, k = 1..6 -/
def S1 : List Nat :=
  [0, 0, 0, 0, 17043521, 549790, 12264242, 0, 0, 0, 0, 33554431, 33554431, 549790, 32472030, 1082401, 1082401, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33554431, 1082401, 33554431, 0, 0, 33554431, 0, 0, 0, 0, 0, 0, 1082401, 0, 0, 0, 33554431]

def S2 : List Nat :=
  [1082401, 0, 0, 0, 17043521, 549790, 12264242, 1082401, 1082401, 1, 31, 32472030, 33554400, 549760, 30307228, 3247203, 2164802, 1, 31, 18, 19483218, 0, 0, 0, 0, 0, 0, 0, 0, 14071213, 0, 33554431, 19483218, 2164802, 33554431, 0, 0, 0, 0, 0, 0, 1082401, 2164802, 0, 0, 33554431]

def S3 : List Nat :=
  [1082401, 2164802, 0, 0, 17043521, 549790, 12264242, 3247203, 3247203, 65, 1023, 30307228, 33553408, 548864, 25977624, 7576807, 4329604, 1, 31, 18, 19483218, 64, 992, 800, 27060025, 0, 0, 0, 0, 14071213, 4329604, 6494406, 2164802, 0, 33554431, 17318416, 17318416, 0, 0, 0, 0, 5412005, 2164802, 0, 0, 33554431]

def S4 : List Nat :=
  [5412005, 2164802, 0, 0, 17043521, 549790, 12264242, 7576807, 7576807, 4161, 32767, 25977624, 33521664, 524288, 17318416, 16236015, 8659208, 4097, 31775, 8210, 28142426, 64, 992, 800, 27060025, 0, 0, 0, 0, 5412005, 0, 6494406, 2164802, 0, 33554431, 25977624, 25977624, 8659208, 0, 0, 0, 5412005, 2164802, 8659208, 0, 33554431]

def S5 : List Nat :=
  [5412005, 2164802, 8659208, 0, 17043521, 549790, 12264242, 7576807, 16236015, 266305, 1048575, 17318416, 32505856, 0, 0, 33554431, 17318416, 4097, 31775, 8210, 28142426, 64, 992, 800, 27060025, 262144, 1015808, 720896, 23812822, 5412005, 0, 6494406, 2164802, 0, 9741609, 25977624, 8659208, 0, 17318416, 17318416, 33554431, 5412005, 2164802, 8659208, 33554431, 0]

def S6 : List Nat :=
  [5412005, 2164802, 8659208, 33554431, 17043521, 549790, 12264242, 7576807, 16236015, 266305, 1048575, 17318416, 32505856, 0, 0, 33554431, 17318416, 4097, 31775, 8210, 28142426, 64, 992, 800, 27060025, 262144, 1015808, 720896, 23812822, 5412005, 0, 6494406, 2164802, 0, 9741609, 25977624, 8659208, 0, 17318416, 17318416, 33554431, 5412005, 2164802, 8659208, 33554431, 0]

theorem r1 : round 5 2 753 rules (rules.map fun _ => 0) = S1 := by decide +kernel

theorem r2 : round 5 2 753 rules S1 = S2 := by decide +kernel

theorem r3 : round 5 2 753 rules S2 = S3 := by decide +kernel

theorem r4 : round 5 2 753 rules S3 = S4 := by decide +kernel

theorem r5 : round 5 2 753 rules S4 = S5 := by decide +kernel

theorem r6 : round 5 2 753 rules S5 = S6 := by decide +kernel

theorem iter_succ (n r m : Nat) (rs : List Rule) (k : Nat) (s : List Nat) :
    iter n r m rs (k + 1) s = iter n r m rs k (round n r m rs s) := rfl

theorem reach : iter 5 2 753 rules 6 (rules.map fun _ => 0) = S6 := by
  rw [iter_succ, r1, iter_succ, r2, iter_succ, r3, iter_succ, r4, iter_succ, r5, iter_succ, r6]
  rfl

theorem fixed : round 5 2 753 rules S6 = S6 := by decide +kernel

theorem iter_add (n r m : Nat) (rs : List Rule) (a : Nat) : ∀ (b : Nat) (s : List Nat),
    iter n r m rs (a + b) s = iter n r m rs a (iter n r m rs b s)
  | 0, s => rfl
  | b + 1, s => by
    show iter n r m rs (a + b + 1) s = iter n r m rs a (iter n r m rs b (round n r m rs s))
    rw [← iter_add n r m rs a b (round n r m rs s)]
    rfl

theorem iter_fixed : ∀ k : Nat, iter 5 2 753 rules k S6 = S6
  | 0 => rfl
  | k + 1 => by
    show iter 5 2 753 rules k (round 5 2 753 rules S6) = S6
    rw [fixed]
    exact iter_fixed k

theorem len : rules.length = 46 := by decide

theorem last : (getRel S6 46 == 2 ^ (5 ^ 2) - 1) = false := by decide +kernel

theorem run : iter 5 2 753 rules (rules.length * 5 ^ 2) (rules.map fun _ => 0) = S6 := by
  rw [len, show 46 * 5 ^ 2 = 1144 + 6 by norm_num, iter_add 5 2 753 rules 1144 6, reach,
    iter_fixed]

theorem answer_eq (n r m : Nat) (rs : List Rule) : answer n r m rs =
    (getRel (iter n r m rs (rs.length * n ^ r) (rs.map fun _ => 0)) rs.length == 2 ^ (n ^ r) - 1) :=
  rfl

theorem rejects : answer 5 2 753 rules = false := by
  rw [answer_eq, run, len]
  exact last

end PEqualNP.Outside.L_lib_7439

open PEqualNP.Outside.L_lib_7439 in
theorem PEqualNP.Outside.L_lib_7439 : (let T : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 42, PEqualNP.UniformTemplate.Rule.prev 43, PEqualNP.UniformTemplate.Rule.prev 44, PEqualNP.UniformTemplate.Rule.prev 45, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.or 1 2, PEqualNP.UniformTemplate.Rule.or 8 3, PEqualNP.UniformTemplate.Rule.and 5 9, PEqualNP.UniformTemplate.Rule.ex 1 10, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 6 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.and 12 16, PEqualNP.UniformTemplate.Rule.and 5 1, PEqualNP.UniformTemplate.Rule.ex 1 18, PEqualNP.UniformTemplate.Rule.and 7 19, PEqualNP.UniformTemplate.Rule.ex 2 20, PEqualNP.UniformTemplate.Rule.and 5 2, PEqualNP.UniformTemplate.Rule.ex 1 22, PEqualNP.UniformTemplate.Rule.and 7 23, PEqualNP.UniformTemplate.Rule.ex 2 24, PEqualNP.UniformTemplate.Rule.and 5 3, PEqualNP.UniformTemplate.Rule.ex 1 26, PEqualNP.UniformTemplate.Rule.and 7 27, PEqualNP.UniformTemplate.Rule.ex 2 28, PEqualNP.UniformTemplate.Rule.not 21, PEqualNP.UniformTemplate.Rule.and 17 30, PEqualNP.UniformTemplate.Rule.not 25, PEqualNP.UniformTemplate.Rule.and 21 32, PEqualNP.UniformTemplate.Rule.and 17 33, PEqualNP.UniformTemplate.Rule.not 29, PEqualNP.UniformTemplate.Rule.and 21 25, PEqualNP.UniformTemplate.Rule.and 36 35, PEqualNP.UniformTemplate.Rule.and 17 37, PEqualNP.UniformTemplate.Rule.and 36 29, PEqualNP.UniformTemplate.Rule.and 17 39, PEqualNP.UniformTemplate.Rule.ex 1 40, PEqualNP.UniformTemplate.Rule.or 1 31, PEqualNP.UniformTemplate.Rule.or 2 34, PEqualNP.UniformTemplate.Rule.or 3 38, PEqualNP.UniformTemplate.Rule.or 4 41, PEqualNP.UniformTemplate.Rule.not 45]
(PEqualNP.UniformTemplate.WellFormed 2 true T = true ∧
  PEqualNP.UniformTemplate.answer 5 2 753 T = false ∧
  PEqualNP.UniformTemplate.threeCol 5 753 = true)) := by
  exact ⟨formed, rejects, colour⟩

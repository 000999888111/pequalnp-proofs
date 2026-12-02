import PEqualNP.Defs
import PEqualNP.Defs.UniformTemplate

namespace PEqualNP.Outside.L_lib_7450_aux

open PEqualNP.UniformTemplate

private theorem iterate_add (n r m : ℕ) (T : List Rule) (a b : ℕ) (s : List Nat) :
    iter n r m T (a+b) s = iter n r m T b (iter n r m T a s) := by
  induction a generalizing s with
  | zero => simp [iter]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (round n r m T s)

private theorem iterate_fixed (n r m : ℕ) (T : List Rule) (s : List Nat)
    (h : round n r m T s = s) (k : ℕ) : iter n r m T k s = s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter, h, ih]

private theorem answer_of_fixed (n r m : ℕ) (T : List Rule) (k : ℕ) (s : List Nat)
    (bound : k ≤ T.length * n ^ r)
    (reach : iter n r m T k (T.map fun _ => 0) = s) (fixed : round n r m T s = s) :
    answer n r m T = (getRel s T.length == 2 ^ (n ^ r) - 1) := by
  have clock : T.length * n ^ r = k + (T.length * n ^ r - k) := by omega
  unfold answer
  rw [clock, iterate_add, reach, iterate_fixed _ _ _ _ _ fixed]


def rules : List Rule := [PEqualNP.UniformTemplate.Rule.prev 63, PEqualNP.UniformTemplate.Rule.prev 64, PEqualNP.UniformTemplate.Rule.prev 65, PEqualNP.UniformTemplate.Rule.prev 66, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.or 1 2, PEqualNP.UniformTemplate.Rule.or 8 3, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 5 1, PEqualNP.UniformTemplate.Rule.ex 1 11, PEqualNP.UniformTemplate.Rule.and 7 12, PEqualNP.UniformTemplate.Rule.ex 2 13, PEqualNP.UniformTemplate.Rule.and 5 2, PEqualNP.UniformTemplate.Rule.ex 1 15, PEqualNP.UniformTemplate.Rule.and 7 16, PEqualNP.UniformTemplate.Rule.ex 2 17, PEqualNP.UniformTemplate.Rule.and 5 3, PEqualNP.UniformTemplate.Rule.ex 1 19, PEqualNP.UniformTemplate.Rule.and 7 20, PEqualNP.UniformTemplate.Rule.ex 2 21, PEqualNP.UniformTemplate.Rule.and 14 18, PEqualNP.UniformTemplate.Rule.and 14 22, PEqualNP.UniformTemplate.Rule.and 18 22, PEqualNP.UniformTemplate.Rule.and 23 22, PEqualNP.UniformTemplate.Rule.and 10 26, PEqualNP.UniformTemplate.Rule.or 23 24, PEqualNP.UniformTemplate.Rule.or 28 25, PEqualNP.UniformTemplate.Rule.and 10 29, PEqualNP.UniformTemplate.Rule.or 14 18, PEqualNP.UniformTemplate.Rule.or 31 22, PEqualNP.UniformTemplate.Rule.and 10 32, PEqualNP.UniformTemplate.Rule.ex 1 27, PEqualNP.UniformTemplate.Rule.ex 1 30, PEqualNP.UniformTemplate.Rule.ex 1 33, PEqualNP.UniformTemplate.Rule.not 34, PEqualNP.UniformTemplate.Rule.not 35, PEqualNP.UniformTemplate.Rule.not 36, PEqualNP.UniformTemplate.Rule.and 37 30, PEqualNP.UniformTemplate.Rule.and 38 33, PEqualNP.UniformTemplate.Rule.and 39 10, PEqualNP.UniformTemplate.Rule.or 27 40, PEqualNP.UniformTemplate.Rule.or 41 42, PEqualNP.UniformTemplate.Rule.or 43 44, PEqualNP.UniformTemplate.Rule.and 5 45, PEqualNP.UniformTemplate.Rule.ex 1 46, PEqualNP.UniformTemplate.Rule.and 6 47, PEqualNP.UniformTemplate.Rule.ex 2 48, PEqualNP.UniformTemplate.Rule.not 49, PEqualNP.UniformTemplate.Rule.and 45 50, PEqualNP.UniformTemplate.Rule.not 14, PEqualNP.UniformTemplate.Rule.not 18, PEqualNP.UniformTemplate.Rule.not 22, PEqualNP.UniformTemplate.Rule.and 51 52, PEqualNP.UniformTemplate.Rule.and 14 53, PEqualNP.UniformTemplate.Rule.and 51 56, PEqualNP.UniformTemplate.Rule.and 23 54, PEqualNP.UniformTemplate.Rule.and 51 58, PEqualNP.UniformTemplate.Rule.and 23 22, PEqualNP.UniformTemplate.Rule.and 51 60, PEqualNP.UniformTemplate.Rule.ex 1 61, PEqualNP.UniformTemplate.Rule.or 1 55, PEqualNP.UniformTemplate.Rule.or 2 57, PEqualNP.UniformTemplate.Rule.or 3 59, PEqualNP.UniformTemplate.Rule.or 4 62, PEqualNP.UniformTemplate.Rule.not 66]

private def s0 : List Nat := rules.map fun _ => 0

private def s1 : List Nat := [0x0, 0x0, 0x0, 0x0, 0x810204081, 0x20c38f3e, 0x1c95aab30, 0x0, 0x0, 0xfffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffff, 0xfffffffff, 0xfffffffff, 0x0, 0x0, 0xfffffffff, 0x0, 0xfffffffff, 0xfffffffff, 0x810204081, 0xfffffffff, 0x20c38f3e, 0xfbefbefbe, 0x41041041, 0x41041041, 0xfffffffff, 0xfffffffff, 0xfffffffff, 0x41041041, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x41041041, 0x0, 0x0, 0x0, 0xfffffffff]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step1 : round 6 2 7796 rules s0 = s1 := by
  decide +kernel

private def s2 : List Nat := [0x41041041, 0x0, 0x0, 0x0, 0x810204081, 0x20c38f3e, 0x1c95aab30, 0x41041041, 0x41041041, 0xfbefbefbe, 0x1, 0x3f, 0x30, 0xc30c30c30, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xc30c30c30, 0xc30c30c30, 0xc30c30c30, 0x0, 0x0, 0xfffffffff, 0xfffffffff, 0xfffffffff, 0x0, 0x0, 0xc30c30c30, 0x0, 0x0, 0xc30c30c30, 0xc30c30c30, 0x810000000, 0xfff000000, 0x20000000, 0x820820820, 0x7df7df7df, 0x410410410, 0x3cf3cf3cf, 0xfffffffff, 0xfffffffff, 0x0, 0xc30c30c30, 0x410410410, 0x0, 0x0, 0x0, 0x0, 0x0, 0x41041041, 0x410410410, 0x0, 0x0, 0xfffffffff]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step2 : round 6 2 7796 rules s1 = s2 := by
  decide +kernel

private def s3 : List Nat := [0x41041041, 0x410410410, 0x0, 0x0, 0x810204081, 0x20c38f3e, 0x1c95aab30, 0x451451451, 0x451451451, 0xbaebaebae, 0x1, 0x3f, 0x30, 0xc30c30c30, 0x10000000, 0x3f000000, 0x9000000, 0x249249249, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xe79e79e79, 0xe79e79e79, 0xa28a28a28, 0x0, 0x0, 0xfffffffff, 0xfffffffff, 0xfffffffff, 0x0, 0x0, 0xa28a28a28, 0x0, 0x0, 0xa28a28a28, 0xa28a28a28, 0x800200000, 0xfc0fc0000, 0xc00000, 0xc30c30c30, 0x3cf3cf3cf, 0x208208208, 0x3cf3cf3cf, 0xdb6db6db6, 0xfffffffff, 0x208208208, 0xc30c30c30, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x249249249, 0x410410410, 0x0, 0x0, 0xfffffffff]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step3 : round 6 2 7796 rules s2 = s3 := by
  decide +kernel

private def s4 : List Nat := [0x249249249, 0x410410410, 0x0, 0x0, 0x810204081, 0x20c38f3e, 0x1c95aab30, 0x659659659, 0x659659659, 0x9a69a69a6, 0x200001, 0xfc003f, 0x580030, 0xdb6db6db6, 0x10000000, 0x3f000000, 0x9000000, 0x249249249, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffff, 0xfffffffff, 0x9a69a69a6, 0x0, 0x0, 0xfffffffff, 0xfffffffff, 0xfffffffff, 0x0, 0x0, 0x9a69a69a6, 0x0, 0x0, 0x9a69a69a6, 0x9a69a69a6, 0x800004080, 0xfc003ffc0, 0x38f00, 0xf3cf3cf3c, 0xc30c30c3, 0x82082082, 0x249249249, 0xdb6db6db6, 0xfffffffff, 0x0, 0xdb6db6db6, 0x82082082, 0x0, 0x0, 0x0, 0x0, 0x0, 0x249249249, 0x492492492, 0x0, 0x0, 0xfffffffff]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step4 : round 6 2 7796 rules s3 = s4 := by
  decide +kernel

private def s5 : List Nat := [0x249249249, 0x492492492, 0x0, 0x0, 0x810204081, 0x20c38f3e, 0x1c95aab30, 0x6db6db6db, 0x6db6db6db, 0x924924924, 0x200001, 0xfc003f, 0x580030, 0xdb6db6db6, 0x10000080, 0x3f000fc0, 0x9000b00, 0xb6db6db6d, 0x0, 0x0, 0x0, 0x0, 0x924924924, 0x0, 0x0, 0x0, 0x0, 0x924924924, 0x924924924, 0x924924924, 0xfffffffff, 0xfffffffff, 0x924924924, 0x0, 0xfffffffff, 0xfffffffff, 0xfffffffff, 0x0, 0x0, 0x924924924, 0x0, 0x0, 0x924924924, 0x0, 0x924924924, 0x800004000, 0xfc003f000, 0x38000, 0xe38e38e38, 0x1c71c71c7, 0x104104104, 0x249249249, 0x492492492, 0xfffffffff, 0x0, 0x492492492, 0x0, 0x924924924, 0x104104104, 0x0, 0x0, 0x0, 0x249249249, 0x492492492, 0x104104104, 0x0, 0xfffffffff]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step5 : round 6 2 7796 rules s4 = s5 := by
  decide +kernel

private def s6 : List Nat := [0x249249249, 0x492492492, 0x104104104, 0x0, 0x810204081, 0x20c38f3e, 0x1c95aab30, 0x6db6db6db, 0x7df7df7df, 0x820820820, 0x200001, 0xfc003f, 0x580030, 0xdb6db6db6, 0x10000080, 0x3f000fc0, 0x9000b00, 0xb6db6db6d, 0x4000, 0x3f000, 0x2a000, 0xaaaaaaaaa, 0x924924924, 0x8a28a28a2, 0xa28a28a28, 0x820820820, 0x820820820, 0x9a69a69a6, 0xbaebaebae, 0x820820820, 0xfffffffff, 0xfffffffff, 0x820820820, 0xfffffffff, 0xfffffffff, 0xfffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x820820820, 0x0, 0x820820820, 0x800000000, 0xfc0000000, 0x0, 0x0, 0xfffffffff, 0x820820820, 0x249249249, 0x492492492, 0x555555555, 0x0, 0x492492492, 0x0, 0x104104104, 0x0, 0x820820820, 0x820820820, 0xfffffffff, 0x249249249, 0x492492492, 0x104104104, 0xfffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step6 : round 6 2 7796 rules s5 = s6 := by
  decide +kernel

private def s7 : List Nat := [0x249249249, 0x492492492, 0x104104104, 0xfffffffff, 0x810204081, 0x20c38f3e, 0x1c95aab30, 0x6db6db6db, 0x7df7df7df, 0x820820820, 0x200001, 0xfc003f, 0x580030, 0xdb6db6db6, 0x10000080, 0x3f000fc0, 0x9000b00, 0xb6db6db6d, 0x4000, 0x3f000, 0x2a000, 0xaaaaaaaaa, 0x924924924, 0x8a28a28a2, 0xa28a28a28, 0x820820820, 0x820820820, 0x9a69a69a6, 0xbaebaebae, 0x820820820, 0xfffffffff, 0xfffffffff, 0x820820820, 0xfffffffff, 0xfffffffff, 0xfffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x820820820, 0x0, 0x820820820, 0x800000000, 0xfc0000000, 0x0, 0x0, 0xfffffffff, 0x820820820, 0x249249249, 0x492492492, 0x555555555, 0x0, 0x492492492, 0x0, 0x104104104, 0x0, 0x820820820, 0x820820820, 0xfffffffff, 0x249249249, 0x492492492, 0x104104104, 0xfffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step7 : round 6 2 7796 rules s6 = s7 := by
  decide +kernel

private theorem reached0 : iter 6 2 7796 rules 0 s0 = s0 := rfl

private theorem reached1 : iter 6 2 7796 rules 1 s0 = s1 := by
  calc
    _ = iter 6 2 7796 rules 1 (iter 6 2 7796 rules 0 s0) := iterate_add _ _ _ _ 0 1 _
    _ = _ := by
      rw [reached0]
      exact step1

private theorem reached2 : iter 6 2 7796 rules 2 s0 = s2 := by
  calc
    _ = iter 6 2 7796 rules 1 (iter 6 2 7796 rules 1 s0) := iterate_add _ _ _ _ 1 1 _
    _ = _ := by
      rw [reached1]
      exact step2

private theorem reached3 : iter 6 2 7796 rules 3 s0 = s3 := by
  calc
    _ = iter 6 2 7796 rules 1 (iter 6 2 7796 rules 2 s0) := iterate_add _ _ _ _ 2 1 _
    _ = _ := by
      rw [reached2]
      exact step3

private theorem reached4 : iter 6 2 7796 rules 4 s0 = s4 := by
  calc
    _ = iter 6 2 7796 rules 1 (iter 6 2 7796 rules 3 s0) := iterate_add _ _ _ _ 3 1 _
    _ = _ := by
      rw [reached3]
      exact step4

private theorem reached5 : iter 6 2 7796 rules 5 s0 = s5 := by
  calc
    _ = iter 6 2 7796 rules 1 (iter 6 2 7796 rules 4 s0) := iterate_add _ _ _ _ 4 1 _
    _ = _ := by
      rw [reached4]
      exact step5

private theorem reached6 : iter 6 2 7796 rules 6 s0 = s6 := by
  calc
    _ = iter 6 2 7796 rules 1 (iter 6 2 7796 rules 5 s0) := iterate_add _ _ _ _ 5 1 _
    _ = _ := by
      rw [reached5]
      exact step6

private theorem reached7 : iter 6 2 7796 rules 7 s0 = s7 := by
  calc
    _ = iter 6 2 7796 rules 1 (iter 6 2 7796 rules 6 s0) := iterate_add _ _ _ _ 6 1 _
    _ = _ := by
      rw [reached6]
      exact step7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem stable : round 6 2 7796 rules s7 = s7 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem answer_checked : answer 6 2 7796 rules = false := by
  rw [answer_of_fixed _ _ _ _ 7 s7 (by decide) reached7 stable]
  decide

end PEqualNP.Outside.L_lib_7450_aux

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_7450 : let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 63, PEqualNP.UniformTemplate.Rule.prev 64, PEqualNP.UniformTemplate.Rule.prev 65, PEqualNP.UniformTemplate.Rule.prev 66, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.or 1 2, PEqualNP.UniformTemplate.Rule.or 8 3, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 5 1, PEqualNP.UniformTemplate.Rule.ex 1 11, PEqualNP.UniformTemplate.Rule.and 7 12, PEqualNP.UniformTemplate.Rule.ex 2 13, PEqualNP.UniformTemplate.Rule.and 5 2, PEqualNP.UniformTemplate.Rule.ex 1 15, PEqualNP.UniformTemplate.Rule.and 7 16, PEqualNP.UniformTemplate.Rule.ex 2 17, PEqualNP.UniformTemplate.Rule.and 5 3, PEqualNP.UniformTemplate.Rule.ex 1 19, PEqualNP.UniformTemplate.Rule.and 7 20, PEqualNP.UniformTemplate.Rule.ex 2 21, PEqualNP.UniformTemplate.Rule.and 14 18, PEqualNP.UniformTemplate.Rule.and 14 22, PEqualNP.UniformTemplate.Rule.and 18 22, PEqualNP.UniformTemplate.Rule.and 23 22, PEqualNP.UniformTemplate.Rule.and 10 26, PEqualNP.UniformTemplate.Rule.or 23 24, PEqualNP.UniformTemplate.Rule.or 28 25, PEqualNP.UniformTemplate.Rule.and 10 29, PEqualNP.UniformTemplate.Rule.or 14 18, PEqualNP.UniformTemplate.Rule.or 31 22, PEqualNP.UniformTemplate.Rule.and 10 32, PEqualNP.UniformTemplate.Rule.ex 1 27, PEqualNP.UniformTemplate.Rule.ex 1 30, PEqualNP.UniformTemplate.Rule.ex 1 33, PEqualNP.UniformTemplate.Rule.not 34, PEqualNP.UniformTemplate.Rule.not 35, PEqualNP.UniformTemplate.Rule.not 36, PEqualNP.UniformTemplate.Rule.and 37 30, PEqualNP.UniformTemplate.Rule.and 38 33, PEqualNP.UniformTemplate.Rule.and 39 10, PEqualNP.UniformTemplate.Rule.or 27 40, PEqualNP.UniformTemplate.Rule.or 41 42, PEqualNP.UniformTemplate.Rule.or 43 44, PEqualNP.UniformTemplate.Rule.and 5 45, PEqualNP.UniformTemplate.Rule.ex 1 46, PEqualNP.UniformTemplate.Rule.and 6 47, PEqualNP.UniformTemplate.Rule.ex 2 48, PEqualNP.UniformTemplate.Rule.not 49, PEqualNP.UniformTemplate.Rule.and 45 50, PEqualNP.UniformTemplate.Rule.not 14, PEqualNP.UniformTemplate.Rule.not 18, PEqualNP.UniformTemplate.Rule.not 22, PEqualNP.UniformTemplate.Rule.and 51 52, PEqualNP.UniformTemplate.Rule.and 14 53, PEqualNP.UniformTemplate.Rule.and 51 56, PEqualNP.UniformTemplate.Rule.and 23 54, PEqualNP.UniformTemplate.Rule.and 51 58, PEqualNP.UniformTemplate.Rule.and 23 22, PEqualNP.UniformTemplate.Rule.and 51 60, PEqualNP.UniformTemplate.Rule.ex 1 61, PEqualNP.UniformTemplate.Rule.or 1 55, PEqualNP.UniformTemplate.Rule.or 2 57, PEqualNP.UniformTemplate.Rule.or 3 59, PEqualNP.UniformTemplate.Rule.or 4 62, PEqualNP.UniformTemplate.Rule.not 66]; PEqualNP.UniformTemplate.WellFormed 2 true T = true ∧ PEqualNP.UniformTemplate.answer 6 2 7796 T = false ∧ PEqualNP.UniformTemplate.threeCol 6 7796 = true := by
  exact ⟨by decide +kernel, PEqualNP.Outside.L_lib_7450_aux.answer_checked, by decide +kernel⟩

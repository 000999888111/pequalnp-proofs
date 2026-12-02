import PEqualNP.Defs
import PEqualNP.Defs.UniformTemplate

namespace PEqualNP.Outside.L_lib_7435_aux
open PEqualNP.UniformTemplate

def T : List Rule := [.prev 3, .not 1, .and 2 2]

theorem roundLast (n m : ℕ) (s : List Nat) :
    getRel (round n 1 m T s) 3 = (2^n-1) ^^^ getRel s 3 := by
  simp [T, PEqualNP.UniformTemplate.round, evalRule, getRel]

theorem iterLast (n m k : ℕ) (s : List Nat) :
    getRel (iter n 1 m T k s) 3 =
      if k % 2 = 0 then getRel s 3 else (2^n-1) ^^^ getRel s 3 := by
  induction k generalizing s with
  | zero => simp [iter]
  | succ k ih =>
    rw [iter, ih, roundLast]
    by_cases h : k % 2 = 0
    · have h' : (k + 1) % 2 ≠ 0 := by omega
      simp [h, h']
    · have h' : (k + 1) % 2 = 0 := by omega
      simp [h, h']

end PEqualNP.Outside.L_lib_7435_aux

open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_7435_aux

theorem PEqualNP.Outside.L_lib_7435 : (∀ n m : ℕ, 1 ≤ n →
  (PEqualNP.UniformTemplate.answer n 1 m
      [PEqualNP.UniformTemplate.Rule.prev 3, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.and 2 2] = true ↔
   n % 2 = 1)) := by
  intro n m hn
  have hp : (2 : ℕ) ^ n - 1 ≠ 0 := by
    have h : 2 ≤ 2 ^ n := by
      calc
        2 = 2 ^ (1 : ℕ) := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by decide) hn
    omega
  change answer n 1 m T = true ↔ _
  unfold answer
  change (getRel (iter n 1 m T (3 * n^1) [0,0,0]) 3 == 2^(n^1)-1) = true ↔ _
  rw [iterLast]
  simp only [pow_one]
  change ((if (3*n) % 2 = 0 then 0 else (2^n-1) ^^^ 0) == 2^n-1) = true ↔ _
  by_cases h : n % 2 = 1
  · have h' : (3*n) % 2 ≠ 0 := by omega
    simp [h, h']
  · have h' : (3*n) % 2 = 0 := by omega
    simp [h, h', Ne.symm hp]

import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds
namespace PEqualNP.Outside.L_meta_95449

def tbl : List ℕ := [12297829379609722880, 18446744072277895850, 14699973487531969536, 18432388630850633676, 17361376567555522560, 18446727516610621680, 13835058058503389184, 18226291996584102912, 18432372086636605632, 18446744060824649724, 12288248054896656384, 18441953411349672128, 18226291995169556480, 18446744073692442282, 9223372036854775808, 16899934076545269760, 18221783997493575680, 18446461409025652928, 18446744060807540392, 18446744073709551614, 16753531353454084096, 18368186720584761344, 18446461400418674816, 18446744069414518504, 18441939796013647872]

def gs : List Gate := [
  ⟨.and, [0, 5]⟩,
  ⟨.or, [0, 5]⟩,
  ⟨.and, [1, 3]⟩,
  ⟨.or, [1, 3]⟩,
  ⟨.and, [2, 4]⟩,
  ⟨.or, [2, 4]⟩,
  ⟨.and, [8, 10]⟩,
  ⟨.or, [8, 10]⟩,
  ⟨.and, [9, 11]⟩,
  ⟨.or, [9, 11]⟩,
  ⟨.and, [6, 14]⟩,
  ⟨.or, [6, 14]⟩,
  ⟨.and, [13, 7]⟩,
  ⟨.or, [13, 7]⟩,
  ⟨.and, [16, 12]⟩,
  ⟨.or, [16, 12]⟩,
  ⟨.and, [18, 17]⟩,
  ⟨.or, [18, 17]⟩,
  ⟨.and, [15, 19]⟩,
  ⟨.or, [15, 19]⟩,
  ⟨.and, [21, 22]⟩,
  ⟨.or, [21, 22]⟩,
  ⟨.and, [23, 24]⟩,
  ⟨.or, [23, 24]⟩,
  ⟨.or, [6, 8]⟩,
  ⟨.and, [7, 9]⟩,
  ⟨.and, [30, 31]⟩,
  ⟨.or, [30, 31]⟩,
  ⟨.and, [4, 33]⟩,
  ⟨.or, [32, 34]⟩]

def outw (j : Fin 25) : ℕ := if j.val < 24 then j.val + 6 else 35

lemma core : ∀ (j : Fin 25) (a b c d e g : Bool),
    Circuit.eval ⟨gs, outw j⟩ [a, b, c, d, e, g] = Nat.testBit (tbl.getD (j : ℕ) 0)
      ((if a = true then 1 else 0) + (if b = true then 2 else 0) + (if c = true then 4 else 0) +
       (if d = true then 8 else 0) + (if e = true then 16 else 0) + (if g = true then 32 else 0)) := by
  decide +kernel

end PEqualNP.Outside.L_meta_95449

theorem PEqualNP.Outside.L_meta_95449 : ∃ f : Fin 25 → (Fin 6 → Bool) → Bool, (∀ (j : Fin 25) (x : Fin 6 → Bool), f j x = Nat.testBit ([12297829379609722880, 18446744072277895850, 14699973487531969536, 18432388630850633676, 17361376567555522560, 18446727516610621680, 13835058058503389184, 18226291996584102912, 18432372086636605632, 18446744060824649724, 12288248054896656384, 18441953411349672128, 18226291995169556480, 18446744073692442282, 9223372036854775808, 16899934076545269760, 18221783997493575680, 18446461409025652928, 18446744060807540392, 18446744073709551614, 16753531353454084096, 18368186720584761344, 18446461400418674816, 18446744069414518504, 18441939796013647872].getD (j : ℕ) 0) (Finset.sum Finset.univ (fun i : Fin 6 => if x i = true then 2 ^ (i : ℕ) else 0))) ∧ ∃ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin 25 → ℕ), gates.length ≤ 30 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ (∀ (j : Fin 25) (x : Fin 6 → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out j⟩ (List.ofFn x) = f j x) := by
  refine ⟨_, fun _ _ => rfl, PEqualNP.Outside.L_meta_95449.gs, PEqualNP.Outside.L_meta_95449.outw, by decide, ?_, ?_, ?_⟩
  · intro k g h a ha
    have hk : k < 30 := by
      by_contra hc
      rw [List.getElem?_eq_none (by simp [PEqualNP.Outside.L_meta_95449.gs]; omega)] at h
      cases h
    revert a
    interval_cases k <;> simp [PEqualNP.Outside.L_meta_95449.gs] at h <;> subst h <;> decide
  · intro g hg
    simp [PEqualNP.Outside.L_meta_95449.gs] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · intro j x
    have := PEqualNP.Outside.L_meta_95449.core j (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.sum_univ_six]
    convert this using 3 <;> rfl

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58339
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def W : List Gate := [⟨.or, [1, 2]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [6, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [15, 17]⟩]

theorem c1 : FanInTwo ⟨W, 18⟩ := by simp [FanInTwo, W]
theorem c2 : (⟨W, 18⟩ : Circuit).size ≤ 13 := by decide
theorem c3 : ∀ i j : Fin 6, (⟨W, 18⟩ : Circuit).eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (277007023 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by decide +kernel

end PEqualNP.Outside.L_meta_58339

open PEqualNP.Outside.L_meta_58339 in
theorem PEqualNP.Outside.L_meta_58339 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (277007023 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨⟨W, 18⟩, c1, c2, c3⟩

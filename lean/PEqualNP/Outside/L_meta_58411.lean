import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58411
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def W : List Gate := [⟨.or, [0, 1]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [8, 13]⟩, ⟨.not, [13]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [6, 15]⟩, ⟨.or, [11, 16]⟩, ⟨.and, [17, 18]⟩]

theorem c1 : FanInTwo ⟨W, 19⟩ := by simp [FanInTwo, W]
theorem c2 : (⟨W, 19⟩ : Circuit).size ≤ 14 := by decide
theorem c3 : ∀ i j : Fin 6, (⟨W, 19⟩ : Circuit).eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2115381 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by decide +kernel

end PEqualNP.Outside.L_meta_58411

open PEqualNP.Outside.L_meta_58411 in
theorem PEqualNP.Outside.L_meta_58411 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2115381 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨⟨W, 19⟩, c1, c2, c3⟩

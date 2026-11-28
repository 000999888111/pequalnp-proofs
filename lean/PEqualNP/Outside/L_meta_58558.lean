import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58558
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def W : List Gate := [⟨.and, [0, 4]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.not, [16]⟩, ⟨.and, [15, 17]⟩]

theorem c1 : FanInTwo ⟨W, 18⟩ := by simp [FanInTwo, W]
theorem c2 : (⟨W, 18⟩ : Circuit).size ≤ 14 := by decide
theorem c3 : ∀ i j : Fin 6, (⟨W, 18⟩ : Circuit).eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2215102 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by decide +kernel

end PEqualNP.Outside.L_meta_58558

open PEqualNP.Outside.L_meta_58558 in
theorem PEqualNP.Outside.L_meta_58558 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2215102 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨⟨W, 18⟩, c1, c2, c3⟩

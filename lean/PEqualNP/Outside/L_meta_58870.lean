import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58870

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.and, [0, 9]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.and, [1, 8]⟩, ⟨GateOp.and, [4, 8]⟩, ⟨GateOp.or, [6, 14]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.and, [12, 16]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [10, 19]⟩], 20⟩

theorem wit_ok : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

set_option maxRecDepth 100000 in
theorem main_aux : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180266 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨wit, wit_ok, by decide, ?_⟩
  decide +kernel

end PEqualNP.Outside.L_meta_58870

theorem PEqualNP.Outside.L_meta_58870 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180266 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  PEqualNP.Outside.L_meta_58870.main_aux

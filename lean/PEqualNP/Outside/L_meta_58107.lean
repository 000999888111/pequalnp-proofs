import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58107

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.and, [0, 1]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [6, 13]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.or, [3, 15]⟩, ⟨GateOp.and, [9, 16]⟩, ⟨GateOp.or, [14, 17]⟩], 18⟩

theorem wit_ok : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

set_option maxRecDepth 100000 in
theorem main_aux : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4378170 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨wit, wit_ok, by decide, ?_⟩
  decide +kernel

end PEqualNP.Outside.L_meta_58107

theorem PEqualNP.Outside.L_meta_58107 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4378170 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  PEqualNP.Outside.L_meta_58107.main_aux

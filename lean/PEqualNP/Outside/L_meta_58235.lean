import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58235

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.and, [4, 6]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.and, [5, 14]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [9, 16]⟩, ⟨GateOp.not, [17]⟩], 18⟩

theorem wit_ok : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

set_option maxRecDepth 100000 in
theorem main_aux : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270583989 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨wit, wit_ok, by decide, ?_⟩
  decide +kernel

end PEqualNP.Outside.L_meta_58235

theorem PEqualNP.Outside.L_meta_58235 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270583989 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  PEqualNP.Outside.L_meta_58235.main_aux

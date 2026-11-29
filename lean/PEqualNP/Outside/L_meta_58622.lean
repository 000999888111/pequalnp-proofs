import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58622

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.and, [3, 4]⟩, ⟨GateOp.and, [2, 4]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.and, [1, 9]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.and, [8, 12]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.and, [6, 13]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [14, 18]⟩], 19⟩

theorem wit_ok : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

set_option maxRecDepth 100000 in
theorem main_aux : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6408624 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨wit, wit_ok, by decide, ?_⟩
  decide +kernel

end PEqualNP.Outside.L_meta_58622

theorem PEqualNP.Outside.L_meta_58622 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6408624 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  PEqualNP.Outside.L_meta_58622.main_aux

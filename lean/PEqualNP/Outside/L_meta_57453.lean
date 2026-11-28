import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57453

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.and, [7, 8]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [4, 9]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.or, [13, 16]⟩], 17⟩

theorem wit_ok : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

set_option maxRecDepth 100000 in
theorem main_aux : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311742 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨wit, wit_ok, by decide, ?_⟩
  decide +kernel

end PEqualNP.Outside.L_meta_57453

theorem PEqualNP.Outside.L_meta_57453 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311742 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  PEqualNP.Outside.L_meta_57453.main_aux

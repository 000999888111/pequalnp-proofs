import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58404

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.and, [4, 10]⟩, ⟨GateOp.and, [1, 9]⟩, ⟨GateOp.and, [2, 8]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.and, [14, 18]⟩], 19⟩

theorem wit_ok : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

set_option maxRecDepth 100000 in
theorem main_aux : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114876 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨wit, wit_ok, by decide, ?_⟩
  decide +kernel

end PEqualNP.Outside.L_meta_58404

theorem PEqualNP.Outside.L_meta_58404 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114876 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  PEqualNP.Outside.L_meta_58404.main_aux

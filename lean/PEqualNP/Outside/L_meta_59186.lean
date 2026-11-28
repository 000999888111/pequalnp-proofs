import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59186

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.and, [8, 12]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.and, [4, 14]⟩, ⟨GateOp.or, [3, 11]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [9, 16]⟩, ⟨GateOp.not, [17]⟩, ⟨GateOp.or, [9, 19]⟩, ⟨GateOp.and, [18, 20]⟩], 21⟩

theorem wit_ok : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

set_option maxRecDepth 100000 in
theorem main_aux : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270666541 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨wit, wit_ok, by decide, ?_⟩
  decide +kernel

end PEqualNP.Outside.L_meta_59186

theorem PEqualNP.Outside.L_meta_59186 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270666541 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  PEqualNP.Outside.L_meta_59186.main_aux

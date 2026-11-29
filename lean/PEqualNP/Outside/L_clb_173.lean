import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_173

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [0, 6]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [8, 13]⟩, ⟨GateOp.or, [1, 7]⟩, ⟨GateOp.and, [11, 15]⟩, ⟨GateOp.or, [12, 16]⟩, ⟨GateOp.and, [8, 11]⟩, ⟨GateOp.and, [7, 13]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.or, [10, 20]⟩, ⟨GateOp.or, [14, 17]⟩], 22⟩

theorem wit_ok : Monotone2 wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

set_option maxRecDepth 100000 in
theorem main_aux : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 15 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (892 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((892 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } := by
  refine ⟨wit, wit_ok, by decide, by decide, 21, by decide, ?_, ?_⟩ <;> decide +kernel

end PEqualNP.Outside.L_clb_173

theorem PEqualNP.Outside.L_clb_173 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 15 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (892 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((892 : ℕ).testBit (4 * u.val + v.val))) { C with output := j }) :=
  PEqualNP.Outside.L_clb_173.main_aux

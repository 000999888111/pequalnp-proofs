import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58138

open PEqualNP.CircuitLowerBounds

private def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [7]⟩,
    ⟨.and, [5, 8]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [3, 10]⟩, ⟨.not, [11]⟩,
    ⟨.or, [1, 2]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [13, 15]⟩,
    ⟨.or, [14, 16]⟩, ⟨.not, [17]⟩], 18⟩

private theorem witness_fanInTwo : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst g <;> simp

private theorem witness_eval : ∀ i j : Fin 6,
    witness.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (6376889 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_58138

theorem PEqualNP.Outside.L_meta_58138 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6376889 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58138.witness, PEqualNP.Outside.L_meta_58138.witness_fanInTwo,
    by decide, PEqualNP.Outside.L_meta_58138.witness_eval⟩

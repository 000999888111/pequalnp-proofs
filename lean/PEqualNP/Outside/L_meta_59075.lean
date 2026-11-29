import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59075

open PEqualNP.CircuitLowerBounds

private def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 8]⟩,
    ⟨.or, [1, 2]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [5, 12]⟩,
    ⟨.not, [13]⟩, ⟨.and, [4, 10]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [9, 15]⟩,
    ⟨.or, [16, 17]⟩, ⟨.or, [14, 18]⟩, ⟨.not, [19]⟩], 20⟩

private theorem witness_fanIn : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst g <;> simp

private theorem witness_eval (i j : Fin 6) :
    witness.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (274909886 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_59075

theorem PEqualNP.Outside.L_meta_59075 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274909886 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨PEqualNP.Outside.L_meta_59075.witness, PEqualNP.Outside.L_meta_59075.witness_fanIn,
    by decide, PEqualNP.Outside.L_meta_59075.witness_eval⟩

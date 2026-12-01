import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53742

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.and, [0, 8]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [0, 6]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [9, 13]⟩], 14⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 65536 in
theorem witness_eval : ∀ i j : Fin 6, witness.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (35902 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_53742

theorem PEqualNP.Outside.L_meta_53742 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 9 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (35902 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_53742.witness, PEqualNP.Outside.L_meta_53742.witness_gates, by decide, PEqualNP.Outside.L_meta_53742.witness_eval⟩

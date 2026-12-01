import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53790

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [5, 6]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [6, 2]⟩, ⟨GateOp.and, [4, 3]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.and, [6, 2]⟩, ⟨GateOp.or, [12, 0]⟩, ⟨GateOp.and, [14, 8]⟩, ⟨GateOp.or, [15, 11]⟩], 16⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 65536 in
theorem witness_eval : ∀ i j : Fin 6, witness.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4294972 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_53790

theorem PEqualNP.Outside.L_meta_53790 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4294972 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_53790.witness, PEqualNP.Outside.L_meta_53790.witness_gates, by decide, PEqualNP.Outside.L_meta_53790.witness_eval⟩

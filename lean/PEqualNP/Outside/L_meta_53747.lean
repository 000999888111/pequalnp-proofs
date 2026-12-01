import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53747

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.and, [7, 9]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.and, [6, 11]⟩, ⟨GateOp.and, [1, 8]⟩, ⟨GateOp.or, [12, 13]⟩], 14⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 65536 in
theorem witness_eval : ∀ i j : Fin 6, witness.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (100918 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_53747

theorem PEqualNP.Outside.L_meta_53747 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 9 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (100918 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_53747.witness, PEqualNP.Outside.L_meta_53747.witness_gates, by decide, PEqualNP.Outside.L_meta_53747.witness_eval⟩

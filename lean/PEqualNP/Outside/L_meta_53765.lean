import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53765

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.and, [8, 11]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.and, [9, 13]⟩, ⟨GateOp.or, [12, 14]⟩], 15⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 65536 in
theorem witness_eval : ∀ i j : Fin 6, witness.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (34622 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_53765

theorem PEqualNP.Outside.L_meta_53765 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (34622 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_53765.witness, PEqualNP.Outside.L_meta_53765.witness_gates, by decide, PEqualNP.Outside.L_meta_53765.witness_eval⟩

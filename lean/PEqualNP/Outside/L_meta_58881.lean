import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58881

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [0, 8]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.and, [1, 14]⟩, ⟨GateOp.and, [2, 4]⟩, ⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

theorem ok0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_58881

theorem PEqualNP.Outside.L_meta_58881 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180897 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58881.C0, PEqualNP.Outside.L_meta_58881.ok0, by decide, by decide +kernel⟩

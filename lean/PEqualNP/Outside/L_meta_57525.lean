import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57525

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.and, [3, 9]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [9, 11]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.and, [1, 14]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [8, 16]⟩], 17⟩

theorem ok0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_57525

theorem PEqualNP.Outside.L_meta_57525 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6408638 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_57525.C0, PEqualNP.Outside.L_meta_57525.ok0, by decide, by decide +kernel⟩

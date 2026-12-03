import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132400

-- A circuit of 13 gates of AND, OR and NOT for the edge function, checked on all 64 inputs.

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 16]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 17]⟩], 18⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
theorem eval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (9223569070631985247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by decide +kernel

end PEqualNP.Outside.L_meta_132400

theorem PEqualNP.Outside.L_meta_132400 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223569070631985247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132400.C, PEqualNP.Outside.L_meta_132400.fan, by decide, PEqualNP.Outside.L_meta_132400.eval⟩

import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16829

-- A circuit of 12 gates of AND, OR and NOT for the edge function, checked on all 64 inputs.

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 16]⟩], 17⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
theorem eval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (23978582512365728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by decide +kernel

end PEqualNP.Outside.L_lib_16829

theorem PEqualNP.Outside.L_lib_16829 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23978582512365728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_lib_16829.C, PEqualNP.Outside.L_lib_16829.fan, by decide, PEqualNP.Outside.L_lib_16829.eval⟩

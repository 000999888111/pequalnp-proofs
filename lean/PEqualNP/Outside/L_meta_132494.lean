import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132494

-- A circuit of 12 gates of AND, OR and NOT for the edge function, checked on all 64 inputs.

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 16]⟩], 17⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
theorem eval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (18446742977650427137 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by decide +kernel

end PEqualNP.Outside.L_meta_132494

theorem PEqualNP.Outside.L_meta_132494 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742977650427137 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132494.C, PEqualNP.Outside.L_meta_132494.fan, by decide, PEqualNP.Outside.L_meta_132494.eval⟩

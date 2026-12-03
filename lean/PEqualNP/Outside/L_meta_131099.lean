import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131099_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 0]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 16]⟩], 17⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_131099_aux

theorem PEqualNP.Outside.L_meta_131099 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8641972007730872200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact ⟨PEqualNP.Outside.L_meta_131099_aux.C0, PEqualNP.Outside.L_meta_131099_aux.fan, by decide, by decide +kernel⟩

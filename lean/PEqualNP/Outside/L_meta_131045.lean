import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131045_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.not, [1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 0]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 15]⟩], 16⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_131045_aux

theorem PEqualNP.Outside.L_meta_131045 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9871890381249508336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact ⟨PEqualNP.Outside.L_meta_131045_aux.C0, PEqualNP.Outside.L_meta_131045_aux.fan, by decide, by decide +kernel⟩

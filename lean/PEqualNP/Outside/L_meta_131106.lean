import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_131106_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [1]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131106_aux

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem PEqualNP.Outside.L_meta_131106 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297677057152196615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_meta_131106_aux.witness, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_131106_aux.witness]

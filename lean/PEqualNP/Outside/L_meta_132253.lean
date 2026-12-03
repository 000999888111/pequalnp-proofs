import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132253_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132253_aux

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem PEqualNP.Outside.L_meta_132253 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11791272637495185407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  refine ⟨PEqualNP.Outside.L_meta_132253_aux.witness, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_132253_aux.witness]

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140172_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [8, 3]⟩], 9⟩

theorem witness_mono : Monotone2 witness := by
  simp [Monotone2, witness]

theorem witness_fanin : FanInTwo witness := by
  simp [FanInTwo, witness]

end PEqualNP.Outside.L_meta_140172_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140172 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441395830107471820 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140172_aux.witness, PEqualNP.Outside.L_meta_140172_aux.witness_fanin, by decide, ?_⟩
  decide +kernel

import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131147_aux

open PEqualNP.CircuitLowerBounds

private def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [0, 1]⟩,
    ⟨.and, [0, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 9]⟩,
    ⟨.or, [6, 7]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [5, 10]⟩,
    ⟨.not, [12]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131147_aux

open PEqualNP.Outside.L_meta_131147_aux

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_131147 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1233723514873159680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay witness (by decide +kernel)

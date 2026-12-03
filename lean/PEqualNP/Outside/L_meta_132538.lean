import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132538_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [0, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [15, 14]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_132538_aux

theorem PEqualNP.Outside.L_meta_132538 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746751529457968878 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132538_aux.witness (by decide +kernel)

import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131073_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131073_aux

theorem PEqualNP.Outside.L_meta_131073 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (366469377572208384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131073_aux.witness (by decide +kernel)

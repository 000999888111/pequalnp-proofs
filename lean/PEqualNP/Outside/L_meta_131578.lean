import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131578_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131578_aux

theorem PEqualNP.Outside.L_meta_131578 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8607073409920279210 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131578_aux.witness (by decide +kernel)

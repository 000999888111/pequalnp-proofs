import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134800_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134800_aux

theorem PEqualNP.Outside.L_meta_134800 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17343273860300901773 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134800_aux.witness (by decide +kernel)

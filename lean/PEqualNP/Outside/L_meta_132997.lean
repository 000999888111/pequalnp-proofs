import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132997_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.and, [0, 14]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132997_aux

theorem PEqualNP.Outside.L_meta_132997 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16131837276352105642 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132997_aux.witness (by decide +kernel)

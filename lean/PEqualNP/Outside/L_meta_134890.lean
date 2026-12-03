import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134890_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134890_aux

theorem PEqualNP.Outside.L_meta_134890 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16150154776093393151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134890_aux.witness (by decide +kernel)

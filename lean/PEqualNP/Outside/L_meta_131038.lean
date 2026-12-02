import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131038_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [0, 13]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [12, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131038_aux

theorem PEqualNP.Outside.L_meta_131038 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4570660414570807210 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131038_aux.witness (by decide +kernel)

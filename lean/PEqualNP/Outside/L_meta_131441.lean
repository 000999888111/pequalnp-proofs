import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131441_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.and, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131441_aux

theorem PEqualNP.Outside.L_meta_131441 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18156918651158681082 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131441_aux.witness (by decide +kernel)

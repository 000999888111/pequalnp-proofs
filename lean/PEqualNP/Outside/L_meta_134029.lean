import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134029_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.and, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134029_aux

theorem PEqualNP.Outside.L_meta_134029 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16207576410076782815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134029_aux.witness (by decide +kernel)

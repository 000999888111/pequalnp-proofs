import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134608_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134608_aux

theorem PEqualNP.Outside.L_meta_134608 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216886073930484476 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134608_aux.witness (by decide +kernel)

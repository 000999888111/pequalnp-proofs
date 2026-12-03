import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133416_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133416_aux

theorem PEqualNP.Outside.L_meta_133416 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16351134169413857199 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133416_aux.witness (by decide +kernel)

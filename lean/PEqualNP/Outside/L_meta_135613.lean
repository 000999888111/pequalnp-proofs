import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135613_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.and, [15, 11]⟩,
    ⟨.or, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135613_aux

theorem PEqualNP.Outside.L_meta_135613 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16067822010445357055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135613_aux.witness (by decide +kernel)

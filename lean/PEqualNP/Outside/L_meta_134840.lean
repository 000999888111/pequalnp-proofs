import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134840_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.and, [3, 13]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134840_aux

theorem PEqualNP.Outside.L_meta_134840 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18375806143017754643 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134840_aux.witness (by decide +kernel)

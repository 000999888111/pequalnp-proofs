import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134909_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134909_aux

theorem PEqualNP.Outside.L_meta_134909 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446697893516509443 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134909_aux.witness (by decide +kernel)

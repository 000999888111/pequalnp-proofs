import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131572_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [6, 14]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131572_aux

theorem PEqualNP.Outside.L_meta_131572 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557641995755645448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131572_aux.witness (by decide +kernel)

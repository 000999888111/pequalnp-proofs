import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134005_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.and, [9, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134005_aux

theorem PEqualNP.Outside.L_meta_134005 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12178578932572079308 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134005_aux.witness (by decide +kernel)

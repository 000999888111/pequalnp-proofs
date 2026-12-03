import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132109_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [12, 6]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132109_aux

theorem PEqualNP.Outside.L_meta_132109 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422801668847568642 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132109_aux.witness (by decide +kernel)

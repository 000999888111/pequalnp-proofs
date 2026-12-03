import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132558_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [11, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_132558_aux

theorem PEqualNP.Outside.L_meta_132558 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1233703715107569168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132558_aux.witness (by decide +kernel)

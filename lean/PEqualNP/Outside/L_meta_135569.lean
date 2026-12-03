import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135569_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [14, 7]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [16, 11]⟩], 17⟩

end PEqualNP.Outside.L_meta_135569_aux

theorem PEqualNP.Outside.L_meta_135569 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16107219757157580807 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135569_aux.witness (by decide +kernel)

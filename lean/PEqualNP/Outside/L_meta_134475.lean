import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134475_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.or, [12, 4]⟩,
    ⟨.and, [6, 14]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.or, [16, 10]⟩], 17⟩

end PEqualNP.Outside.L_meta_134475_aux

theorem PEqualNP.Outside.L_meta_134475 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433189894798936203 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134475_aux.witness (by decide +kernel)

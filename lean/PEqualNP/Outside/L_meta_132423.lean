import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132423_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.and, [0, 13]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132423_aux

theorem PEqualNP.Outside.L_meta_132423 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11719107997089988604 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132423_aux.witness (by decide +kernel)

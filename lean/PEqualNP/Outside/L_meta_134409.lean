import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134409_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [1, 14]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134409_aux

theorem PEqualNP.Outside.L_meta_134409 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13961459964217135360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134409_aux.witness (by decide +kernel)

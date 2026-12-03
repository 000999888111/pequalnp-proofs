import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135269_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.and, [12, 0]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135269_aux

theorem PEqualNP.Outside.L_meta_135269 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (506381196997232580 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135269_aux.witness (by decide +kernel)

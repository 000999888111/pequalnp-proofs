import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134578_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [12, 2]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 9]⟩,
    ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_134578_aux

theorem PEqualNP.Outside.L_meta_134578 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17846361985588068355 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134578_aux.witness (by decide +kernel)

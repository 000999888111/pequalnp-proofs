import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135078_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [11, 5]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [12, 9]⟩,
    ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_135078_aux

theorem PEqualNP.Outside.L_meta_135078 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17332253287911460616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135078_aux.witness (by decide +kernel)

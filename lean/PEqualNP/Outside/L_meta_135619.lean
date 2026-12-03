import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135619_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [11, 3]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.or, [14, 6]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.or, [16, 12]⟩], 17⟩

end PEqualNP.Outside.L_meta_135619_aux

theorem PEqualNP.Outside.L_meta_135619 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16873485874094932223 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135619_aux.witness (by decide +kernel)

import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133134_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.and, [4, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [6, 14]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_133134_aux

theorem PEqualNP.Outside.L_meta_133134 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927622528260243251 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133134_aux.witness (by decide +kernel)

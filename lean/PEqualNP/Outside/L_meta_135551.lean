import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135551_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.or, [16, 11]⟩], 17⟩

end PEqualNP.Outside.L_meta_135551_aux

theorem PEqualNP.Outside.L_meta_135551 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6379449732372650922 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135551_aux.witness (by decide +kernel)

import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131742_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 6]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.and, [5, 13]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_131742_aux

theorem PEqualNP.Outside.L_meta_131742 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742958443868979 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131742_aux.witness (by decide +kernel)

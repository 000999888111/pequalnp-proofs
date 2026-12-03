import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135607_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.and, [12, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_135607_aux

theorem PEqualNP.Outside.L_meta_135607 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15982336682443714432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135607_aux.witness (by decide +kernel)

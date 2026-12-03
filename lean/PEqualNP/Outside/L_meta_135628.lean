import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135628_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135628_aux

theorem PEqualNP.Outside.L_meta_135628 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (66053891198419714 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135628_aux.witness (by decide +kernel)

import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135290_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [11, 8]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [13, 3]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135290_aux

theorem PEqualNP.Outside.L_meta_135290 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (104732488953792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135290_aux.witness (by decide +kernel)

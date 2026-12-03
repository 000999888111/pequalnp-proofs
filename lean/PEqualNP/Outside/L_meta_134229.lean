import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134229_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134229_aux

theorem PEqualNP.Outside.L_meta_134229 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432332624733077525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134229_aux.witness (by decide +kernel)

import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134896_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134896_aux

theorem PEqualNP.Outside.L_meta_134896 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (129761922828075914 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134896_aux.witness (by decide +kernel)

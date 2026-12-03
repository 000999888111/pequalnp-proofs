import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134301_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134301_aux

theorem PEqualNP.Outside.L_meta_134301 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4278410197052072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134301_aux.witness (by decide +kernel)

import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134284_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134284_aux

theorem PEqualNP.Outside.L_meta_134284 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302613440609378511 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134284_aux.witness (by decide +kernel)

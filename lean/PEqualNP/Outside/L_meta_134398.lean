import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134398_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134398_aux

theorem PEqualNP.Outside.L_meta_134398 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (144773065446737100 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134398_aux.witness (by decide +kernel)

import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134853_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [8, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134853_aux

theorem PEqualNP.Outside.L_meta_134853 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3698915930271510768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134853_aux.witness (by decide +kernel)

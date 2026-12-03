import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134491_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134491_aux

theorem PEqualNP.Outside.L_meta_134491 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3684788551812120236 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134491_aux.witness (by decide +kernel)

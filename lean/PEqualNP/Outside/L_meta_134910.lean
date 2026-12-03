import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134910_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [9, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134910_aux

theorem PEqualNP.Outside.L_meta_134910 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4539768337541912000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134910_aux.witness (by decide +kernel)

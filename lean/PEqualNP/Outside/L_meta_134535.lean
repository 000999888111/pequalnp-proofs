import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134535_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [6, 15]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134535_aux

theorem PEqualNP.Outside.L_meta_134535 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072279775921118464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134535_aux.witness (by decide +kernel)

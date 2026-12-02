import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131056_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [8, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131056_aux

theorem PEqualNP.Outside.L_meta_131056 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17220301321798352977 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131056_aux.witness (by decide +kernel)

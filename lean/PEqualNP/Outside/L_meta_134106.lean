import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134106_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [12, 3]⟩,
    ⟨.and, [10, 0]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134106_aux

theorem PEqualNP.Outside.L_meta_134106 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216360656364690833 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134106_aux.witness (by decide +kernel)

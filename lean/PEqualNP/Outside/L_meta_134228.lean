import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134228_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134228_aux

theorem PEqualNP.Outside.L_meta_134228 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650270765875975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134228_aux.witness (by decide +kernel)

import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135219_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [2, 14]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.and, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135219_aux

theorem PEqualNP.Outside.L_meta_135219 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17363611467053664162 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135219_aux.witness (by decide +kernel)

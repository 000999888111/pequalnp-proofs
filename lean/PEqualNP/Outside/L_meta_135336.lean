import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135336_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.or, [11, 4]⟩,
    ⟨.or, [6, 15]⟩,
    ⟨.and, [16, 14]⟩,
    ⟨.and, [17, 13]⟩], 18⟩

end PEqualNP.Outside.L_meta_135336_aux

theorem PEqualNP.Outside.L_meta_135336 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1230027982935616170 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135336_aux.witness (by decide +kernel)

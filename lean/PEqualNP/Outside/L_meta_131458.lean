import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131458_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.and, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131458_aux

theorem PEqualNP.Outside.L_meta_131458 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18207433775501872157 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131458_aux.witness (by decide +kernel)

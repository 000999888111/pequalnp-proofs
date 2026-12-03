import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134602_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [8, 15]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134602_aux

theorem PEqualNP.Outside.L_meta_134602 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4030986623964463354 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134602_aux.witness (by decide +kernel)

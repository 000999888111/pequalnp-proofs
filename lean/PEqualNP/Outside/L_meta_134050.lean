import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134050_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [11, 16]⟩,
    ⟨.or, [7, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134050_aux

theorem PEqualNP.Outside.L_meta_134050 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14982596203045216085 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134050_aux.witness (by decide +kernel)

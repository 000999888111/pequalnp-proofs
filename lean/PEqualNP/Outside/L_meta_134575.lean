import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134575_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [11, 5]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.or, [15, 7]⟩,
    ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_134575_aux

theorem PEqualNP.Outside.L_meta_134575 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12682036863088500816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134575_aux.witness (by decide +kernel)

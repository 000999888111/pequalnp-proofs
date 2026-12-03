import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131870_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.and, [3, 14]⟩,
    ⟨.or, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_131870_aux

theorem PEqualNP.Outside.L_meta_131870 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13801491652126751996 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131870_aux.witness (by decide +kernel)

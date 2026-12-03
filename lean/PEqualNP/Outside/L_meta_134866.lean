import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134866_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_134866_aux

theorem PEqualNP.Outside.L_meta_134866 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17868022178444058837 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134866_aux.witness (by decide +kernel)

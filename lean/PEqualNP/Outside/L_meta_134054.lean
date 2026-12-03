import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134054_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.or, [14, 10]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134054_aux

theorem PEqualNP.Outside.L_meta_134054 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13744699067621376000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134054_aux.witness (by decide +kernel)

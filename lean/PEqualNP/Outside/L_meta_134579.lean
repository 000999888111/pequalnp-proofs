import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134579_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.and, [17, 12]⟩], 18⟩

end PEqualNP.Outside.L_meta_134579_aux

theorem PEqualNP.Outside.L_meta_134579 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196760651250990024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134579_aux.witness (by decide +kernel)

import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135509_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135509_aux

theorem PEqualNP.Outside.L_meta_135509 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446538242791653825 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135509_aux.witness (by decide +kernel)

import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131110_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131110_aux

theorem PEqualNP.Outside.L_meta_131110 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13780883836395030783 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131110_aux.witness (by decide +kernel)

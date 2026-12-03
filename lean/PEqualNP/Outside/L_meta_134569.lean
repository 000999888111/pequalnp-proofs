import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134569_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.not, [1]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.and, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134569_aux

theorem PEqualNP.Outside.L_meta_134569 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259558212481290018 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134569_aux.witness (by decide +kernel)

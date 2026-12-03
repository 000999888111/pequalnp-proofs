import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135572_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [4, 15]⟩,
    ⟨.and, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135572_aux

theorem PEqualNP.Outside.L_meta_135572 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18068442532878021619 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135572_aux.witness (by decide +kernel)

import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131474_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.and, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131474_aux

theorem PEqualNP.Outside.L_meta_131474 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18210583261069455477 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131474_aux.witness (by decide +kernel)

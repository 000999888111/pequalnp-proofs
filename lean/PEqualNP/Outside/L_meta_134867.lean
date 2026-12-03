import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134867_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [12, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_134867_aux

theorem PEqualNP.Outside.L_meta_134867 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422779775142646675 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134867_aux.witness (by decide +kernel)

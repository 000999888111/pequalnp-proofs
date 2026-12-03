import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134571_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [0, 13]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134571_aux

theorem PEqualNP.Outside.L_meta_134571 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446368773746393603 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134571_aux.witness (by decide +kernel)

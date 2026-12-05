import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139728_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.and, [3, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_139728_aux

theorem PEqualNP.Outside.L_meta_139728 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13194139536384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_139728_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139728_aux.witness],
    by decide,
    by decide +kernel⟩

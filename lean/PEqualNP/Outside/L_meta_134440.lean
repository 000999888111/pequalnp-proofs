import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134440_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [13, 5]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [14, 3]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134440_aux

theorem PEqualNP.Outside.L_meta_134440 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17428949253479159295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_134440_aux.witness,
   by simp [PEqualNP.Outside.L_meta_134440_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩

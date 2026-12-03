import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134442_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [14, 11]⟩, ⟨.not, [9]⟩, ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134442_aux

theorem PEqualNP.Outside.L_meta_134442 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2242545340276277130 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_134442_aux.witness,
   by simp [PEqualNP.Outside.L_meta_134442_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134410_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [4, 3]⟩, ⟨.not, [10]⟩, ⟨.and, [12, 9]⟩, ⟨.or, [13, 11]⟩, ⟨.or, [5, 2]⟩, ⟨.not, [15]⟩, ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_134410_aux

theorem PEqualNP.Outside.L_meta_134410 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18413099606294335247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_134410_aux.witness,
   by simp [PEqualNP.Outside.L_meta_134410_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩

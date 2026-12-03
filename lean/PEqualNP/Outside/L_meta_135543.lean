import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135543_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [4, 2]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [12, 6]⟩, ⟨.or, [12, 5]⟩, ⟨.not, [13]⟩, ⟨.and, [14, 8]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_135543_aux

theorem PEqualNP.Outside.L_meta_135543 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15632215035071420915 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_135543_aux.witness,
   by simp [PEqualNP.Outside.L_meta_135543_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩

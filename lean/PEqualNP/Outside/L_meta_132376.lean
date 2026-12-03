import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132376_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [11, 10]⟩, ⟨.not, [0]⟩, ⟨.not, [8]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [16, 12]⟩, ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_132376_aux

theorem PEqualNP.Outside.L_meta_132376 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14472786600363401393 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132376_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132376_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩

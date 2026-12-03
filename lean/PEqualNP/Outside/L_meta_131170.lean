import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131170

open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [8, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [9, 15]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131170

theorem PEqualNP.Outside.L_meta_131170 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12804084742342705151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131170.wit (by decide +kernel)

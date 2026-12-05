import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139708_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [2]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_139708_aux

theorem PEqualNP.Outside.L_meta_139708 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17287893911941607402 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_139708_aux.ckt, PEqualNP.Outside.L_meta_139708_aux.basisC, by decide, by decide +kernel⟩

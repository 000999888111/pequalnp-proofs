import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170172

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [5, 0]⟩, ⟨GateOp.and, [2, 1]⟩, ⟨GateOp.and, [4, 6]⟩, ⟨GateOp.not, [7, 7]⟩, ⟨GateOp.and, [8, 3]⟩, ⟨GateOp.or, [10, 9]⟩], 11⟩

theorem ok0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170172

theorem PEqualNP.Outside.L_meta_170172 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18392488946228477759 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_170172.C0, PEqualNP.Outside.L_meta_170172.ok0, by decide, by decide +kernel⟩

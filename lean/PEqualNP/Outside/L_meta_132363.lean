import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132363_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
     ⟨.or, [1, 2]⟩,
     ⟨.and, [4, 7]⟩,
     ⟨.not, [1]⟩,
     ⟨.or, [6, 9]⟩,
     ⟨.and, [6, 0]⟩,
     ⟨.and, [11, 3]⟩,
     ⟨.not, [12]⟩,
     ⟨.or, [13, 8]⟩,
     ⟨.and, [4, 5]⟩,
     ⟨.or, [3, 15]⟩,
     ⟨.and, [10, 14]⟩,
     ⟨.and, [16, 17]⟩], 18⟩

theorem fanInTwo : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro gate member
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_132363_aux

theorem PEqualNP.Outside.L_meta_132363 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302440873222230784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  exact ⟨PEqualNP.Outside.L_meta_132363_aux.witness,
    PEqualNP.Outside.L_meta_132363_aux.fanInTwo, by decide, by decide +kernel⟩

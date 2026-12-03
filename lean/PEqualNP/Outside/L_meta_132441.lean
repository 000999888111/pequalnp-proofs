import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132441

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- Circuit supplied with the desk instance. Input 0 is the least significant bit.
def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

theorem fan : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_132441

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_132441 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (26824012413734928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132441.witness, PEqualNP.Outside.L_meta_132441.fan, by decide, by decide +kernel⟩

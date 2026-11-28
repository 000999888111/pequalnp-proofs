import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53695

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [1, 4]⟩,
      ⟨GateOp.or, [6, 7]⟩,
      ⟨GateOp.or, [0, 5]⟩,
      ⟨GateOp.or, [10, 12]⟩,
      ⟨GateOp.or, [2, 11]⟩,
      ⟨GateOp.or, [3, 12]⟩,
      ⟨GateOp.or, [14, 15]⟩,
      ⟨GateOp.or, [14, 10]⟩,
      ⟨GateOp.or, [8, 17]⟩,
      ⟨GateOp.or, [9, 18]⟩,
      ⟨GateOp.and, [13, 16]⟩,
      ⟨GateOp.and, [20, 19]⟩
    ],
    output := 21 }

theorem mono : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem rep : Represents (fun (u : Fin 4) (v : Fin 6) => (275389 : ℕ).testBit (6 * u.val + v.val)) ckt := by
  decide +kernel

end PEqualNP.Outside.L_meta_53695

theorem PEqualNP.Outside.L_meta_53695 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (275389 : ℕ).testBit (6 * u.val + v.val)) 12 :=
  ⟨PEqualNP.Outside.L_meta_53695.ckt, PEqualNP.Outside.L_meta_53695.mono, by decide, PEqualNP.Outside.L_meta_53695.rep⟩

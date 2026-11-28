import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54492

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [5, 7]⟩,
      ⟨GateOp.or, [8, 10]⟩,
      ⟨GateOp.or, [6, 9]⟩,
      ⟨GateOp.or, [10, 12]⟩,
      ⟨GateOp.and, [3, 5]⟩,
      ⟨GateOp.and, [2, 6]⟩,
      ⟨GateOp.and, [1, 11]⟩,
      ⟨GateOp.and, [0, 13]⟩,
      ⟨GateOp.or, [14, 15]⟩,
      ⟨GateOp.or, [18, 16]⟩,
      ⟨GateOp.or, [19, 17]⟩,
      ⟨GateOp.or, [20, 4]⟩
    ],
    output := 21 }

theorem mono : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem rep : Represents (fun (u : Fin 4) (v : Fin 6) => (808687 : ℕ).testBit (6 * u.val + v.val)) ckt := by
  decide +kernel

end PEqualNP.Outside.L_meta_54492

theorem PEqualNP.Outside.L_meta_54492 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (808687 : ℕ).testBit (6 * u.val + v.val)) 12 :=
  ⟨PEqualNP.Outside.L_meta_54492.ckt, PEqualNP.Outside.L_meta_54492.mono, by decide, PEqualNP.Outside.L_meta_54492.rep⟩

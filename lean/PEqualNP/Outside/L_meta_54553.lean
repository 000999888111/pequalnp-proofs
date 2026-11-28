import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54553

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 5]⟩,
      ⟨GateOp.or, [2, 6]⟩,
      ⟨GateOp.or, [3, 7]⟩,
      ⟨GateOp.or, [11, 12]⟩,
      ⟨GateOp.or, [9, 13]⟩,
      ⟨GateOp.and, [10, 14]⟩,
      ⟨GateOp.and, [11, 12]⟩,
      ⟨GateOp.or, [8, 13]⟩,
      ⟨GateOp.and, [1, 17]⟩,
      ⟨GateOp.or, [15, 16]⟩,
      ⟨GateOp.or, [19, 18]⟩,
      ⟨GateOp.or, [20, 4]⟩
    ],
    output := 21 }

theorem mono : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem rep : Represents (fun (u : Fin 4) (v : Fin 6) => (1881965 : ℕ).testBit (6 * u.val + v.val)) ckt := by
  decide +kernel

end PEqualNP.Outside.L_meta_54553

theorem PEqualNP.Outside.L_meta_54553 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (1881965 : ℕ).testBit (6 * u.val + v.val)) 12 :=
  ⟨PEqualNP.Outside.L_meta_54553.ckt, PEqualNP.Outside.L_meta_54553.mono, by decide, PEqualNP.Outside.L_meta_54553.rep⟩

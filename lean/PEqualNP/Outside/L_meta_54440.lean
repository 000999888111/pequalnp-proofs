import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54440

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [1, 4]⟩,
      ⟨GateOp.or, [0, 10]⟩,
      ⟨GateOp.or, [2, 9]⟩,
      ⟨GateOp.or, [10, 12]⟩,
      ⟨GateOp.or, [3, 5]⟩,
      ⟨GateOp.or, [8, 14]⟩,
      ⟨GateOp.or, [0, 5]⟩,
      ⟨GateOp.or, [6, 7]⟩,
      ⟨GateOp.or, [16, 17]⟩,
      ⟨GateOp.and, [11, 15]⟩,
      ⟨GateOp.and, [18, 13]⟩,
      ⟨GateOp.or, [19, 20]⟩
    ],
    output := 21 }

theorem mono : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem rep : Represents (fun (u : Fin 4) (v : Fin 6) => (321459 : ℕ).testBit (6 * u.val + v.val)) ckt := by
  decide +kernel

end PEqualNP.Outside.L_meta_54440

theorem PEqualNP.Outside.L_meta_54440 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (321459 : ℕ).testBit (6 * u.val + v.val)) 12 :=
  ⟨PEqualNP.Outside.L_meta_54440.ckt, PEqualNP.Outside.L_meta_54440.mono, by decide, PEqualNP.Outside.L_meta_54440.rep⟩

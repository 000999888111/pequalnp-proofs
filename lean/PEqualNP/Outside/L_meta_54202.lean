import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54202

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def witGates : List Gate :=
  [ ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.or, [0, 10]⟩,
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.or, [2, 13]⟩,
    ⟨GateOp.or, [14, 11]⟩,
    ⟨GateOp.and, [12, 15]⟩,
    ⟨GateOp.or, [7, 3]⟩,
    ⟨GateOp.and, [13, 17]⟩,
    ⟨GateOp.or, [16, 18]⟩ ]

def wit : Circuit := ⟨witGates, 19⟩

theorem wit_mono : Monotone2 wit := by
  intro g hg
  simp only [wit, witGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem wit_size : wit.size ≤ 10 := by
  decide

theorem wit_rep : Represents (fun (u : Fin 4) (v : Fin 6) => (287665 : ℕ).testBit (6 * u.val + v.val)) wit := by
  decide

end PEqualNP.Outside.L_meta_54202

theorem PEqualNP.Outside.L_meta_54202 : (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (287665 : ℕ).testBit (6 * u.val + v.val)) 10) :=
  ⟨PEqualNP.Outside.L_meta_54202.wit,
   PEqualNP.Outside.L_meta_54202.wit_mono,
   PEqualNP.Outside.L_meta_54202.wit_size,
   PEqualNP.Outside.L_meta_54202.wit_rep⟩

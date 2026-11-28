import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53638

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def witGates : List Gate :=
  [ ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.or, [0, 10]⟩,
    ⟨GateOp.or, [1, 11]⟩,
    ⟨GateOp.or, [2, 9]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.and, [14, 13]⟩,
    ⟨GateOp.or, [16, 4]⟩,
    ⟨GateOp.or, [15, 3]⟩,
    ⟨GateOp.and, [12, 18]⟩,
    ⟨GateOp.or, [17, 19]⟩ ]

def wit : Circuit := ⟨witGates, 20⟩

theorem wit_mono : Monotone2 wit := by
  intro g hg
  simp only [wit, witGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem wit_size : wit.size ≤ 11 := by
  decide

theorem wit_rep : Represents (fun (u : Fin 4) (v : Fin 6) => (1898105 : ℕ).testBit (6 * u.val + v.val)) wit := by
  decide

end PEqualNP.Outside.L_meta_53638

theorem PEqualNP.Outside.L_meta_53638 : (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (1898105 : ℕ).testBit (6 * u.val + v.val)) 11) :=
  ⟨PEqualNP.Outside.L_meta_53638.wit,
   PEqualNP.Outside.L_meta_53638.wit_mono,
   PEqualNP.Outside.L_meta_53638.wit_size,
   PEqualNP.Outside.L_meta_53638.wit_rep⟩

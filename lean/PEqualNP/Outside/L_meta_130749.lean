import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_130749

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [4, 8]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.or, [0, 14]⟩, ⟨GateOp.or, [10, 15]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.or, [4, 13]⟩, ⟨GateOp.and, [13, 16]⟩, ⟨GateOp.not, [18]⟩, ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.and, [17, 22]⟩, ⟨GateOp.or, [20, 24]⟩, ⟨GateOp.and, [21, 23]⟩, ⟨GateOp.or, [25, 26]⟩], 27⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_130749

theorem PEqualNP.Outside.L_meta_130749 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2533013106 (6 * i.val + j.val)) C)) := by
  exact ⟨PEqualNP.Outside.L_meta_130749.circ, PEqualNP.Outside.L_meta_130749.fan, by decide, by decide, by decide, by decide⟩

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58982

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 18]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 19]⟩], 20⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem sz : ckt.size ≤ 15 := by decide

theorem ev : (∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6507705 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by decide

end PEqualNP.Outside.L_meta_58982

theorem PEqualNP.Outside.L_meta_58982 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6507705 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨PEqualNP.Outside.L_meta_58982.ckt, PEqualNP.Outside.L_meta_58982.fan, PEqualNP.Outside.L_meta_58982.sz, PEqualNP.Outside.L_meta_58982.ev⟩

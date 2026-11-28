import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58223

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [16]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 17]⟩], 18⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem sz : ckt.size ≤ 13 := by decide

theorem ev : (∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551470 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by decide

end PEqualNP.Outside.L_meta_58223

theorem PEqualNP.Outside.L_meta_58223 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551470 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨PEqualNP.Outside.L_meta_58223.ckt, PEqualNP.Outside.L_meta_58223.fan, PEqualNP.Outside.L_meta_58223.sz, PEqualNP.Outside.L_meta_58223.ev⟩

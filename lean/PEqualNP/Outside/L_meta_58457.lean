import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58457

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [4, 5]⟩,
      ⟨GateOp.or, [1, 6]⟩,
      ⟨GateOp.or, [2, 7]⟩,
      ⟨GateOp.or, [0, 3]⟩,
      ⟨GateOp.or, [9, 4]⟩,
      ⟨GateOp.not, [10]⟩,
      ⟨GateOp.and, [1, 11]⟩,
      ⟨GateOp.not, [8]⟩,
      ⟨GateOp.and, [3, 13]⟩,
      ⟨GateOp.and, [2, 4]⟩,
      ⟨GateOp.and, [0, 6]⟩,
      ⟨GateOp.or, [12, 14]⟩,
      ⟨GateOp.or, [17, 15]⟩,
      ⟨GateOp.or, [18, 16]⟩
    ],
    output := 19 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2165176 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58457

theorem PEqualNP.Outside.L_meta_58457 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2165176 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58457.ckt, PEqualNP.Outside.L_meta_58457.fan, by decide, PEqualNP.Outside.L_meta_58457.ev⟩

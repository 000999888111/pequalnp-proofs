import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58717

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [2, 5]⟩,
      ⟨GateOp.or, [4, 6]⟩,
      ⟨GateOp.or, [3, 6]⟩,
      ⟨GateOp.not, [7]⟩,
      ⟨GateOp.and, [3, 9]⟩,
      ⟨GateOp.not, [8]⟩,
      ⟨GateOp.and, [4, 11]⟩,
      ⟨GateOp.and, [2, 5]⟩,
      ⟨GateOp.and, [1, 6]⟩,
      ⟨GateOp.or, [0, 10]⟩,
      ⟨GateOp.or, [15, 12]⟩,
      ⟨GateOp.or, [16, 13]⟩,
      ⟨GateOp.or, [17, 14]⟩
    ],
    output := 18 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270667583 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58717

theorem PEqualNP.Outside.L_meta_58717 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270667583 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58717.ckt, PEqualNP.Outside.L_meta_58717.fan, by decide, PEqualNP.Outside.L_meta_58717.ev⟩

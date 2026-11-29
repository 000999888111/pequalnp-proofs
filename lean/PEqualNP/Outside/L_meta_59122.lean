import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59122

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [2, 3]⟩,
      ⟨GateOp.or, [0, 6]⟩,
      ⟨GateOp.or, [2, 5]⟩,
      ⟨GateOp.or, [4, 8]⟩,
      ⟨GateOp.and, [0, 6]⟩,
      ⟨GateOp.and, [2, 5]⟩,
      ⟨GateOp.and, [3, 9]⟩,
      ⟨GateOp.or, [1, 10]⟩,
      ⟨GateOp.or, [13, 11]⟩,
      ⟨GateOp.or, [14, 12]⟩,
      ⟨GateOp.not, [15]⟩,
      ⟨GateOp.and, [7, 16]⟩,
      ⟨GateOp.and, [4, 1]⟩,
      ⟨GateOp.and, [1, 5]⟩,
      ⟨GateOp.or, [17, 18]⟩,
      ⟨GateOp.or, [20, 19]⟩
    ],
    output := 21 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182193 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_59122

theorem PEqualNP.Outside.L_meta_59122 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182193 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_59122.ckt, PEqualNP.Outside.L_meta_59122.fan, by decide, PEqualNP.Outside.L_meta_59122.ev⟩

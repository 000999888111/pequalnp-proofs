import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59115

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 5]⟩,
      ⟨GateOp.or, [3, 6]⟩,
      ⟨GateOp.or, [2, 6]⟩,
      ⟨GateOp.or, [4, 8]⟩,
      ⟨GateOp.or, [1, 2]⟩,
      ⟨GateOp.or, [10, 3]⟩,
      ⟨GateOp.not, [11]⟩,
      ⟨GateOp.and, [0, 12]⟩,
      ⟨GateOp.not, [7]⟩,
      ⟨GateOp.and, [2, 14]⟩,
      ⟨GateOp.not, [9]⟩,
      ⟨GateOp.and, [3, 16]⟩,
      ⟨GateOp.and, [1, 4]⟩,
      ⟨GateOp.or, [13, 15]⟩,
      ⟨GateOp.or, [19, 17]⟩,
      ⟨GateOp.or, [20, 18]⟩
    ],
    output := 21 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180913 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_59115

theorem PEqualNP.Outside.L_meta_59115 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180913 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_59115.ckt, PEqualNP.Outside.L_meta_59115.fan, by decide, PEqualNP.Outside.L_meta_59115.ev⟩

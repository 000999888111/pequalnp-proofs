import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58084

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 4]⟩,
      ⟨GateOp.or, [2, 4]⟩,
      ⟨GateOp.or, [1, 5]⟩,
      ⟨GateOp.or, [0, 8]⟩,
      ⟨GateOp.or, [3, 8]⟩,
      ⟨GateOp.and, [10, 6]⟩,
      ⟨GateOp.or, [1, 2]⟩,
      ⟨GateOp.or, [12, 11]⟩,
      ⟨GateOp.and, [7, 9]⟩,
      ⟨GateOp.not, [14]⟩,
      ⟨GateOp.and, [13, 15]⟩,
      ⟨GateOp.and, [0, 4]⟩,
      ⟨GateOp.or, [16, 17]⟩
    ],
    output := 18 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311738 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58084

theorem PEqualNP.Outside.L_meta_58084 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311738 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58084.ckt, PEqualNP.Outside.L_meta_58084.fan, by decide, PEqualNP.Outside.L_meta_58084.ev⟩

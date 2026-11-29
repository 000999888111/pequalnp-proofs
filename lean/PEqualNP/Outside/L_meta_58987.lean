import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58987

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [2, 4]⟩,
      ⟨GateOp.or, [3, 6]⟩,
      ⟨GateOp.or, [7, 5]⟩,
      ⟨GateOp.or, [0, 5]⟩,
      ⟨GateOp.or, [1, 9]⟩,
      ⟨GateOp.and, [4, 2]⟩,
      ⟨GateOp.and, [3, 6]⟩,
      ⟨GateOp.or, [10, 11]⟩,
      ⟨GateOp.or, [13, 12]⟩,
      ⟨GateOp.not, [14]⟩,
      ⟨GateOp.not, [8]⟩,
      ⟨GateOp.and, [1, 16]⟩,
      ⟨GateOp.and, [5, 0]⟩,
      ⟨GateOp.or, [15, 17]⟩,
      ⟨GateOp.or, [19, 18]⟩
    ],
    output := 20 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270549154 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58987

theorem PEqualNP.Outside.L_meta_58987 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270549154 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58987.ckt, PEqualNP.Outside.L_meta_58987.fan, by decide, PEqualNP.Outside.L_meta_58987.ev⟩

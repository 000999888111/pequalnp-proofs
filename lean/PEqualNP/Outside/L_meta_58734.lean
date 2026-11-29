import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58734

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [2, 5]⟩,
      ⟨GateOp.or, [0, 4]⟩,
      ⟨GateOp.or, [1, 7]⟩,
      ⟨GateOp.or, [3, 8]⟩,
      ⟨GateOp.or, [8, 5]⟩,
      ⟨GateOp.and, [0, 1]⟩,
      ⟨GateOp.and, [4, 6]⟩,
      ⟨GateOp.and, [3, 10]⟩,
      ⟨GateOp.or, [11, 12]⟩,
      ⟨GateOp.or, [14, 13]⟩,
      ⟨GateOp.not, [15]⟩,
      ⟨GateOp.and, [9, 16]⟩,
      ⟨GateOp.and, [2, 5]⟩,
      ⟨GateOp.or, [17, 18]⟩
    ],
    output := 19 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699957 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58734

theorem PEqualNP.Outside.L_meta_58734 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699957 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58734.ckt, PEqualNP.Outside.L_meta_58734.fan, by decide, PEqualNP.Outside.L_meta_58734.ev⟩

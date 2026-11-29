import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58665

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [1, 2]⟩,
      ⟨GateOp.or, [6, 5]⟩,
      ⟨GateOp.or, [6, 3]⟩,
      ⟨GateOp.not, [0]⟩,
      ⟨GateOp.or, [7, 9]⟩,
      ⟨GateOp.and, [1, 2]⟩,
      ⟨GateOp.or, [5, 11]⟩,
      ⟨GateOp.and, [3, 6]⟩,
      ⟨GateOp.or, [12, 13]⟩,
      ⟨GateOp.and, [4, 8]⟩,
      ⟨GateOp.or, [14, 15]⟩,
      ⟨GateOp.not, [16]⟩,
      ⟨GateOp.or, [0, 17]⟩,
      ⟨GateOp.and, [10, 18]⟩
    ],
    output := 19 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270549158 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58665

theorem PEqualNP.Outside.L_meta_58665 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270549158 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58665.ckt, PEqualNP.Outside.L_meta_58665.fan, by decide, PEqualNP.Outside.L_meta_58665.ev⟩

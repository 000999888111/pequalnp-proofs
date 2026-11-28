import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57488

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 1]⟩,
      ⟨GateOp.or, [3, 4]⟩,
      ⟨GateOp.and, [0, 1]⟩,
      ⟨GateOp.or, [2, 8]⟩,
      ⟨GateOp.not, [9]⟩,
      ⟨GateOp.and, [6, 10]⟩,
      ⟨GateOp.and, [5, 2]⟩,
      ⟨GateOp.and, [3, 4]⟩,
      ⟨GateOp.and, [2, 7]⟩,
      ⟨GateOp.or, [11, 12]⟩,
      ⟨GateOp.or, [15, 13]⟩,
      ⟨GateOp.or, [16, 14]⟩
    ],
    output := 17 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4427449 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_57488

theorem PEqualNP.Outside.L_meta_57488 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4427449 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_57488.ckt, PEqualNP.Outside.L_meta_57488.fan, by decide, PEqualNP.Outside.L_meta_57488.ev⟩

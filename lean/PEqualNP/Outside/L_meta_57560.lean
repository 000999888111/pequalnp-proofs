import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57560

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [4, 5]⟩,
      ⟨GateOp.or, [0, 1]⟩,
      ⟨GateOp.or, [7, 3]⟩,
      ⟨GateOp.or, [1, 2]⟩,
      ⟨GateOp.or, [9, 5]⟩,
      ⟨GateOp.and, [0, 2]⟩,
      ⟨GateOp.and, [3, 10]⟩,
      ⟨GateOp.or, [11, 12]⟩,
      ⟨GateOp.not, [13]⟩,
      ⟨GateOp.and, [8, 14]⟩,
      ⟨GateOp.and, [2, 6]⟩,
      ⟨GateOp.or, [15, 16]⟩
    ],
    output := 17 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6491579 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_57560

theorem PEqualNP.Outside.L_meta_57560 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6491579 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_57560.ckt, PEqualNP.Outside.L_meta_57560.fan, by decide, PEqualNP.Outside.L_meta_57560.ev⟩

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57368

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [1, 3]⟩,
      ⟨GateOp.or, [0, 6]⟩,
      ⟨GateOp.or, [4, 5]⟩,
      ⟨GateOp.and, [0, 6]⟩,
      ⟨GateOp.and, [1, 4]⟩,
      ⟨GateOp.and, [3, 8]⟩,
      ⟨GateOp.or, [9, 10]⟩,
      ⟨GateOp.or, [12, 11]⟩,
      ⟨GateOp.not, [13]⟩,
      ⟨GateOp.and, [7, 14]⟩,
      ⟨GateOp.and, [4, 2]⟩,
      ⟨GateOp.or, [15, 16]⟩
    ],
    output := 17 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198453 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_57368

theorem PEqualNP.Outside.L_meta_57368 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198453 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_57368.ckt, PEqualNP.Outside.L_meta_57368.fan, by decide, PEqualNP.Outside.L_meta_57368.ev⟩

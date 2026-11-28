import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57475

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [3, 4]⟩,
      ⟨GateOp.or, [6, 5]⟩,
      ⟨GateOp.or, [1, 7]⟩,
      ⟨GateOp.not, [6]⟩,
      ⟨GateOp.and, [2, 9]⟩,
      ⟨GateOp.and, [3, 4]⟩,
      ⟨GateOp.and, [1, 7]⟩,
      ⟨GateOp.and, [0, 8]⟩,
      ⟨GateOp.or, [10, 11]⟩,
      ⟨GateOp.or, [14, 12]⟩,
      ⟨GateOp.or, [15, 13]⟩
    ],
    output := 16 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4345662 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_57475

theorem PEqualNP.Outside.L_meta_57475 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4345662 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_57475.ckt, PEqualNP.Outside.L_meta_57475.fan, by decide, PEqualNP.Outside.L_meta_57475.ev⟩

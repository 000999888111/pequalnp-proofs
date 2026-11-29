import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58141

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [1, 5]⟩,
      ⟨GateOp.or, [3, 5]⟩,
      ⟨GateOp.or, [4, 5]⟩,
      ⟨GateOp.or, [1, 3]⟩,
      ⟨GateOp.or, [2, 9]⟩,
      ⟨GateOp.and, [3, 6]⟩,
      ⟨GateOp.and, [2, 7]⟩,
      ⟨GateOp.or, [11, 12]⟩,
      ⟨GateOp.not, [13]⟩,
      ⟨GateOp.and, [10, 14]⟩,
      ⟨GateOp.and, [8, 0]⟩,
      ⟨GateOp.or, [15, 16]⟩
    ],
    output := 17 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6376894 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58141

theorem PEqualNP.Outside.L_meta_58141 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6376894 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58141.ckt, PEqualNP.Outside.L_meta_58141.fan, by decide, PEqualNP.Outside.L_meta_58141.ev⟩

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58493

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 5]⟩,
      ⟨GateOp.or, [3, 6]⟩,
      ⟨GateOp.or, [4, 5]⟩,
      ⟨GateOp.or, [2, 8]⟩,
      ⟨GateOp.not, [6]⟩,
      ⟨GateOp.and, [1, 10]⟩,
      ⟨GateOp.not, [7]⟩,
      ⟨GateOp.and, [2, 12]⟩,
      ⟨GateOp.not, [9]⟩,
      ⟨GateOp.and, [3, 14]⟩,
      ⟨GateOp.and, [0, 8]⟩,
      ⟨GateOp.or, [11, 13]⟩,
      ⟨GateOp.or, [17, 15]⟩,
      ⟨GateOp.or, [18, 16]⟩
    ],
    output := 19 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181048 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58493

theorem PEqualNP.Outside.L_meta_58493 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181048 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58493.ckt, PEqualNP.Outside.L_meta_58493.fan, by decide, PEqualNP.Outside.L_meta_58493.ev⟩

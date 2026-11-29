import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58492

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [3, 5]⟩,
      ⟨GateOp.or, [4, 5]⟩,
      ⟨GateOp.or, [0, 7]⟩,
      ⟨GateOp.or, [2, 8]⟩,
      ⟨GateOp.not, [5]⟩,
      ⟨GateOp.and, [1, 10]⟩,
      ⟨GateOp.not, [6]⟩,
      ⟨GateOp.and, [2, 12]⟩,
      ⟨GateOp.not, [9]⟩,
      ⟨GateOp.and, [0, 7]⟩,
      ⟨GateOp.or, [11, 13]⟩,
      ⟨GateOp.or, [16, 14]⟩,
      ⟨GateOp.or, [17, 15]⟩
    ],
    output := 18 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181046 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58492

theorem PEqualNP.Outside.L_meta_58492 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181046 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58492.ckt, PEqualNP.Outside.L_meta_58492.fan, by decide, PEqualNP.Outside.L_meta_58492.ev⟩

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58171

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 3]⟩,
      ⟨GateOp.or, [1, 2]⟩,
      ⟨GateOp.or, [7, 6]⟩,
      ⟨GateOp.and, [0, 2]⟩,
      ⟨GateOp.and, [1, 6]⟩,
      ⟨GateOp.and, [2, 4]⟩,
      ⟨GateOp.and, [3, 5]⟩,
      ⟨GateOp.or, [9, 10]⟩,
      ⟨GateOp.or, [13, 11]⟩,
      ⟨GateOp.or, [14, 12]⟩,
      ⟨GateOp.not, [15]⟩,
      ⟨GateOp.and, [8, 16]⟩
    ],
    output := 17 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6475193 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58171

theorem PEqualNP.Outside.L_meta_58171 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6475193 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58171.ckt, PEqualNP.Outside.L_meta_58171.fan, by decide, PEqualNP.Outside.L_meta_58171.ev⟩

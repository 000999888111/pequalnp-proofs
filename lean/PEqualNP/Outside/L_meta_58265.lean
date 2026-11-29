import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58265

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [1, 3]⟩,
      ⟨GateOp.or, [2, 4]⟩,
      ⟨GateOp.or, [3, 7]⟩,
      ⟨GateOp.and, [4, 6]⟩,
      ⟨GateOp.or, [5, 0]⟩,
      ⟨GateOp.or, [10, 9]⟩,
      ⟨GateOp.not, [11]⟩,
      ⟨GateOp.and, [8, 12]⟩,
      ⟨GateOp.and, [5, 1]⟩,
      ⟨GateOp.or, [0, 14]⟩,
      ⟨GateOp.not, [2]⟩,
      ⟨GateOp.and, [15, 16]⟩,
      ⟨GateOp.or, [13, 17]⟩
    ],
    output := 18 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270650171 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58265

theorem PEqualNP.Outside.L_meta_58265 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270650171 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58265.ckt, PEqualNP.Outside.L_meta_58265.fan, by decide, PEqualNP.Outside.L_meta_58265.ev⟩

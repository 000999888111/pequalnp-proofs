import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58256

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 5]⟩,
      ⟨GateOp.or, [2, 3]⟩,
      ⟨GateOp.or, [7, 4]⟩,
      ⟨GateOp.or, [7, 5]⟩,
      ⟨GateOp.and, [3, 4]⟩,
      ⟨GateOp.and, [1, 8]⟩,
      ⟨GateOp.or, [6, 10]⟩,
      ⟨GateOp.or, [12, 11]⟩,
      ⟨GateOp.and, [1, 5]⟩,
      ⟨GateOp.and, [0, 9]⟩,
      ⟨GateOp.or, [14, 15]⟩,
      ⟨GateOp.not, [13]⟩,
      ⟨GateOp.or, [16, 17]⟩
    ],
    output := 18 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649516 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58256

theorem PEqualNP.Outside.L_meta_58256 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649516 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58256.ckt, PEqualNP.Outside.L_meta_58256.fan, by decide, PEqualNP.Outside.L_meta_58256.ev⟩

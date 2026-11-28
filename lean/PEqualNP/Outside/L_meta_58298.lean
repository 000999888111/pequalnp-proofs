import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58298

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [3, 4]⟩,
      ⟨GateOp.or, [0, 1]⟩,
      ⟨GateOp.and, [4, 3]⟩,
      ⟨GateOp.or, [5, 8]⟩,
      ⟨GateOp.not, [9]⟩,
      ⟨GateOp.and, [6, 10]⟩,
      ⟨GateOp.and, [0, 1]⟩,
      ⟨GateOp.or, [2, 12]⟩,
      ⟨GateOp.not, [13]⟩,
      ⟨GateOp.and, [7, 14]⟩,
      ⟨GateOp.and, [5, 2]⟩,
      ⟨GateOp.or, [11, 15]⟩,
      ⟨GateOp.or, [17, 16]⟩
    ],
    output := 18 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270765753 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58298

theorem PEqualNP.Outside.L_meta_58298 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270765753 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58298.ckt, PEqualNP.Outside.L_meta_58298.fan, by decide, PEqualNP.Outside.L_meta_58298.ev⟩

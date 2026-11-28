import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55200

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [4, 5]⟩,
      ⟨GateOp.or, [1, 6]⟩,
      ⟨GateOp.or, [2, 6]⟩,
      ⟨GateOp.not, [7]⟩,
      ⟨GateOp.and, [3, 9]⟩,
      ⟨GateOp.and, [2, 4]⟩,
      ⟨GateOp.and, [0, 7]⟩,
      ⟨GateOp.and, [1, 8]⟩,
      ⟨GateOp.or, [10, 11]⟩,
      ⟨GateOp.or, [14, 12]⟩,
      ⟨GateOp.or, [15, 13]⟩
    ],
    output := 16 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198842 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_55200

theorem PEqualNP.Outside.L_meta_55200 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198842 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_55200.ckt, PEqualNP.Outside.L_meta_55200.fan, by decide, PEqualNP.Outside.L_meta_55200.ev⟩

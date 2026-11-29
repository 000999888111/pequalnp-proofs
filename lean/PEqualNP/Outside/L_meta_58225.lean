import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58225

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [1, 5]⟩,
      ⟨GateOp.or, [2, 3]⟩,
      ⟨GateOp.or, [7, 5]⟩,
      ⟨GateOp.or, [0, 7]⟩,
      ⟨GateOp.and, [1, 8]⟩,
      ⟨GateOp.or, [0, 10]⟩,
      ⟨GateOp.not, [11]⟩,
      ⟨GateOp.and, [6, 12]⟩,
      ⟨GateOp.and, [3, 2]⟩,
      ⟨GateOp.and, [4, 9]⟩,
      ⟨GateOp.or, [13, 14]⟩,
      ⟨GateOp.or, [16, 15]⟩,
      ⟨GateOp.not, [17]⟩
    ],
    output := 18 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551855 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58225

theorem PEqualNP.Outside.L_meta_58225 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551855 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58225.ckt, PEqualNP.Outside.L_meta_58225.fan, by decide, PEqualNP.Outside.L_meta_58225.ev⟩

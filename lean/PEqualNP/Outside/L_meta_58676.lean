import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58676

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 1]⟩,
      ⟨GateOp.or, [2, 3]⟩,
      ⟨GateOp.or, [7, 5]⟩,
      ⟨GateOp.or, [0, 7]⟩,
      ⟨GateOp.and, [2, 3]⟩,
      ⟨GateOp.or, [5, 10]⟩,
      ⟨GateOp.not, [6]⟩,
      ⟨GateOp.and, [11, 12]⟩,
      ⟨GateOp.not, [8]⟩,
      ⟨GateOp.and, [1, 14]⟩,
      ⟨GateOp.and, [4, 9]⟩,
      ⟨GateOp.or, [13, 15]⟩,
      ⟨GateOp.or, [17, 16]⟩,
      ⟨GateOp.not, [18]⟩
    ],
    output := 19 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551853 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58676

theorem PEqualNP.Outside.L_meta_58676 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551853 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58676.ckt, PEqualNP.Outside.L_meta_58676.fan, by decide, PEqualNP.Outside.L_meta_58676.ev⟩

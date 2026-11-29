import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58349

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 2]⟩,
      ⟨GateOp.or, [6, 4]⟩,
      ⟨GateOp.or, [1, 7]⟩,
      ⟨GateOp.or, [3, 8]⟩,
      ⟨GateOp.and, [1, 6]⟩,
      ⟨GateOp.and, [2, 4]⟩,
      ⟨GateOp.and, [3, 8]⟩,
      ⟨GateOp.and, [4, 5]⟩,
      ⟨GateOp.or, [10, 11]⟩,
      ⟨GateOp.or, [14, 12]⟩,
      ⟨GateOp.or, [15, 13]⟩,
      ⟨GateOp.not, [16]⟩,
      ⟨GateOp.and, [9, 17]⟩
    ],
    output := 18 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279071925 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58349

theorem PEqualNP.Outside.L_meta_58349 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279071925 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58349.ckt, PEqualNP.Outside.L_meta_58349.fan, by decide, PEqualNP.Outside.L_meta_58349.ev⟩

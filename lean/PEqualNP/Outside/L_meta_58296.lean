import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58296

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [2, 3]⟩,
      ⟨GateOp.or, [6, 5]⟩,
      ⟨GateOp.or, [0, 6]⟩,
      ⟨GateOp.or, [8, 4]⟩,
      ⟨GateOp.and, [2, 1]⟩,
      ⟨GateOp.and, [3, 5]⟩,
      ⟨GateOp.and, [4, 7]⟩,
      ⟨GateOp.or, [10, 11]⟩,
      ⟨GateOp.or, [13, 12]⟩,
      ⟨GateOp.not, [14]⟩,
      ⟨GateOp.and, [9, 15]⟩,
      ⟨GateOp.and, [5, 1]⟩,
      ⟨GateOp.or, [16, 17]⟩
    ],
    output := 18 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270716479 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58296

theorem PEqualNP.Outside.L_meta_58296 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270716479 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58296.ckt, PEqualNP.Outside.L_meta_58296.fan, by decide, PEqualNP.Outside.L_meta_58296.ev⟩

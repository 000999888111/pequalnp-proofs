import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57677

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [2, 5]⟩,
      ⟨GateOp.or, [1, 4]⟩,
      ⟨GateOp.or, [3, 7]⟩,
      ⟨GateOp.or, [7, 5]⟩,
      ⟨GateOp.and, [4, 6]⟩,
      ⟨GateOp.and, [3, 9]⟩,
      ⟨GateOp.or, [10, 11]⟩,
      ⟨GateOp.not, [12]⟩,
      ⟨GateOp.and, [8, 13]⟩,
      ⟨GateOp.and, [5, 2]⟩,
      ⟨GateOp.or, [0, 14]⟩,
      ⟨GateOp.or, [16, 15]⟩
    ],
    output := 17 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699967 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_57677

theorem PEqualNP.Outside.L_meta_57677 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699967 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_57677.ckt, PEqualNP.Outside.L_meta_57677.fan, by decide, PEqualNP.Outside.L_meta_57677.ev⟩

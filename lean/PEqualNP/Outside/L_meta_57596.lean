import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57596

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [1, 2]⟩,
      ⟨GateOp.or, [2, 4]⟩,
      ⟨GateOp.or, [7, 5]⟩,
      ⟨GateOp.not, [0]⟩,
      ⟨GateOp.or, [8, 9]⟩,
      ⟨GateOp.and, [6, 4]⟩,
      ⟨GateOp.or, [5, 11]⟩,
      ⟨GateOp.and, [3, 7]⟩,
      ⟨GateOp.or, [12, 13]⟩,
      ⟨GateOp.not, [14]⟩,
      ⟨GateOp.or, [0, 15]⟩,
      ⟨GateOp.and, [10, 16]⟩
    ],
    output := 17 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270549940 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_57596

theorem PEqualNP.Outside.L_meta_57596 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270549940 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_57596.ckt, PEqualNP.Outside.L_meta_57596.fan, by decide, PEqualNP.Outside.L_meta_57596.ev⟩

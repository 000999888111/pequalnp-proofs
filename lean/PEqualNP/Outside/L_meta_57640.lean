import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57640

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [1, 5]⟩,
      ⟨GateOp.and, [5, 1]⟩,
      ⟨GateOp.and, [1, 2]⟩,
      ⟨GateOp.or, [0, 7]⟩,
      ⟨GateOp.or, [9, 8]⟩,
      ⟨GateOp.not, [10]⟩,
      ⟨GateOp.and, [6, 11]⟩,
      ⟨GateOp.and, [0, 2]⟩,
      ⟨GateOp.and, [4, 3]⟩,
      ⟨GateOp.or, [12, 13]⟩,
      ⟨GateOp.or, [15, 14]⟩,
      ⟨GateOp.not, [16]⟩
    ],
    output := 17 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649659 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_57640

theorem PEqualNP.Outside.L_meta_57640 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649659 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_57640.ckt, PEqualNP.Outside.L_meta_57640.fan, by decide, PEqualNP.Outside.L_meta_57640.ev⟩

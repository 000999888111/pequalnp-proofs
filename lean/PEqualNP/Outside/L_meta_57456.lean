import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57456

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 2]⟩,
      ⟨GateOp.or, [0, 5]⟩,
      ⟨GateOp.or, [1, 7]⟩,
      ⟨GateOp.or, [4, 5]⟩,
      ⟨GateOp.or, [3, 9]⟩,
      ⟨GateOp.and, [2, 8]⟩,
      ⟨GateOp.not, [11]⟩,
      ⟨GateOp.and, [6, 12]⟩,
      ⟨GateOp.and, [3, 4]⟩,
      ⟨GateOp.and, [1, 10]⟩,
      ⟨GateOp.or, [13, 14]⟩,
      ⟨GateOp.or, [16, 15]⟩
    ],
    output := 17 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4312635 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_57456

theorem PEqualNP.Outside.L_meta_57456 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4312635 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_57456.ckt, PEqualNP.Outside.L_meta_57456.fan, by decide, PEqualNP.Outside.L_meta_57456.ev⟩

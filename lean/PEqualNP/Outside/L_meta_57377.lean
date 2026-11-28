import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57377

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 1]⟩,
      ⟨GateOp.or, [6, 3]⟩,
      ⟨GateOp.or, [1, 5]⟩,
      ⟨GateOp.or, [4, 8]⟩,
      ⟨GateOp.and, [6, 2]⟩,
      ⟨GateOp.and, [3, 9]⟩,
      ⟨GateOp.or, [10, 11]⟩,
      ⟨GateOp.not, [12]⟩,
      ⟨GateOp.and, [7, 13]⟩,
      ⟨GateOp.and, [4, 2]⟩,
      ⟨GateOp.or, [14, 15]⟩
    ],
    output := 16 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198715 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_57377

theorem PEqualNP.Outside.L_meta_57377 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198715 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_57377.ckt, PEqualNP.Outside.L_meta_57377.fan, by decide, PEqualNP.Outside.L_meta_57377.ev⟩

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57370

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [1, 2]⟩,
      ⟨GateOp.or, [1, 3]⟩,
      ⟨GateOp.not, [6]⟩,
      ⟨GateOp.and, [0, 8]⟩,
      ⟨GateOp.and, [3, 5]⟩,
      ⟨GateOp.or, [4, 0]⟩,
      ⟨GateOp.or, [11, 10]⟩,
      ⟨GateOp.not, [12]⟩,
      ⟨GateOp.and, [7, 13]⟩,
      ⟨GateOp.and, [4, 2]⟩,
      ⟨GateOp.or, [9, 14]⟩,
      ⟨GateOp.or, [16, 15]⟩
    ],
    output := 17 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198457 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_57370

theorem PEqualNP.Outside.L_meta_57370 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198457 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_57370.ckt, PEqualNP.Outside.L_meta_57370.fan, by decide, PEqualNP.Outside.L_meta_57370.ev⟩

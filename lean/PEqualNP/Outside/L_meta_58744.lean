import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58744

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [3, 4]⟩,
      ⟨GateOp.or, [0, 2]⟩,
      ⟨GateOp.not, [2]⟩,
      ⟨GateOp.and, [1, 8]⟩,
      ⟨GateOp.and, [3, 4]⟩,
      ⟨GateOp.or, [5, 10]⟩,
      ⟨GateOp.not, [11]⟩,
      ⟨GateOp.and, [6, 12]⟩,
      ⟨GateOp.and, [2, 0]⟩,
      ⟨GateOp.and, [5, 7]⟩,
      ⟨GateOp.or, [9, 13]⟩,
      ⟨GateOp.or, [16, 14]⟩,
      ⟨GateOp.or, [17, 15]⟩
    ],
    output := 18 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270765758 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58744

theorem PEqualNP.Outside.L_meta_58744 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270765758 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58744.ckt, PEqualNP.Outside.L_meta_58744.fan, by decide, PEqualNP.Outside.L_meta_58744.ev⟩

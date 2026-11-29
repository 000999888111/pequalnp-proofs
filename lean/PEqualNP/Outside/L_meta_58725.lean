import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58725

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [1, 2]⟩,
      ⟨GateOp.or, [2, 4]⟩,
      ⟨GateOp.or, [3, 7]⟩,
      ⟨GateOp.or, [0, 4]⟩,
      ⟨GateOp.and, [3, 7]⟩,
      ⟨GateOp.or, [5, 10]⟩,
      ⟨GateOp.not, [11]⟩,
      ⟨GateOp.and, [8, 12]⟩,
      ⟨GateOp.or, [0, 13]⟩,
      ⟨GateOp.and, [6, 9]⟩,
      ⟨GateOp.not, [15]⟩,
      ⟨GateOp.and, [14, 16]⟩,
      ⟨GateOp.and, [6, 5]⟩,
      ⟨GateOp.or, [17, 18]⟩
    ],
    output := 19 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270682937 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58725

theorem PEqualNP.Outside.L_meta_58725 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270682937 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58725.ckt, PEqualNP.Outside.L_meta_58725.fan, by decide, PEqualNP.Outside.L_meta_58725.ev⟩

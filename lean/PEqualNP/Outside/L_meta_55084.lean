import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55084

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 2]⟩,
      ⟨GateOp.or, [1, 3]⟩,
      ⟨GateOp.or, [0, 5]⟩,
      ⟨GateOp.or, [6, 7]⟩,
      ⟨GateOp.or, [3, 8]⟩,
      ⟨GateOp.and, [7, 8]⟩,
      ⟨GateOp.or, [2, 11]⟩,
      ⟨GateOp.or, [4, 12]⟩,
      ⟨GateOp.and, [10, 13]⟩,
      ⟨GateOp.not, [14]⟩,
      ⟨GateOp.and, [9, 15]⟩
    ],
    output := 16 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181025 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_55084

theorem PEqualNP.Outside.L_meta_55084 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181025 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_55084.ckt, PEqualNP.Outside.L_meta_55084.fan, by decide, PEqualNP.Outside.L_meta_55084.ev⟩

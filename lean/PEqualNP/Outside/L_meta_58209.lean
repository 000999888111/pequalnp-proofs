import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58209

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [2, 4]⟩,
      ⟨GateOp.or, [1, 3]⟩,
      ⟨GateOp.or, [7, 6]⟩,
      ⟨GateOp.and, [4, 2]⟩,
      ⟨GateOp.and, [1, 4]⟩,
      ⟨GateOp.and, [3, 6]⟩,
      ⟨GateOp.or, [5, 9]⟩,
      ⟨GateOp.or, [12, 10]⟩,
      ⟨GateOp.or, [13, 11]⟩,
      ⟨GateOp.not, [14]⟩,
      ⟨GateOp.and, [8, 15]⟩,
      ⟨GateOp.and, [5, 0]⟩,
      ⟨GateOp.or, [16, 17]⟩
    ],
    output := 18 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270549950 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58209

theorem PEqualNP.Outside.L_meta_58209 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270549950 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58209.ckt, PEqualNP.Outside.L_meta_58209.fan, by decide, PEqualNP.Outside.L_meta_58209.ev⟩

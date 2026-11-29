import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58208

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [1, 2]⟩,
      ⟨GateOp.or, [2, 4]⟩,
      ⟨GateOp.or, [0, 7]⟩,
      ⟨GateOp.or, [6, 7]⟩,
      ⟨GateOp.or, [3, 9]⟩,
      ⟨GateOp.and, [6, 4]⟩,
      ⟨GateOp.and, [3, 8]⟩,
      ⟨GateOp.or, [5, 11]⟩,
      ⟨GateOp.or, [13, 12]⟩,
      ⟨GateOp.not, [14]⟩,
      ⟨GateOp.and, [10, 15]⟩,
      ⟨GateOp.and, [5, 0]⟩,
      ⟨GateOp.or, [16, 17]⟩
    ],
    output := 18 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270549942 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58208

theorem PEqualNP.Outside.L_meta_58208 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270549942 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58208.ckt, PEqualNP.Outside.L_meta_58208.fan, by decide, PEqualNP.Outside.L_meta_58208.ev⟩

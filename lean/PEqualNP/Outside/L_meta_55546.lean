import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55546

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 1]⟩,
      ⟨GateOp.or, [6, 3]⟩,
      ⟨GateOp.or, [7, 4]⟩,
      ⟨GateOp.not, [2]⟩,
      ⟨GateOp.and, [6, 9]⟩,
      ⟨GateOp.not, [8]⟩,
      ⟨GateOp.and, [2, 11]⟩,
      ⟨GateOp.and, [3, 4]⟩,
      ⟨GateOp.or, [10, 12]⟩,
      ⟨GateOp.or, [14, 13]⟩
    ],
    output := 15 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4345531 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_55546

theorem PEqualNP.Outside.L_meta_55546 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4345531 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_55546.ckt, PEqualNP.Outside.L_meta_55546.fan, by decide, PEqualNP.Outside.L_meta_55546.ev⟩

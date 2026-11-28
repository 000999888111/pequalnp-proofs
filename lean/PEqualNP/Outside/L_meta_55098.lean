import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55098

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 1]⟩,
      ⟨GateOp.or, [6, 3]⟩,
      ⟨GateOp.or, [2, 7]⟩,
      ⟨GateOp.or, [7, 5]⟩,
      ⟨GateOp.or, [4, 5]⟩,
      ⟨GateOp.or, [6, 10]⟩,
      ⟨GateOp.and, [2, 9]⟩,
      ⟨GateOp.and, [3, 11]⟩,
      ⟨GateOp.or, [12, 13]⟩,
      ⟨GateOp.not, [14]⟩,
      ⟨GateOp.and, [8, 15]⟩
    ],
    output := 16 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182323 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_55098

theorem PEqualNP.Outside.L_meta_55098 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182323 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_55098.ckt, PEqualNP.Outside.L_meta_55098.fan, by decide, PEqualNP.Outside.L_meta_55098.ev⟩

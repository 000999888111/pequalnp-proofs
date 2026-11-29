import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58800

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [2, 3]⟩,
      ⟨GateOp.or, [6, 4]⟩,
      ⟨GateOp.or, [6, 5]⟩,
      ⟨GateOp.and, [2, 3]⟩,
      ⟨GateOp.and, [4, 8]⟩,
      ⟨GateOp.or, [9, 10]⟩,
      ⟨GateOp.not, [11]⟩,
      ⟨GateOp.and, [7, 12]⟩,
      ⟨GateOp.and, [1, 5]⟩,
      ⟨GateOp.or, [0, 13]⟩,
      ⟨GateOp.or, [15, 14]⟩
    ],
    output := 16 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279072575 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58800

theorem PEqualNP.Outside.L_meta_58800 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279072575 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58800.ckt, PEqualNP.Outside.L_meta_58800.fan, by decide, PEqualNP.Outside.L_meta_58800.ev⟩

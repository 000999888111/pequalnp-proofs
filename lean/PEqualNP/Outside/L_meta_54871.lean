import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54871

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 2]⟩,
      ⟨GateOp.or, [1, 6]⟩,
      ⟨GateOp.or, [6, 4]⟩,
      ⟨GateOp.or, [3, 4]⟩,
      ⟨GateOp.or, [0, 9]⟩,
      ⟨GateOp.and, [1, 8]⟩,
      ⟨GateOp.and, [2, 10]⟩,
      ⟨GateOp.or, [5, 11]⟩,
      ⟨GateOp.or, [13, 12]⟩,
      ⟨GateOp.not, [14]⟩,
      ⟨GateOp.and, [7, 15]⟩
    ],
    output := 16 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (17049 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_54871

theorem PEqualNP.Outside.L_meta_54871 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (17049 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_54871.ckt, PEqualNP.Outside.L_meta_54871.fan, by decide, PEqualNP.Outside.L_meta_54871.ev⟩

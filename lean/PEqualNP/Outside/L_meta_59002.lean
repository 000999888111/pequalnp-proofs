import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59002

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 4]⟩,
      ⟨GateOp.or, [3, 4]⟩,
      ⟨GateOp.or, [2, 7]⟩,
      ⟨GateOp.and, [2, 6]⟩,
      ⟨GateOp.and, [3, 4]⟩,
      ⟨GateOp.or, [5, 1]⟩,
      ⟨GateOp.or, [11, 9]⟩,
      ⟨GateOp.or, [12, 10]⟩,
      ⟨GateOp.not, [13]⟩,
      ⟨GateOp.and, [8, 14]⟩,
      ⟨GateOp.and, [5, 0]⟩,
      ⟨GateOp.or, [1, 16]⟩,
      ⟨GateOp.not, [7]⟩,
      ⟨GateOp.and, [17, 18]⟩,
      ⟨GateOp.or, [15, 19]⟩
    ],
    output := 20 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584250 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_59002

theorem PEqualNP.Outside.L_meta_59002 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584250 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_59002.ckt, PEqualNP.Outside.L_meta_59002.fan, by decide, PEqualNP.Outside.L_meta_59002.ev⟩

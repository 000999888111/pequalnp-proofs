import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59123

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [4, 5]⟩,
      ⟨GateOp.or, [1, 6]⟩,
      ⟨GateOp.or, [0, 1]⟩,
      ⟨GateOp.or, [8, 5]⟩,
      ⟨GateOp.or, [3, 9]⟩,
      ⟨GateOp.or, [0, 7]⟩,
      ⟨GateOp.or, [2, 11]⟩,
      ⟨GateOp.not, [10]⟩,
      ⟨GateOp.and, [2, 13]⟩,
      ⟨GateOp.not, [12]⟩,
      ⟨GateOp.and, [1, 6]⟩,
      ⟨GateOp.and, [0, 7]⟩,
      ⟨GateOp.or, [14, 15]⟩,
      ⟨GateOp.or, [18, 16]⟩,
      ⟨GateOp.or, [19, 17]⟩
    ],
    output := 20 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182194 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_59123

theorem PEqualNP.Outside.L_meta_59123 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182194 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_59123.ckt, PEqualNP.Outside.L_meta_59123.fan, by decide, PEqualNP.Outside.L_meta_59123.ev⟩

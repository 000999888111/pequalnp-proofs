import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57469

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 2]⟩,
      ⟨GateOp.or, [0, 4]⟩,
      ⟨GateOp.or, [0, 3]⟩,
      ⟨GateOp.or, [1, 3]⟩,
      ⟨GateOp.or, [9, 4]⟩,
      ⟨GateOp.not, [10]⟩,
      ⟨GateOp.and, [6, 11]⟩,
      ⟨GateOp.not, [7]⟩,
      ⟨GateOp.and, [1, 13]⟩,
      ⟨GateOp.and, [8, 4]⟩,
      ⟨GateOp.or, [12, 14]⟩,
      ⟨GateOp.or, [16, 15]⟩
    ],
    output := 17 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4344757 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_57469

theorem PEqualNP.Outside.L_meta_57469 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4344757 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_57469.ckt, PEqualNP.Outside.L_meta_57469.fan, by decide, PEqualNP.Outside.L_meta_57469.ev⟩

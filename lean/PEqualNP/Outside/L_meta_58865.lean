import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58865

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [3, 4]⟩,
      ⟨GateOp.or, [2, 4]⟩,
      ⟨GateOp.or, [7, 5]⟩,
      ⟨GateOp.or, [0, 8]⟩,
      ⟨GateOp.or, [1, 9]⟩,
      ⟨GateOp.not, [6]⟩,
      ⟨GateOp.and, [1, 11]⟩,
      ⟨GateOp.not, [10]⟩,
      ⟨GateOp.and, [2, 4]⟩,
      ⟨GateOp.and, [0, 8]⟩,
      ⟨GateOp.or, [12, 13]⟩,
      ⟨GateOp.or, [16, 14]⟩,
      ⟨GateOp.or, [17, 15]⟩
    ],
    output := 18 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2165174 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58865

theorem PEqualNP.Outside.L_meta_58865 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2165174 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58865.ckt, PEqualNP.Outside.L_meta_58865.fan, by decide, PEqualNP.Outside.L_meta_58865.ev⟩

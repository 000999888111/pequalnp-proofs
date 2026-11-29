import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58044

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 5]⟩,
      ⟨GateOp.or, [4, 5]⟩,
      ⟨GateOp.or, [1, 7]⟩,
      ⟨GateOp.not, [3]⟩,
      ⟨GateOp.and, [1, 9]⟩,
      ⟨GateOp.not, [6]⟩,
      ⟨GateOp.and, [2, 11]⟩,
      ⟨GateOp.not, [8]⟩,
      ⟨GateOp.and, [3, 13]⟩,
      ⟨GateOp.and, [0, 7]⟩,
      ⟨GateOp.or, [10, 12]⟩,
      ⟨GateOp.or, [16, 14]⟩,
      ⟨GateOp.or, [17, 15]⟩
    ],
    output := 18 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2215354 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58044

theorem PEqualNP.Outside.L_meta_58044 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2215354 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58044.ckt, PEqualNP.Outside.L_meta_58044.fan, by decide, PEqualNP.Outside.L_meta_58044.ev⟩

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57388

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [2, 4]⟩,
      ⟨GateOp.or, [1, 5]⟩,
      ⟨GateOp.or, [4, 5]⟩,
      ⟨GateOp.not, [8]⟩,
      ⟨GateOp.and, [3, 9]⟩,
      ⟨GateOp.and, [0, 8]⟩,
      ⟨GateOp.or, [1, 2]⟩,
      ⟨GateOp.or, [12, 10]⟩,
      ⟨GateOp.or, [13, 11]⟩,
      ⟨GateOp.and, [6, 7]⟩,
      ⟨GateOp.not, [15]⟩,
      ⟨GateOp.and, [14, 16]⟩
    ],
    output := 17 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2214590 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_57388

theorem PEqualNP.Outside.L_meta_57388 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2214590 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_57388.ckt, PEqualNP.Outside.L_meta_57388.fan, by decide, PEqualNP.Outside.L_meta_57388.ev⟩

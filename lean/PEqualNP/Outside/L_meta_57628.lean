import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57628

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 5]⟩,
      ⟨GateOp.or, [2, 5]⟩,
      ⟨GateOp.or, [4, 7]⟩,
      ⟨GateOp.or, [2, 3]⟩,
      ⟨GateOp.or, [1, 9]⟩,
      ⟨GateOp.and, [0, 8]⟩,
      ⟨GateOp.or, [1, 11]⟩,
      ⟨GateOp.not, [12]⟩,
      ⟨GateOp.and, [6, 13]⟩,
      ⟨GateOp.and, [10, 4]⟩,
      ⟨GateOp.or, [14, 15]⟩,
      ⟨GateOp.not, [16]⟩
    ],
    output := 17 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584758 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_57628

theorem PEqualNP.Outside.L_meta_57628 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584758 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_57628.ckt, PEqualNP.Outside.L_meta_57628.fan, by decide, PEqualNP.Outside.L_meta_57628.ev⟩

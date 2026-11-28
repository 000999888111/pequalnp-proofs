import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57624

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 1]⟩,
      ⟨GateOp.or, [2, 3]⟩,
      ⟨GateOp.or, [7, 5]⟩,
      ⟨GateOp.and, [7, 4]⟩,
      ⟨GateOp.or, [1, 5]⟩,
      ⟨GateOp.or, [10, 9]⟩,
      ⟨GateOp.and, [6, 8]⟩,
      ⟨GateOp.not, [12]⟩,
      ⟨GateOp.and, [11, 13]⟩,
      ⟨GateOp.and, [0, 3]⟩,
      ⟨GateOp.or, [14, 15]⟩,
      ⟨GateOp.not, [16]⟩
    ],
    output := 17 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584629 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_57624

theorem PEqualNP.Outside.L_meta_57624 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584629 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_57624.ckt, PEqualNP.Outside.L_meta_57624.fan, by decide, PEqualNP.Outside.L_meta_57624.ev⟩

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57504

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 2]⟩,
      ⟨GateOp.or, [6, 5]⟩,
      ⟨GateOp.or, [6, 3]⟩,
      ⟨GateOp.or, [1, 8]⟩,
      ⟨GateOp.or, [8, 4]⟩,
      ⟨GateOp.and, [1, 10]⟩,
      ⟨GateOp.and, [2, 5]⟩,
      ⟨GateOp.and, [3, 7]⟩,
      ⟨GateOp.or, [11, 12]⟩,
      ⟨GateOp.or, [14, 13]⟩,
      ⟨GateOp.not, [15]⟩,
      ⟨GateOp.and, [9, 16]⟩
    ],
    output := 17 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375605 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_57504

theorem PEqualNP.Outside.L_meta_57504 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375605 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_57504.ckt, PEqualNP.Outside.L_meta_57504.fan, by decide, PEqualNP.Outside.L_meta_57504.ev⟩

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57671

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [2, 5]⟩,
      ⟨GateOp.or, [3, 5]⟩,
      ⟨GateOp.or, [1, 3]⟩,
      ⟨GateOp.and, [5, 1]⟩,
      ⟨GateOp.and, [2, 7]⟩,
      ⟨GateOp.or, [0, 9]⟩,
      ⟨GateOp.or, [11, 10]⟩,
      ⟨GateOp.not, [12]⟩,
      ⟨GateOp.and, [6, 13]⟩,
      ⟨GateOp.and, [8, 4]⟩,
      ⟨GateOp.or, [14, 15]⟩,
      ⟨GateOp.not, [16]⟩
    ],
    output := 17 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699199 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_57671

theorem PEqualNP.Outside.L_meta_57671 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699199 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_57671.ckt, PEqualNP.Outside.L_meta_57671.fan, by decide, PEqualNP.Outside.L_meta_57671.ev⟩

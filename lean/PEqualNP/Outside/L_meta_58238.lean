import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58238

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 1]⟩,
      ⟨GateOp.or, [2, 5]⟩,
      ⟨GateOp.or, [0, 2]⟩,
      ⟨GateOp.or, [8, 3]⟩,
      ⟨GateOp.and, [9, 4]⟩,
      ⟨GateOp.or, [1, 5]⟩,
      ⟨GateOp.or, [11, 10]⟩,
      ⟨GateOp.and, [6, 7]⟩,
      ⟨GateOp.not, [13]⟩,
      ⟨GateOp.and, [12, 14]⟩,
      ⟨GateOp.and, [0, 2]⟩,
      ⟨GateOp.or, [15, 16]⟩,
      ⟨GateOp.not, [17]⟩
    ],
    output := 18 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584105 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58238

theorem PEqualNP.Outside.L_meta_58238 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584105 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58238.ckt, PEqualNP.Outside.L_meta_58238.fan, by decide, PEqualNP.Outside.L_meta_58238.ev⟩

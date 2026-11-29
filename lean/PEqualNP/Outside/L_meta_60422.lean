import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60422

def D : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.not, [2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 12]⟩], 0⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo D := by
  intro g hg
  simp only [D, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

end PEqualNP.Outside.L_meta_60422

theorem PEqualNP.Outside.L_meta_60422 : ∃ (D : PEqualNP.CircuitLowerBounds.Circuit) (p q r : Fin (7+D.size)),
  PEqualNP.MetaComplexity.FanInTwo D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 7 D ∧
  PEqualNP.NotBracket.notCount D ≤ 2 ∧ D.size ≤ 7 ∧
  ∀ t : Fin 6,
    let xs := (List.ofFn (fun i : Fin 5 => decide (i.val < t.val))) ++ [false,true]
    let w := D.wires xs
    w.getD p.val false = (20 : Nat).testBit t.val ∧
    w.getD q.val false = (24 : Nat).testBit t.val ∧
    w.getD r.val false = (38 : Nat).testBit t.val := by
  refine ⟨PEqualNP.Outside.L_meta_60422.D, ⟨13, by decide⟩, ⟨11, by decide⟩, ⟨10, by decide⟩, PEqualNP.Outside.L_meta_60422.fan, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57369

private def witnessCircuit : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates :=
      [ ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [0]⟩
      , ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩
      , ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩
      , ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 5]⟩
      , ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 9]⟩
      , ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 4]⟩
      , ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [11]⟩
      , ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 11]⟩
      , ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 12]⟩
      , ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 6]⟩
      , ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 13]⟩
      , ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 14]⟩
      ]
    output := 17 }

private theorem witness_fanInTwo : PEqualNP.MetaComplexity.FanInTwo witnessCircuit := by
  intro g hg
  simp only [witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem witness_size : witnessCircuit.size ≤ 12 := by
  decide

private theorem witness_correct :
    ∀ i j : Fin 6,
      witnessCircuit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
        (2198454 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_57369

theorem PEqualNP.Outside.L_meta_57369 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198454 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨PEqualNP.Outside.L_meta_57369.witnessCircuit,
    PEqualNP.Outside.L_meta_57369.witness_fanInTwo,
    PEqualNP.Outside.L_meta_57369.witness_size,
    PEqualNP.Outside.L_meta_57369.witness_correct⟩

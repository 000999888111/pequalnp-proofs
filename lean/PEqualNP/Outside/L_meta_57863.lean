import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57863

private def witnessCircuit : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates :=
      [ ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 4]⟩
      , ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩
      , ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 7]⟩
      , ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 3]⟩
      , ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 7]⟩
      , ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 7]⟩
      , ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 6]⟩
      , ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 12]⟩
      , ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 13]⟩
      , ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 13]⟩
      , ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [14]⟩
      , ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 9]⟩
      , ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 16]⟩
      ]
    output := 18 }

private theorem witness_fanInTwo : PEqualNP.MetaComplexity.FanInTwo witnessCircuit := by
  intro g hg
  simp only [witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem witness_size : witnessCircuit.size ≤ 13 := by
  decide

private theorem witness_correct :
    ∀ i j : Fin 6,
      witnessCircuit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
        (2147764 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_57863

theorem PEqualNP.Outside.L_meta_57863 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2147764 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨PEqualNP.Outside.L_meta_57863.witnessCircuit,
    PEqualNP.Outside.L_meta_57863.witness_fanInTwo,
    PEqualNP.Outside.L_meta_57863.witness_size,
    PEqualNP.Outside.L_meta_57863.witness_correct⟩
